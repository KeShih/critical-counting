import CritFPTAS.CA1V2I
import CritFPTAS.CA1V2_P16_Degree
import CritFPTAS.CA1V2_P4
import CritFPTAS.CA1V2_P5
import CritFPTAS.CA1V2_P6
import CritFPTAS.CA1V2_P8
import CritFPTAS.CA1V2_P3
import CritFPTAS.CA1V2_P14
import CritFPTAS.CA1V2_P15

/-!
# P16. Bounding whole signed sources by degree

CA1V2-design.md §3.2–3.3 and pivots.md:127. Each long transition can
be recovered using one bit per potential start and its kind at each
departure. The count below includes repeated occurrences. It lets us
pay for a source at any horizon once its own support spans the path.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P16.altCodex2
open Finset MeasureTheory AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words D2
set_option maxHeartbeats 850000
set_option maxRecDepth 4096
variable {d m t R : ℕ}

section Counting

def kind : Option ℕ → Fin 4
  | none => 0
  | some 0 => 1
  | some 1 => 2
  | some (_+2) => 3

def enc (f : Transitions t) : (Fin t → Fin 4) × (Fin t → Bool) :=
  (kind ∘ f, fun r => decide (∃ i, f i = some (r.val+2)))

private lemma start_lt {f : Transitions t} (hf : f ∈ transitions t)
    {i : Fin t} {r : ℕ} (hi : f i = some (r+2)) : r < i.val := by
  have hs := Fintype.mem_piFinset.mp (mem_filter.mp hf).1 i
  unfold selOpts at hs
  split at hs <;> simp [hi] at hs
  omega

/-- Every other long start strictly before i belongs to an earlier arm. -/
private lemma past {f : Transitions t} (hf : f ∈ transitions t)
    {i : Fin t} {r l : ℕ} (hi : f i = some (r+2)) (hl : l < i.val)
    (hc : ∃ j, f j = some (l+2)) : l ≤ r := by
  obtain ⟨j,hj⟩ := hc
  have hc := (mem_filter.mp hf).2
  have hi' : isLong (f i) = true := by rw [hi]; rfl
  have hj' : isLong (f j) = true := by rw [hj]; rfl
  rcases lt_trichotomy i j with h|rfl|h
  · have he := hc i j h hi' hj'
    simp [hj] at he
    omega
  · rw [hi] at hj
    simp at hj
    omega
  · have he := hc j i h hj' hi'
    simp [hi] at he
    exact (start_lt hf hj).le.trans (by omega)

private lemma read_start {f f' : Transitions t} (hf : f ∈ transitions t)
    (hf' : f' ∈ transitions t) (he : enc f = enc f')
    {i : Fin t} {r l : ℕ} (hi : f i = some (r+2)) (hl : f' i = some (l+2)) :
    l ≤ r := by
  have hl' := start_lt hf' hl
  let a : Fin t := ⟨l,hl'.trans i.isLt⟩
  have ha : (enc f).2 a = true := by
    rw [he]
    exact decide_eq_true (show ∃ j, f' j = some (a.val+2) from ⟨i,hl⟩)
  exact past hf hi hl' (of_decide_eq_true ha)

lemma enc_inj : Set.InjOn (enc (t := t)) (transitions t : Set (Transitions t)) := by
  intro f hf f' hf' he
  funext i
  have hk : kind (f i) = kind (f' i) := congrFun (congrArg Prod.fst he) i
  rcases h₁ : f i with _ | (_ | _ | a) <;>
    rcases h₂ : f' i with _ | (_ | _ | b) <;>
    simp [h₁,h₂,kind] at hk ⊢
  exact Nat.le_antisymm (read_start hf' hf he.symm h₂ h₁) (read_start hf hf' he h₁ h₂)

lemma transition_count (t : ℕ) : (transitions t).card ≤ 2^(3*t) := by
  refine le_trans (card_le_card_of_injOn enc (fun _ _ => mem_univ _) enc_inj) ?_
  simp only [card_univ,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,
    Fintype.card_bool,← mul_pow,pow_mul]
  exact le_rfl

-- The factors count the initial choice, transition, signs, sides and centers.
def bits (d t : ℕ) := 1 + (3*t + (2*t + (3*d*t + t)))

private lemma flat_length {α β : Type} {l : List α} {f : α → List β} {n b : ℕ}
    (hl : l.length ≤ n) (hf : ∀ x, (f x).length ≤ b) : (l.flatMap f).length ≤ n * b := by
  refine le_trans ?_ (Nat.mul_le_mul_right b hl)
  clear hl
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul,add_comm]
    exact Nat.add_le_add ih (hf a)

theorem source_count (d t : ℕ) : (sources d t).length ≤ 2 ^ bits d t := by
  unfold sources bits
  simp only [pow_add]
  refine flat_length (by decide) fun f => flat_length ?_ fun g =>
    flat_length ?_ fun e => flat_length ?_ fun v => ?_
  · simpa only [tables,ordered,length_sort] using transition_count t
  · simp only [endTables,tables,ordered,length_sort]
    refine le_trans (card_le_univ _) ?_
    simp [Ends,pow_mul]
  · simp only [sideTables,tables,ordered,length_sort,card_univ]
    simp only [Sides,Row,SideChoice,Fintype.card_fun,Fintype.card_fin,
      Fintype.card_prod,Fintype.card_bool,Fintype.card_option,pow_mul]
    exact Nat.pow_le_pow_left ((Nat.pow_le_pow_left (by decide : 2 * (2+1) ≤ 2^3) _).trans
      (Nat.pow_le_pow_right (by decide) (Nat.sub_le d 1))) _
  · simp only [centers,List.length_map,ordered,length_sort,card_powerset]
    exact Nat.pow_le_pow_right (by decide) ((card_le_univ _).trans (Fintype.card_fin t).le)

end Counting

section Span

def degree (R : ℕ) (s : Source d t) : ℕ :=
  (raw R s).card + s.xdegree + s.wdegree

/-- A switch covers its physical bit and the successor of that bit.
The first bit of each long arm pays for the left endpoint too. -/
def footprint (R : ℕ) (s : Source d t) : Finset ℕ :=
  ((raw R s).image fun q => q-R) ∪ ((raw R s).image fun q => q+1-R)

private lemma mark {s : Source d t} (hr : 1 ≤ R) {i : ℕ} (hi : i ∈ s.need) :
    i ∈ footprint R s ∧ i-1 ∈ footprint R s := by
  have hq : i+R-1 ∈ raw R s := mem_biUnion.mpr ⟨i,hi,mem_Ico.mpr ⟨by omega,by omega⟩⟩
  exact ⟨mem_union_right _ (mem_image.mpr ⟨_,hq,by omega⟩),
    mem_union_left _ (mem_image.mpr ⟨_,hq,by omega⟩)⟩

def marked (v : Sides d t) (b : Bool) : Finset ℕ :=
  (univ.filter fun k => (axisLabels (v k) b).Nonempty).image Fin.val

private lemma marked_le (v : Sides d t) (b : Bool) :
    (marked v b).card ≤ ∑ k, (axisLabels (v k) b).card := by
  unfold marked
  refine card_image_le.trans ?_
  let U := univ.filter fun k => (axisLabels (v k) b).Nonempty
  calc
    U.card = ∑ _k ∈ U, 1 := by simp
    _ ≤ ∑ k ∈ U, (axisLabels (v k) b).card :=
      sum_le_sum fun _ h => card_pos.mpr (mem_filter.mp h).2
    _ ≤ ∑ k, (axisLabels (v k) b).card := sum_le_sum_of_subset (subset_univ _)

theorem support_le {s : Source d t} (hr : 1 ≤ R) (hs : s ∈ sources d t) :
    (support R s).card ≤ 2 * degree R s := by
  obtain ⟨pin,f,e,v,C,rfl,hf,_⟩ := P3.source_mem hs
  let s := source pin f e v C
  have sub : support R s ⊆ footprint R s ∪ (marked v false ∪ marked v true) := by
    intro i hi
    simp only [support,mem_union,mem_biUnion,mem_univ,true_and] at hi
    rcases hi with ((hi | hi) | ⟨k,hk⟩) | ⟨k,hk⟩
    · exact mem_union_left _ (mark hr (s := s) (mem_union_left _ (mem_union_left _ hi))).1
    · exact mem_union_left _ (mem_union_left _ hi)
    · apply mem_union_left
      change i ∈ armSites k.val (f k) at hk
      have pay (j : ℕ) (hj : j ∈ armNeed k.val (e k) (f k)) : j ∈ footprint R s ∧
          j-1 ∈ footprint R s := mark hr (mem_union_left _
            (mem_union_right _ (mem_biUnion.mpr ⟨k,mem_univ _,hj⟩)))
      rcases ha : f k with _ | (_ | _ | r) <;> simp [armSites,ha] at hk
      · simpa [hk] using (pay (k.val+1) (by simp [ha,armNeed])).2
      · simpa [hk] using (pay k.val (by simp [ha,armNeed])).1
      · by_cases h : i = r
        · simpa [h] using (pay (r+1) (by simp [ha,armNeed,start_lt hf ha])).2
        exact (pay i (by simp [ha,armNeed]; omega)).1
    · simp only [s,row_source] at hk
      split at hk
      · rename_i hv
        rw [mem_singleton] at hk
        subst i
        obtain ⟨j,hj⟩ := hv
        by_cases h : (v k j).1 = true
        · have h' : k.val ∈ sideNeed k.val (v k) := by
            rw [sideNeed,if_pos ⟨j,h⟩]
            exact mem_singleton_self _
          exact mem_union_left _ (mark hr (s := s)
            (mem_union_right _ (mem_biUnion.mpr ⟨k,mem_univ _,h'⟩))).1
        rcases he : (v k j).2 with _ | b
        · have := (mem_filter.mp hj).2
          simp [selected,h,he] at this
        have hx : k.val ∈ marked v b := mem_image.mpr ⟨k,
          mem_filter.mpr ⟨mem_univ _,j,mem_filter.mpr ⟨mem_univ _,he⟩⟩,rfl⟩
        exact mem_union_right _ (by cases b <;> simp [hx])
      · simp at hk
  refine (card_le_card sub).trans ((card_union_le _ _).trans ((Nat.add_le_add
    ((card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le))
    ((card_union_le _ _).trans (Nat.add_le_add (marked_le v false) (marked_le v true)))).trans ?_))
  change (raw R s).card + (raw R s).card + (s.xdegree+s.wdegree) ≤ 2 * degree R s
  unfold degree
  omega

lemma close_le (g t : ℕ) (U : Finset ℕ) :
    (closeSet g t U).card ≤ U.card * (g+1) := by
  have hs : closeSet g t U ⊆ U.biUnion (fun i => Icc i (i+g)) := by
    intro i hi
    obtain ⟨a,ha,b,_,h₁,h₂,h₃⟩ := (mem_filter.mp hi).2
    exact mem_biUnion.mpr ⟨a,ha,mem_Icc.mpr ⟨h₁,h₂.trans h₃⟩⟩
  refine (card_le_card hs).trans (card_biUnion_le.trans ?_)
  simpa using (sum_le_sum (s := U) (f := fun i => (Icc i (i+g)).card)
    (g := fun _ => g+1) fun i _ => by rw [Nat.card_Icc]; omega)

lemma degree_pos {s : Source d t} (hr : 1 ≤ R) (hs : s ∈ sources d t)
    (ha : s.occurrence ≠ [0]) : 0 < degree R s := by
  by_contra hn
  apply ha
  apply P7.zero_occurrence hr hs
  change ((raw R s).card,s.xdegree,s.wdegree) = (0,0,0)
  unfold degree at hn
  simp only [Prod.mk.injEq]
  omega

theorem covered_span {x : Instc d} {L : Plan d} {p : Par} {s : Source d x.t}
    (hr : 1 ≤ p.R) (hs : s ∈ original x) (ha : s.occurrence ≠ [0])
    (hc : P7.Covered L p x s) :
    x.t+1 ≤ 4 * degree p.R s * (L.block.g+1) := by
  have h := (card_le_card hc).trans (close_le ..)
  rw [Nat.card_Icc,Nat.sub_zero] at h
  refine h.trans (Nat.mul_le_mul_right _ ?_)
  have ht := card_insert_le x.t (support p.R s)
  have h₀ := card_insert_le 0 (insert x.t (support p.R s))
  have := support_le hr hs
  have := degree_pos hr hs ha
  omega

end Span


open D0 AH.N.RD8S
variable (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par) (x : Instc d)
local notation "L₀" => (plan hd Q ε h)
local notation "r₀" => (D0.tube hd ε h)
local notation "E₀" => (D0.envelope hd ε h)

section Rates

theorem fit {g n : ℕ} (hg : 6 ≤ g) (ht : t+1 ≤ 4*n*(g+1)) :
    bits d t + (t+2+Short.valueBits d t) ≤ (g+2*g+4)*(g+1)*(4*(d+2)+1)*n := by
  calc
    _ ≤ (5*d+10)*(t+1) := by unfold bits Short.valueBits; nlinarith
    _ ≤ (5*d+10)*(4*n*(g+1)) := Nat.mul_le_mul_left _ ht
    _ = (4*(5*d+10))*(g+1)*n := by ring
    _ ≤ ((g+2*g+4)*(4*(d+2)+1))*(g+1)*n := by
      gcongr ?_ * _ * _
      nlinarith [Nat.mul_le_mul_right d hg]
    _ = _ := by ring

theorem span_price {n : ℕ} (ht : t+1 ≤ 4*n*((layout hd ε).g+1)) :
    bits d t + (t+2+Short.valueBits d t) ≤ padding hd ε * n := by
  refine (fit (le_max_left _ _) ht).trans (Nat.mul_le_mul_right _ ?_)
  unfold padding sitePrice D0.span D0.roles
  exact le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
    (show gap d (small hd ε) + 2*gap d (small hd ε) + 4 ≤ _ from
      Nat.add_le_add_right (Nat.add_le_add_right (Nat.le_add_left _ _) _) _)))
    (Nat.le_add_right _ _ |>.trans (Nat.le_add_right _ _))

lemma envelope_ge : (2 : ℝ)^padding hd ε ≤ E₀ := by
  have hu : reserve hd ε h ≤ E₀ := by
    unfold envelope
    have ht : 0 ≤ tieCount hd ε := by unfold tieCount; positivity
    repeat' apply le_add_of_le_of_nonneg _ (abs_nonneg _)
    linarith only [ht]
  have hs := small_pos hd h
  refine le_trans ?_ hu
  refine le_trans (pow_le_pow_left₀ (by norm_num)
    (show (2 : ℝ) ≤ d + 2 by linarith [Nat.cast_nonneg (α := ℝ) d]) _) ?_
  apply le_mul_of_one_le_left (by positivity)
  repeat' apply le_add_of_le_of_nonneg _ (by positivity)
  exact le_rfl

def share (d t : ℕ) : ℝ := (1/64) / 2^bits d t

lemma share_nonneg : 0 ≤ share d t := by unfold share; positivity

lemma afford {n : ℕ} (hn : 1 ≤ n) (ht : t+1 ≤ 4*n*((layout hd ε).g+1)) :
    (2*r₀)^n * 2^(t+2) * 2^Short.valueBits d t ≤ share d t := by
  have hp := tube_pos hd ε h
  have he := envelope_pos hd ε h
  have hb : (2 : ℝ)^(bits d t + (t+2+Short.valueBits d t)) ≤ E₀ ^ n := by
    refine (pow_le_pow_right₀ (by norm_num) (span_price hd ε ht)).trans ?_
    rw [pow_mul]
    exact pow_le_pow_left₀ (by positivity) (envelope_ge hd ε h) _
  rw [share,le_div_iff₀ (by positivity)]
  calc
    _ = (2*r₀)^n * 2^(bits d t + (t+2+Short.valueBits d t)) := by
      rw [pow_add _ (bits d t),pow_add _ (t+2)]
      ring
    _ ≤ (2*r₀)^n * E₀ ^ n := mul_le_mul_of_nonneg_left hb (by positivity)
    _ = (2*r₀*E₀)^n := (mul_pow _ _ _).symm
    _ ≤ (1/64:ℝ)^n := pow_le_pow_left₀ (by positivity) (Short.rate hd ε h).1 _
    _ ≤ (1/64:ℝ) := by
      simpa only [pow_one] using pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/64)
        (by norm_num) hn

lemma total_share (l : List (Source d t)) (hl : l.length ≤ (sources d t).length) :
    (l.length : ℝ) * share d t ≤ 1/64 := by
  have hc : (l.length : ℝ) ≤ 2 ^ bits d t := by exact_mod_cast hl.trans (source_count d t)
  unfold share
  rw [← mul_div_assoc,div_le_iff₀ (by positivity),mul_comm]
  exact mul_le_mul_of_nonneg_left hc (by norm_num)

end Rates

section Packet
variable (w : Word d x.t) (ρ : Fin x.t → Fin m) (u : U3) (z v : ℂ)
local notation "P₀" => (permanents x.P w)
local notation "μ₀" => (μ L₀ p x)
local notation "F₀" => (Short.packet hd Q ε h p x w ρ u)

theorem grade_bound (hu : ∀ i, ‖u i‖ ≤ r₀) (hz : ‖z‖ ≤ Real.exp r₀)
    (s : Source d x.t) (hs : s ∈ original x)
    (hn : 1 ≤ degree p.R s)
    (ht : x.t+1 ≤ 4 * degree p.R s * ((L₀).block.g+1)) {k : ℕ}
    (hk : k ≤ degree p.R s + 1 + (x.t + 1)) :
    ‖z ^ k * P3.weight Q L₀ p x w ρ u (start L₀ p x P₀ s)‖ ≤ share d x.t := by
  let n := degree p.R s
  let f := fun σ => bracket Q x w ρ s σ
  have hp := tube_pos hd ε h
  have hm : ‖mon (s.degree p.R) u‖ ≤ r₀ ^ n := by
    unfold mon n degree
    rw [norm_mul,norm_mul,norm_pow,norm_pow,norm_pow,pow_add,pow_add]
    gcongr <;> exact pow_le_pow_left₀ (norm_nonneg _) (hu _) _
  have hm' : ‖z ^ k * mon (s.degree p.R) u‖ ≤ (2*r₀)^n * 2^(x.t+2) := by
    rw [norm_mul,norm_pow]
    calc
      _ ≤ (2 : ℝ) ^ (n + (x.t+2)) * (r₀ ^ n) := by
        refine mul_le_mul ?_ hm (by positivity) (by positivity)
        exact (pow_le_pow_left₀ (norm_nonneg z) (hz.trans (Short.exp_le hd ε h)) _).trans
          (pow_le_pow_right₀ (by norm_num) (by unfold n; omega))
      _ = _ := by rw [pow_add,mul_pow]; ring
  have hf : ‖∑ σ ∈ indepSets x.P.G x.P.S, (gibbsW x.P σ : ℂ) * f σ‖ ≤
      2 ^ Short.valueBits d x.t := by
    refine (norm_sum_le _ _).trans ?_
    refine le_trans (b := ∑ σ ∈ indepSets x.P.G x.P.S,
      gibbsW x.P σ * (2 : ℝ) ^ Short.valueBits d x.t)
      (sum_le_sum fun σ _ => ?_) (by rw [← sum_mul,sum_gibbsW x.P hd,one_mul])
    have hg := (N2.gibbsW_pos x.P hd σ).le
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hg]
    exact mul_le_mul_of_nonneg_left (Short.bracket_le hd Q x w ρ s σ) hg
  unfold P3.weight
  simp_rw [P3.start_eq Q L₀ p x (P3.gap_pos hd Q ε h) w ρ s hs]
  rw [← mul_assoc,norm_mul]
  exact (mul_le_mul hm' hf (norm_nonneg _) (by positivity)).trans (afford hd ε h hn ht)


lemma packet_diff
    (hu : ∀ i, ‖u i‖ ≤ r₀) (hz : ‖z‖ ≤ Real.exp r₀)
    (hr : 1 ≤ p.R) (s : Source d x.t) (hs : s ∈ original x)
    (hc : P7.Covered L₀ p x s) :
    Integrable (fun η => F₀ z v s η - F₀ 0 v s η) μ₀ ∧
    ‖∫ η, F₀ z v s η - F₀ 0 v s η ∂μ₀‖ ≤ share d x.t := by
  classical
  let a := start L₀ p x P₀ s
  have hw : a.work = [.ob 0 x.t []] := P7.start_covered L₀ p x w hc
  let P := insert 0 (insert x.t P₀)
  let U := support p.R s
  have hf : a.fixed = [(0,x.t)] := by
    change fixedSpans (L₀).block.g x.t P U = _
    simp [fixedSpans, P, U, P7.full_span hc, P7.first_wit]
  have hsrc : a.src = s := rfl
  by_cases hn : s.occurrence = [0]
  · have hu' : unfinishedAny a.work = false := by rw [hw]; rfl
    have hspl : split L₀ p x a = [[]] := by simp [split,hu',hsrc,hn]
    have he (z : ℂ) (η : Ω L₀ p x) : F₀ z v s η = 1 := by
      have hc : compatible L₀ p x w [] := Or.inl rfl
      unfold a at hspl
      simp [Short.packet,hspl,hc]
    simp only [he,sub_self,integral_zero,norm_zero]
    refine ⟨integrable_const _,?_⟩
    exact share_nonneg
  have hp : a.walls = [(0,x.t)] := by
    change paidWalls (L₀).block.g x.t P U a.fixed = _
    rw [hf]
    simp [paidWalls,P,U,P7.active hs hn p.R,P7.first_wit]
    apply P7.full_span
    intro i hi
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (mem_Icc.mp hi).2), i,hi,i,hi,
      le_rfl,le_rfl,Nat.le_add_right _ _⟩
  obtain ⟨b,he⟩ := P7.wall_split L₀ p x hd w a hs hn hw rfl hp hf
  let I := P7.wallPart L₀ p x w s b (P7.slot0 hd)
  have hcomp : compatible L₀ p x w [I] :=
    P7.wall_compatible L₀ p x hd (P3.gap_pos hd Q ε h) w s b
  change split L₀ p x (start L₀ p x P₀ s) = [[I]] at he
  have he' (z v : ℂ) (η : Ω L₀ p x) :
      F₀ z v s η = z^I.cost * P7.total L₀ p x Q w ρ u [a] η := by
    have hrow : D4.rows I.recd = [] := rfl
    unfold Short.packet P7.total P7.packet a
    simp [he,hcomp,full,D8.scalar,hrow]
    ring
  have hi : I.cost ≠ 0 := by
    let n := (s.degree p.R).1 + (s.degree p.R).2.1 + (s.degree p.R).2.2
    change n + 0 + 1 + (Icc 0 x.t \ D4.blockers (P7.wall s b)).card + 0 + 0 ≠ 0
    omega
  have hg := P6.grid hd Q ε h p x
  have hb := P7.wall_balanced L₀ p x Q w ρ u hd (P3.gap_pos hd Q ε h) hg.2.1 hg.2.2.1
    s hs hw hf hp
  simp only [he',zero_pow hi,zero_mul,sub_zero]
  refine ⟨hb.1.const_mul _,?_⟩
  unfold a
  rw [integral_const_mul,hb.2,List.map_singleton,List.sum_singleton]
  exact grade_bound hd Q ε h p x w ρ u z hu hz s hs (degree_pos hr hs hn)
    (covered_span hr hs hn hc) (Short.wall_cost hd Q ε h p x w s b (P7.slot0 hd))
open Classical in
def covered (L : Plan d) (p : Par) (x : Instc d) : List (Source d x.t) :=
  (original x).filter fun s => decide (P7.Covered L p x s)

def whole (η : Ω L₀ p x) :=
  ((covered L₀ p x).map (fun s => F₀ z v s η)).sum -
    ((covered L₀ p x).map (fun s => F₀ 0 v s η)).sum

/-- The total of all nonconstant sources spanning the entire path is small.
This estimate is uniform in the path length and in the second mask. -/
theorem whole_small (hr : 1 ≤ p.R) (hu : ∀ i, ‖u i‖ ≤ r₀)
    (hz : ‖z‖ ≤ Real.exp r₀) :
    Integrable (whole hd Q ε h p x w ρ u z v) μ₀ ∧
    ‖∫ η, whole hd Q ε h p x w ρ u z v η ∂μ₀‖ ≤ 1/64 := by
  classical
  have hb := Short.integrated (μ := μ₀) (F₀ z v) (F₀ 0 v) (covered L₀ p x) (share d x.t)
    fun s hs => packet_diff hd Q ε h p x w ρ u z v hu hz hr s (List.mem_filter.mp hs).1
      (of_decide_eq_true (List.mem_filter.mp hs).2)
  exact ⟨hb.1, hb.2.trans (total_share (covered L₀ p x) (List.length_filter_le ..))⟩

end Packet


section Partition

variable (L : Plan d) (w : Word d x.t)
local notation "P₀" => (permanents x.P w)

/-- A closed class of finished sources keeps all its multiplicities in
every round. Other sources can branch or disappear without affecting it. -/
theorem filter_layer (b : Source d x.t → Bool)
    (hb : ∀ s ∈ original x, b s → unfinishedAny (start L p x P₀ s).work = false)
    (n : ℕ) :
    (P3.layer L p x w n).filter (fun a => b a.src) =
      ((original x).filter b).map (start L p x P₀) := by
  induction n with
  | zero =>
    change ((original x).map (start L p x P₀)).filter _ = _
    rw [List.filter_map]
    rfl
  | succ n ih =>
    rw [P3.layer_succ,← ih]
    have step (a : Replay d x.t) (ha : a ∈ P3.layer L p x w n) :
        (reduce L x P₀ a).filter (fun a => b a.src) = [a].filter (fun a => b a.src) := by
      by_cases h : b a.src = true
      · have hu := hb a.src (P3.layer_reach p x L w ha).1 h
        have hd : unfinishedAny a.work = false := by
          conv => lhs; arg 1; rw [P7.start_only L p x w ha hu]
          exact hu
        rw [reduce,hd]
        rfl
      · rw [List.filter_cons_of_neg (p := fun a => b a.src) (a := a) h,List.filter_nil]
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro y hy
        obtain ⟨hy,hy'⟩ := List.mem_filter.mp hy
        apply h
        unfold reduce at hy
        split at hy
        · obtain ⟨z,_,rfl⟩ := List.mem_map.mp hy
          exact hy'
        · rw [List.mem_singleton] at hy
          rwa [← hy]
    clear ih
    generalize P3.layer L p x w n = l at *
    induction l with
    | nil => rfl
    | cons a l ih =>
      rw [List.flatMap_cons,List.filter_append,step a List.mem_cons_self,
        ih (fun a ha => step a (List.mem_cons_of_mem _ ha)),← List.filter_append]
      rfl

open Classical in
def isolated (L : Plan d) (p : Par) (x : Instc d) (s : Source d x.t) : Bool :=
  decide (P7.Covered L p x s ∨ s.occurrence = [0])

theorem filter_finals :
    (finals L p x P₀).filter (fun a => isolated L p x a.src) =
      ((original x).filter (isolated L p x)).map (start L p x P₀) := by
  classical
  apply filter_layer p x L w _ _ (rounds L p x P₀)
  intro s hs h
  unfold isolated at h
  rcases of_decide_eq_true h with hc|h₀
  · rw [P7.start_covered L p x w hc]
    rfl
  exact P7.neutral_work L p x w hs h₀

private lemma split_sum {α : Type} (l : List α) (b : α → Bool) (f : α → ℂ) :
    (l.map f).sum = ((l.filter b).map f).sum + ((l.filter fun x => !b x).map f).sum := by
  induction l with
  | nil => simp
  | cons x l ih =>
    cases h : b x <;> simp [h,ih,add_left_comm,add_assoc]

open Classical in
def chunk (ρ : Fin x.t → Fin m) (u : U3) (z v : ℂ) (η : Ω L p x)
    (a : Replay d x.t) : ℂ :=
  (((split L p x a).filter (fun c => decide (compatible L p x w c))).map
    fun c => (c.map fun I => full Q L p x w ρ η I u z v).prod).sum

variable (ρ : Fin x.t → Fin m) (u : U3) (z v : ℂ)
local notation "F₀" => (Short.packet hd Q ε h p x w ρ u)
local notation "μ₀" => (μ L₀ p x)

def rest (η : Ω L p x) :=
  ((P7.residual L p x w).map (chunk Q p x L w ρ u z v η)).sum

theorem partition (η : Ω L₀ p x) :
    shadow Q L₀ p x w ρ η u z v =
      (((original x).filter (isolated L₀ p x)).map fun s => F₀ z v s η).sum +
      rest Q p x L₀ w ρ u z v η := by
  classical
  have hs : shadow Q L₀ p x w ρ η u z v =
      ((finals L₀ p x P₀).map (chunk Q p x L₀ w ρ u z v η)).sum := by
    unfold shadow D8.placements chunk
    induction finals L₀ p x P₀ with
    | nil => rfl
    | cons a l ih =>
      simp only [List.flatMap_cons,List.filter_append,List.map_append,
        List.sum_append,List.map_cons,List.sum_cons,ih]
  rw [hs,split_sum _ (fun a => isolated L₀ p x a.src),filter_finals,List.map_map]
  rfl

private lemma neutral_packet (s : Source d x.t) (hs : s ∈ original x)
    (hn : s.occurrence = [0]) (η : Ω L₀ p x) : F₀ z v s η = 1 := by
  classical
  have hu := P7.neutral_work L₀ p x w hs hn
  have hc : compatible L₀ p x w [] := Or.inl rfl
  have he : (start L₀ p x P₀ s).src = s := rfl
  simp [Short.packet,split,hu,he,hn,hc]

private lemma drop_neutral (η : Ω L₀ p x) :
    (((original x).filter (isolated L₀ p x)).map fun s => F₀ z v s η).sum -
      (((original x).filter (isolated L₀ p x)).map fun s => F₀ 0 v s η).sum =
      whole hd Q ε h p x w ρ u z v η := by
  classical
  unfold whole covered
  generalize he : original x = l
  have hs : ∀ s ∈ l, s ∈ original x := by rw [he]; exact fun _ h => h
  clear he
  induction l with
  | nil => rfl
  | cons s l ih =>
    have ht := ih fun y hy => hs y (List.mem_cons_of_mem _ hy)
    by_cases hc : P7.Covered L₀ p x s
    · have hi : isolated L₀ p x s := by simp [isolated,hc]
      simp only [List.filter_cons,hi, hc,decide_true,ite_true,List.map_cons,List.sum_cons]
      linear_combination ht
    by_cases hn : s.occurrence = [0]
    · have hi : isolated L₀ p x s := by simp [isolated,hn]
      have hu := neutral_packet hd Q ε h p x w ρ u z v s (hs _ List.mem_cons_self) hn η
      have hv := neutral_packet hd Q ε h p x w ρ u 0 v s (hs _ List.mem_cons_self) hn η
      simpa [List.filter_cons,hi,hc,hu,hv] using ht
    have hi : isolated L₀ p x s = false := by simp [isolated,hc,hn]
    simpa [List.filter_cons,hi,hc] using ht

theorem shadow_eq (hx : OK (L₀).K ε p x) (hw : x.P.live w) (η : Ω L₀ p x) :
    shadow Q L₀ p x w ρ η u z v =
      1 + whole hd Q ε h p x w ρ u z v η +
      (rest Q p x L₀ w ρ u z v η - rest Q p x L₀ w ρ u 0 v η) := by
  have h₀ := shadow_zero_cost hd Q ε h p x hx w (x.P.sdl_bareLive_of_live w hw) ρ η u v
  rw [partition] at h₀
  rw [partition,← drop_neutral]
  linear_combination h₀

end Partition


section Integral
variable (w : Word d x.t) (ρ : Fin x.t → Fin m) (u : U3) (z v : ℂ)
local notation "μ₀" => (μ L₀ p x)
local notation "P₀" => (permanents x.P w)

/-- All cost-zero contributions have already been removed from the remainder. -/
lemma rest_zero (hx : OK (L₀).K ε p x) (hw : x.P.live w) (η : Ω L₀ p x) :
    rest Q p x L₀ w ρ u 0 v η = 0 := by
  classical
  have hm := missing_proof hd Q ε h p x hx
  have hp := paid_proof hd Q ε h p x hx hm
    (origin_proof hd Q ε h p x hx) (walls_proof hd Q ε h p x hx)
  apply List.sum_eq_zero
  intro y hy
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hy
  obtain ⟨hf,hn⟩ := List.mem_filter.mp ha
  have hn' : a.src.occurrence ≠ [0] := by
    intro he
    simp [he] at hn
  unfold chunk
  apply List.sum_eq_zero
  intro r hr
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hr
  obtain ⟨hs,hco⟩ := List.mem_filter.mp hc
  have hpl : c ∈ D8.placements L₀ p x w :=
    List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨a,hf,hs⟩,hco⟩
  have hne : c.isEmpty = false := by
    simp only [split,hn',if_false] at hs
    split at hs
    · contradiction
    obtain ⟨bs,_,hb⟩ := List.mem_flatMap.mp hs
    simpa using (List.mem_filter.mp hb).2
  cases c with
  | nil => contradiction
  | cons I c =>
    have hi := (hm w (x.P.sdl_bareLive_of_live w hw)).2 _ hpl I List.mem_cons_self
    simp [full,zero_pow (hp I hi).1.ne']

def meanRest : ℂ := ∫ η, rest Q p x L₀ w ρ u z v η ∂μ₀

theorem mean_error (hx : OK (L₀).K ε p x) (hw : x.P.live w)
    (hu : ∀ i, ‖u i‖ ≤ r₀) (hz : ‖z‖ ≤ Real.exp r₀) :
    ‖avg hd Q ε h p x u z v w ρ - meanRest hd Q ε h p x w ρ u z v - 1‖ ≤ 1/64 := by
  have he := whole_small hd Q ε h p x w ρ u z v hx.1 hu hz
  have hμ := CritFPTAS.CA1V2J.prob L₀ p x
  have hi : Integrable (fun η => shadow Q L₀ p x w ρ η u z v) μ₀ :=
    (shadow_bm hd Q ε h p x w ρ u z v).integrable
  have hj : Integrable (fun _ : Ω L₀ p x => (1 : ℂ)) μ₀ := integrable_const _
  have hr : rest Q p x L₀ w ρ u z v = fun η =>
      shadow Q L₀ p x w ρ η u z v - (1 + whole hd Q ε h p x w ρ u z v η) := by
    funext η
    rw [shadow_eq hd Q ε h p x w ρ u z v hx hw,rest_zero hd Q ε h p x w ρ u v hx hw]
    ring
  unfold meanRest avg
  have hj' : Integrable (fun η => 1 + whole hd Q ε h p x w ρ u z v η) μ₀ := hj.add he.1
  simp only [hr]
  rw [integral_sub hi hj', integral_add hj he.1,
    integral_const,probReal_univ,one_smul]
  rw [sub_sub_cancel,add_sub_cancel_left]
  exact he.2

end Integral

section Posterior

local notation "D₀" => (make hd Q ε h p x)
local notation "X₀" => SC.KID.extFull x.P x.Dr p.rb p.bexp x.n x.T x.t

def residualPosterior (u : U3) (z v : ℂ) (w : Word d x.t) : ℂ :=
  (X₀ w : ℂ) * ∑ ρ, (postW Q w ρ : ℂ) * meanRest hd Q ε h p x w ρ u z v

def rhs (C : ℝ) (n : ℕ) (T : ℝ) := C * (2*(n : ℝ)+2)^C * Real.exp (C*T)

variable (u : U3) (z v : ℂ)
local notation "R₀" => (residualPosterior hd Q ε h p x u z v)

lemma exterior_le (hx : OK (L₀).K ε p x) (w : Word d x.t) (hw : x.P.live w) :
    ‖(X₀ w : ℂ)‖ ≤ 4/3 := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,hD,_⟩ := hx
  obtain ⟨h0,h1⟩ := dampU_nonneg_le_one x.P x.Dr (x.P.sdl_sandwich_bounds hD)
    p.rb p.bexp w hw
  obtain ⟨hm0,hm1⟩ := AH.N.rd11_maskV_mem x.P x.n x.T x.t w
  have hc := cstar_nonneg hd
  rw [Complex.norm_real,Real.norm_eq_abs,SC.KID.extFull,
    abs_of_nonneg (mul_nonneg (mul_nonneg hm0 hc) h0)]
  exact (mul_le_of_le_one_right (mul_nonneg hm0 hc) h1).trans
    ((mul_le_of_le_one_left hc hm1).trans (cstar_le_four_thirds hd))

/-- Only the remaining signed posterior enters the path estimate. The unit
term, spanned sources and the outside mask together use less than 3/2. -/
theorem posterior_error (hx : OK (L₀).K ε p x) (hu : ∀ i, ‖u i‖ ≤ r₀)
    (hz : ‖z‖ ≤ Real.exp r₀) (hv : v ∈ InterpLog.tube (L₀).K.rv)
    (w : Word d x.t) (hw : x.P.live w) :
    ‖(∑ ρ, (postW Q w ρ : ℂ) * (D₀).kit.model.base.phiAt w ρ u z v) - R₀ w‖ ≤ 3/2 := by
  have he (ρ : Fin x.t → Fin m) :
      (D₀).kit.model.base.phiAt w ρ u z v = (X₀ w : ℂ) * avg hd Q ε h p x u z v w ρ :=
    (analytic_proof hd Q ε h p x hx w hw ρ u z v ((P8.dom_tube hd Q ε h).2 hv)).2
  unfold residualPosterior
  rw [Finset.mul_sum,← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ ρ, postW Q w ρ * (3/2) := by
      refine sum_le_sum fun ρ _ => ?_
      rw [he,mul_left_comm (X₀ w : ℂ),← mul_sub,← mul_sub,norm_mul,
        Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (postW_nonneg Q w ρ)]
      apply mul_le_mul_of_nonneg_left _ (postW_nonneg Q w ρ)
      rw [norm_mul]
      have hm := mean_error hd Q ε h p x w ρ u z v hx hw hu hz
      refine le_trans (b := 4/3 * (1/64+1)) (mul_le_mul (exterior_le hd Q ε h p x hx w hw) ?_
        (norm_nonneg _) (by norm_num)) (by norm_num)
      exact (norm_le_norm_sub_add _ (1 : ℂ)).trans (by simp only [norm_one]; linarith)
    _ = _ := by rw [← sum_mul,postW_sum Q hd,one_mul]

/-- The variational test is on the live subprobability itself. In particular,
no conditioning on survival is charged to a long masked path. -/
def logCost (w : Word d x.t) : ℝ := Real.log (1 + ‖R₀ w‖^2)

def price (C : ℝ) (n : ℕ) (T : ℝ) := Real.log ((rhs C n T)^2 / 4)

open SCProb in
def EntropyBound : Prop :=
  let m : Word d x.t → ℝ := liveMass (x.P.toTree hd)
  let f := logCost hd Q ε h p x u z v
  let q := tilt m f
  ∑ w, q w * f w ≤ kl q m + price (L₀).K.CB x.n x.T

lemma cost_eq (w : Word d x.t) :
    Real.exp (logCost hd Q ε h p x u z v w) = 1 + ‖R₀ w‖^2 :=
  Real.exp_log (by positivity)

theorem residual_moment (hb : EntropyBound hd Q ε h p x u z v) :
    ∑ w : Word d x.t, liveMass (x.P.toTree hd) w * (1 + ‖R₀ w‖^2) ≤
      (rhs (L₀).K.CB x.n x.T)^2 / 4 := by
  let M : Word d x.t → ℝ := liveMass (x.P.toTree hd)
  let f := logCost hd Q ε h p x u z v
  simp_rw [← cost_eq hd Q ε h p x u z v]
  by_cases h0 : 0 < ∑ w, M w * Real.exp (f w)
  · have he := SCProb.kl_tilt_eq M f (fun w => liveMass_nonneg _ _) h0
    have hs : 1 ≤ (L₀).K.CB := (kbdSpec hd ε h).1
    have hc : 0 < (L₀).K.CB := zero_lt_one.trans_le hs
    apply (Real.log_le_log_iff h0 (by unfold rhs; positivity)).mp
    unfold EntropyBound price at hb
    dsimp only at hb
    change ∑ w, SCProb.tilt M f w * f w ≤ SCProb.kl (SCProb.tilt M f) M + _ at hb
    linarith only [he,hb]
  exact (not_lt.mp h0).trans (by positivity)

theorem square_of_entropy (hx : OK (L₀).K ε p x) (hu : ∀ i, ‖u i‖ ≤ r₀)
    (hz : ‖z‖ ≤ Real.exp r₀) (hv : v ∈ InterpLog.tube (L₀).K.rv)
    (hb : EntropyBound hd Q ε h p x u z v) : SquareBound hd Q ε h p x u z v := by
  have hm := residual_moment hd Q ε h p x u z v hb
  unfold SquareBound
  refine le_trans (b := 4 * ∑ w : Word d x.t, liveMass (x.P.toTree hd) w *
      (1 + ‖R₀ w‖^2)) ?_ (by unfold rhs at hm; linarith only [hm])
  rw [Finset.mul_sum]
  refine sum_le_sum fun w _ => ?_
  by_cases hw : x.P.live w
  · rw [mul_left_comm (4:ℝ)]
    apply mul_le_mul_of_nonneg_left _ (liveMass_nonneg _ _)
    have he := posterior_error hd Q ε h p x u z v hx hu hz hv w hw
    have hn := (norm_le_norm_sub_add _ (R₀ w)).trans
      (add_le_add he (le_refl ‖R₀ w‖))
    refine (pow_le_pow_left₀ (norm_nonneg _) hn 2).trans ?_
    nlinarith [sq_nonneg (‖R₀ w‖ - 1/2)]
  · have hm0 : liveMass (x.P.toTree hd) w = 0 :=
      if_neg (show ¬ (x.P.toTree hd).live w from hw)
    simp only [hm0,zero_mul,mul_zero,le_refl]

end Posterior

section Unmasked
local notation "D₀" => (make hd Q ε h p x)
variable (w : Word d x.t) (ρ : Fin x.t → Fin m) (u : U3)
local notation "P₀" => (permanents x.P w)

private lemma mon_zero (δ : A3) (hδ : δ ≠ 0) : mon δ 0 = 0 := by
  by_cases hi : δ.1 = 0
  · by_cases hj : δ.2.1 = 0
    · have hk : δ.2.2 ≠ 0 := fun e => hδ (Prod.ext hi (Prod.ext hj e))
      simp [mon,zero_pow hk]
    simp [mon,zero_pow hj]
  simp [mon,zero_pow hi]

def Supported : Prop :=
  ∀ s ∈ original x, s.occurrence ≠ [0] → mon (s.degree p.R) u ≠ 0 →
    x.t+1 ≤ 4 * degree p.R s * ((L₀).block.g+1)

theorem supported_short (hr : 1 ≤ p.R) (ht : x.t+1 ≤ 4*((L₀).block.g+1)) :
    Supported hd Q ε h p x u := by
  intro s hs hn _
  have hm := degree_pos hr hs hn
  exact ht.trans (Nat.mul_le_mul_right _ (by omega))

/-- If only the clock is turned on, one nonzero source must pay for an
entire length-R switch interval. No relation between R and d is needed. -/
theorem supported_clock (hu : u 1 = 0) (hv : u 2 = 0)
    (ht : x.t+1 ≤ 4*p.R*((L₀).block.g+1)) : Supported hd Q ε h p x u := by
  intro s hs hn hm
  have h₁ : s.xdegree = 0 := by
    by_contra h'
    apply hm
    simp [mon,Source.degree,hu,zero_pow h']
  have h₂ : s.wdegree = 0 := by
    by_contra h'
    apply hm
    simp [mon,Source.degree,hv,zero_pow h']
  have home : s.need.Nonempty := by
    by_contra h'
    have he := not_nonempty_iff_eq_empty.mp h'
    have hzero : s.degree p.R = 0 := by
      change ((raw p.R s).card,s.xdegree,s.wdegree) = (0,0,0)
      simp [raw,he,h₁,h₂]
    have h0 : 1 ≤ p.R := by
      by_contra hb
      rw [show p.R = 0 by omega] at ht
      simp at ht
    exact hn (P7.zero_occurrence h0 hs hzero)
  obtain ⟨i,hi⟩ := home
  have hh : Ico i (i+p.R) ⊆ raw p.R s :=
    fun _ h => mem_biUnion.mpr ⟨i,hi,h⟩
  have he := card_le_card hh
  rw [Nat.card_Ico,Nat.add_sub_cancel_left] at he
  refine ht.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ ?_))
  unfold degree
  omega

private lemma initial_diff (hr : 1 ≤ p.R) (hu : ∀ i, ‖u i‖ ≤ r₀)
    (ht : Supported hd Q ε h p x u) (s : Source d x.t) (hs : s ∈ original x) :
    ‖P3.weight Q L₀ p x w ρ u (start L₀ p x P₀ s) -
      P3.weight Q L₀ p x w ρ 0 (start L₀ p x P₀ s)‖ ≤ share d x.t := by
  by_cases hn : s.occurrence = [0]
  · have he (u : U3) : P3.weight Q L₀ p x w ρ u (start L₀ p x P₀ s) = 1 := by
      have hb := P7.neutral_balanced L₀ p x Q w ρ u hd (P3.gap_pos hd Q ε h)
        s hs hn (P7.neutral_work L₀ p x w hs hn)
      have hμ := CritFPTAS.CA1V2J.prob L₀ p x
      have h1 := neutral_packet hd Q ε h p x w ρ u 1 1 s hs hn
      have h2 : (∫ η, Short.packet hd Q ε h p x w ρ u 1 1 s η ∂μ L₀ p x) = 1 := by
        simp_rw [h1]
        rw [integral_const,probReal_univ,one_smul]
      have hb' := hb.2
      simp only [P7.total,List.map_singleton,List.sum_singleton] at hb'
      exact hb'.symm.trans h2
    rw [he,he,sub_self,norm_zero]
    exact share_nonneg
  have hne : s.degree p.R ≠ 0 := fun hf => hn (P7.zero_occurrence hr hs hf)
  have h₀ : P3.weight Q L₀ p x w ρ 0 (start L₀ p x P₀ s) = 0 := by
    unfold P3.weight
    rw [show (start L₀ p x P₀ s).src = s from rfl,mon_zero _ hne,zero_mul]
  rw [h₀,sub_zero]
  by_cases hm : mon (s.degree p.R) u = 0
  · unfold P3.weight
    rw [show (start L₀ p x P₀ s).src = s from rfl,hm,zero_mul,norm_zero]
    exact share_nonneg
  simpa only [pow_zero,one_mul] using
    grade_bound hd Q ε h p x w ρ u 0 hu (by rw [norm_zero]; positivity)
      s hs (degree_pos hr hs hn) (ht _ hs hn hm) (Nat.zero_le _)

theorem unmasked_estimate (hx : OK (L₀).K ε p x)
    (h_agreement : Agreement D₀) (hw : x.P.live w)
    (hu : ∀ i, ‖u i‖ ≤ r₀) (ht : Supported hd Q ε h p x u) :
    ‖avg hd Q ε h p x u 1 1 w ρ - 1‖ ≤ 1/64 := by
  let f := fun u s => P3.weight Q L₀ p x w ρ u (start L₀ p x P₀ s)
  have he (u : U3) : avg hd Q ε h p x u 1 1 w ρ = ((original x).map (f u)).sum := by
    have ha : avg hd Q ε h p x u 1 1 w ρ =
        ((finals L₀ p x P₀).map (P3.weight Q L₀ p x w ρ u)).sum := h_agreement w hw ρ u
    rw [ha,← grouped_proof hd Q ε h p x hx w hw ρ u,
      P3.grouped_start hd Q ε h p x hx w hw ρ u,List.map_map]
    rfl
  have hμ := CritFPTAS.CA1V2J.prob L₀ p x
  have h₀ : ((original x).map (f 0)).sum = 1 := by
    rw [← he]
    unfold avg
    simp_rw [shadow_zero_input hd Q ε h p x hx w hw]
    rw [integral_const,probReal_univ,one_smul]
  rw [he,← h₀]
  refine le_trans ?_ (total_share (original x) le_rfl)
  generalize h' : original x = l
  have hs : ∀ s ∈ l, s ∈ original x := by rw [h']; exact fun _ h => h
  clear h'
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,add_sub_add_comm,
      List.length_cons,Nat.cast_succ,add_mul,one_mul,add_comm (_ * share _ _)]
    exact (norm_add_le _ _).trans (add_le_add
      (initial_diff hd Q ε h p x w ρ u hx.1 hu ht a (hs _ List.mem_cons_self))
      (ih fun s h => hs _ (List.mem_cons_of_mem _ h)))

theorem unmasked_square (hx : OK (L₀).K ε p x)
    (h_agreement : Agreement D₀) (hu : ∀ i, ‖u i‖ ≤ r₀)
    (hv : (1 : ℂ) ∈ InterpLog.tube (L₀).K.rv) (ht : Supported hd Q ε h p x u) :
    SquareBound hd Q ε h p x u 1 1 := by
  apply small_comparison hd Q ε h p x hx u 1 hv
  intro w hw _ ρ
  have he := unmasked_estimate hd Q ε h p x w ρ u hx h_agreement hw hu ht
  exact (norm_le_norm_sub_add _ (1 : ℂ)).trans (by rw [norm_one]; linarith only [he])

end Unmasked
