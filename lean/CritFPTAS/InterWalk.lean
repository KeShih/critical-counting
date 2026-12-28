import CritFPTAS.InterDefs

/-!
# Nonbacktracking walks: counting with multiplicative potentials

The probability estimates of `intersection.md` §4 and the walk count at the end of §3 are proved
by counting: the nonbacktracking walk with `d` slots per step gives every nonbacktracking walk of
length `l` from a fixed dart the weight `d^{-(l-1)}`. A step weight `g(u, v, w)` (from the dart
`(u, v)` to the next vertex `w`) whose sum over the nonbacktracking continuations is at most `d`
gives the supermartingale bound `Σ_Q Π g ≤ d^{l-1}` (`sum_prodG_le`, `nbF_le`).
-/

set_option linter.unusedSectionVars false

namespace CritFPTAS.IntersectionBound

open CritFPTAS.Intersection Finset

section Walk

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Nonbacktracking walks (nonempty; consecutive vertices adjacent; no immediate reversal). -/
def IsNBW : List V → Prop
  | [] => False
  | [_] => True
  | [a, b] => G.Adj a b
  | a :: b :: c :: l => G.Adj a b ∧ a ≠ c ∧ IsNBW (b :: c :: l)

/-- The product of a step weight over the consecutive triples of a walk. -/
def prodG (g : V → V → V → ℝ) : List V → ℝ
  | a :: b :: c :: l => g a b c * prodG g (b :: c :: l)
  | _ => 1

/-- The number of consecutive triples satisfying `p`. -/
def cnt (p : V → V → V → Bool) : List V → ℕ
  | a :: b :: c :: l => (if p a b c then 1 else 0) + cnt p (b :: c :: l)
  | _ => 0

/-- The nonbacktracking continuations of the dart `(u, v)`. -/
def nbr (u v : V) : Finset V := univ.filter (fun w => G.Adj v w ∧ w ≠ u)

/-- `nbF g u v m`: the total `g`-weight of the nonbacktracking continuations of length `m` of the
dart `(u, v)`. -/
noncomputable def nbF (g : V → V → V → ℝ) : V → V → ℕ → ℝ
  | _, _, 0 => 1
  | u, v, m + 1 => ∑ w ∈ nbr G u v, g u v w * nbF g v w m

variable {G}

theorem mem_nbr {u v w : V} : w ∈ nbr G u v ↔ G.Adj v w ∧ w ≠ u := by
  simp [nbr]

theorem card_nbr_le {d : ℕ} (hdeg : ∀ v, G.degree v ≤ d + 1) {u v : V} (huv : G.Adj u v) :
    (nbr G u v).card ≤ d := by
  have hsub : nbr G u v ⊆ (G.neighborFinset v).erase u := by
    intro w hw
    rw [mem_nbr] at hw
    simp [hw.1, hw.2]
  have h1 := card_le_card hsub
  rw [card_erase_of_mem (by simpa using huv.symm), SimpleGraph.card_neighborFinset_eq_degree] at h1
  have := hdeg v
  omega

theorem prodG_nonneg {g : V → V → V → ℝ} (hg : ∀ u v w, 0 ≤ g u v w) :
    ∀ Q : List V, 0 ≤ prodG g Q
  | a :: b :: c :: l => mul_nonneg (hg a b c) (prodG_nonneg hg (b :: c :: l))
  | [] => le_of_eq rfl |>.trans (by simp [prodG])
  | [_] => by simp [prodG]
  | [_, _] => by simp [prodG]

theorem nbF_nonneg {g : V → V → V → ℝ} (hg : ∀ u v w, 0 ≤ g u v w) :
    ∀ (m : ℕ) (u v : V), 0 ≤ nbF G g u v m := by
  intro m
  induction m with
  | zero => intro u v; simp [nbF]
  | succ m ih =>
    intro u v
    simp only [nbF]
    exact sum_nonneg fun w _ => mul_nonneg (hg _ _ _) (ih _ _)

/-- **Supermartingale bound**: if the step weights sum to at most `d` over the nonbacktracking
continuations, the total weight of the continuations of length `m` is at most `d^m`. -/
theorem nbF_le {g : V → V → V → ℝ} {d : ℝ} (hg : ∀ u v w, 0 ≤ g u v w)
    (hgs : ∀ u v, G.Adj u v → ∑ w ∈ nbr G u v, g u v w ≤ d) :
    ∀ (m : ℕ) (u v : V), G.Adj u v → nbF G g u v m ≤ d ^ m := by
  intro m
  induction m with
  | zero => intro u v _; simp [nbF]
  | succ m ih =>
    intro u v huv
    simp only [nbF]
    have hd0 : 0 ≤ d := le_trans (sum_nonneg fun w _ => hg u v w) (hgs u v huv)
    calc ∑ w ∈ nbr G u v, g u v w * nbF G g v w m
        ≤ ∑ w ∈ nbr G u v, g u v w * d ^ m :=
          sum_le_sum fun w hw => mul_le_mul_of_nonneg_left (ih v w (mem_nbr.1 hw).1) (hg _ _ _)
      _ = (∑ w ∈ nbr G u v, g u v w) * d ^ m := by rw [sum_mul]
      _ ≤ d * d ^ m := mul_le_mul_of_nonneg_right (hgs u v huv) (pow_nonneg hd0 _)
      _ = d ^ (m + 1) := by ring

theorem isNBW_tail {a b : V} {l : List V} (h : IsNBW G (a :: b :: l)) : IsNBW G (b :: l) := by
  cases l with
  | nil => trivial
  | cons c l => exact h.2.2

theorem isNBW_adj {a b : V} {l : List V} (h : IsNBW G (a :: b :: l)) : G.Adj a b := by
  cases l with
  | nil => exact h
  | cons c l => exact h.1

theorem shape_of_take {Q : List V} {u₀ u₁ : V} {m : ℕ} (hl : Q.length = m + 3)
    (ht : Q.take 2 = [u₀, u₁]) : ∃ w r, Q = u₀ :: u₁ :: w :: r := by
  match Q, hl, ht with
  | a :: b :: c :: r, _, ht =>
    simp only [List.take_succ_cons, List.take_zero, List.cons.injEq, and_true] at ht
    obtain ⟨rfl, rfl⟩ := ht
    exact ⟨c, r, rfl⟩

/-- The `g`-weight of a set of nonbacktracking walks of length `m + 1` from a dart is at most
`nbF g`. -/
theorem sum_prodG_le {g : V → V → V → ℝ} (hg : ∀ u v w, 0 ≤ g u v w) :
    ∀ (m : ℕ) (u₀ u₁ : V) (S : Finset (List V)),
      (∀ Q ∈ S, IsNBW G Q ∧ Q.length = m + 2 ∧ Q.take 2 = [u₀, u₁]) →
      ∑ Q ∈ S, prodG g Q ≤ nbF G g u₀ u₁ m := by
  intro m
  induction m with
  | zero =>
    intro u₀ u₁ S hS
    have hsub : S ⊆ {[u₀, u₁]} := by
      intro Q hQ
      obtain ⟨-, hl, ht⟩ := hS Q hQ
      match Q, hl, ht with
      | [a, b], _, ht => simpa using ht
    have h1 : ∑ Q ∈ S, prodG g Q = ∑ Q ∈ S, (1 : ℝ) := by
      refine sum_congr rfl fun Q hQ => ?_
      have := hsub hQ
      rw [mem_singleton] at this
      subst this; rfl
    rw [h1, sum_const, nsmul_eq_mul, mul_one]
    simp only [nbF]
    have := card_le_card hsub
    rw [card_singleton] at this
    exact_mod_cast this
  | succ m ih =>
    intro u₀ u₁ S hS
    have hshape : ∀ Q ∈ S, ∃ w r, Q = u₀ :: u₁ :: w :: r := fun Q hQ =>
      shape_of_take (hS Q hQ).2.1 (hS Q hQ).2.2
    let key : List V → V := fun Q => Q.getD 2 u₀
    have hmaps : ∀ Q ∈ S, key Q ∈ nbr G u₀ u₁ := by
      intro Q hQ
      obtain ⟨w, r, rfl⟩ := hshape Q hQ
      have hnb := (hS _ hQ).1
      exact mem_nbr.2 ⟨isNBW_adj (isNBW_tail hnb), fun h => hnb.2.1 h.symm⟩
    rw [← sum_fiberwise_of_maps_to hmaps]
    simp only [nbF]
    apply sum_le_sum
    intro w hw
    set Sw := S.filter (fun Q => key Q = w) with hSw
    have hprod : ∀ Q ∈ Sw, prodG g Q = g u₀ u₁ w * prodG g Q.tail := by
      intro Q hQ
      obtain ⟨hQS, hkey⟩ := mem_filter.1 hQ
      obtain ⟨w', r, rfl⟩ := hshape Q hQS
      simp only [key, List.getD_cons_succ, List.getD_cons_zero] at hkey
      subst hkey
      rfl
    rw [sum_congr rfl hprod, ← mul_sum]
    apply mul_le_mul_of_nonneg_left _ (hg _ _ _)
    have hinj : Set.InjOn List.tail (Sw : Set (List V)) := by
      intro Q hQ Q' hQ' he
      obtain ⟨w₁, r₁, rfl⟩ := hshape Q (mem_filter.1 hQ).1
      obtain ⟨w₂, r₂, rfl⟩ := hshape Q' (mem_filter.1 hQ').1
      simp only [List.tail_cons] at he
      rw [he]
    rw [← sum_image hinj]
    apply ih u₁ w
    intro Q' hQ'
    obtain ⟨Q, hQ, rfl⟩ := mem_image.1 hQ'
    obtain ⟨hQS, hkey⟩ := mem_filter.1 hQ
    obtain ⟨w', r, rfl⟩ := hshape Q hQS
    simp only [key, List.getD_cons_succ, List.getD_cons_zero] at hkey
    subst hkey
    obtain ⟨hnb, hl, -⟩ := hS _ hQS
    refine ⟨isNBW_tail hnb, by simp at hl ⊢; omega, by simp⟩

/-- Vertex-simple paths are nonbacktracking walks. -/
theorem isNBW_of_spath : ∀ {Q : List V}, IsSPath G Q → IsNBW G Q
  | [], h => absurd rfl h.1
  | [_], _ => trivial
  | [_, _], h => List.isChain_pair.1 h.2.2
  | a :: b :: c :: l, h => by
    obtain ⟨-, hnd, hch⟩ := h
    refine ⟨(List.isChain_cons_cons.1 hch).1, ?_, ?_⟩
    · intro hac
      subst hac
      simp at hnd
    · exact isNBW_of_spath ⟨by simp, (List.nodup_cons.1 hnd).2, (List.isChain_cons_cons.1 hch).2⟩

/-- The number of nonbacktracking walks of length `m + 1` from a dart is at most `d^m`. -/
theorem card_nbw_le {d : ℕ} (hdeg : ∀ v, G.degree v ≤ d + 1) (m : ℕ) (u₀ u₁ : V)
    (S : Finset (List V)) (hS : ∀ Q ∈ S, IsNBW G Q ∧ Q.length = m + 2 ∧ Q.take 2 = [u₀, u₁]) :
    (S.card : ℝ) ≤ (d : ℝ) ^ m := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨Q, hQ⟩
  · simp
  have hadj : G.Adj u₀ u₁ := by
    obtain ⟨hnb, hl, ht⟩ := hS Q hQ
    match Q, hl, ht, hnb with
    | a :: b :: r, _, ht, hnb =>
      simp only [List.take_succ_cons, List.take_zero, List.cons.injEq, and_true] at ht
      obtain ⟨rfl, rfl⟩ := ht
      exact isNBW_adj hnb
  have h1 := sum_prodG_le (G := G) (g := fun _ _ _ => (1 : ℝ)) (fun _ _ _ => zero_le_one) m u₀ u₁ S hS
  have h2 := nbF_le (G := G) (g := fun _ _ _ => (1 : ℝ)) (d := (d : ℝ)) (fun _ _ _ => zero_le_one)
    (fun u v huv => by
      rw [sum_const, nsmul_eq_mul, mul_one]
      exact_mod_cast card_nbr_le hdeg huv) m u₀ u₁ hadj
  have hone : ∀ Q : List V, prodG (fun _ _ _ => (1 : ℝ)) Q = 1 := by
    intro Q
    induction Q with
    | nil => rfl
    | cons a l ih =>
      match l, ih with
      | [], _ => rfl
      | [_], _ => rfl
      | b :: c :: r, ih => simp only [prodG] at ih ⊢; rw [ih, one_mul]
  simp only [hone, sum_const, nsmul_eq_mul, mul_one] at h1
  exact h1.trans h2

end Walk

/-! ## The walk mass -/

section Mass

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

variable (G) in
/-- The simple paths of length `l` starting with the dart `(u₀, u₁)`. -/
noncomputable def wbase (u₀ u₁ : V) (l : ℕ) : Finset (List V) :=
  (spaths G).filter (fun Q => Q.take 2 = [u₀, u₁] ∧ plen Q = l)

theorem walkMass_eq (d : ℕ) (u₀ u₁ : V) (l : ℕ) (E : List V → Prop) [DecidablePred E] :
    walkMass G d u₀ u₁ l E =
      ∑ Q ∈ wbase G u₀ u₁ l, if E Q then ((d : ℝ)⁻¹) ^ (l - 1) else 0 := by
  unfold walkMass wbase
  rw [sum_filter, sum_filter]
  refine sum_congr rfl fun Q _ => ?_
  by_cases h1 : Q.take 2 = [u₀, u₁] <;> by_cases h2 : plen Q = l <;> by_cases h3 : E Q <;>
    simp [h1, h2, h3]

theorem walkMass_nonneg (d : ℕ) (u₀ u₁ : V) (l : ℕ) (E : List V → Prop) [DecidablePred E] :
    0 ≤ walkMass G d u₀ u₁ l E := by
  rw [walkMass_eq]
  exact sum_nonneg fun Q _ => by split_ifs <;> positivity

/-- Union bound for the walk mass. -/
theorem walkMass_le_sum (d : ℕ) (u₀ u₁ : V) (l : ℕ) (E F₀ : List V → Prop) [DecidablePred E]
    [DecidablePred F₀] {ι : Type*} (K : Finset ι) (F : ι → List V → Prop)
    [∀ k, DecidablePred (F k)]
    (h : ∀ Q ∈ wbase G u₀ u₁ l, E Q → F₀ Q ∨ ∃ k ∈ K, F k Q) :
    walkMass G d u₀ u₁ l E ≤ walkMass G d u₀ u₁ l F₀ + ∑ k ∈ K, walkMass G d u₀ u₁ l (F k) := by
  simp only [walkMass_eq]
  rw [sum_comm, ← sum_add_distrib]
  refine sum_le_sum fun Q hQ => ?_
  have hc : (0 : ℝ) ≤ ((d : ℝ)⁻¹) ^ (l - 1) := by positivity
  have hnn : ∀ k ∈ K, (0 : ℝ) ≤ if F k Q then ((d : ℝ)⁻¹) ^ (l - 1) else 0 :=
    fun k _ => by split_ifs <;> positivity
  by_cases hE : E Q
  · rw [if_pos hE]
    rcases h Q hQ hE with h0 | ⟨k, hk, hkQ⟩
    · rw [if_pos h0]
      linarith [sum_nonneg hnn]
    · have : ((d : ℝ)⁻¹) ^ (l - 1) ≤ ∑ k ∈ K, if F k Q then ((d : ℝ)⁻¹) ^ (l - 1) else 0 := by
        have := single_le_sum hnn hk
        rwa [if_pos hkQ] at this
      have h0 : (0 : ℝ) ≤ if F₀ Q then ((d : ℝ)⁻¹) ^ (l - 1) else 0 := by
        split_ifs <;> positivity
      linarith
  · rw [if_neg hE]
    have h0 : (0 : ℝ) ≤ if F₀ Q then ((d : ℝ)⁻¹) ^ (l - 1) else 0 := by split_ifs <;> positivity
    linarith [sum_nonneg hnn]

theorem walkMass_le_add (d : ℕ) (u₀ u₁ : V) (l : ℕ) (E F₁ F₂ : List V → Prop) [DecidablePred E]
    [DecidablePred F₁] [DecidablePred F₂] (h : ∀ Q ∈ wbase G u₀ u₁ l, E Q → F₁ Q ∨ F₂ Q) :
    walkMass G d u₀ u₁ l E ≤ walkMass G d u₀ u₁ l F₁ + walkMass G d u₀ u₁ l F₂ := by
  have := walkMass_le_sum (G := G) d u₀ u₁ l E F₁ ({()} : Finset Unit) (fun _ => F₂)
    (fun Q hQ hE => by
      rcases h Q hQ hE with h1 | h2
      · exact Or.inl h1
      · exact Or.inr ⟨(), mem_singleton_self _, h2⟩)
  simpa using this

theorem walkMass_mono (d : ℕ) (u₀ u₁ : V) (l : ℕ) (E F : List V → Prop) [DecidablePred E]
    [DecidablePred F] (h : ∀ Q ∈ wbase G u₀ u₁ l, E Q → F Q) :
    walkMass G d u₀ u₁ l E ≤ walkMass G d u₀ u₁ l F := by
  have := walkMass_le_sum (G := G) d u₀ u₁ l E F (∅ : Finset Unit) (fun _ _ => False)
    (fun Q hQ hE => Or.inl (h Q hQ hE))
  simpa using this

theorem mem_wbase {u₀ u₁ : V} {l : ℕ} {Q : List V} :
    Q ∈ wbase G u₀ u₁ l ↔ IsSPath G Q ∧ Q.take 2 = [u₀, u₁] ∧ plen Q = l := by
  simp [wbase, mem_spaths]

/-- **Potential bound for the walk mass**: if the step weights `g` sum to at most `d` over the
nonbacktracking continuations and every path of the event has `g`-weight at least `θ > 0`, the
walk mass of the event is at most `1/θ`. -/
theorem walkMass_le_pot {d : ℕ} (hd : 1 ≤ d) {g : V → V → V → ℝ} (hg : ∀ u v w, 0 ≤ g u v w)
    (hgs : ∀ u v, G.Adj u v → ∑ w ∈ nbr G u v, g u v w ≤ d) {θ : ℝ} (hθ : 0 < θ)
    (u₀ u₁ : V) {l : ℕ} (hl : 1 ≤ l) (E : List V → Prop) [DecidablePred E]
    (hE : ∀ Q ∈ wbase G u₀ u₁ l, E Q → θ ≤ prodG g Q) :
    walkMass G d u₀ u₁ l E ≤ 1 / θ := by
  set F := (wbase G u₀ u₁ l).filter E with hF
  have hW : walkMass G d u₀ u₁ l E = F.card * ((d : ℝ)⁻¹) ^ (l - 1) := by
    rw [walkMass_eq, ← sum_filter, sum_const, nsmul_eq_mul]
  rcases F.eq_empty_or_nonempty with hF0 | ⟨Q₀, hQ₀⟩
  · rw [hW, hF0]; simp; positivity
  have hshape : ∀ Q ∈ F, IsNBW G Q ∧ Q.length = (l - 1) + 2 ∧ Q.take 2 = [u₀, u₁] := by
    intro Q hQ
    obtain ⟨hs, ht, hp⟩ := mem_wbase.1 (mem_filter.1 hQ).1
    refine ⟨isNBW_of_spath hs, ?_, ht⟩
    unfold plen at hp
    omega
  have hadj : G.Adj u₀ u₁ := by
    obtain ⟨hnb, hl', ht⟩ := hshape Q₀ hQ₀
    match Q₀, hl', ht, hnb with
    | a :: b :: r, _, ht, hnb =>
      simp only [List.take_succ_cons, List.take_zero, List.cons.injEq, and_true] at ht
      obtain ⟨rfl, rfl⟩ := ht
      exact isNBW_adj hnb
  have h1 : θ * F.card ≤ ∑ Q ∈ F, prodG g Q := by
    rw [mul_comm, ← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum fun Q hQ => hE Q (mem_filter.1 hQ).1 (mem_filter.1 hQ).2
  have h2 := sum_prodG_le hg (l - 1) u₀ u₁ F hshape
  have h3 := nbF_le (d := (d : ℝ)) hg hgs (l - 1) u₀ u₁ hadj
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hd
  have hcard : (F.card : ℝ) ≤ (d : ℝ) ^ (l - 1) / θ := by
    rw [le_div_iff₀ hθ]; linarith
  rw [hW]
  calc (F.card : ℝ) * ((d : ℝ)⁻¹) ^ (l - 1) ≤ (d : ℝ) ^ (l - 1) / θ * ((d : ℝ)⁻¹) ^ (l - 1) :=
        mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = 1 / θ := by
        rw [inv_pow, div_mul_eq_mul_div, mul_inv_cancel₀ (by positivity)]

theorem walkMass_le_one {d : ℕ} (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) (u₀ u₁ : V)
    {l : ℕ} (hl : 1 ≤ l) (E : List V → Prop) [DecidablePred E] :
    walkMass G d u₀ u₁ l E ≤ 1 := by
  have := walkMass_le_pot (G := G) hd (g := fun _ _ _ => 1) (fun _ _ _ => zero_le_one)
    (fun u v huv => by
      rw [sum_const, nsmul_eq_mul, mul_one]
      exact_mod_cast card_nbr_le hdeg huv) one_pos u₀ u₁ hl E (fun Q _ _ => by
      have hone : ∀ Q : List V, prodG (fun _ _ _ => (1 : ℝ)) Q = 1 := by
        intro Q
        induction Q with
        | nil => rfl
        | cons a l ih =>
          match l, ih with
          | [], _ => rfl
          | [_], _ => rfl
          | b :: c :: r, ih => simp only [prodG] at ih ⊢; rw [ih, one_mul]
      rw [hone])
  simpa using this

/-- Splitting a sum over walks of length between `1` and `L` by first dart and length. -/
theorem sum_eq_darts (S : Finset (List V)) (f : List V → ℝ) (L : ℕ)
    (hS : ∀ A ∈ S, 1 ≤ plen A ∧ plen A ≤ L) :
    ∑ A ∈ S, f A = ∑ u₀ : V, ∑ u₁ : V, ∑ l ∈ range (L + 1),
      ∑ A ∈ S.filter (fun A => A.take 2 = [u₀, u₁] ∧ plen A = l), f A := by
  have key : ∀ A ∈ S, ∑ p ∈ (univ ×ˢ univ ×ˢ range (L + 1) : Finset (V × V × ℕ)),
      (if A.take 2 = [p.1, p.2.1] ∧ plen A = p.2.2 then f A else 0) = f A := by
    intro A hA
    obtain ⟨h1, h2⟩ := hS A hA
    obtain ⟨a, b, r, rfl⟩ : ∃ a b r, A = a :: b :: r := by
      match A, h1 with
      | a :: b :: r, _ => exact ⟨a, b, r, rfl⟩
    rw [sum_eq_single (a, b, plen (a :: b :: r))]
    · simp
    · rintro ⟨p1, p2, p3⟩ _ hp
      rw [if_neg]
      simp only [List.take_succ_cons, List.take_zero, List.cons.injEq, and_true] at hp ⊢
      rintro ⟨⟨rfl, rfl⟩, rfl⟩
      exact hp rfl
    · intro hp
      exfalso; apply hp
      simp only [mem_product, mem_univ, mem_range, true_and]
      omega
  calc ∑ A ∈ S, f A
      = ∑ A ∈ S, ∑ p ∈ (univ ×ˢ univ ×ˢ range (L + 1) : Finset (V × V × ℕ)),
          (if A.take 2 = [p.1, p.2.1] ∧ plen A = p.2.2 then f A else 0) :=
        (sum_congr rfl key).symm
    _ = ∑ p ∈ (univ ×ˢ univ ×ˢ range (L + 1) : Finset (V × V × ℕ)), ∑ A ∈ S,
          (if A.take 2 = [p.1, p.2.1] ∧ plen A = p.2.2 then f A else 0) := sum_comm
    _ = _ := by
        rw [sum_product]
        refine sum_congr rfl fun u₀ _ => ?_
        rw [sum_product]
        refine sum_congr rfl fun u₁ _ => sum_congr rfl fun l _ => ?_
        rw [sum_filter]

/-- The `d^{-|A|}`-mass of any set of nonbacktracking walks of length at most `L` is at most
`n + n² (L + 1)`. -/
theorem sum_nbw_le {d : ℕ} (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) (S : Finset (List V))
    (L : ℕ) (hS : ∀ A ∈ S, IsNBW G A ∧ plen A ≤ L) :
    ∑ A ∈ S, ((d : ℝ)⁻¹) ^ plen A ≤
      (Fintype.card V : ℝ) + (Fintype.card V : ℝ) ^ 2 * (L + 1) := by
  rw [← sum_filter_add_sum_filter_not S (fun A => plen A = 0)]
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hd
  have h0 : ∑ A ∈ S.filter (fun A => plen A = 0), ((d : ℝ)⁻¹) ^ plen A ≤ Fintype.card V := by
    have hc : ∀ A ∈ S.filter (fun A => plen A = 0), ((d : ℝ)⁻¹) ^ plen A = 1 := by
      intro A hA
      rw [(mem_filter.1 hA).2, pow_zero]
    rw [sum_congr rfl hc, sum_const, nsmul_eq_mul, mul_one]
    have hinj : Set.InjOn (fun A : List V => A.head?) (S.filter (fun A => plen A = 0) : Set _) := by
      intro A hA A' hA' he
      have h1 := (mem_filter.1 hA).2
      have h1' := (mem_filter.1 hA').2
      have hn := (hS A (mem_filter.1 hA).1).1
      have hn' := (hS A' (mem_filter.1 hA').1).1
      unfold plen at h1 h1'
      match A, A', hn, hn', h1, h1', he with
      | [a], [a'], _, _, _, _, he => simpa using he
    have := card_le_card_of_injOn (fun A : List V => A.head?) (t := univ.image some)
      (fun A hA => by
        have hn := (hS A (mem_filter.1 hA).1).1
        match A, hn with
        | a :: _, _ => simp) hinj
    rw [card_image_of_injective _ (Option.some_injective V), card_univ] at this
    exact_mod_cast this
  have h1 : ∑ A ∈ S.filter (fun A => ¬ plen A = 0), ((d : ℝ)⁻¹) ^ plen A ≤
      (Fintype.card V : ℝ) ^ 2 * (L + 1) := by
    rw [sum_eq_darts _ _ L (fun A hA => ⟨by have := (mem_filter.1 hA).2; omega,
      (hS A (mem_filter.1 hA).1).2⟩)]
    have hb : ∀ u₀ u₁ : V, ∀ l ∈ range (L + 1),
        ∑ A ∈ (S.filter (fun A => ¬ plen A = 0)).filter
          (fun A => A.take 2 = [u₀, u₁] ∧ plen A = l), ((d : ℝ)⁻¹) ^ plen A ≤ 1 := by
      intro u₀ u₁ l _
      rcases Nat.eq_zero_or_pos l with rfl | hl
      · have : (S.filter (fun A => ¬ plen A = 0)).filter
            (fun A => A.take 2 = [u₀, u₁] ∧ plen A = 0) = ∅ := by
          ext A; simp only [mem_filter, notMem_empty, iff_false]; tauto
        rw [this, sum_empty]; exact zero_le_one
      set T := (S.filter (fun A => ¬ plen A = 0)).filter (fun A => A.take 2 = [u₀, u₁] ∧ plen A = l)
      have hc : ∀ A ∈ T, ((d : ℝ)⁻¹) ^ plen A = ((d : ℝ)⁻¹) ^ l := fun A hA => by
        rw [(mem_filter.1 hA).2.2]
      rw [sum_congr rfl hc, sum_const, nsmul_eq_mul]
      have hcard := card_nbw_le (G := G) hdeg (l - 1) u₀ u₁ T (fun A hA => by
        obtain ⟨hA1, hA2, hA3⟩ := mem_filter.1 hA
        refine ⟨(hS A (mem_filter.1 hA1).1).1, ?_, hA2⟩
        unfold plen at hA3; omega)
      calc (T.card : ℝ) * ((d : ℝ)⁻¹) ^ l ≤ (d : ℝ) ^ (l - 1) * ((d : ℝ)⁻¹) ^ l :=
            mul_le_mul_of_nonneg_right hcard (by positivity)
        _ = (d : ℝ)⁻¹ := by
            obtain ⟨m, rfl⟩ : ∃ m, l = m + 1 := ⟨l - 1, by omega⟩
            rw [Nat.add_sub_cancel, inv_pow, pow_succ, mul_inv, ← mul_assoc,
              mul_inv_cancel₀ (by positivity), one_mul]
        _ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hd)
    calc ∑ u₀ : V, ∑ u₁ : V, ∑ l ∈ range (L + 1), ∑ A ∈ (S.filter (fun A => ¬ plen A = 0)).filter
          (fun A => A.take 2 = [u₀, u₁] ∧ plen A = l), ((d : ℝ)⁻¹) ^ plen A
        ≤ ∑ u₀ : V, ∑ u₁ : V, ∑ l ∈ range (L + 1), (1 : ℝ) :=
          sum_le_sum fun u₀ _ => sum_le_sum fun u₁ _ => sum_le_sum fun l hl => hb u₀ u₁ l hl
      _ = (Fintype.card V : ℝ) ^ 2 * (L + 1) := by
          simp only [sum_const, card_range, card_univ, nsmul_eq_mul, mul_one]
          push_cast; ring
  linarith

/-- Splitting the `w`-weighted sum over simple paths by the first dart and the length. -/
theorem sum_spaths_le {d : ℕ} (hd : 1 ≤ d) (F : List V → Prop) [DecidablePred F] :
    ∑ Q ∈ (spaths G).filter F, wt d Q ≤
      ((spaths G).filter (fun Q => F Q ∧ plen Q = 0)).card +
        ∑ u₀ : V, ∑ u₁ : V, ∑ l ∈ range (Fintype.card V + 1),
          (d : ℝ)⁻¹ * walkMass G d u₀ u₁ l F := by
  rw [← sum_filter_add_sum_filter_not ((spaths G).filter F) (fun Q => plen Q = 0)]
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hd
  apply add_le_add
  · have hc : ∀ Q ∈ ((spaths G).filter F).filter (fun Q => plen Q = 0), wt d Q = 1 := by
      intro Q hQ; simp [wt, (mem_filter.1 hQ).2]
    rw [sum_congr rfl hc, sum_const, nsmul_eq_mul, mul_one, filter_filter]
  · rw [sum_eq_darts _ _ (Fintype.card V) (fun Q hQ => by
      obtain ⟨hQ1, hQ2⟩ := mem_filter.1 hQ
      obtain ⟨hs, -⟩ := mem_filter.1 hQ1
      have := ((mem_spaths G).1 hs).2.1.length_le_card
      unfold plen at hQ2 ⊢; omega)]
    refine sum_le_sum fun u₀ _ => sum_le_sum fun u₁ _ => sum_le_sum fun l _ => ?_
    rcases Nat.eq_zero_or_pos l with rfl | hl
    · have : (((spaths G).filter F).filter (fun Q => ¬ plen Q = 0)).filter
          (fun A => A.take 2 = [u₀, u₁] ∧ plen A = 0) = ∅ := by
        ext A; simp only [mem_filter, notMem_empty, iff_false]; tauto
      rw [this, sum_empty]
      exact mul_nonneg (by positivity) (walkMass_nonneg _ _ _ _ _)
    · unfold walkMass
      rw [mul_sum]
      have hc : ∀ A ∈ (((spaths G).filter F).filter (fun Q => ¬ plen Q = 0)).filter
          (fun A => A.take 2 = [u₀, u₁] ∧ plen A = l),
          wt d A = (d : ℝ)⁻¹ * ((d : ℝ)⁻¹) ^ (l - 1) := by
        intro A hA
        rw [wt, (mem_filter.1 hA).2.2, ← pow_succ']
        congr 1; omega
      rw [sum_congr rfl hc]
      apply sum_le_sum_of_subset_of_nonneg
      · intro Q hQ
        simp only [mem_filter] at hQ ⊢
        exact ⟨hQ.1.1.1, hQ.2.1, hQ.2.2, hQ.1.1.2⟩
      · intro Q _ _; positivity

end Mass

end CritFPTAS.IntersectionBound
