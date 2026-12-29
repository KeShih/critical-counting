import CritFPTAS.CA1V2_P25_TabInit

/-!
# CA-1 v2, P25. The spin table of a restricted replay

`TabMove.fold_inv` started at the initial local layer. Words of the
initial list cost at most 6 per degree, fixed spans also 6 per degree
of their own span. If the words of the replay are among those of the
final layer, the whole table is at most `unit^(2·deg)`.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P25.Tab
open Finset AH ReadoutAsm CA2 SC.Phi SC.Words D2 D3 ConcreteCA1.L
open P12 P12.altCodex P3
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096

variable {d m t : ℕ}

theorem wdeg_items (R : ℕ) (s : Source d t) (P : Finset ℕ) (zs : List D2.Span) :
    wdeg (zs.map (item R s P)) ≤ (zs.map fun z => total (degreeAt R s z)).sum := by
  induction zs with
  | nil => simp [wdeg,words]
  | cons z zs ih =>
    rw [List.map_cons,wdeg_cons,List.map_cons,List.sum_cons]
    have : wdeg [item R s P z] ≤ total (degreeAt R s z) := by
      unfold item
      split
      · simp [wdeg,words,freeWord,total]
      · simp [wdeg,words]
    omega

/-- The bound on the final local layer of an arbitrary restricted replay. -/
theorem local_bound (hd : 2 ≤ d) (Q : Quadrature d m) {g R : ℕ} (hg : 1 ≤ g) (hr : 1 ≤ R)
    (e : D3.Draw d m t) (h : Replay d t) (hs : h.src ∈ sources d t)
    (hP : ∀ i ∈ D4.blockers h, i ≤ t) (hfix : h.fixed.Pairwise fun x y => x.2 < y.1)
    {l : Layer d} (hl : D4.localLayer Q g R e h = some l) :
    GoodK l ∧ wdeg l.work ≤ total (h.src.degree R) ∧
      ∀ σ, UnitSpins σ → |frozenProd l σ| ≤
        6 ^ total (h.src.degree R) * unit d ^ (total (h.src.degree R) - wdeg l.work) := by
  let s := h.src
  let D := total (s.degree R)
  let P := insert 0 (insert t (D4.blockers h))
  let b := D2.beginReplay g R (D4.blockers h) s
  let l₀ := D3.initial Q e {b with fixed := h.fixed}
  have hP' : ∀ i ∈ P, i ≤ t := by
    intro i hi
    simp only [P,mem_insert] at hi
    rcases hi with rfl|rfl|hi
    · exact Nat.zero_le _
    · exact le_rfl
    · exact hP i hi
  have h0 : 0 ∈ P := mem_insert_self _ _
  have hu : ∀ i ∈ support R s ∪ P, i ≤ t :=
    fun i hi => (mem_union.mp hi).elim (support_bound hs i) (hP' i)
  have hsep := spans_separated (R := R) (s := s) (P := P) hu g
  have hw0 : l₀.work = (spans g t (support R s ∪ P)).map (item R s P) := rfl
  have hgood : GoodK l₀ := by
    intro v hv
    rw [hw0] at hv
    obtain ⟨z,hz,he⟩ := List.mem_map.mp hv
    unfold item at he
    split at he
    · rename_i hdis
      cases Item.wd.inj he
      have hi := mem_spans.mp hz
      have hn := free_degree hs hr hg hP' h0 hi hdis
      have hz0 : z.1 ≠ 0 := fun he =>
        disjoint_left.mp hdis h0 (mem_Icc.mpr ⟨he.le,Nat.zero_le _⟩)
      refine ⟨hn,?_⟩
      intro σ hσ
      refine (word_table hd Q hr hs e z hz0 σ hσ).trans ?_
      have hs1 := stagePrice_one d
      change (6:ℝ) ^ (freeWord R s z).deg ≤ 6 ^ (freeWord R s z).deg *
        stagePrice d ^ stages (freeWord R s z) * thetaW d ^ 0
      rw [pow_zero,mul_one]
      exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ hs1)
    · cases he
  have hwd : wdeg l₀.work ≤ D := by
    rw [hw0]
    refine (wdeg_items R s P _).trans (degree_sum hs _ ?_)
    exact hsep.imp fun h => by omega
  have hfz : ∀ σ, UnitSpins σ → |frozenProd l₀ σ| ≤ 6 ^ D * unit d ^ (D - wdeg l₀.work) := by
    intro σ hσ
    have hfl : frozenProd l₀ σ = (h.fixed.map fun z => initialTable Q s e z [] [] σ).prod := by
      simp [frozenProd,l₀,D3.initial,Function.comp_def]
      rfl
    rw [hfl]
    have hprod : ∀ zs : List D2.Span,
        |(zs.map fun z => initialTable Q s e z [] [] σ).prod| ≤
          6 ^ (zs.map fun z => total (degreeAt R s z)).sum := by
      intro zs
      induction zs with
      | nil => simp
      | cons z zs ih =>
        simp only [List.map_cons,List.prod_cons,List.sum_cons,abs_mul,pow_add]
        exact mul_le_mul (fixed_table hd Q hr hs e z σ hσ) ih (abs_nonneg _) (by positivity)
    refine (hprod h.fixed).trans ?_
    refine (pow_le_pow_right₀ (by norm_num) (degree_sum hs _ hfix)).trans ?_
    exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ unit_one)
  have hfold : D4.localLayer Q g R e h =
      h.steps.foldlM (fun l s => (D4.localMove g l.work s).map l.applyMove) l₀ := rfl
  rw [hfold] at hl
  exact fold_inv hd D (6 ^ D) h.steps l₀ l hgood hwd hfz hl

/-- If the replay's own words are among those of the final layer. -/
theorem table_bound (hd : 2 ≤ d) (Q : Quadrature d m) {g R : ℕ} (hg : 1 ≤ g) (hr : 1 ≤ R)
    (e : D3.Draw d m t) (h : Replay d t) (hs : h.src ∈ sources d t)
    (hP : ∀ i ∈ D4.blockers h, i ≤ t) (hfix : h.fixed.Pairwise fun x y => x.2 < y.1)
    {l : Layer d} (hl : D4.localLayer Q g R e h = some l)
    (hsub : (words h.work).Sublist (words l.work)) {σ : Spins d} (hσ : UnitSpins σ) :
    |D9.evaluate h l σ| ≤ unit d ^ (2 * total (h.src.degree R)) := by
  obtain ⟨hgood,hwd,hfz⟩ := local_bound hd Q hg hr e h hs hP hfix hl
  let D := total (h.src.degree R)
  have hu := unit_one (d := d)
  have hu0 := zero_le_one.trans hu
  have hw : ∀ ws : List (WWord d), (∀ u ∈ ws, Item.wd u ∈ l.work) →
      |(ws.map fun u => l.free u σ).prod| ≤ unit d ^ (ws.map (·.deg)).sum := by
    intro ws hws
    induction ws with
    | nil => simp
    | cons u us ih =>
      simp only [List.map_cons,List.prod_cons,List.sum_cons,abs_mul,pow_add]
      have hg' := hgood u (hws u List.mem_cons_self)
      exact mul_le_mul ((hg'.2 σ hσ).trans (capK_le hd hg'.1))
        (ih fun v hv => hws v (List.mem_cons_of_mem _ hv)) (abs_nonneg _) (pow_nonneg hu0 _)
  have hmem : ∀ u ∈ words h.work, Item.wd u ∈ l.work := by
    intro u hu'
    obtain ⟨y,hy,hyu⟩ := List.mem_filterMap.mp (hsub.subset hu')
    cases y <;> simp at hyu
    exact hyu ▸ hy
  have hsum : ((words h.work).map (·.deg)).sum ≤ wdeg l.work :=
    (hsub.map _).sum_le_sum (fun _ _ => Nat.zero_le _)
  unfold D9.evaluate
  rw [abs_mul]
  change |((words h.work).map fun u => l.free u σ).prod| * |frozenProd l σ| ≤ _
  calc _ ≤ unit d ^ wdeg l.work * (6 ^ D * unit d ^ (D - wdeg l.work)) :=
        mul_le_mul ((hw _ hmem).trans (pow_le_pow_right₀ hu hsum)) (hfz σ hσ) (abs_nonneg _)
          (pow_nonneg hu0 _)
    _ = 6 ^ D * unit d ^ D := by
        rw [mul_left_comm,← pow_add]
        congr 2
        omega
    _ ≤ unit d ^ D * unit d ^ D := by
        refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) ?_ _) (pow_nonneg hu0 _)
        unfold unit
        nlinarith [one_le_pow₀ (n := 2) (stagePrice_one d)]
    _ = unit d ^ (2 * D) := by rw [← pow_add]; congr 1; omega

end CritFPTAS.CA1V2J.P25.Tab
end
