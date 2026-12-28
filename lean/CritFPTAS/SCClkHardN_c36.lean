import CritFPTAS.SCClkHardDefs
import CritFPTAS.SCClkHardLib
import CritFPTAS.SCScoresSubDefs

/-!
# CLOCKS-HARD node `c36` (proof; obligation `scclkhard`)

Proves the frozen statement `SCClkHard.C36Stmt d` (`SCClkHardNodes.lean:39`, `proof/clocks.md:491`).
Imports only sorry-free modules (`SCClkHardDefs`, `SCClkHardLib`, `SCScoresSubDefs`).
-/

set_option linter.unusedSectionVars false

noncomputable section

namespace CritFPTAS
namespace SCClkHard
namespace N

open Finset SCScores

section aux

variable {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}

/-- `X_k(J) = −1` at an occupied site (`SCScoresDefs.lean:119`). -/
theorem c36_Xsp_mem {J : Finset V} {k : V} (hk : k ∈ J) :
    AH.Xsp (d := d) J (some k) = -1 := by
  change (1 - (if k ∈ J then (1 : ℝ) else 0)) / qd d - 1 = -1
  rw [if_pos hk]
  simp

/-- `X_k(J) = 1/(d−1)` at a vacant site (`SCScoresDefs.lean:119`). -/
theorem c36_Xsp_not_mem (hd : 2 ≤ d) {J : Finset V} {k : V} (hk : k ∉ J) :
    AH.Xsp (d := d) J (some k) = 1 / ((d : ℝ) - 1) := by
  change (1 - (if k ∈ J then (1 : ℝ) else 0)) / qd d - 1 = 1 / ((d : ℝ) - 1)
  rw [if_neg hk, sub_zero]
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have h1 : (d : ℝ) - 1 ≠ 0 := ne_of_gt (by linarith)
  have h2 : (d : ℝ) ≠ 0 := ne_of_gt (by linarith)
  unfold qd
  field_simp
  ring

/-- `b(x) = 1 + x/(d−1) ≥ 1` for `x ≥ 0` (`SCScoresDefs.lean:136`). -/
theorem c36_one_le_labB (hd : 2 ≤ d) {x : ℝ} (hx : 0 ≤ x) : 1 ≤ labB d x := by
  unfold labB
  have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have := div_nonneg hx hd1.le
  linarith

/-- Per-configuration reweighting for `F` (`SCScoresDefs.lean:124`). -/
theorem c36_perJ (hd : 2 ≤ d) (P : DirectedProblem V d) (l : List V) {u : V → ℝ}
    (hu : u ∈ cube (SCForest.exX P l)) (J : Finset V) :
    (∏ _v ∈ J, lamc d) * ∏ k ∈ SCForest.exX P l, (1 + u k * AH.Xsp (d := d) J (some k)) =
      (∏ k ∈ SCForest.exX P l, labB d (u k)) * ∏ v ∈ J, labAct P l u v := by
  have hb : ∀ k ∈ SCForest.exX P l, labB d (u k) ≠ 0 := fun k hk =>
    (lt_of_lt_of_le one_pos (c36_one_le_labB hd (hu k hk).1)).ne'
  have h1 : ∀ k ∈ SCForest.exX P l, 1 + u k * AH.Xsp (d := d) J (some k) =
      labB d (u k) * (if k ∈ J then (1 - u k) / labB d (u k) else 1) := by
    intro k hk
    by_cases hkJ : k ∈ J
    · rw [c36_Xsp_mem hkJ, if_pos hkJ]
      have := hb k hk
      field_simp
      ring
    · rw [c36_Xsp_not_mem hd hkJ, if_neg hkJ]
      unfold labB
      ring
  have h2 : ∀ v, labAct P l u v =
      lamc d * (if v ∈ SCForest.exX P l then (1 - u v) / labB d (u v) else 1) := by
    intro v
    unfold labAct
    split_ifs <;> ring
  rw [prod_congr rfl h1, prod_mul_distrib, prod_congr rfl (fun v _ => h2 v), prod_mul_distrib,
    prod_ite_mem, prod_ite_mem, inter_comm]
  ring

/-- Activity representation of `F` on the cube (`SCScoresSubDefs.lean:45`). -/
theorem c36_maEval_eq (hd : 2 ≤ d) (P : DirectedProblem V d) (l : List V) {u : V → ℝ}
    (hu : u ∈ cube (SCForest.exX P l)) :
    maEval (SCForest.exX P l) (labCoef P l) u =
      (∏ i ∈ SCForest.exX P l, labB d (u i)) *
          SCClock.Zw P.GS (labAct P l u) (SCClkRows.extV P l) /
        SCClock.Zw P.GS (fun _ => lamc d) (SCClkRows.extV P l) := by
  rw [← labF_eq_maEval]
  unfold labF SCClock.hcE
  congr 1
  unfold SCClock.Zw
  rw [mul_sum]
  exact sum_congr rfl fun J _ => c36_perJ hd P l hu J

/-- Direct algebraic expansion of `maDer` at `D ⊆ X` (`SCScoresDefs.lean:51`). -/
theorem c36_maDer_eq (P : DirectedProblem V d) (l : List V) (u : V → ℝ) {D : Finset V}
    (hDX : D ⊆ SCForest.exX P l) :
    maDer (SCForest.exX P l) (labCoef P l) D u =
      (∑ J ∈ indepSets P.GS (SCClkRows.extV P l), (∏ _v ∈ J, lamc d) *
          ((∏ i ∈ D, AH.Xsp (d := d) J (some i)) *
            ∏ k ∈ SCForest.exX P l \ D, (1 + u k * AH.Xsp (d := d) J (some k)))) /
        SCClock.Zw P.GS (fun _ => lamc d) (SCClkRows.extV P l) := by
  unfold maDer labCoef SCClock.hcE
  have hinner : ∀ J : Finset V,
      ∑ S ∈ (SCForest.exX P l).powerset.filter (fun S => D ⊆ S),
          (∏ i ∈ S, AH.Xsp (d := d) J (some i)) * ∏ k ∈ S \ D, u k =
        (∏ i ∈ D, AH.Xsp (d := d) J (some i)) *
          ∏ k ∈ SCForest.exX P l \ D, (1 + u k * AH.Xsp (d := d) J (some k)) := by
    intro J
    rw [prod_one_add, mul_sum]
    refine sum_bij' (fun S _ => S \ D) (fun R _ => D ∪ R) ?_ ?_ ?_ ?_ ?_
    · intro S hS
      rw [mem_filter, mem_powerset] at hS
      exact mem_powerset.2 (sdiff_subset_sdiff hS.1 subset_rfl)
    · intro R hR
      have hR' : R ⊆ SCForest.exX P l \ D := mem_powerset.1 hR
      rw [mem_filter, mem_powerset]
      exact ⟨union_subset hDX (hR'.trans sdiff_subset), subset_union_left⟩
    · intro S hS
      exact union_sdiff_of_subset (mem_filter.1 hS).2
    · intro R hR
      have hdisj : Disjoint D R := disjoint_sdiff.mono_right (mem_powerset.1 hR)
      exact union_sdiff_cancel_left hdisj
    · intro S hS
      have hDS : D ⊆ S := (mem_filter.1 hS).2
      rw [prod_mul_distrib]
      conv_lhs => arg 1; rw [← union_sdiff_of_subset hDS, prod_union disjoint_sdiff]
      ring
  simp_rw [div_mul_eq_mul_div, ← sum_div]
  congr 1
  simp_rw [sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun J _ => ?_
  rw [← hinner J, mul_sum]
  refine sum_congr rfl fun S _ => ?_
  ring

/-- Per-configuration reweighting of the `maDer` summand (`proof/clocks.md:491`). -/
theorem c36_perJ_sdiff (hd : 2 ≤ d) (P : DirectedProblem V d) (l : List V) {u : V → ℝ}
    (hu : u ∈ cube (SCForest.exX P l)) {D : Finset V} (hDX : D ⊆ SCForest.exX P l)
    (J : Finset V) :
    (∏ _v ∈ J, lamc d) *
        ((∏ i ∈ D, AH.Xsp (d := d) J (some i)) *
          ∏ k ∈ SCForest.exX P l \ D, (1 + u k * AH.Xsp (d := d) J (some k))) =
      (∏ k ∈ SCForest.exX P l, labB d (u k)) *
        ((∏ v ∈ J \ D, labAct P l u v) *
          ∏ i ∈ D, ((if i ∈ J then -(lamc d) else 1 / ((d : ℝ) - 1)) / labB d (u i))) := by
  have hb : ∀ k ∈ SCForest.exX P l, labB d (u k) ≠ 0 := fun k hk =>
    (lt_of_lt_of_le one_pos (c36_one_le_labB hd (hu k hk).1)).ne'
  have hBsplit : ∏ k ∈ SCForest.exX P l, labB d (u k) =
      (∏ k ∈ SCForest.exX P l \ D, labB d (u k)) * ∏ i ∈ D, labB d (u i) := by
    conv_lhs => rw [← sdiff_union_of_subset hDX, prod_union sdiff_disjoint]
  have hBcancel : (∏ i ∈ D, labB d (u i)) *
      ∏ i ∈ D, ((if i ∈ J then -(lamc d) else 1 / ((d : ℝ) - 1)) / labB d (u i)) =
      ∏ i ∈ D, (if i ∈ J then -(lamc d) else 1 / ((d : ℝ) - 1)) := by
    rw [← prod_mul_distrib]
    exact prod_congr rfl fun i hi => mul_div_cancel₀ _ (hb i (hDX hi))
  have hJsplit : ∏ _v ∈ J, lamc d = (∏ _v ∈ J \ D, lamc d) * ∏ _i ∈ J ∩ D, lamc d := by
    conv_lhs => rw [← sdiff_union_inter J D, prod_union (disjoint_sdiff_inter J D)]
  have hDpart : (∏ _i ∈ J ∩ D, lamc d) * ∏ i ∈ D, AH.Xsp (d := d) J (some i) =
      ∏ i ∈ D, (if i ∈ J then -(lamc d) else 1 / ((d : ℝ) - 1)) := by
    have hite : ∏ _i ∈ J ∩ D, lamc d = ∏ i ∈ D, (if i ∈ J then lamc d else 1) := by
      rw [prod_ite_mem, inter_comm]
    rw [hite, ← prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    by_cases hiJ : i ∈ J
    · rw [if_pos hiJ, if_pos hiJ, c36_Xsp_mem hiJ]; ring
    · rw [if_neg hiJ, if_neg hiJ, c36_Xsp_not_mem hd hiJ, one_mul]
  have hXDpart : (∏ _v ∈ J \ D, lamc d) *
      ∏ k ∈ SCForest.exX P l \ D, (1 + u k * AH.Xsp (d := d) J (some k)) =
      (∏ k ∈ SCForest.exX P l \ D, labB d (u k)) * ∏ v ∈ J \ D, labAct P l u v := by
    have h1 : ∀ k ∈ SCForest.exX P l \ D, 1 + u k * AH.Xsp (d := d) J (some k) =
        labB d (u k) * (if k ∈ J \ D then (1 - u k) / labB d (u k) else 1) := by
      intro k hk
      have hkX : k ∈ SCForest.exX P l := (mem_sdiff.1 hk).1
      have hkD : k ∉ D := (mem_sdiff.1 hk).2
      have hiff : k ∈ J \ D ↔ k ∈ J := by simp [hkD]
      by_cases hkJ : k ∈ J
      · rw [c36_Xsp_mem hkJ, if_pos (hiff.2 hkJ)]
        have := hb k hkX
        field_simp
        ring
      · rw [c36_Xsp_not_mem hd hkJ, if_neg (mt hiff.1 hkJ)]
        unfold labB
        ring
    have h2 : ∀ v ∈ J \ D, labAct P l u v =
        lamc d * (if v ∈ SCForest.exX P l \ D then (1 - u v) / labB d (u v) else 1) := by
      intro v hv
      have hvD : v ∉ D := (mem_sdiff.1 hv).2
      have hiff : v ∈ SCForest.exX P l \ D ↔ v ∈ SCForest.exX P l := by simp [hvD]
      unfold labAct
      by_cases hvX : v ∈ SCForest.exX P l
      · rw [if_pos hvX, if_pos (hiff.2 hvX)]; ring
      · rw [if_neg hvX, if_neg (mt hiff.1 hvX), mul_one]
    rw [prod_congr rfl h1, prod_mul_distrib, prod_congr rfl h2, prod_mul_distrib,
      prod_ite_mem, prod_ite_mem, inter_comm]
    ring
  rw [hBsplit, hJsplit]
  calc ((∏ _v ∈ J \ D, lamc d) * ∏ _i ∈ J ∩ D, lamc d) *
        ((∏ i ∈ D, AH.Xsp (d := d) J (some i)) *
          ∏ k ∈ SCForest.exX P l \ D, (1 + u k * AH.Xsp (d := d) J (some k)))
      = ((∏ _v ∈ J \ D, lamc d) *
          ∏ k ∈ SCForest.exX P l \ D, (1 + u k * AH.Xsp (d := d) J (some k))) *
        ((∏ _i ∈ J ∩ D, lamc d) * ∏ i ∈ D, AH.Xsp (d := d) J (some i)) := by ring
    _ = ((∏ k ∈ SCForest.exX P l \ D, labB d (u k)) * ∏ v ∈ J \ D, labAct P l u v) *
        ∏ i ∈ D, (if i ∈ J then -(lamc d) else 1 / ((d : ℝ) - 1)) := by rw [hXDpart, hDpart]
    _ = ((∏ k ∈ SCForest.exX P l \ D, labB d (u k)) * ∏ v ∈ J \ D, labAct P l u v) *
        ((∏ i ∈ D, labB d (u i)) *
          ∏ i ∈ D, ((if i ∈ J then -(lamc d) else 1 / ((d : ℝ) - 1)) / labB d (u i))) := by
        rw [hBcancel]
    _ = (∏ k ∈ SCForest.exX P l \ D, labB d (u k)) * (∏ i ∈ D, labB d (u i)) *
        ((∏ v ∈ J \ D, labAct P l u v) *
          ∏ i ∈ D, ((if i ∈ J then -(lamc d) else 1 / ((d : ℝ) - 1)) / labB d (u i))) := by ring

/-- Free sites in `D` whose closed `H`-neighbourhoods avoid `J₀` (`proof/clocks.md:491`). -/
def c36_freeD (P : DirectedProblem V d) (l : List V) (D J₀ : Finset V) : Finset V :=
  D.filter (fun i => J₀ ∩ SCClkRows.nbH P l i = ∅)

/-- Partitioning `indepSets P.GS (extV P l)` by `(J \ D, J ∩ D)` for `D ⊆ X_g` (`proof/clocks.md:491`). -/
theorem c36_sum_indepSets_partition (P : DirectedProblem V d) (l : List V) {D : Finset V}
    (hD : D ⊆ sepRoots P l) (Φ : Finset V → ℝ) :
    ∑ J ∈ indepSets P.GS (SCClkRows.extV P l), Φ J =
      ∑ J₀ ∈ indepSets P.GS (SCClkRows.extV P l \ D),
        ∑ S ∈ (c36_freeD P l D J₀).powerset, Φ (J₀ ∪ S) := by
  have hDE : D ⊆ SCClkRows.extV P l := fun i hi =>
    L.root_mem_extV (sepRoots_subset P l (hD hi))
  rw [sum_sigma']
  refine sum_bij' (fun J _ => ⟨J \ D, J ∩ D⟩) (fun p _ => p.1 ∪ p.2) ?_ ?_ ?_ ?_ ?_
  · intro J hJ
    obtain ⟨hJE, hJind⟩ := SCClock.mem_indepSets.1 hJ
    refine mem_sigma.2 ⟨?_, ?_⟩
    · refine SCClock.mem_indepSets.2 ⟨sdiff_subset_sdiff hJE subset_rfl, ?_⟩
      intro x hx y hy
      exact hJind x (mem_sdiff.1 hx).1 y (mem_sdiff.1 hy).1
    · refine mem_powerset.2 fun i hi => ?_
      obtain ⟨hiJ, hiD⟩ := mem_inter.1 hi
      refine mem_filter.2 ⟨hiD, eq_empty_iff_forall_notMem.2 fun v hv => ?_⟩
      obtain ⟨hvJD, hvB⟩ := mem_inter.1 hv
      obtain ⟨hvJ, hvD⟩ := mem_sdiff.1 hvJD
      rcases L.mem_nbH.1 hvB with rfl | hadj
      · exact hvD hiD
      · exact hJind i hiJ v hvJ hadj.1
  · rintro ⟨J₀, S⟩ hp
    obtain ⟨hJ₀, hS⟩ := mem_sigma.1 hp
    obtain ⟨hJ₀E, hJ₀ind⟩ := SCClock.mem_indepSets.1 hJ₀
    have hSfree : S ⊆ c36_freeD P l D J₀ := mem_powerset.1 hS
    have hSD : S ⊆ D := hSfree.trans (filter_subset _ _)
    refine SCClock.mem_indepSets.2 ⟨union_subset (hJ₀E.trans sdiff_subset) (hSD.trans hDE), ?_⟩
    intro x hx y hy hadj
    rcases mem_union.1 hx with hx0 | hxS <;> rcases mem_union.1 hy with hy0 | hyS
    · exact hJ₀ind x hx0 y hy0 hadj
    · have hyF := mem_filter.1 (hSfree hyS)
      have hxE : x ∈ SCClkRows.extV P l := (hJ₀E.trans sdiff_subset) hx0
      have hyE : y ∈ SCClkRows.extV P l := hDE hyF.1
      have hadjH : (SCForest.exH P l).Adj y x :=
        ⟨hadj.symm, (mem_sdiff.1 hyE).2, (mem_sdiff.1 hxE).2⟩
      have hxB : x ∈ SCClkRows.nbH P l y := L.mem_nbH.2 (Or.inr hadjH)
      have : x ∈ J₀ ∩ SCClkRows.nbH P l y := mem_inter.2 ⟨hx0, hxB⟩
      rw [hyF.2] at this
      exact notMem_empty x this
    · have hxF := mem_filter.1 (hSfree hxS)
      have hxE : x ∈ SCClkRows.extV P l := hDE hxF.1
      have hyE : y ∈ SCClkRows.extV P l := (hJ₀E.trans sdiff_subset) hy0
      have hadjH : (SCForest.exH P l).Adj x y :=
        ⟨hadj, (mem_sdiff.1 hxE).2, (mem_sdiff.1 hyE).2⟩
      have hyB : y ∈ SCClkRows.nbH P l x := L.mem_nbH.2 (Or.inr hadjH)
      have : y ∈ J₀ ∩ SCClkRows.nbH P l x := mem_inter.2 ⟨hy0, hyB⟩
      rw [hxF.2] at this
      exact notMem_empty y this
    · by_cases hxy : x = y
      · subst hxy; exact P.GS.irrefl hadj
      · exact L.not_adj_GS (hD (hSD hxS)) (hD (hSD hyS)) hxy
          (L.mem_nbH.2 (Or.inl rfl)) (L.mem_nbH.2 (Or.inl rfl)) hadj
  · intro J _
    exact sdiff_union_inter J D
  · rintro ⟨J₀, S⟩ hp
    obtain ⟨hJ₀, hS⟩ := mem_sigma.1 hp
    have hJ₀E : J₀ ⊆ SCClkRows.extV P l \ D := (SCClock.mem_indepSets.1 hJ₀).1
    have hSD : S ⊆ D := (mem_powerset.1 hS).trans (filter_subset _ _)
    have hdisj : Disjoint J₀ D := disjoint_left.2 fun x hx => (mem_sdiff.1 (hJ₀E hx)).2
    ext1
    · simp only
      rw [union_sdiff_distrib, sdiff_eq_self_of_disjoint hdisj, sdiff_eq_empty_iff_subset.2 hSD,
        union_empty]
    · simp only
      rw [union_inter_distrib_right, disjoint_iff_inter_eq_empty.1 hdisj, empty_union,
        inter_eq_left.2 hSD]
  · intro J _
    rw [sdiff_union_inter]

/-- Distributing a product of binary sums over `F.powerset` (`proof/clocks.md:491`). -/
theorem c36_sum_powerset_prod_ite {α : Type*} [DecidableEq α] (F : Finset α) (f g : α → ℝ) :
    ∑ S ∈ F.powerset, ∏ i ∈ F, (if i ∈ S then f i else g i) = ∏ i ∈ F, (f i + g i) := by
  induction F using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [powerset_insert, sum_union, prod_insert ha]
    · have h1 : ∑ S ∈ s.powerset, ∏ i ∈ insert a s, (if i ∈ S then f i else g i) =
          g a * ∑ S ∈ s.powerset, ∏ i ∈ s, (if i ∈ S then f i else g i) := by
        rw [mul_sum]
        refine sum_congr rfl fun S hS => ?_
        have haS : a ∉ S := fun h => ha (mem_powerset.1 hS h)
        rw [prod_insert ha, if_neg haS]
      have h2 : ∑ S ∈ s.powerset.image (insert a), ∏ i ∈ insert a s, (if i ∈ S then f i else g i) =
          f a * ∑ S ∈ s.powerset, ∏ i ∈ s, (if i ∈ S then f i else g i) := by
        rw [sum_image, mul_sum]
        · refine sum_congr rfl fun S hS => ?_
          rw [prod_insert ha, if_pos (mem_insert_self a S)]
          congr 1
          refine prod_congr rfl fun i hi => ?_
          have hia : i ≠ a := fun h => ha (h ▸ hi)
          simp [mem_insert, hia]
        · intro S₁ hS₁ S₂ hS₂ heq
          have ha1 : a ∉ S₁ := fun h => ha (mem_powerset.1 hS₁ h)
          have ha2 : a ∉ S₂ := fun h => ha (mem_powerset.1 hS₂ h)
          have := congr_arg (fun T => T.erase a) heq
          simpa [erase_insert ha1, erase_insert ha2] using this
      rw [h1, h2, ih]
      ring
    · refine disjoint_left.2 fun S hS hS' => ?_
      obtain ⟨T, -, rfl⟩ := mem_image.1 hS'
      exact ha (mem_powerset.1 hS (mem_insert_self a T))

/-- Single-site algebraic identity `a_i·(c₁/b_i) + (c₁/b_i + a'_i) = (−λ_c + c₁)/b_i` (`proof/clocks.md:491`). -/
theorem c36_site_alg (hd : 2 ≤ d) (P : DirectedProblem V d) (l : List V) {u : V → ℝ}
    (hu : u ∈ cube (SCForest.exX P l)) {i : V} (hi : i ∈ SCForest.exX P l) :
    labAct P l u i * (1 / ((d : ℝ) - 1) / labB d (u i)) +
        (1 / ((d : ℝ) - 1) / labB d (u i) + labActD d (u i)) =
      -(lamc d) / labB d (u i) + 1 / ((d : ℝ) - 1) / labB d (u i) := by
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd1 : (d : ℝ) - 1 ≠ 0 := ne_of_gt (by linarith)
  have hb : labB d (u i) ≠ 0 :=
    (lt_of_lt_of_le one_pos (c36_one_le_labB hd (hu i hi).1)).ne'
  have hai : labAct P l u i = lamc d * (1 - u i) / labB d (u i) := by
    unfold labAct; rw [if_pos hi]
  rw [hai]
  unfold labActD
  set b := labB d (u i) with hb_def
  have hu_eq : u i = ((d : ℝ) - 1) * (b - 1) := by
    rw [hb_def]; unfold labB; field_simp; ring
  rw [hu_eq]
  field_simp
  ring

/-- For `S ⊆ D ⊆ X_g` and `i ∈ D`, `S ∩ B_i = ∅ ↔ i ∉ S` (`SCClkHardLib.lean:87`). -/
theorem c36_inter_nbH_eq_empty {P : DirectedProblem V d} {l : List V} {D S : Finset V}
    (hD : D ⊆ sepRoots P l) (hSD : S ⊆ D) {i : V} (hi : i ∈ D) :
    S ∩ SCClkRows.nbH P l i = ∅ ↔ i ∉ S := by
  constructor
  · intro h hiS
    have : i ∈ S ∩ SCClkRows.nbH P l i := mem_inter.2 ⟨hiS, L.mem_nbH.2 (Or.inl rfl)⟩
    rw [h] at this
    exact notMem_empty i this
  · intro hiS
    refine eq_empty_iff_forall_notMem.2 fun x hx => ?_
    obtain ⟨hxS, hxB⟩ := mem_inter.1 hx
    by_cases hxi : x = i
    · exact hiS (hxi ▸ hxS)
    · exact (L.nbH_sep (hD (hSD hxS)) (hD hi) hxi (L.mem_nbH.2 (Or.inl rfl)) hxB).1 rfl

/-- Matching the inner sum over `S ⊆ freeD` for a fixed `J₀ ∈ indepSets (E \ D)` (`proof/clocks.md:491`). -/
theorem c36_inner_eq (hd : 2 ≤ d) (P : DirectedProblem V d) (l : List V) {u : V → ℝ}
    (hu : u ∈ cube (SCForest.exX P l)) {D : Finset V} (hD : D ⊆ sepRoots P l)
    {J₀ : Finset V} (hJ₀ : J₀ ∈ indepSets P.GS (SCClkRows.extV P l \ D)) :
    ∑ S ∈ (c36_freeD P l D J₀).powerset,
        (∏ v ∈ (J₀ ∪ S) \ D, labAct P l u v) *
          ∏ i ∈ D, ((if i ∈ J₀ ∪ S then -(lamc d) else 1 / ((d : ℝ) - 1)) / labB d (u i)) =
      ∑ S ∈ (c36_freeD P l D J₀).powerset,
        (∏ v ∈ J₀ ∪ S, labAct P l u v) * ∏ i ∈ D, fHard P l u i (J₀ ∪ S) := by
  set F := c36_freeD P l D J₀ with hF_def
  have hFD : F ⊆ D := filter_subset _ _
  have hDX : D ⊆ SCForest.exX P l := hD.trans (sepRoots_subset P l)
  have hJ₀E : J₀ ⊆ SCClkRows.extV P l \ D := (SCClock.mem_indepSets.1 hJ₀).1
  have hdisjJ₀D : Disjoint J₀ D := disjoint_left.2 fun x hx => (mem_sdiff.1 (hJ₀E hx)).2
  have hLHS : ∑ S ∈ F.powerset,
        (∏ v ∈ (J₀ ∪ S) \ D, labAct P l u v) *
          ∏ i ∈ D, ((if i ∈ J₀ ∪ S then -(lamc d) else 1 / ((d : ℝ) - 1)) / labB d (u i)) =
      (∏ v ∈ J₀, labAct P l u v) * (∏ i ∈ D \ F, (1 / ((d : ℝ) - 1) / labB d (u i))) *
        ∏ i ∈ F, (-(lamc d) / labB d (u i) + 1 / ((d : ℝ) - 1) / labB d (u i)) := by
    rw [← c36_sum_powerset_prod_ite F, mul_sum]
    refine sum_congr rfl fun S hS => ?_
    have hSF : S ⊆ F := mem_powerset.1 hS
    have hSD : S ⊆ D := hSF.trans hFD
    have hJD : (J₀ ∪ S) \ D = J₀ := by
      rw [union_sdiff_distrib, sdiff_eq_self_of_disjoint hdisjJ₀D,
        sdiff_eq_empty_iff_subset.2 hSD, union_empty]
    rw [hJD]
    have hsplit : ∏ i ∈ D, ((if i ∈ J₀ ∪ S then -(lamc d) else 1 / ((d : ℝ) - 1)) / labB d (u i)) =
        (∏ i ∈ D \ F, (1 / ((d : ℝ) - 1) / labB d (u i))) *
          ∏ i ∈ F, (if i ∈ S then -(lamc d) / labB d (u i) else 1 / ((d : ℝ) - 1) / labB d (u i)) := by
      conv_lhs => rw [← sdiff_union_of_subset hFD, prod_union sdiff_disjoint]
      congr 1
      · refine prod_congr rfl fun i hi => ?_
        have hiD : i ∈ D := (mem_sdiff.1 hi).1
        have hiF : i ∉ F := (mem_sdiff.1 hi).2
        have hiJ₀ : i ∉ J₀ := fun h => disjoint_left.1 hdisjJ₀D h hiD
        have hiS : i ∉ S := fun h => hiF (hSF h)
        rw [if_neg (by simp [hiJ₀, hiS])]
      · refine prod_congr rfl fun i hi => ?_
        have hiJ₀ : i ∉ J₀ := fun h => disjoint_left.1 hdisjJ₀D h (hFD hi)
        by_cases hiS : i ∈ S
        · rw [if_pos (mem_union_right _ hiS), if_pos hiS]
        · rw [if_neg (by simp [hiJ₀, hiS]), if_neg hiS]
    rw [hsplit]
    ring
  have hRHS : ∑ S ∈ F.powerset,
        (∏ v ∈ J₀ ∪ S, labAct P l u v) * ∏ i ∈ D, fHard P l u i (J₀ ∪ S) =
      (∏ v ∈ J₀, labAct P l u v) * (∏ i ∈ D \ F, (1 / ((d : ℝ) - 1) / labB d (u i))) *
        ∏ i ∈ F, (labAct P l u i * (1 / ((d : ℝ) - 1) / labB d (u i)) +
          (1 / ((d : ℝ) - 1) / labB d (u i) + labActD d (u i))) := by
    rw [← c36_sum_powerset_prod_ite F, mul_sum]
    refine sum_congr rfl fun S hS => ?_
    have hSF : S ⊆ F := mem_powerset.1 hS
    have hSD : S ⊆ D := hSF.trans hFD
    have hdisjJ₀S : Disjoint J₀ S := hdisjJ₀D.mono_right hSD
    rw [prod_union hdisjJ₀S]
    have hSprod : ∏ v ∈ S, labAct P l u v = ∏ i ∈ F, (if i ∈ S then labAct P l u i else 1) := by
      rw [prod_ite_mem, inter_eq_right.2 hSF]
    have hDsplit : ∏ i ∈ D, fHard P l u i (J₀ ∪ S) =
        (∏ i ∈ D \ F, (1 / ((d : ℝ) - 1) / labB d (u i))) *
          ∏ i ∈ F, fHard P l u i (J₀ ∪ S) := by
      conv_lhs => rw [← sdiff_union_of_subset hFD, prod_union sdiff_disjoint]
      congr 1
      refine prod_congr rfl fun i hi => ?_
      have hiD : i ∈ D := (mem_sdiff.1 hi).1
      have hiF : i ∉ F := (mem_sdiff.1 hi).2
      have hne : J₀ ∩ SCClkRows.nbH P l i ≠ ∅ := fun h => hiF (mem_filter.2 ⟨hiD, h⟩)
      have hne' : (J₀ ∪ S) ∩ SCClkRows.nbH P l i ≠ ∅ := by
        rw [union_inter_distrib_right]
        intro h
        exact hne (union_eq_empty.1 h).1
      unfold fHard
      rw [if_neg hne', mul_zero, add_zero]
    have hFprod : (∏ i ∈ F, (if i ∈ S then labAct P l u i else 1)) *
        ∏ i ∈ F, fHard P l u i (J₀ ∪ S) =
        ∏ i ∈ F, (if i ∈ S then labAct P l u i * (1 / ((d : ℝ) - 1) / labB d (u i))
          else 1 / ((d : ℝ) - 1) / labB d (u i) + labActD d (u i)) := by
      rw [← prod_mul_distrib]
      refine prod_congr rfl fun i hi => ?_
      have hJ₀i : J₀ ∩ SCClkRows.nbH P l i = ∅ := (mem_filter.1 hi).2
      have hiff : (J₀ ∪ S) ∩ SCClkRows.nbH P l i = ∅ ↔ i ∉ S := by
        rw [union_inter_distrib_right, hJ₀i, empty_union]
        exact c36_inter_nbH_eq_empty hD hSD (hFD hi)
      unfold fHard
      by_cases hiS : i ∈ S
      · rw [if_pos hiS, if_pos hiS, if_neg (mt hiff.1 (not_not.2 hiS)), mul_zero, add_zero]
      · rw [if_neg hiS, if_neg hiS, if_pos (hiff.2 hiS), one_mul, mul_one]
    rw [hDsplit, hSprod]
    calc (∏ v ∈ J₀, labAct P l u v) * (∏ i ∈ F, if i ∈ S then labAct P l u i else 1) *
          ((∏ i ∈ D \ F, 1 / ((d : ℝ) - 1) / labB d (u i)) * ∏ i ∈ F, fHard P l u i (J₀ ∪ S))
        = (∏ v ∈ J₀, labAct P l u v) * (∏ i ∈ D \ F, 1 / ((d : ℝ) - 1) / labB d (u i)) *
          ((∏ i ∈ F, if i ∈ S then labAct P l u i else 1) * ∏ i ∈ F, fHard P l u i (J₀ ∪ S)) := by
          ring
      _ = _ := by rw [hFprod]
  rw [hLHS, hRHS]
  congr 1
  refine prod_congr rfl fun i hi => ?_
  exact (c36_site_alg hd P l hu (hDX (hFD hi))).symm

end aux

/-- Core unconditional proof of `C36Stmt d` (`SCClkHardNodes.lean:39`, `proof/clocks.md:491`). -/
theorem c36_main {d : ℕ} (hd : 2 ≤ d) : C36Stmt d := by
  intro V _ _ P l u hu D hD
  have hDX : D ⊆ SCForest.exX P l := hD.trans (sepRoots_subset P l)
  have hPb : (∏ k ∈ SCForest.exX P l, labB d (u k)) ≠ 0 :=
    (prod_pos fun k hk => lt_of_lt_of_le one_pos (c36_one_le_labB hd (hu k hk).1)).ne'
  have hZ0 : SCClock.Zw P.GS (fun _ => lamc d) (SCClkRows.extV P l) ≠ 0 :=
    (SCClock.Zw_pos (fun _ => (lamc_pos hd).le) _).ne'
  have hsum_eq :
      ∑ J ∈ indepSets P.GS (SCClkRows.extV P l),
          (∏ v ∈ J \ D, labAct P l u v) *
            ∏ i ∈ D, ((if i ∈ J then -(lamc d) else 1 / ((d : ℝ) - 1)) / labB d (u i)) =
        ∑ I ∈ indepSets P.GS (SCClkRows.extV P l),
          (∏ v ∈ I, labAct P l u v) * ∏ i ∈ D, fHard P l u i I := by
    rw [c36_sum_indepSets_partition P l hD, c36_sum_indepSets_partition P l hD]
    exact sum_congr rfl fun J₀ hJ₀ => c36_inner_eq hd P l hu hD hJ₀
  unfold hcT maT SCClock.hcE
  rw [c36_maDer_eq P l u hDX, c36_maEval_eq hd P l hu]
  have hnum :
      ∑ J ∈ indepSets P.GS (SCClkRows.extV P l),
          (∏ _v ∈ J, lamc d) * ((∏ i ∈ D, AH.Xsp (d := d) J (some i)) *
            ∏ k ∈ SCForest.exX P l \ D, (1 + u k * AH.Xsp (d := d) J (some k))) =
        (∏ k ∈ SCForest.exX P l, labB d (u k)) *
          ∑ I ∈ indepSets P.GS (SCClkRows.extV P l),
            (∏ v ∈ I, labAct P l u v) * ∏ i ∈ D, fHard P l u i I := by
    rw [← hsum_eq, mul_sum]
    exact sum_congr rfl fun J _ => c36_perJ_sdiff hd P l hu hDX J
  rw [hnum, div_div_div_cancel_right₀ hZ0, mul_div_mul_left _ _ hPb]

set_option linter.unusedVariables false in
/-- Frozen node `c36` in round-1 `PlanSig` signature (`SCCLKHARD-design.md:509`). -/
theorem c36 {d : ℕ} (hd : 2 ≤ d) (H_lab_repr : _root_.CritFPTAS.SCScores.LabReprStmt d) :
    C36Stmt d :=
  c36_main hd

end N

/-- **c36** (`SCClkHardNodes.lean:39`, `proof/clocks.md:491`). -/
theorem c36_proof {d : ℕ} (hd : 2 ≤ d) : C36Stmt d :=
  N.c36_main hd

end SCClkHard
end CritFPTAS
