import CritFPTAS.SCChainDefs
import CritFPTAS.SCSparseEmitDefs
import CritFPTAS.ScaleDampCycle
import CritFPTAS.ScaleDampNeg

/-!
# SC-CHAIN node 21 `s15_enlarge` (`proof/chain.md:167–168`)

Proves `CritFPTAS.SCChain.N.s15_enlarge_proof`, the frozen statement of `s15_enlarge`
(`SCChainNodes.lean:124`, `S15EnlargeStmt` at `SCChainDefs.lean:971`), from its frozen hypotheses.

Construction (`chain.md:168`): `Aext ρ ω = A ω + T ρ ω + W ρ`, with `A = B + Σ|μ|²` from `(R5)`,
`T = log(1 + Σ_j ‖F_ω(u_j)‖)` over the four real probes `u_j = p₀ ± δD, p₀ ± δE` on `Y` (labels `u`
off `Y`), and `W = Z_{I8} + #(X∖Y)`. The charge is `Z_{I8} + Z_{R5} + R_t + log(1 + Σ_j ‖H(p_j)‖)`.
* linear `(S15)` bounds: `(S5)` of `CoreAt` at the probes (`s15e_lin_bound`, `s15e_lin_arith`);
* bilinear bounds: `(I8)` and symmetric polarization (`s15e_polar`, `SCSparseEmit.NMat_symm`);
* neutral moment: `E_ν ‖F_ω(u_j)‖ = labF(u_j)/labF(u)` (`s15e_labFC_div_labF_eq_nu`, `FwCondStmt`),
  bounded by `AuxGraphIdStmt` (`H` vs `K labF`, normalization comparison) and `U ≥ 2^{-bR}`
  (`s15e_ratio`); `(I4)` makes the probe log a charge (`s15e_aug_probe`);
* active moment: Young's inequality with the `(1 + τ₀)` density moment of `(R5)`.

Reused (imports): `SCSparseEmit.NMat_symm`, `bareCycle_unif_proof`, `DirectedProblem.sdl_expmom`,
`DirectedProblem.dampU_bounds`, `CritTree.sum_mass`, `AH.postW_sum`, `SCInterp.labFC_ofReal`,
`SCClock.Zw_pos`, `SCClock.hcE_const`. Restated (private or outside the line's farm):
`SCInterpN_seg_bound.lean` §4, `SCV6N_ext_gibbs_fw.lean:98`, `SCInterpN_i9_log.lean:222–240`,
`CompT4Lemmas.lean` (`nuExp_eq_hcE`, `unique_owner`, `card_sdiff_le_bStar`, charge signs).
-/

set_option linter.unusedSectionVars false

noncomputable section

namespace CritFPTAS
namespace SCChain
namespace N

open Finset AH

/-! ## §1. Elementary inequalities -/

/-- `e^{a+b} ≤ (e^{2a} + e^{2b}) / 2`. -/
lemma s15e_exp_add_le (a b : ℝ) :
    Real.exp (a + b) ≤ (Real.exp (2 * a) + Real.exp (2 * b)) / 2 := by
  have h := two_mul_le_add_sq (Real.exp a) (Real.exp b)
  have e1 : Real.exp (2 * a) = Real.exp a ^ 2 := by rw [sq, ← Real.exp_add, two_mul]
  have e2 : Real.exp (2 * b) = Real.exp b ^ 2 := by rw [sq, ← Real.exp_add, two_mul]
  rw [Real.exp_add, e1, e2]
  linarith

/-- `x ≤ 1 + x^h` for `x ≥ 0`, `h ≥ 1`. -/
lemma s15e_le_one_add_rpow {x h : ℝ} (hx : 0 ≤ x) (hh : 1 ≤ h) : x ≤ 1 + x ^ h := by
  rcases le_total x 1 with h1 | h1
  · linarith [Real.rpow_nonneg hx h]
  · have : x ^ (1 : ℝ) ≤ x ^ h := Real.rpow_le_rpow_of_exponent_le h1 hh
    rw [Real.rpow_one] at this
    linarith

/-- A weighted bound for an average against a probability vector. -/
lemma s15e_wsum_le {ι : Type*} {s : Finset ι} {p f e : ι → ℝ} {F : Fin 4 → ι → ℝ} {k : ℝ}
    (hp : ∀ i ∈ s, 0 ≤ p i) (hp1 : ∑ i ∈ s, p i = 1)
    (hf : ∀ i ∈ s, f i ≤ k * (e i + (1 + ∑ j, F j i))) :
    ∑ i ∈ s, p i * f i ≤ k * (∑ i ∈ s, p i * e i + 1 + ∑ j, ∑ i ∈ s, p i * F j i) := by
  calc ∑ i ∈ s, p i * f i ≤ ∑ i ∈ s, p i * (k * (e i + (1 + ∑ j, F j i))) :=
        sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hf i hi) (hp i hi)
    _ = ∑ i ∈ s, (k * (p i * e i) + k * p i + k * ∑ j, p i * F j i) := by
        refine sum_congr rfl fun i _ => ?_
        rw [← Finset.mul_sum]; ring
    _ = k * (∑ i ∈ s, p i * e i + 1 + ∑ j, ∑ i ∈ s, p i * F j i) := by
        rw [sum_add_distrib, sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
          hp1, Finset.sum_comm]
        ring

/-! ## §2. Model bridges (restated from private lemmas of `SCInterpN_seg_bound.lean` §4,
`SCV6N_ext_gibbs_fw.lean:98`, `SCChainN_r5_close.lean:382–455` and `CompT4Lemmas.lean`) -/

section bridge

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Roots belong to `extV` (`SCInterpN_seg_bound.lean:690`). -/
lemma s15e_root_mem_extV {d : ℕ} (P : DirectedProblem V d) (l : List V) {i : V}
    (hi : i ∈ SCForest.exX P l) : i ∈ SCClkRows.extV P l := by
  have h : i ∉ l.toFinset ∧ ∃ v ∈ l.toFinset, P.GS.Adj v i := by
    simpa [SCForest.exX, SCForest.extRoots] using hi
  obtain ⟨hil, v, -, hvi⟩ := h
  have hvi' : P.G.Adj v i ∧ v ∈ P.S ∧ i ∈ P.S := hvi
  exact Finset.mem_sdiff.2 ⟨hvi'.2.2, hil⟩

/-- `Xsp J (some i) = xSpin d (i ∈ J)` (`SCInterpN_seg_bound.lean:700`). -/
lemma s15e_Xsp_eq_xSpin {d : ℕ} (hd : 2 ≤ d) (J : Finset V) (i : V) :
    AH.Xsp (d := d) J (some i) = SCSparse.xSpin d (decide (i ∈ J)) := by
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have h1 : (d : ℝ) - 1 ≠ 0 := by linarith
  have h2 : (d : ℝ) ≠ 0 := by linarith
  have e : AH.Xsp (d := d) J (some i) = (1 - (if i ∈ J then (1 : ℝ) else 0)) / qd d - 1 := rfl
  rw [e]
  unfold SCSparse.xSpin
  by_cases hi : i ∈ J
  · simp [hi]
  · simp only [hi, ↓reduceIte, decide_false, Bool.false_eq_true, sub_zero]
    unfold qd
    field_simp
    ring

/-- `extAct ≥ 0`, and `> 0` on `Y'` (`SCInterpN_seg_bound.lean:722`). -/
lemma s15e_extAct_nonneg_and_pos {d : ℕ} (hd : 2 ≤ d) (X Y' : Finset V) (hY'X : Y' ⊆ X)
    (u : V → ℝ) (hu : u ∈ SCScores.cube X) (huY' : ∀ i ∈ Y', 0 ≤ u i ∧ u i < 1) :
    (∀ v, 0 ≤ SCArms.extAct d X u v) ∧ (∀ i ∈ Y', 0 < SCArms.extAct d X u i) := by
  have hlam : 0 < lamc d := lamc_pos hd
  have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  constructor
  · intro v
    unfold SCArms.extAct
    split_ifs with hv
    · unfold SCArms.rootAct
      have hv0 := (hu v hv).1
      have hv1 := (hu v hv).2
      have hden : 0 < 1 + u v / ((d : ℝ) - 1) := by
        have : 0 ≤ u v / ((d : ℝ) - 1) := div_nonneg hv0 hd1.le
        linarith
      exact div_nonneg (mul_nonneg hlam.le (by linarith)) hden.le
    · exact hlam.le
  · intro i hi
    unfold SCArms.extAct
    rw [if_pos (hY'X hi)]
    unfold SCArms.rootAct
    have hi0 := (huY' i hi).1
    have hi1 := (huY' i hi).2
    have hden : 0 < 1 + u i / ((d : ℝ) - 1) := by
      have : 0 ≤ u i / ((d : ℝ) - 1) := div_nonneg hi0 hd1.le
      linarith
    exact div_pos (mul_pos hlam (by linarith)) hden

/-- Sum expansion of `labFC` (`SCInterpN_seg_bound.lean:789`). -/
lemma s15e_labFC_eq_sum {d : ℕ} (hd : 2 ≤ d) (P : DirectedProblem V d) (l : List V)
    (y : V → ℂ) :
    SCInterp.labFC P l y =
      (∑ J ∈ indepSets P.GS (SCClkRows.extV P l),
        ((∏ _v ∈ J, lamc d : ℝ) : ℂ) *
          ∏ i ∈ SCForest.exX P l, SCSparse.ellC d (y i) (decide (i ∈ J))) /
      ((SCClock.Zw P.GS (fun _ => lamc d) (SCClkRows.extV P l) : ℝ) : ℂ) := by
  unfold SCInterp.labFC SCInterp.maEvalC SCScores.labCoef SCClock.hcE
  have hcast : ∀ D ∈ (SCForest.exX P l).powerset,
      (((∑ J ∈ indepSets P.GS (SCClkRows.extV P l),
          (∏ _v ∈ J, lamc d) * ∏ i ∈ D, AH.Xsp (d := d) J (some i)) /
        SCClock.Zw P.GS (fun _ => lamc d) (SCClkRows.extV P l) : ℝ) : ℂ) * ∏ i ∈ D, y i =
      (∑ J ∈ indepSets P.GS (SCClkRows.extV P l),
        ((∏ _v ∈ J, lamc d : ℝ) : ℂ) * ∏ i ∈ D, (y i * (AH.Xsp (d := d) J (some i) : ℂ))) /
      ((SCClock.Zw P.GS (fun _ => lamc d) (SCClkRows.extV P l) : ℝ) : ℂ) := by
    intro D _
    rw [Complex.ofReal_div, div_mul_eq_mul_div]
    congr 1
    rw [Complex.ofReal_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun J _ => ?_
    rw [Complex.ofReal_mul, mul_assoc]
    congr 1
    rw [Complex.ofReal_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => by ring
  rw [Finset.sum_congr rfl hcast, ← Finset.sum_div, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [← Finset.mul_sum]
  congr 1
  unfold SCSparse.ellC
  rw [Finset.prod_one_add]
  refine Finset.sum_congr rfl fun D _ => ?_
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [s15e_Xsp_eq_xSpin hd]

/-- Per-configuration reweighting (`SCInterpN_seg_bound.lean:825`). -/
lemma s15e_perJ_reweight_real {d : ℕ} (hd : 2 ≤ d) (P : DirectedProblem V d) (l : List V)
    {u : V → ℝ} (hu : u ∈ SCScores.cube (SCForest.exX P l)) (J : Finset V) :
    (∏ _v ∈ J, lamc d) *
        ∏ k ∈ SCForest.exX P l, (1 + u k * SCSparse.xSpin d (decide (k ∈ J))) =
      (∏ k ∈ SCForest.exX P l, SCScores.labB d (u k)) *
        ∏ v ∈ J, SCArms.extAct d (SCForest.exX P l) u v := by
  have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hb : ∀ k ∈ SCForest.exX P l, SCScores.labB d (u k) ≠ 0 := by
    intro k hk
    unfold SCScores.labB
    have : 0 ≤ u k / ((d : ℝ) - 1) := div_nonneg (hu k hk).1 hd1.le
    linarith
  have h1 : ∀ k ∈ SCForest.exX P l,
      1 + u k * SCSparse.xSpin d (decide (k ∈ J)) =
        SCScores.labB d (u k) * (if k ∈ J then (1 - u k) / SCScores.labB d (u k) else 1) := by
    intro k hk
    unfold SCSparse.xSpin
    by_cases hkJ : k ∈ J
    · simp only [hkJ, decide_true, ↓reduceIte]
      have := hb k hk
      field_simp
      ring
    · simp only [hkJ, decide_false, Bool.false_eq_true, ↓reduceIte]
      unfold SCScores.labB
      ring
  have h2 : ∀ v, SCArms.extAct d (SCForest.exX P l) u v =
      lamc d * (if v ∈ SCForest.exX P l then (1 - u v) / SCScores.labB d (u v) else 1) := by
    intro v
    unfold SCArms.extAct SCArms.rootAct SCScores.labB
    split_ifs <;> ring
  rw [Finset.prod_congr rfl h1, Finset.prod_mul_distrib,
    Finset.prod_congr rfl (fun v _ => h2 v), Finset.prod_mul_distrib,
    Finset.prod_ite_mem, Finset.prod_ite_mem, Finset.inter_comm]
  ring

/-- `ellC d (u : ℂ) b ≠ 0` for `u ∈ [0, 1)` (`SCInterpN_seg_bound.lean:276`). -/
lemma s15e_ellC_ofReal_ne_zero {d : ℕ} (hd : 2 ≤ d) {u : ℝ} (h0 : 0 ≤ u) (h1 : u < 1)
    (b : Bool) : SCSparse.ellC d (u : ℂ) b ≠ 0 := by
  have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  unfold SCSparse.ellC SCSparse.xSpin
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hpos : (0 : ℝ) < 1 + u * (1 / ((d : ℝ) - 1)) := by positivity
    have hcast : (1 : ℂ) + (u : ℂ) * ((1 / ((d : ℝ) - 1) : ℝ) : ℂ) =
        ((1 + u * (1 / ((d : ℝ) - 1)) : ℝ) : ℂ) := by push_cast; ring
    rw [hcast]
    exact Complex.ofReal_ne_zero.2 hpos.ne'
  · simp only [↓reduceIte]
    have hpos : (0 : ℝ) < 1 - u := by linarith
    have hcast : (1 : ℂ) + (u : ℂ) * ((-1 : ℝ) : ℂ) = ((1 - u : ℝ) : ℂ) := by push_cast; ring
    rw [hcast]
    exact Complex.ofReal_ne_zero.2 hpos.ne'

/-- Per-configuration complex tilt identity (`SCInterpN_seg_bound.lean:864`). -/
lemma s15e_perJ_reweight_complex {d : ℕ} (hd : 2 ≤ d) (P : DirectedProblem V d) (l : List V)
    {Y' : Finset V} (hY'X : Y' ⊆ SCForest.exX P l)
    {u : V → ℝ} (hu : u ∈ SCScores.cube (SCForest.exX P l))
    (huY' : ∀ i ∈ Y', 0 ≤ u i ∧ u i < 1) {y : V → ℂ}
    (hy : ∀ i ∈ SCForest.exX P l \ Y', y i = (u i : ℂ)) (J : Finset V) :
    ((∏ _v ∈ J, lamc d : ℝ) : ℂ) *
        ∏ k ∈ SCForest.exX P l, SCSparse.ellC d (y k) (decide (k ∈ J)) =
      ((∏ k ∈ SCForest.exX P l, SCScores.labB d (u k) : ℝ) : ℂ) *
        ((∏ v ∈ J, SCArms.extAct d (SCForest.exX P l) u v : ℝ) : ℂ) *
        ∏ k ∈ Y', SCSparse.ellC d (y k) (decide (k ∈ J)) /
          SCSparse.ellC d (u k : ℂ) (decide (k ∈ J)) := by
  have hsplit_y :
      ∏ k ∈ SCForest.exX P l, SCSparse.ellC d (y k) (decide (k ∈ J)) =
        (∏ k ∈ SCForest.exX P l, SCSparse.ellC d (u k : ℂ) (decide (k ∈ J))) *
          ∏ k ∈ Y', SCSparse.ellC d (y k) (decide (k ∈ J)) /
            SCSparse.ellC d (u k : ℂ) (decide (k ∈ J)) := by
    rw [← Finset.prod_sdiff hY'X, ← Finset.prod_sdiff hY'X]
    have hrest :
        ∏ k ∈ SCForest.exX P l \ Y', SCSparse.ellC d (y k) (decide (k ∈ J)) =
          ∏ k ∈ SCForest.exX P l \ Y', SCSparse.ellC d (u k : ℂ) (decide (k ∈ J)) :=
      Finset.prod_congr rfl fun k hk => by rw [hy k hk]
    have hY'eq :
        ∏ k ∈ Y', SCSparse.ellC d (y k) (decide (k ∈ J)) =
          (∏ k ∈ Y', SCSparse.ellC d (u k : ℂ) (decide (k ∈ J))) *
            ∏ k ∈ Y', SCSparse.ellC d (y k) (decide (k ∈ J)) /
              SCSparse.ellC d (u k : ℂ) (decide (k ∈ J)) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun k hk => ?_
      have hne := s15e_ellC_ofReal_ne_zero hd (huY' k hk).1 (huY' k hk).2 (decide (k ∈ J))
      rw [mul_div_cancel₀ _ hne]
    rw [hrest, hY'eq]
    ring
  have hreal := congrArg (fun r : ℝ => (r : ℂ)) (s15e_perJ_reweight_real hd P l hu J)
  rw [Complex.ofReal_mul, Complex.ofReal_mul] at hreal
  have hell_u : ∏ k ∈ SCForest.exX P l, SCSparse.ellC d (u k : ℂ) (decide (k ∈ J)) =
      ((∏ k ∈ SCForest.exX P l, (1 + u k * SCSparse.xSpin d (decide (k ∈ J))) : ℝ) : ℂ) := by
    rw [Complex.ofReal_prod]
    refine Finset.prod_congr rfl fun k _ => ?_
    unfold SCSparse.ellC
    push_cast
    rfl
  rw [hsplit_y, ← mul_assoc, hell_u, hreal]

/-- Isolated-vertex factorization (`SCInterpN_seg_bound.lean:908`). -/
lemma s15e_sum_indepSets_exH_factor {d : ℕ} (P : DirectedProblem V d) (l : List V) (b : V → ℝ)
    (f : Finset V → ℂ) (hf : ∀ I : Finset V, f I = f (I ∩ SCClkRows.extV P l)) :
    ∑ I ∈ indepSets (SCForest.exH P l) Finset.univ, ((∏ v ∈ I, b v : ℝ) : ℂ) * f I =
      ((∑ K ∈ (Finset.univ \ SCClkRows.extV P l).powerset, ∏ v ∈ K, b v : ℝ) : ℂ) *
        ∑ J ∈ indepSets P.GS (SCClkRows.extV P l), ((∏ v ∈ J, b v : ℝ) : ℂ) * f J := by
  set E := SCClkRows.extV P l
  set O := Finset.univ \ E
  have hEO_disj : Disjoint E O := disjoint_sdiff_self_right
  have hEO_union : E ∪ O = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ E)
  have hprod_sum :
      ((∑ K ∈ O.powerset, ∏ v ∈ K, b v : ℝ) : ℂ) *
          ∑ J ∈ indepSets P.GS E, ((∏ v ∈ J, b v : ℝ) : ℂ) * f J =
        ∑ p ∈ indepSets P.GS E ×ˢ O.powerset,
          ((∏ v ∈ p.1, b v : ℝ) : ℂ) * ((∏ v ∈ p.2, b v : ℝ) : ℂ) * f p.1 := by
    rw [Complex.ofReal_sum, Finset.sum_mul, Finset.sum_product_right]
    refine Finset.sum_congr rfl fun K _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun J _ => by ring
  rw [hprod_sum]
  refine Finset.sum_bij' (fun I _ => (I ∩ E, I ∩ O)) (fun p _ => p.1 ∪ p.2) ?_ ?_ ?_ ?_ ?_
  · intro I hI
    have hInd := (SCClock.mem_indepSets.1 hI).2
    refine Finset.mem_product.2 ⟨SCClock.mem_indepSets.2 ⟨Finset.inter_subset_right, ?_⟩,
      Finset.mem_powerset.2 Finset.inter_subset_right⟩
    intro x hx y hy hadj
    have hxE := (Finset.mem_inter.1 hx).2
    have hyE := (Finset.mem_inter.1 hy).2
    have hxl : x ∉ l.toFinset := (Finset.mem_sdiff.1 hxE).2
    have hyl : y ∉ l.toFinset := (Finset.mem_sdiff.1 hyE).2
    exact hInd x (Finset.mem_inter.1 hx).1 y (Finset.mem_inter.1 hy).1 ⟨hadj, hxl, hyl⟩
  · intro p hp
    rcases Finset.mem_product.1 hp with ⟨hJ, hK⟩
    have hJE := (SCClock.mem_indepSets.1 hJ).1
    have hJind := (SCClock.mem_indepSets.1 hJ).2
    have hKO := Finset.mem_powerset.1 hK
    refine SCClock.mem_indepSets.2 ⟨Finset.subset_univ _, fun x hx y hy hadj => ?_⟩
    have hxS : x ∈ P.S := hadj.1.2.1
    have hyS : y ∈ P.S := hadj.1.2.2
    have hxE : x ∈ E := Finset.mem_sdiff.2 ⟨hxS, hadj.2.1⟩
    have hyE : y ∈ E := Finset.mem_sdiff.2 ⟨hyS, hadj.2.2⟩
    have hxJ : x ∈ p.1 := by
      rcases Finset.mem_union.1 hx with h | h
      · exact h
      · exact absurd hxE (Finset.disjoint_left.1 hEO_disj.symm (hKO h))
    have hyJ : y ∈ p.1 := by
      rcases Finset.mem_union.1 hy with h | h
      · exact h
      · exact absurd hyE (Finset.disjoint_left.1 hEO_disj.symm (hKO h))
    exact hJind x hxJ y hyJ hadj.1
  · intro I _
    rw [← Finset.inter_union_distrib_left, hEO_union, Finset.inter_univ]
  · intro p hp
    rcases Finset.mem_product.1 hp with ⟨hJ, hK⟩
    have hJE := (SCClock.mem_indepSets.1 hJ).1
    have hKO := Finset.mem_powerset.1 hK
    ext x
    · simp only [Finset.mem_inter, Finset.mem_union]
      constructor
      · rintro ⟨hx | hx, hxE⟩
        · exact hx
        · exact absurd hxE (Finset.disjoint_left.1 hEO_disj.symm (hKO hx))
      · intro hx; exact ⟨Or.inl hx, hJE hx⟩
    · simp only [Finset.mem_inter, Finset.mem_union]
      constructor
      · rintro ⟨hx | hx, hxO⟩
        · exact absurd (hJE hx) (Finset.disjoint_left.1 hEO_disj.symm hxO)
        · exact hx
      · intro hx; exact ⟨Or.inr hx, hKO hx⟩
  · intro I _
    have hdisj : Disjoint (I ∩ E) (I ∩ O) :=
      hEO_disj.mono Finset.inter_subset_right Finset.inter_subset_right
    have hunion : I = (I ∩ E) ∪ (I ∩ O) := by
      rw [← Finset.inter_union_distrib_left, hEO_union, Finset.inter_univ]
    conv_lhs => rw [hunion, Finset.prod_union hdisj, Complex.ofReal_mul]
    rw [← hunion, hf I]

/-- Real partition-function factorization (`SCInterpN_seg_bound.lean:985`). -/
lemma s15e_Zw_exH_factor {d : ℕ} (P : DirectedProblem V d) (l : List V) (b : V → ℝ) :
    SCClock.Zw (SCForest.exH P l) b Finset.univ =
      (∑ K ∈ (Finset.univ \ SCClkRows.extV P l).powerset, ∏ v ∈ K, b v) *
        SCClock.Zw P.GS b (SCClkRows.extV P l) := by
  have h := s15e_sum_indepSets_exH_factor P l b (fun _ => (1 : ℂ)) (fun _ => rfl)
  simp only [mul_one] at h
  have hL : ∑ I ∈ indepSets (SCForest.exH P l) Finset.univ, ((∏ v ∈ I, b v : ℝ) : ℂ) =
      ((SCClock.Zw (SCForest.exH P l) b Finset.univ : ℝ) : ℂ) := by
    unfold SCClock.Zw; rw [Complex.ofReal_sum]
  have hR : ∑ J ∈ indepSets P.GS (SCClkRows.extV P l), ((∏ v ∈ J, b v : ℝ) : ℂ) =
      ((SCClock.Zw P.GS b (SCClkRows.extV P l) : ℝ) : ℂ) := by
    unfold SCClock.Zw; rw [Complex.ofReal_sum]
  rw [hL, hR, ← Complex.ofReal_mul] at h
  exact Complex.ofReal_injective h

/-- Exterior tilt identity `labFC y / labF u = E_ν F_ω(y)` (from `SCInterpN_seg_bound.lean:1047`). -/
lemma s15e_labFC_div_labF_eq_nu {d : ℕ} (hd : 2 ≤ d) (H_fwc : SCSparse.FwCondStmt d)
    (P : DirectedProblem V d) (l : List V) {Y' D : Finset V}
    (hY'X : Y' ⊆ SCForest.exX P l) (hFar : SCSparse.FarFromD (SCForest.exH P l) D Y')
    {u : V → ℝ} (hu : u ∈ SCScores.cube (SCForest.exX P l))
    (huY' : ∀ i ∈ Y', 0 ≤ u i ∧ u i < 1) {y : V → ℂ}
    (hy : ∀ i ∈ SCForest.exX P l \ Y', y i = (u i : ℂ)) :
    SCInterp.labFC P l y / (SCScores.labF P l u : ℂ) =
      ∑ ω ∈ D.powerset,
        ((nuLaw (SCForest.exH P l) (SCForest.exX P l) d u D ω : ℝ) : ℂ) *
          SCSparse.Fw (SCForest.exH P l) (SCForest.exX P l) d u Y' D ω y := by
  set H := SCForest.exH P l
  set X := SCForest.exX P l
  set E := SCClkRows.extV P l
  set act := SCArms.extAct d X u
  obtain ⟨hact_nn, hact_pos⟩ := s15e_extAct_nonneg_and_pos hd X Y' hY'X u hu huY'
  have hlam : 0 < lamc d := lamc_pos hd
  have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hPb_pos : 0 < ∏ k ∈ X, SCScores.labB d (u k) := by
    refine Finset.prod_pos fun k hk => ?_
    unfold SCScores.labB
    have : 0 ≤ u k / ((d : ℝ) - 1) := div_nonneg (hu k hk).1 hd1.le
    linarith
  have hZlam_pos : 0 < SCClock.Zw P.GS (fun _ => lamc d) E := SCClock.Zw_pos (fun _ => hlam.le) E
  have hZactE_pos : 0 < SCClock.Zw P.GS act E := SCClock.Zw_pos hact_nn E
  have hZactH_pos : 0 < SCClock.Zw H act Finset.univ := SCClock.Zw_pos hact_nn Finset.univ
  have hCO_pos : 0 < ∑ K ∈ (Finset.univ \ E).powerset, ∏ v ∈ K, act v := by
    have h0 : (∅ : Finset V) ∈ (Finset.univ \ E).powerset := Finset.empty_mem_powerset _
    have hnn : ∀ K ∈ (Finset.univ \ E).powerset, 0 ≤ ∏ v ∈ K, act v := fun K _ =>
      Finset.prod_nonneg fun v _ => hact_nn v
    have h1 := Finset.single_le_sum hnn h0
    rw [Finset.prod_empty] at h1
    linarith
  have hlabF_eq : SCScores.labF P l u =
      (∏ k ∈ X, SCScores.labB d (u k)) * SCClock.Zw P.GS act E /
        SCClock.Zw P.GS (fun _ => lamc d) E := by
    unfold SCScores.labF SCClock.hcE
    congr 1
    unfold SCClock.Zw
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun J _ => ?_
    have := s15e_perJ_reweight_real hd P l hu J
    simp_rw [s15e_Xsp_eq_xSpin hd]
    exact this
  have hratio_E :
      SCInterp.labFC P l y / (SCScores.labF P l u : ℂ) =
        (∑ J ∈ indepSets P.GS E, ((∏ v ∈ J, act v : ℝ) : ℂ) *
          ∏ k ∈ Y', SCSparse.ellC d (y k) (decide (k ∈ J)) /
            SCSparse.ellC d (u k : ℂ) (decide (k ∈ J))) /
        ((SCClock.Zw P.GS act E : ℝ) : ℂ) := by
    rw [s15e_labFC_eq_sum hd P l y, hlabF_eq, Complex.ofReal_div, Complex.ofReal_mul]
    have hnum :
        ∑ J ∈ indepSets P.GS E,
            ((∏ _v ∈ J, lamc d : ℝ) : ℂ) *
              ∏ k ∈ X, SCSparse.ellC d (y k) (decide (k ∈ J)) =
          ((∏ k ∈ X, SCScores.labB d (u k) : ℝ) : ℂ) *
            ∑ J ∈ indepSets P.GS E, ((∏ v ∈ J, act v : ℝ) : ℂ) *
              ∏ k ∈ Y', SCSparse.ellC d (y k) (decide (k ∈ J)) /
                SCSparse.ellC d (u k : ℂ) (decide (k ∈ J)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun J _ => ?_
      rw [s15e_perJ_reweight_complex hd P l hY'X hu huY' hy J]
      ring
    rw [hnum]
    have hZne : ((SCClock.Zw P.GS (fun _ => lamc d) E : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 hZlam_pos.ne'
    have hPne : ((∏ k ∈ X, SCScores.labB d (u k) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 hPb_pos.ne'
    have hAne : ((SCClock.Zw P.GS act E : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 hZactE_pos.ne'
    field_simp
    exact mul_div_cancel_right₀ _ hZne
  let f : Finset V → ℂ := fun I =>
    ∏ k ∈ Y', SCSparse.ellC d (y k) (decide (k ∈ I)) /
      SCSparse.ellC d (u k : ℂ) (decide (k ∈ I))
  have hf_dep : ∀ I : Finset V, f I = f (I ∩ E) := by
    intro I
    refine Finset.prod_congr rfl fun k hk => ?_
    have hkE : k ∈ E := s15e_root_mem_extV P l (hY'X hk)
    simp only [Finset.mem_inter, hkE, and_true]
  have hlift_num := s15e_sum_indepSets_exH_factor P l act f hf_dep
  have hlift_den := congrArg (fun r : ℝ => (r : ℂ)) (s15e_Zw_exH_factor P l act)
  rw [Complex.ofReal_mul] at hlift_den
  have hCO_ne : ((∑ K ∈ (Finset.univ \ E).powerset, ∏ v ∈ K, act v : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 hCO_pos.ne'
  have hratio_H :
      SCInterp.labFC P l y / (SCScores.labF P l u : ℂ) =
        (∑ I ∈ indepSets H Finset.univ, ((∏ v ∈ I, act v : ℝ) : ℂ) * f I) /
        ((SCClock.Zw H act Finset.univ : ℝ) : ℂ) := by
    rw [hratio_E, hlift_num, hlift_den, mul_div_mul_left _ _ hCO_ne]
  rw [hratio_H]
  have hpart :
      ∑ I ∈ indepSets H Finset.univ, ((∏ v ∈ I, act v : ℝ) : ℂ) * f I =
        ∑ ω ∈ D.powerset, ∑ I ∈ indepSets H Finset.univ,
          if I ∩ D = ω then ((∏ v ∈ I, act v : ℝ) : ℂ) * f I else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [Finset.sum_eq_single (I ∩ D)]
    · simp
    · intro ω _ hne; simp [hne.symm]
    · intro hnot
      exact absurd (Finset.mem_powerset.2 Finset.inter_subset_right) hnot
  rw [hpart, Finset.sum_div]
  refine Finset.sum_congr rfl fun ω hω => ?_
  have hcond := H_fwc V H X u Y' D hact_nn hact_pos huY' hFar ω (Finset.mem_powerset.1 hω) y
  change (∑ I ∈ indepSets H Finset.univ,
      if I ∩ D = ω then ((∏ v ∈ I, act v : ℝ) : ℂ) * f I else 0) /
    ((SCClock.Zw H act Finset.univ : ℝ) : ℂ) = _
  rw [hcond]
  have hnu : nuLaw H X d u D ω =
      (∑ I ∈ indepSets H univ, if I ∩ D = ω then ∏ v ∈ I, act v else 0) /
        SCClock.Zw H act univ := by
    unfold nuLaw SCClock.hcE
    congr 1
    exact sum_congr rfl fun I _ => by by_cases h : I ∩ D = ω <;> simp [h, act]
  rw [hnu, Complex.ofReal_div]
  ring

/-- `fNum` at real labels in `[0,1]` is a positive real (`SCV6N_ext_gibbs_fw.lean:98`). -/
lemma s15e_fNum_cl_real_pos (H : SimpleGraph V) [DecidableRel H.Adj] (X : Finset V) {d : ℕ}
    (hd : 2 ≤ d) (u : V → ℝ) (Y' D ω : Finset V)
    (hact : ∀ v, 0 ≤ SCArms.extAct d X u v) (hu : ∀ i ∈ Y', 0 ≤ u i ∧ u i < 1)
    (x : V → ℝ) (hx : ∀ i ∈ Y', 0 ≤ x i ∧ x i ≤ 1) :
    ∃ r : ℝ, 0 < r ∧ SCSparse.fNum H X d u Y' D ω (SCSparse.cl x) = (r : ℂ) := by
  have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  let ellR : ℝ → Bool → ℝ := fun y b => 1 + y * SCSparse.xSpin d b
  have hell_eq : ∀ (y : ℝ) (b : Bool), SCSparse.ellC d (y : ℂ) b = ((ellR y b : ℝ) : ℂ) := by
    intro y b; simp [SCSparse.ellC, ellR]
  have hell_u_pos : ∀ i ∈ Y', ∀ b : Bool, 0 < ellR (u i) b := by
    intro i hi b
    unfold ellR SCSparse.xSpin
    cases b
    · have : 0 ≤ u i * (1 / ((d : ℝ) - 1)) := mul_nonneg (hu i hi).1 (by positivity)
      simp only [Bool.false_eq_true, ↓reduceIte]; linarith
    · simp only [↓reduceIte]; linarith [(hu i hi).2]
  have hell_x_nn : ∀ i ∈ Y', ∀ b : Bool, 0 ≤ ellR (x i) b := by
    intro i hi b
    unfold ellR SCSparse.xSpin
    cases b
    · have : 0 ≤ x i * (1 / ((d : ℝ) - 1)) := mul_nonneg (hx i hi).1 (by positivity)
      simp only [Bool.false_eq_true, ↓reduceIte]; linarith
    · simp only [↓reduceIte]; linarith [(hx i hi).2]
  have hell_x_false_pos : ∀ i ∈ Y', 0 < ellR (x i) false := by
    intro i hi
    unfold ellR SCSparse.xSpin
    have : 0 ≤ x i * (1 / ((d : ℝ) - 1)) := mul_nonneg (hx i hi).1 (by positivity)
    simp only [Bool.false_eq_true, ↓reduceIte]; linarith
  set J := SCArms.jSet H (SCArms.extAct d X u) D ω
  set r : ℝ := ∑ I ∈ indepSets H J, (∏ v ∈ I, SCArms.extAct d X u v) *
      ∏ i ∈ Y', ellR (x i) (decide (i ∈ I)) / ellR (u i) (decide (i ∈ I)) with hr_def
  refine ⟨r, ?_, ?_⟩
  · have h0 : (∅ : Finset V) ∈ indepSets H J := SCClock.empty_mem_indepSets J
    have hterm_pos : 0 < (∏ v ∈ (∅ : Finset V), SCArms.extAct d X u v) *
        ∏ i ∈ Y', ellR (x i) (decide (i ∈ (∅ : Finset V))) /
          ellR (u i) (decide (i ∈ (∅ : Finset V))) := by
      rw [Finset.prod_empty, one_mul]
      refine Finset.prod_pos fun i hi => ?_
      simp only [Finset.notMem_empty, decide_false]
      exact div_pos (hell_x_false_pos i hi) (hell_u_pos i hi false)
    have hterm_nn : ∀ I ∈ indepSets H J, 0 ≤ (∏ v ∈ I, SCArms.extAct d X u v) *
        ∏ i ∈ Y', ellR (x i) (decide (i ∈ I)) / ellR (u i) (decide (i ∈ I)) := fun I _ =>
      mul_nonneg (Finset.prod_nonneg fun v _ => hact v)
        (Finset.prod_nonneg fun i hi => div_nonneg (hell_x_nn i hi _) (hell_u_pos i hi _).le)
    exact lt_of_lt_of_le hterm_pos (Finset.single_le_sum hterm_nn h0)
  · unfold SCSparse.fNum
    rw [hr_def]
    push_cast
    refine Finset.sum_congr rfl fun I _ => ?_
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    simp only [SCSparse.cl, hell_eq]

/-- `F_ω(x)` is a nonnegative real for real `x ∈ [0,1]^{Y'}` (`SCInterpN_seg_bound.lean:397`). -/
lemma s15e_fw_real (H : SimpleGraph V) [DecidableRel H.Adj] (X : Finset V) {d : ℕ}
    (hd : 2 ≤ d) (u : V → ℝ) (Y' D ω : Finset V)
    (hact : ∀ v, 0 ≤ SCArms.extAct d X u v) (hu : ∀ i ∈ Y', 0 ≤ u i ∧ u i < 1)
    (x : V → ℝ) (hx : ∀ i ∈ Y', 0 ≤ x i ∧ x i ≤ 1) :
    SCSparse.Fw H X d u Y' D ω (SCSparse.cl x) =
      ((‖SCSparse.Fw H X d u Y' D ω (SCSparse.cl x)‖ : ℝ) : ℂ) := by
  obtain ⟨ru, hru, hfu⟩ := s15e_fNum_cl_real_pos H X hd u Y' D ω hact hu u
    (fun i hi => ⟨(hu i hi).1, (hu i hi).2.le⟩)
  obtain ⟨rx, hrx, hfx⟩ := s15e_fNum_cl_real_pos H X hd u Y' D ω hact hu x hx
  have hq_pos : 0 < rx / ru := div_pos hrx hru
  have hFw : SCSparse.Fw H X d u Y' D ω (SCSparse.cl x) = ((rx / ru : ℝ) : ℂ) := by
    unfold SCSparse.Fw
    rw [hfx, show SCSparse.cl u = SCSparse.cl u from rfl, hfu, Complex.ofReal_div]
  rw [hFw, Complex.norm_real, Real.norm_of_nonneg hq_pos.le]

/-- `fNum` at real labels is self-conjugate (`SCInterpN_i9_log.lean:222`). -/
lemma s15e_conj_fNum_cl {d : ℕ} (H : SimpleGraph V) [DecidableRel H.Adj] (X : Finset V)
    (u : V → ℝ) (Y' D ω : Finset V) (r : V → ℝ) :
    starRingEnd ℂ (SCSparse.fNum H X d u Y' D ω (SCSparse.cl r)) =
      SCSparse.fNum H X d u Y' D ω (SCSparse.cl r) := by
  unfold SCSparse.fNum SCSparse.cl SCSparse.ellC
  simp only [map_sum, map_mul, map_prod, map_div₀, map_add, map_one, Complex.conj_ofReal]

/-- `F_ω` at real labels is self-conjugate (`SCInterpN_i9_log.lean:231`). -/
lemma s15e_conj_Fw_cl {d : ℕ} (H : SimpleGraph V) [DecidableRel H.Adj] (X : Finset V)
    (u : V → ℝ) (Y' D ω : Finset V) (r : V → ℝ) :
    starRingEnd ℂ (SCSparse.Fw H X d u Y' D ω (SCSparse.cl r)) =
      SCSparse.Fw H X d u Y' D ω (SCSparse.cl r) := by
  unfold SCSparse.Fw
  rw [map_div₀, s15e_conj_fNum_cl, s15e_conj_fNum_cl]

/-- The base score is real (`SCInterpN_i9_log.lean:240`). -/
lemma s15e_gradLog_im {d : ℕ} (H : SimpleGraph V) [DecidableRel H.Adj] (X : Finset V)
    (u : V → ℝ) (Y' D ω : Finset V) (i : V) :
    (SCSparse.gradLog (SCSparse.Fw H X d u Y' D ω) i (SCSparse.cl u)).im = 0 := by
  have hupd1 : Function.update (SCSparse.cl u) i (1 : ℂ) =
      SCSparse.cl (Function.update u i (1 : ℝ)) := by
    funext v
    by_cases hv : v = i <;> simp [Function.update, SCSparse.cl, hv]
  have hupd0 : Function.update (SCSparse.cl u) i (0 : ℂ) =
      SCSparse.cl (Function.update u i (0 : ℝ)) := by
    funext v
    by_cases hv : v = i <;> simp [Function.update, SCSparse.cl, hv]
  have h : starRingEnd ℂ (SCSparse.gradLog (SCSparse.Fw H X d u Y' D ω) i (SCSparse.cl u)) =
      SCSparse.gradLog (SCSparse.Fw H X d u Y' D ω) i (SCSparse.cl u) := by
    unfold SCSparse.gradLog SCSparse.dPart
    rw [hupd1, hupd0, map_div₀, map_sub, s15e_conj_Fw_cl, s15e_conj_Fw_cl, s15e_conj_Fw_cl]
  exact Complex.conj_eq_iff_im.1 h

/-- `Z_{G_S}(λ_c, extV) = Z_G(λ_c, extV)` (`SCChainN_r5_close.lean:435–454`). -/
lemma s15e_Zw_GS {d : ℕ} (P : DirectedProblem V d) (l : List V) :
    SCClock.Zw P.GS (fun _ => lamc d) (SCClkRows.extV P l) =
      CritFPTAS.Z P.G (lamc d) (SCClkRows.extV P l) := by
  have hT : SCClkRows.extV P l ⊆ P.S := by unfold SCClkRows.extV; exact sdiff_subset
  have hI : indepSets P.GS (SCClkRows.extV P l) = indepSets P.G (SCClkRows.extV P l) := by
    ext I
    simp only [indepSets, mem_filter, mem_powerset]
    refine and_congr_right fun hIT => ?_
    constructor
    · intro h x hx y hy hadj
      exact h x hx y hy ⟨hadj, hT (hIT hx), hT (hIT hy)⟩
    · intro h x hx y hy hadj
      exact h x hx y hy hadj.1
  unfold SCClock.Zw CritFPTAS.Z
  rw [hI]
  exact sum_congr rfl fun I _ => prod_const _

end bridge

/-! ## §3. The (S15) linear and bilinear bounds -/

section lin

variable {V : Type*} [DecidableEq V]

/-- (S5) at the real probes `u ± δr` bounds `δ|⟨μ, r⟩|` (`chain.md:168`). -/
lemma s15e_lin_bound {Y' : Finset V} {F : (V → ℂ) → ℂ} {u : V → ℂ} {N : V → V → ℝ}
    {τ C A δ : ℝ} (hS5 : SCSparse.S5Shape Y' F u N τ C A) (hδ : 0 < δ)
    (r : V → ℝ) (hr : ∀ i ∈ Y', |r i| ≤ 1) {yp ym : V → ℂ}
    (hyp : ∀ i ∈ Y', yp i - u i = ((δ * r i : ℝ) : ℂ))
    (hym : ∀ i ∈ Y', ym i - u i = ((-δ * r i : ℝ) : ℂ))
    (hdp : SCSparse.InDom τ Y' yp) (hdm : SCSparse.InDom τ Y' ym)
    (him : ∀ i ∈ Y', (SCSparse.gradLog F i u).im = 0) :
    δ * ‖∑ i ∈ Y', SCSparse.gradLog F i u * (r i : ℂ)‖ ≤
      Real.log (1 + ‖F yp‖) + Real.log (1 + ‖F ym‖) +
        δ ^ 2 / 2 * |∑ i ∈ Y', ∑ j ∈ Y', N i j * r i * r j| + 2 * (C * A * δ ^ 2) := by
  set L := ∑ i ∈ Y', SCSparse.gradLog F i u * (r i : ℂ) with hL
  set Q := ∑ i ∈ Y', ∑ j ∈ Y', N i j * r i * r j with hQ
  have hLim : L.im = 0 := by
    rw [hL, Complex.im_sum]
    refine sum_eq_zero fun i hi => ?_
    rw [Complex.mul_im, him i hi, Complex.ofReal_im]; ring
  have hLnorm : ‖L‖ = |L.re| := by
    have hz : L = ((L.re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [hLim])
    rw [hz, Complex.norm_real, Real.norm_eq_abs, Complex.ofReal_re]
  have probe : ∀ (s : ℝ) (y : V → ℂ), (∀ i ∈ Y', y i - u i = ((s * r i : ℝ) : ℂ)) →
      SCSparse.InDom τ Y' y → |s| ≤ δ →
      s * L.re = Real.log ‖F y‖ - s ^ 2 / 2 * Q - (SCSparse.remQ F Y' u N y).re ∧
        ‖SCSparse.remQ F Y' u N y‖ ≤ C * A * δ ^ 2 ∧ 0 < ‖F y‖ := by
    intro s y hy hdom hs
    obtain ⟨hexp, hrem⟩ := hS5 y hdom
    have hρ : ∀ i ∈ Y', ‖y i - u i‖ ≤ δ := by
      intro i hi
      rw [hy i hi, Complex.norm_real, Real.norm_eq_abs, abs_mul]
      calc |s| * |r i| ≤ δ * 1 := mul_le_mul hs (hr i hi) (abs_nonneg _) hδ.le
        _ = δ := mul_one δ
    have hR := (hrem δ hδ.le hρ).1
    have hFne : F y ≠ 0 := by rw [← hexp]; exact Complex.exp_ne_zero _
    have hlog : Real.log ‖F y‖ = (SCSparse.logSeg F Y' u y).re := by
      rw [← hexp, Complex.norm_exp, Real.log_exp]
    have hS1 : ∑ i ∈ Y', SCSparse.gradLog F i u * (y i - u i) = ((s : ℝ) : ℂ) * L := by
      rw [hL, Finset.mul_sum]
      refine sum_congr rfl fun i hi => ?_
      rw [hy i hi]; push_cast; ring
    have hS2 : ∑ i ∈ Y', ∑ j ∈ Y', (N i j : ℂ) * (y i - u i) * (y j - u j) =
        ((s ^ 2 * Q : ℝ) : ℂ) := by
      rw [hQ, Finset.mul_sum, Complex.ofReal_sum]
      refine sum_congr rfl fun i hi => ?_
      rw [Finset.mul_sum, Complex.ofReal_sum]
      refine sum_congr rfl fun j hj => ?_
      rw [hy i hi, hy j hj]; push_cast; ring
    have hdecomp : SCSparse.logSeg F Y' u y = SCSparse.remQ F Y' u N y +
        (((s : ℝ) : ℂ) * L + (((1 / 2 * (s ^ 2 * Q)) : ℝ) : ℂ)) := by
      unfold SCSparse.remQ
      rw [hS1, hS2]; push_cast; ring
    have hre : (SCSparse.logSeg F Y' u y).re =
        (SCSparse.remQ F Y' u N y).re + s * L.re + s ^ 2 / 2 * Q := by
      rw [hdecomp]
      simp only [Complex.add_re, Complex.re_ofReal_mul, Complex.ofReal_re]
      ring
    refine ⟨?_, hR, norm_pos_iff.2 hFne⟩
    rw [hlog, hre]; ring
  obtain ⟨hp, hpR, hpF⟩ := probe δ yp hyp hdp (by rw [abs_of_pos hδ])
  obtain ⟨hm, hmR, hmF⟩ := probe (-δ) ym hym hdm (by rw [abs_neg, abs_of_pos hδ])
  have hlp : Real.log ‖F yp‖ ≤ Real.log (1 + ‖F yp‖) := Real.log_le_log hpF (by linarith)
  have hlm : Real.log ‖F ym‖ ≤ Real.log (1 + ‖F ym‖) := Real.log_le_log hmF (by linarith)
  have hlp0 : 0 ≤ Real.log (1 + ‖F yp‖) := Real.log_nonneg (by linarith [norm_nonneg (F yp)])
  have hlm0 : 0 ≤ Real.log (1 + ‖F ym‖) := Real.log_nonneg (by linarith [norm_nonneg (F ym)])
  have hδ2 : 0 ≤ δ ^ 2 / 2 := by positivity
  have hq1 : δ ^ 2 / 2 * Q ≤ δ ^ 2 / 2 * |Q| := mul_le_mul_of_nonneg_left (le_abs_self Q) hδ2
  have hq2 : δ ^ 2 / 2 * (-|Q|) ≤ δ ^ 2 / 2 * Q := mul_le_mul_of_nonneg_left (neg_abs_le Q) hδ2
  have hRp := abs_le.1 ((Complex.abs_re_le_norm _).trans hpR)
  have hRm := abs_le.1 ((Complex.abs_re_le_norm _).trans hmR)
  have hR0 : 0 ≤ C * A * δ ^ 2 := le_trans (norm_nonneg _) hpR
  have e2 : (-δ) ^ 2 = δ ^ 2 := by ring
  rw [e2] at hm
  have hab : δ * |L.re| = |δ * L.re| := by rw [abs_mul, abs_of_pos hδ]
  rw [hLnorm, hab, abs_le]
  constructor <;> nlinarith

/-- Symmetric polarization on `span{1, a, b}`: `K` on quadratic forms gives `3K` (`SCSparseEmit.lean:57`). -/
lemma s15e_polar {ι : Type*} (Y : Finset ι) (N : ι → ι → ℝ) (hN : ∀ i j, N i j = N j i)
    (a b : ι → ℝ) (K : ℝ)
    (hQ : ∀ p₁ p₂ p₃ : ℝ, |p₁| ≤ 1 → |p₂| ≤ 1 → |p₃| ≤ 1 →
      |∑ i ∈ Y, ∑ j ∈ Y, (p₁ + p₂ * a i + p₃ * b i) * N i j * (p₁ + p₂ * a j + p₃ * b j)| ≤ K)
    {α₁ β₁ γ₁ α₂ β₂ γ₂ : ℝ} (h1 : |α₁| ≤ 1) (h2 : |β₁| ≤ 1) (h3 : |γ₁| ≤ 1)
    (h4 : |α₂| ≤ 1) (h5 : |β₂| ≤ 1) (h6 : |γ₂| ≤ 1) :
    |∑ i ∈ Y, ∑ j ∈ Y, (α₁ + β₁ * a i + γ₁ * b i) * N i j * (α₂ + β₂ * a j + γ₂ * b j)| ≤
      3 * K := by
  let r₁ : ι → ℝ := fun i => α₁ + β₁ * a i + γ₁ * b i
  let r₂ : ι → ℝ := fun i => α₂ + β₂ * a i + γ₂ * b i
  let m : ι → ℝ := fun i => (α₁ + α₂) / 2 + (β₁ + β₂) / 2 * a i + (γ₁ + γ₂) / 2 * b i
  have hsym : ∑ i ∈ Y, ∑ j ∈ Y, r₂ i * N i j * r₁ j = ∑ i ∈ Y, ∑ j ∈ Y, r₁ i * N i j * r₂ j := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hN j i]; ring
  have hm : ∑ i ∈ Y, ∑ j ∈ Y, m i * N i j * m j =
      (1 / 4) * (∑ i ∈ Y, ∑ j ∈ Y, r₁ i * N i j * r₁ j) +
        (1 / 4) * (∑ i ∈ Y, ∑ j ∈ Y, r₁ i * N i j * r₂ j) +
        (1 / 4) * (∑ i ∈ Y, ∑ j ∈ Y, r₂ i * N i j * r₁ j) +
        (1 / 4) * (∑ i ∈ Y, ∑ j ∈ Y, r₂ i * N i j * r₂ j) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [m, r₁, r₂]; ring
  have hmid : ∀ x y : ℝ, |x| ≤ 1 → |y| ≤ 1 → |(x + y) / 2| ≤ 1 := by
    intro x y hx hy
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), div_le_one (by norm_num)]
    linarith [abs_add_le x y]
  have k1 : |∑ i ∈ Y, ∑ j ∈ Y, r₁ i * N i j * r₁ j| ≤ K := hQ α₁ β₁ γ₁ h1 h2 h3
  have k2 : |∑ i ∈ Y, ∑ j ∈ Y, r₂ i * N i j * r₂ j| ≤ K := hQ α₂ β₂ γ₂ h4 h5 h6
  have km : |∑ i ∈ Y, ∑ j ∈ Y, m i * N i j * m j| ≤ K :=
    hQ _ _ _ (hmid _ _ h1 h4) (hmid _ _ h2 h5) (hmid _ _ h3 h6)
  rw [hm, hsym] at km
  change |∑ i ∈ Y, ∑ j ∈ Y, r₁ i * N i j * r₂ j| ≤ 3 * K
  have a1 := abs_le.1 k1
  have a2 := abs_le.1 k2
  have a3 := abs_le.1 km
  rw [abs_le]
  constructor <;> linarith

end lin

/-! ## §4. Charges on the augmented law -/

section charge

variable {d m t n : ℕ}

/-- Sum of two augmented charges (adapted from `SCForestCharge.lean:87`). -/
lemma s15e_aug_add (Qd : Quadrature d m) {c₁ c₂ C₁ C₂ : ℝ}
    {Z₁ Z₂ : Word d t → (Fin t → Fin m) → ℝ}
    (hZ₁ : ∀ w ρ, 0 ≤ Z₁ w ρ) (hZ₂ : ∀ w ρ, 0 ≤ Z₂ w ρ)
    (h₁ : ∑ w : Word d t, mass d t * ∑ ρ, postW Qd w ρ * Real.exp (c₁ * Z₁ w ρ) ≤
      (2 * (n : ℝ) + 2) ^ C₁)
    (h₂ : ∑ w : Word d t, mass d t * ∑ ρ, postW Qd w ρ * Real.exp (c₂ * Z₂ w ρ) ≤
      (2 * (n : ℝ) + 2) ^ C₂) :
    ∑ w : Word d t, mass d t * ∑ ρ, postW Qd w ρ *
        Real.exp (min c₁ c₂ / 2 * (Z₁ w ρ + Z₂ w ρ)) ≤ (2 * (n : ℝ) + 2) ^ (max C₁ C₂) := by
  set c := min c₁ c₂
  have hn : (1 : ℝ) ≤ 2 * (n : ℝ) + 2 := by have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith
  have hm : 0 ≤ mass d t := by unfold mass; positivity
  have key : ∀ w ρ, Real.exp (c / 2 * (Z₁ w ρ + Z₂ w ρ)) ≤
      (1 / 2) * Real.exp (c₁ * Z₁ w ρ) + (1 / 2) * Real.exp (c₂ * Z₂ w ρ) := by
    intro w ρ
    have e : c / 2 * (Z₁ w ρ + Z₂ w ρ) = c / 2 * Z₁ w ρ + c / 2 * Z₂ w ρ := by ring
    rw [e]
    have h := s15e_exp_add_le (c / 2 * Z₁ w ρ) (c / 2 * Z₂ w ρ)
    have e1 : 2 * (c / 2 * Z₁ w ρ) = c * Z₁ w ρ := by ring
    have e2 : 2 * (c / 2 * Z₂ w ρ) = c * Z₂ w ρ := by ring
    rw [e1, e2] at h
    have m1 : Real.exp (c * Z₁ w ρ) ≤ Real.exp (c₁ * Z₁ w ρ) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (min_le_left _ _) (hZ₁ w ρ))
    have m2 : Real.exp (c * Z₂ w ρ) ≤ Real.exp (c₂ * Z₂ w ρ) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (min_le_right _ _) (hZ₂ w ρ))
    linarith
  have hsum : ∑ w : Word d t, mass d t * ∑ ρ, postW Qd w ρ *
      ((1 / 2) * Real.exp (c₁ * Z₁ w ρ) + (1 / 2) * Real.exp (c₂ * Z₂ w ρ)) =
      (1 / 2) * (∑ w : Word d t, mass d t * ∑ ρ, postW Qd w ρ * Real.exp (c₁ * Z₁ w ρ)) +
      (1 / 2) * (∑ w : Word d t, mass d t * ∑ ρ, postW Qd w ρ * Real.exp (c₂ * Z₂ w ρ)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine sum_congr rfl fun w _ => ?_
    have : ∑ ρ, postW Qd w ρ *
        ((1 / 2) * Real.exp (c₁ * Z₁ w ρ) + (1 / 2) * Real.exp (c₂ * Z₂ w ρ)) =
        (1 / 2) * ∑ ρ, postW Qd w ρ * Real.exp (c₁ * Z₁ w ρ) +
          (1 / 2) * ∑ ρ, postW Qd w ρ * Real.exp (c₂ * Z₂ w ρ) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact sum_congr rfl fun ρ _ => by ring
    rw [this]; ring
  have r1 := Real.rpow_le_rpow_of_exponent_le hn (le_max_left C₁ C₂)
  have r2 := Real.rpow_le_rpow_of_exponent_le hn (le_max_right C₁ C₂)
  calc ∑ w : Word d t, mass d t * ∑ ρ, postW Qd w ρ * Real.exp (c / 2 * (Z₁ w ρ + Z₂ w ρ))
      ≤ ∑ w : Word d t, mass d t * ∑ ρ, postW Qd w ρ *
          ((1 / 2) * Real.exp (c₁ * Z₁ w ρ) + (1 / 2) * Real.exp (c₂ * Z₂ w ρ)) :=
        sum_le_sum fun w _ => mul_le_mul_of_nonneg_left
          (sum_le_sum fun ρ _ => mul_le_mul_of_nonneg_left (key w ρ) (postW_nonneg Qd w ρ)) hm
    _ = _ := hsum
    _ ≤ (2 * (n : ℝ) + 2) ^ (max C₁ C₂) := by linarith

/-- A word charge is an augmented charge (`AH.postW_sum`). -/
lemma s15e_aug_of_word (Qd : Quadrature d m) (hd : 2 ≤ d) {c C : ℝ} {Z : Word d t → ℝ}
    (h : SCForest.IsCharge d t n c C Z) :
    ∑ w : Word d t, mass d t * ∑ ρ, postW Qd w ρ * Real.exp (c * Z w) ≤
      (2 * (n : ℝ) + 2) ^ C := by
  have e : ∀ w : Word d t, ∑ ρ, postW Qd w ρ * Real.exp (c * Z w) = Real.exp (c * Z w) := by
    intro w; rw [← Finset.sum_mul, postW_sum Qd hd w, one_mul]
  simp only [e]; exact h.2

/-- The damping charge `R_t` on the augmented law (`DirectedProblem.sdl_expmom`). -/
lemma s15e_aug_damp {V : Type*} [Fintype V] [DecidableEq V] (Qd : Quadrature d m) (hd : 2 ≤ d)
    (P : DirectedProblem V d) {Dp : V → ℝ} (hn : P.S.card ≤ n) (hs : P.DampSandwich Dp n)
    (rb : ℕ) {Ccyc : ℝ} (hcyc : UnifRem P.bareLiveP P.bareCycleCharge Ccyc) :
    ∑ w : Word d t, mass d t * ∑ ρ, postW Qd w ρ *
        Real.exp (1 / (2 * (|Ccyc| + 1 + ((rb + 1 : ℕ) : ℝ) * (d : ℝ) ^ (rb + 1))) *
          P.dampCharge Dp rb t w) ≤ (2 * (n : ℝ) + 2) ^ (1 : ℝ) := by
  set M : ℝ := |Ccyc| + 1 + ((rb + 1 : ℕ) : ℝ) * (d : ℝ) ^ (rb + 1) with hM
  have hM0 : 0 < M := by
    have : 0 ≤ ((rb + 1 : ℕ) : ℝ) * (d : ℝ) ^ (rb + 1) := by positivity
    have := abs_nonneg Ccyc
    linarith
  have h := P.sdl_expmom hd hcyc hn hs rb (M := M) (by linarith [le_abs_self Ccyc]) hM0 t
  unfold nomE at h
  have e : ∀ w : Word d t, ∑ ρ, postW Qd w ρ * Real.exp (1 / (2 * M) * P.dampCharge Dp rb t w) =
      Real.exp (1 / (2 * M) * P.dampCharge Dp rb t w) := by
    intro w; rw [← Finset.sum_mul, postW_sum Qd hd w, one_mul]
  simp only [e]
  rw [Real.rpow_one]
  have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  linarith

/-- `avgSgnT` of a constant. -/
lemma s15e_avgSgnT_const (c : ℝ) : SCInterp.avgSgnT (d := d) (t := t) (fun _ => c) = c := by
  unfold SCInterp.avgSgnT
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  push_cast
  rw [← mul_assoc, ← pow_mul, inv_pow, mul_comm d t, mul_inv_cancel₀ (by positivity), one_mul]

end charge


/-! ## §5. Probe labels, omission counts, the neutral law and the probe-ratio bound -/

section probe

variable {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}

/-- `nuExp f = E_π[f(J ∩ D)]` (restated from `CompT4Lemmas.lean:85`). -/
lemma s15e_nuExp_eq_hcE (H : SimpleGraph V) [DecidableRel H.Adj] (X : Finset V)
    (u : V → ℝ) (D : Finset V) (f : Finset V → ℝ) :
    nuExp H X d u D f = SCClock.hcE H (SCArms.extAct d X u) univ (fun J => f (J ∩ D)) := by
  unfold nuExp nuLaw SCClock.hcE
  simp_rw [div_mul_eq_mul_div, ← sum_div]
  congr 1
  simp_rw [sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun J _ => ?_
  have hmem : J ∩ D ∈ D.powerset := mem_powerset.2 inter_subset_right
  rw [← add_sum_erase _ _ hmem]
  simp

/-- `ν ≥ 0` (`SCChainDefs.lean:165`). -/
lemma s15e_nuLaw_nonneg (H : SimpleGraph V) [DecidableRel H.Adj] (X : Finset V)
    (u : V → ℝ) (D ω : Finset V) (hact : ∀ v, 0 ≤ SCArms.extAct d X u v) :
    0 ≤ nuLaw H X d u D ω := by
  unfold nuLaw SCClock.hcE
  refine div_nonneg (sum_nonneg fun J _ => mul_nonneg (prod_nonneg fun v _ => hact v) ?_)
    (SCClock.Zw_pos (G := H) hact univ).le
  dsimp only
  split_ifs <;> norm_num

/-- `ν` is a probability on `D.powerset`. -/
lemma s15e_nuLaw_sum (H : SimpleGraph V) [DecidableRel H.Adj] (X : Finset V)
    (u : V → ℝ) (D : Finset V) (hact : ∀ v, 0 ≤ SCArms.extAct d X u v) :
    ∑ ω ∈ D.powerset, nuLaw H X d u D ω = 1 := by
  have h := s15e_nuExp_eq_hcE (d := d) H X u D (fun _ => 1)
  unfold nuExp at h
  simp only [mul_one] at h
  rw [h, SCClock.hcE_const hact]

variable (P : DirectedProblem V d)

/-- An ordinary root has exactly one owner slot (restated from `CompT4Lemmas.lean:166`). -/
lemma s15e_unique_owner {t : ℕ} (w : Word d t) {i : V} (hi : i ∈ SCInterp.ordRoots P w) :
    ∃ k : Fin t, (SCInterp.slotsTo P w k i).card = 1 ∧
      ∀ k' : Fin t, k' ≠ k → SCInterp.slotsTo P w k' i = ∅ := by
  have hsum : ∑ k : Fin t, (SCInterp.slotsTo P w k i).card = 1 :=
    (Finset.mem_filter.1 hi).2.1
  have hne : ∃ k : Fin t, (SCInterp.slotsTo P w k i).card ≠ 0 := by
    by_contra h
    have h0 : ∑ k : Fin t, (SCInterp.slotsTo P w k i).card = 0 :=
      Finset.sum_eq_zero fun k _ => by
        by_contra hk
        exact h ⟨k, hk⟩
    omega
  obtain ⟨k₀, hk₀⟩ := hne
  have hsplit : ∑ k : Fin t, (SCInterp.slotsTo P w k i).card =
      (SCInterp.slotsTo P w k₀ i).card +
        ∑ k ∈ Finset.univ.erase k₀, (SCInterp.slotsTo P w k i).card :=
    (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k₀)).symm
  have hk0_card : (SCInterp.slotsTo P w k₀ i).card = 1 := by omega
  have hrest_zero : ∑ k ∈ Finset.univ.erase k₀, (SCInterp.slotsTo P w k i).card = 0 := by omega
  refine ⟨k₀, hk0_card, fun k' hk' => ?_⟩
  have h0 : (SCInterp.slotsTo P w k' i).card = 0 :=
    (Finset.sum_eq_zero_iff.1 hrest_zero) k' (Finset.mem_erase.2 ⟨hk', Finset.mem_univ k'⟩)
  exact Finset.card_eq_zero.1 h0

/-- On an ordinary root addressed by the slot `(k, s)`: `D_i = D_k`, `E_i = E_{k,s}` (`SCInterpDefs.lean:167`). -/
lemma s15e_dir_of_slot {m t : ℕ} (Qd : Quadrature d m) (w : Word d t) (ρ : Fin t → Fin m)
    {i : V} (hi : i ∈ SCInterp.ordRoots P w) {k : Fin t} {s : Fin d}
    (hs : s ∈ sideSlots (letterAt w k)) (hsl : slotAt P w k s = some i) :
    SCInterp.dirD P Qd w ρ i = SCInterp.dirDs Qd ρ k ∧
      SCInterp.dirE P Qd w ρ i = SCInterp.dirEs Qd w ρ k s := by
  obtain ⟨k₀, hk₀, hother⟩ := s15e_unique_owner P w hi
  have hsk : s ∈ SCInterp.slotsTo P w k i := Finset.mem_filter.2 ⟨hs, hsl⟩
  have hkk : k = k₀ := by
    by_contra hne
    rw [hother k hne] at hsk
    exact Finset.notMem_empty s hsk
  have hk1 : (SCInterp.slotsTo P w k i).card = 1 := hkk ▸ hk₀
  have hoth : ∀ k' : Fin t, k' ≠ k → SCInterp.slotsTo P w k' i = ∅ :=
    fun k' h => hother k' (hkk ▸ h)
  obtain ⟨a, ha⟩ := Finset.card_eq_one.1 hk1
  have hsa : s = a := by rw [ha] at hsk; exact Finset.mem_singleton.1 hsk
  rw [← hsa] at ha
  constructor
  · unfold SCInterp.dirD
    rw [Finset.sum_eq_single k]
    · rw [hk1]; simp
    · intro k' _ hk'; rw [hoth k' hk']; simp
    · intro h; exact absurd (Finset.mem_univ k) h
  · unfold SCInterp.dirE
    rw [Finset.sum_eq_single k]
    · rw [ha, Finset.sum_singleton]
    · intro k' _ hk'; rw [hoth k' hk']; simp
    · intro h; exact absurd (Finset.mem_univ k) h

omit [Fintype V] in
lemma s15e_dirDs_abs (hd : 2 ≤ d) {m t : ℕ} (Qd : Quadrature d m) (ρ : Fin t → Fin m)
    (k : Fin t) : |SCInterp.dirDs Qd ρ k| ≤ 1 := by
  unfold SCInterp.dirDs
  have h1 := Qd.node_mem (ρ (Fin.rev k))
  have h2 := p0_pos d
  have h3 := p0_lt_one (d := d) (by omega)
  rw [abs_le]; constructor <;> linarith [h1.1, h1.2]

lemma s15e_dirEs_abs {m t : ℕ} (Qd : Quadrature d m) (w : Word d t) (ρ : Fin t → Fin m)
    (k : Fin t) (s : Fin d) : |SCInterp.dirEs Qd w ρ k s| ≤ 1 := by
  unfold SCInterp.dirEs AH.markOf
  have h1 := Qd.node_mem (ρ (Fin.rev k))
  split_ifs <;> (rw [abs_le]; constructor <;> linarith [h1.1, h1.2])

omit [Fintype V] [DecidableEq V] in
/-- Probe labels `p₀ + xD + yE` stay in `[0, 1 − a₁]`. -/
lemma s15e_lab_mem (hd : 2 ≤ d) {x y δ a₁ D E : ℝ} (hD : |D| ≤ 1) (hE : |E| ≤ 1)
    (hxy : |x| + |y| ≤ δ) (hδ : δ ≤ p0 d / 2) (ha₁ : a₁ ≤ 1 / 3) :
    0 ≤ p0 d + x * D + y * E ∧ p0 d + x * D + y * E ≤ 1 - a₁ := by
  have h1 : |x * D + y * E| ≤ δ := by
    calc |x * D + y * E| ≤ |x * D| + |y * E| := abs_add_le _ _
      _ = |x| * |D| + |y| * |E| := by rw [abs_mul, abs_mul]
      _ ≤ |x| * 1 + |y| * 1 := by gcongr
      _ ≤ δ := by linarith
  have hp0 : p0 d ≤ 1 / 3 := by
    unfold p0
    have : (3 : ℝ) ≤ (d : ℝ) + 1 := by
      have : (2 : ℝ) ≤ d := by exact_mod_cast hd
      linarith
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  have hp0' := p0_pos d
  obtain ⟨h2, h3⟩ := abs_le.1 h1
  constructor <;> linarith

/-- The real slot labels at sign size `0` (`SCInterpDefs.lean:93`). -/
lemma s15e_slotLab_zero {m t : ℕ} (Qd : Quadrature d m) (w : Word d t) (ρ : Fin t → Fin m)
    (x y : ℝ) (k : Fin t) (s : Fin d) (b : Bool) :
    SCInterp.slotLab Qd w ρ (x : ℂ) (y : ℂ) k s + (((0 : ℝ) * SCProb.sgn b : ℝ) : ℂ) =
      ((p0 d + x * SCInterp.dirDs Qd ρ k + y * SCInterp.dirEs Qd w ρ k s : ℝ) : ℂ) := by
  unfold SCInterp.slotLab
  push_cast
  ring

lemma s15e_cstar_ge_one (hd : 2 ≤ d) : 1 ≤ cstar d := by
  unfold cstar
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have h4 : (4 : ℝ) ≤ (d : ℝ) ^ 2 := by nlinarith
  have hi : ((d : ℝ) ^ 2)⁻¹ ≤ 1 / 4 := by
    rw [inv_le_comm₀ (by positivity) (by norm_num)]; norm_num; linarith
  have hi0 : 0 ≤ ((d : ℝ) ^ 2)⁻¹ := by positivity
  rw [one_le_inv₀ (by linarith)]
  linarith

/-- `R_t ≥ 0` (restated from `CompT4Lemmas.lean:336`). -/
lemma s15e_dampCharge_nonneg {Dp : V → ℝ} {n : ℕ} (hD : P.DampSandwich Dp n) (rb t : ℕ)
    (w : Word d t) : 0 ≤ P.dampCharge Dp rb t w := by
  unfold DirectedProblem.dampCharge
  exact sdl_cumSum_nonneg _ _
    (P.sdl_charge_nonneg Dp (fun v => (P.sdl_sandwich_bounds hD v).1) rb) t w

/-- `𝒴 ≥ 0` (restated from `CompT4Lemmas.lean:343`). -/
lemma s15e_biasCharge_nonneg {t : ℕ} (w : Word d t) : 0 ≤ AH.biasCharge P t w := by
  unfold AH.biasCharge
  refine sdl_cumSum_nonneg _ _ (fun s u => ?_) t w
  split
  · exact AH.vertexCost_nonneg P _
  · exact le_rfl

/-- `|X ∖ Y| ≤ b_*` (restated from `CompT4Lemmas.lean:295`). -/
lemma s15e_card_sdiff_le_bStar {t : ℕ} (w : Word d t) (par : V → Option V) (m : ℕ) :
    ((SCForest.exX P (SCGreen.barePath P w) \ retainRoots P w par m).card : ℝ) ≤
      bStar P w par m := by
  have hsub : SCForest.exX P (SCGreen.barePath P w) \ retainRoots P w par m ⊆
      (SCForest.exX P (SCGreen.barePath P w) \ SCInterp.ordRoots P w) ∪
        (SCInterp.ordRoots P w \ retainRoots P w par m) := by
    intro x hx
    rw [mem_sdiff] at hx
    by_cases hxO : x ∈ SCInterp.ordRoots P w
    · exact mem_union_right _ (mem_sdiff.2 ⟨hxO, hx.2⟩)
    · exact mem_union_left _ (mem_sdiff.2 ⟨hx.1, hxO⟩)
  have h1 := (card_le_card hsub).trans (card_union_le _ _)
  have h2 : (SCForest.exX P (SCGreen.barePath P w) \ SCInterp.ordRoots P w).card ≤
      SCInterp.nExc P w := Nat.le_add_left _ _
  have h3 : (SCForest.exX P (SCGreen.barePath P w) \ retainRoots P w par m).card ≤
      SCInterp.nExc P w + (SCInterp.ordRoots P w \ retainRoots P w par m).card := by
    omega
  have h4 : ((SCForest.exX P (SCGreen.barePath P w) \ retainRoots P w par m).card : ℝ) ≤
      (SCInterp.nExc P w : ℝ) + ((SCInterp.ordRoots P w \ retainRoots P w par m).card : ℝ) := by
    exact_mod_cast h3
  unfold bStar
  linarith

open Classical in
/-- The probe log `log(1 + Σ_j ‖H(p_j)‖)` is an augmented charge by `(I4)` (`chain.md:168`). -/
lemma s15e_aug_probe {m t n : ℕ} (Qd : Quadrature d m) (hd : 2 ≤ d) {h C : ℝ} (hh : 1 ≤ h)
    (G : Fin 4 → Word d t → (Fin t → Fin m) → ℝ) (hG : ∀ j w ρ, 0 ≤ G j w ρ)
    (hI : ∀ j, SCInterp.augLiveAt P Qd t (fun w ρ => G j w ρ ^ h) ≤ (2 * (n : ℝ) + 2) ^ C) :
    ∑ w : Word d t, mass d t * ∑ ρ, postW Qd w ρ *
        Real.exp (1 * (if P.live w then Real.log (1 + ∑ j, G j w ρ) else 0)) ≤
      (2 * (n : ℝ) + 2) ^ (max C 0 + 4) := by
  have hm : 0 ≤ mass d t := by unfold mass; positivity
  have hn2 : (2 : ℝ) ≤ 2 * (n : ℝ) + 2 := by have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith
  have hpt : ∀ w : Word d t, mass d t * ∑ ρ, postW Qd w ρ *
        Real.exp (1 * (if P.live w then Real.log (1 + ∑ j, G j w ρ) else 0)) ≤
      5 * mass d t + ∑ j, (if P.live w then
        mass d t * ∑ ρ, postW Qd w ρ * G j w ρ ^ h else 0) := by
    intro w
    by_cases hl : P.live w
    · simp only [if_pos hl, one_mul]
      have hS : ∀ ρ, 0 ≤ ∑ j, G j w ρ := fun ρ => sum_nonneg fun j _ => hG j w ρ
      have e1 : ∀ ρ, Real.exp (Real.log (1 + ∑ j, G j w ρ)) = 1 + ∑ j, G j w ρ := fun ρ =>
        Real.exp_log (by linarith [hS ρ])
      simp only [e1]
      have hb : ∀ ρ, 1 + ∑ j, G j w ρ ≤ 5 + ∑ j, G j w ρ ^ h := by
        intro ρ
        have h1 : ∑ j, G j w ρ ≤ ∑ j : Fin 4, (1 + G j w ρ ^ h) :=
          sum_le_sum fun j _ => s15e_le_one_add_rpow (hG j w ρ) hh
        rw [sum_add_distrib] at h1
        simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
        norm_num at h1
        linarith
      have e2 : ∀ ρ, postW Qd w ρ * (5 + ∑ j, G j w ρ ^ h) =
          5 * postW Qd w ρ + ∑ j, postW Qd w ρ * G j w ρ ^ h := fun ρ => by
        rw [← Finset.mul_sum]; ring
      calc mass d t * ∑ ρ, postW Qd w ρ * (1 + ∑ j, G j w ρ)
          ≤ mass d t * ∑ ρ, postW Qd w ρ * (5 + ∑ j, G j w ρ ^ h) :=
            mul_le_mul_of_nonneg_left (sum_le_sum fun ρ _ =>
              mul_le_mul_of_nonneg_left (hb ρ) (postW_nonneg Qd w ρ)) hm
        _ = 5 * mass d t + ∑ j, mass d t * ∑ ρ, postW Qd w ρ * G j w ρ ^ h := by
            simp only [e2]
            rw [sum_add_distrib, ← Finset.mul_sum, postW_sum Qd hd w, Finset.sum_comm, mul_add,
              Finset.mul_sum]
            ring
    · simp only [if_neg hl, mul_zero, Real.exp_zero, mul_one, sum_const_zero, add_zero]
      rw [postW_sum Qd hd w]
      linarith
  have hsumj : ∑ w : Word d t, ∑ j, (if P.live w then
        mass d t * ∑ ρ, postW Qd w ρ * G j w ρ ^ h else 0) =
      ∑ j, SCInterp.augLiveAt P Qd t (fun w ρ => G j w ρ ^ h) := by
    rw [Finset.sum_comm]
    refine sum_congr rfl fun j _ => ?_
    unfold SCInterp.augLiveAt
    refine sum_congr rfl fun w _ => ?_
    by_cases hl : P.live w <;> simp [hl]
  set X : ℝ := 2 * (n : ℝ) + 2 with hX
  have hX1 : (1 : ℝ) ≤ X := by linarith
  have hM1 : X ^ C ≤ X ^ (max C 0) := Real.rpow_le_rpow_of_exponent_le hX1 (le_max_left _ _)
  have hM0 : (1 : ℝ) ≤ X ^ (max C 0) := Real.one_le_rpow hX1 (le_max_right _ _)
  have hX4 : (16 : ℝ) ≤ X ^ (4 : ℝ) := by
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hn2 4
    norm_num at this ⊢
    linarith
  have hsplit : X ^ (max C 0 + 4) = X ^ (max C 0) * X ^ (4 : ℝ) :=
    Real.rpow_add (by linarith) _ _
  have hIs : ∑ j, SCInterp.augLiveAt P Qd t (fun w ρ => G j w ρ ^ h) ≤ 4 * X ^ C := by
    have := sum_le_sum fun j (_ : j ∈ (univ : Finset (Fin 4))) => hI j
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at this
    norm_num at this
    exact this
  calc ∑ w : Word d t, mass d t * ∑ ρ, postW Qd w ρ *
        Real.exp (1 * (if P.live w then Real.log (1 + ∑ j, G j w ρ) else 0))
      ≤ ∑ w : Word d t, (5 * mass d t + ∑ j, (if P.live w then
          mass d t * ∑ ρ, postW Qd w ρ * G j w ρ ^ h else 0)) := sum_le_sum fun w _ => hpt w
    _ = 5 + ∑ j, SCInterp.augLiveAt P Qd t (fun w ρ => G j w ρ ^ h) := by
        rw [sum_add_distrib, ← Finset.mul_sum, CritTree.sum_mass hd t, hsumj, mul_one]
    _ ≤ 5 + 4 * X ^ (max C 0) := by linarith
    _ ≤ X ^ (max C 0) * X ^ (4 : ℝ) := by nlinarith
    _ = X ^ (max C 0 + 4) := hsplit.symm

omit [Fintype V] [DecidableEq V] in
/-- Probe-ratio bound from `H ≥ e^{−Cb_*}KF`, the normalization comparison and `U ≥ 2^{−bR}` (`chain.md:108`). -/
lemma s15e_ratio {N Q U K lu lv Hn cst Cba CH bS R bexp : ℝ} (hN0 : 0 < N)
    (haux : Real.exp (-(Cba * bS)) / N ≤ Q) (hQ : Q * (cst * U) = K * lu)
    (hH : Real.exp (-(CH * bS)) * (K * lv) ≤ Hn) (hU : ((1 : ℝ) / 2) ^ (bexp * R) ≤ U)
    (hcst : 1 ≤ cst) (hK : 0 < K) (hHn : 0 ≤ Hn) :
    lv / lu ≤ Real.exp ((Cba + CH) * bS + bexp * Real.log 2 * R) * Hn * N := by
  have hU0 : 0 < U := lt_of_lt_of_le (Real.rpow_pos_of_pos (by norm_num) _) hU
  have hQpos : 0 < Q := lt_of_lt_of_le (div_pos (Real.exp_pos _) hN0) haux
  have hKlu : 0 < K * lu := by rw [← hQ]; exact mul_pos hQpos (mul_pos (by linarith) hU0)
  have hlu : 0 < lu := pos_of_mul_pos_right hKlu hK.le
  have hlvK : K * lv ≤ Real.exp (CH * bS) * Hn := by
    have := mul_le_mul_of_nonneg_left hH (Real.exp_pos (CH * bS)).le
    rwa [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at this
  have hdiv : lv / lu = (K * lv) / (Q * (cst * U)) := by
    rw [hQ]; field_simp
  have hUinv : U⁻¹ ≤ Real.exp (bexp * Real.log 2 * R) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 1 / 2), one_div, Real.log_inv] at hU
    rw [inv_le_comm₀ hU0 (Real.exp_pos _), ← Real.exp_neg]
    refine le_of_eq_of_le ?_ hU
    ring_nf
  have hQinv : Q⁻¹ ≤ Real.exp (Cba * bS) * N := by
    rw [inv_le_comm₀ hQpos (mul_pos (Real.exp_pos _) hN0)]
    calc (Real.exp (Cba * bS) * N)⁻¹ = Real.exp (-(Cba * bS)) / N := by
          rw [mul_inv, Real.exp_neg]; ring
      _ ≤ Q := haux
  have hE0 : 0 ≤ Real.exp (CH * bS) * Hn := mul_nonneg (Real.exp_pos _).le hHn
  calc lv / lu = (K * lv) / (Q * (cst * U)) := hdiv
    _ ≤ (Real.exp (CH * bS) * Hn) / (Q * (1 * U)) := by
        apply div_le_div₀ hE0 hlvK (by rw [one_mul]; exact mul_pos hQpos hU0)
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcst hU0.le) hQpos.le
    _ = Real.exp (CH * bS) * Hn * (Q⁻¹ * U⁻¹) := by rw [one_mul]; field_simp
    _ ≤ Real.exp (CH * bS) * Hn * ((Real.exp (Cba * bS) * N) *
          Real.exp (bexp * Real.log 2 * R)) := by
        refine mul_le_mul_of_nonneg_left ?_ hE0
        exact mul_le_mul hQinv hUinv (inv_nonneg.2 hU0.le)
          (mul_nonneg (Real.exp_pos _).le hN0.le)
    _ = Real.exp ((Cba + CH) * bS + bexp * Real.log 2 * R) * Hn * N := by
        rw [show (Cba + CH) * bS + bexp * Real.log 2 * R =
          CH * bS + Cba * bS + bexp * Real.log 2 * R by ring, Real.exp_add, Real.exp_add]
        ring

omit [Fintype V] [DecidableEq V] in
/-- Arithmetic closing of the `(S15)` linear bound. -/
lemma s15e_lin_arith {δ C8 Cc A T W LD LE QD QE : ℝ} (hδ : 0 < δ) (hC8 : 0 ≤ C8)
    (hCc : 0 ≤ Cc) (hA : 0 ≤ A) (hT : 0 ≤ T) (hW : 0 ≤ W) (hQD : QD ≤ C8 * W)
    (hQE : QE ≤ C8 * W)
    (hLD : δ * LD ≤ 2 * T + δ ^ 2 / 2 * QD + 2 * (Cc * A * δ ^ 2))
    (hLE : δ * LE ≤ 2 * T + δ ^ 2 / 2 * QE + 2 * (Cc * A * δ ^ 2)) :
    LD + LE ≤ (4 / δ + δ * C8 + 4 * Cc * δ + 3 * C8) * (A + T + W) := by
  have hδ2 : 0 ≤ δ ^ 2 / 2 := by positivity
  have h1 : δ ^ 2 / 2 * QD ≤ δ ^ 2 / 2 * (C8 * W) := mul_le_mul_of_nonneg_left hQD hδ2
  have h2 : δ ^ 2 / 2 * QE ≤ δ ^ 2 / 2 * (C8 * W) := mul_le_mul_of_nonneg_left hQE hδ2
  have hsum : δ * (LD + LE) ≤ 4 * T + δ ^ 2 * C8 * W + 4 * Cc * δ ^ 2 * A := by nlinarith
  have hexp : δ * ((4 / δ + δ * C8 + 4 * Cc * δ + 3 * C8) * (A + T + W)) =
      4 * T + δ ^ 2 * C8 * W + 4 * Cc * δ ^ 2 * A +
        (4 * A + 4 * W + δ ^ 2 * C8 * (A + T) + 4 * Cc * δ ^ 2 * (T + W) +
          3 * C8 * δ * (A + T + W)) := by
    field_simp; ring
  have hextra : 0 ≤ 4 * A + 4 * W + δ ^ 2 * C8 * (A + T) + 4 * Cc * δ ^ 2 * (T + W) +
      3 * C8 * δ * (A + T + W) := by positivity
  have : δ * (LD + LE) ≤ δ * ((4 / δ + δ * C8 + 4 * Cc * δ + 3 * C8) * (A + T + W)) := by
    rw [hexp]; linarith
  exact le_of_mul_le_mul_left this hδ

end probe

/-- `X, Y ≥ 1`, `log X + log Y ≤ K` give `X ≤ e^K` (restated from `CompT4Lemmas.lean:76`). -/
lemma s15e_le_exp_of_log_add {X Y K : ℝ} (hX : 1 ≤ X) (hY : 1 ≤ Y)
    (h : Real.log X + Real.log Y ≤ K) : X ≤ Real.exp K := by
  have hlY := Real.log_nonneg hY
  rw [← Real.log_le_iff_le_exp (by linarith)]; linarith

/-! ## §6. Node 21 -/

section main

variable {d : ℕ} (hd : 2 ≤ d)
include hd

set_option maxHeartbeats 1600000 in
/-- Node 21 (`proof/chain.md:167–168`): `(S15)` enlargement of `A` to `Aext` preserving `(R5)`, `CoreAt`, and `(S6)`. -/
theorem s15_enlarge_proof {mQ : ℕ} (Qd : Quadrature d mQ) (H_ret : RetainBasicStmt d)
    (H_own : OwnerPropsStmt d) (H_r5 : R5CloseStmt d) (H_aux : AuxGraphIdStmt d)
    (H_I8 : SCInterp.I8Stmt d Qd) (H_I4 : SCInterp.I4Stmt d Qd)
    (H_fwc : SCSparse.FwCondStmt d) : S15EnlargeStmt d Qd := by
  classical
  intro a ha
  obtain ⟨L₀, hL₀⟩ := H_r5 a ha
  obtain ⟨Cba, hCba, hauxa⟩ := H_aux a ha
  have ha₁ : 0 < min a (1 / 3) := lt_min ha (by norm_num)
  obtain ⟨CH, hCH, haux⟩ := hauxa (min a (1 / 3)) ha₁ (min_le_left _ _)
  obtain ⟨c8, C18, C8, hc8, hC8, hI8⟩ := H_I8
  obtain ⟨h4, c₀, τ4, hh2, -, hc₀, hτ4, rb4, hrb4⟩ := H_I4
  obtain ⟨bexp4, hbexp4⟩ := hrb4 rb4 le_rfl
  obtain ⟨C4I, hI4⟩ := hbexp4 bexp4 le_rfl
  obtain ⟨Ccyc, hcyc⟩ := bareCycle_unif_proof hd
  refine ⟨L₀, fun L hL => ?_⟩
  obtain ⟨τ, Ccore, C4, κ, cZ5, CZ5, CΦ, cA5, CA5, Cb, CR0, τ₀, Cmom, rb₀, m₀, hτ, hCcore,
    hC4, hκ, hcZ5, hcA5, hCA5, hCb, hCR0, hτ₀, hCmom, hR5⟩ := hL₀ L hL
  have hp0 := p0_pos d
  have hp01 : p0 d < 1 := p0_lt_one (by omega)
  set δ : ℝ := min c₀ (p0 d / 2) with hδdef
  have hδ : 0 < δ := lt_min hc₀ (by positivity)
  have hδc : δ ≤ c₀ := min_le_left _ _
  have hδp : δ ≤ p0 d / 2 := min_le_right _ _
  set θ : ℝ := 1 / (2 * (|Ccyc| + 1 + ((rb4 + 1 : ℕ) : ℝ) * (d : ℝ) ^ (rb4 + 1))) with hθdef
  have hθ : 0 < θ := by
    have : 0 ≤ ((rb4 + 1 : ℕ) : ℝ) * (d : ℝ) ^ (rb4 + 1) := by positivity
    have := abs_nonneg Ccyc
    rw [hθdef]; apply div_pos one_pos; linarith
  set Cp : ℝ := max C4I 0 + 4 with hCpdef
  set cZ : ℝ := min c8 (min cZ5 (min θ 1 / 2) / 2) / 2 with hcZdef
  set CZ : ℝ := max C18 (max CZ5 (max 1 Cp)) with hCZdef
  set q : ℝ := (1 + τ₀) / (1 + τ₀ - 1) with hqdef
  have hq1 : 1 ≤ q := by
    rw [hqdef, show 1 + τ₀ - 1 = τ₀ by ring, le_div_iff₀ hτ₀]; linarith
  have hq0 : 0 < q := by linarith
  have hpq : (1 + τ₀).HolderConjugate q :=
    (Real.holderConjugate_iff_eq_conjExponent (by linarith)).2 rfl
  set cN : ℝ := min (cA5 / 2) (1 / 2) with hcNdef
  have hcN : 0 < cN := lt_min (by positivity) (by norm_num)
  have hcN1 : cN ≤ cA5 / 2 := min_le_left _ _
  have hcN2 : cN ≤ 1 / 2 := min_le_right _ _
  set cA : ℝ := cN / q with hcAdef
  have hcA : 0 < cA := div_pos hcN hq0
  have hcAN : cA ≤ cN := div_le_self hcN.le hq1
  have hqcA : cA * q = cN := by rw [hcAdef]; field_simp
  have hl2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  set Kp : ℝ := Cba + CH + (bexp4 : ℝ) * Real.log 2 + 1 + CA5 with hKpdef
  have hKp : 0 ≤ Kp := by rw [hKpdef]; positivity
  set K' : ℝ := max CA5 Kp with hK'def
  have hK'1 : CA5 ≤ K' := le_max_left _ _
  have hK'2 : Kp ≤ K' := le_max_right _ _
  have hK'0 : 0 ≤ K' := le_trans hKp hK'2
  set Kn : ℝ := 3 + K' with hKndef
  have hKn : 0 ≤ Kn := by rw [hKndef]; linarith
  set CA : ℝ := CA5 + Kn + 1 + max Cmom Kn with hCAdef
  have hmx1 : Cmom ≤ max Cmom Kn := le_max_left _ _
  have hmx2 : Kn ≤ max Cmom Kn := le_max_right _ _
  set CS15 : ℝ := 4 / δ + δ * C8 + 4 * Ccore * δ + 3 * C8 with hCSdef
  have hCS0 : 0 ≤ CS15 := by rw [hCSdef]; positivity
  have hCS3 : 3 * C8 ≤ CS15 := by
    rw [hCSdef]
    have : 0 ≤ 4 / δ + δ * C8 + 4 * Ccore * δ := by positivity
    linarith
  have hcZ : 0 < cZ := by
    rw [hcZdef]
    exact div_pos (lt_min hc8 (div_pos (lt_min hcZ5 (div_pos (lt_min hθ one_pos) two_pos))
      two_pos)) two_pos
  refine ⟨τ, Ccore, C4, κ, cZ, CZ, CΦ, cA, CA, CS15, Cb, CR0, rb₀, m₀, hτ, hCcore, hC4, hκ,
    hcZ, hcA, by rw [hCAdef]; linarith, hCS0, hCb, hCR0, ?_⟩
  intro V _ _ P Dp n hn hVn hDp t
  obtain ⟨Φ, Zc5, hΦ1, hΦ16, hZc5, hR5'⟩ := hR5 V P Dp n hn hVn hDp t
  obtain ⟨Z8, hZ8, hI8'⟩ := hI8 V P n hn t
  have hDp01 : ∀ v, 0 ≤ Dp v ∧ Dp v ≤ 1 := P.sdl_sandwich_bounds hDp
  -- the four real probes `(±δ, 0)`, `(0, ±δ)` (`chain.md:168`, "the four probes of (I9)")
  let px : Fin 4 → ℝ := ![δ, -δ, 0, 0]
  let py : Fin 4 → ℝ := ![0, 0, δ, -δ]
  have hpxy : ∀ j, |px j| + |py j| ≤ δ := by
    intro j; fin_cases j <;> simp [px, py, abs_of_pos hδ]
  have hpx : ∀ j, -c₀ ≤ px j ∧ px j ≤ 1 + c₀ := by
    intro j; fin_cases j <;> refine ⟨?_, ?_⟩ <;> simp [px] <;> linarith
  have hpy : ∀ j, |py j| ≤ c₀ := by
    intro j; fin_cases j <;> simp [py, abs_of_pos hδ] <;> linarith
  let lab : Word d t → (Fin t → Fin mQ) → Fin 4 → Fin t → Fin d → ℝ := fun w ρ j k s =>
    p0 d + px j * SCInterp.dirDs Qd ρ k + py j * SCInterp.dirEs Qd w ρ k s
  let G : Fin 4 → Word d t → (Fin t → Fin mQ) → ℝ := fun j w ρ =>
    ‖SCInterp.Hlab P Dp rb4 bexp4 w (fun k s => ((lab w ρ j k s : ℝ) : ℂ))‖
  let pz : Word d t → (Fin t → Fin mQ) → ℝ := fun w ρ =>
    if P.live w then Real.log (1 + ∑ j, G j w ρ) else 0
  let Zc : Word d t → (Fin t → Fin mQ) → ℝ := fun w ρ =>
    Z8 w ρ + (Zc5 w + (P.dampCharge Dp rb4 t w + pz w ρ))
  have hG0 : ∀ j w ρ, 0 ≤ G j w ρ := fun _ _ _ => norm_nonneg _
  have hSG : ∀ w ρ, 0 ≤ ∑ j, G j w ρ := fun w ρ => sum_nonneg fun j _ => hG0 j w ρ
  have hpz0 : ∀ w ρ, 0 ≤ pz w ρ := by
    intro w ρ
    simp only [pz]
    split_ifs
    · exact Real.log_nonneg (by linarith [hSG w ρ])
    · exact le_rfl
  have hR0 : ∀ w, 0 ≤ P.dampCharge Dp rb4 t w := fun w => s15e_dampCharge_nonneg P hDp rb4 t w
  have hI4' : ∀ j, SCInterp.augLiveAt P Qd t (fun w ρ => G j w ρ ^ h4) ≤
      (2 * (n : ℝ) + 2) ^ C4I := by
    intro j
    have h := hI4 V P Dp n hn hDp t (px j) (py j) 0 (hpx j).1 (hpx j).2 (hpy j) le_rfl hτ4.le
    simp only [s15e_slotLab_zero, s15e_avgSgnT_const] at h
    exact h
  have hcharge : SCInterp.AugCharge Qd t n cZ CZ Zc := by
    refine ⟨fun w ρ => by
      simp only [Zc]; linarith [hZ8.1 w ρ, hZc5.1 w, hR0 w, hpz0 w ρ], ?_⟩
    have m8 := hZ8.2
    have m5 := s15e_aug_of_word Qd hd hZc5
    have mR := s15e_aug_damp (t := t) Qd hd P hn hDp rb4 (hcyc V P)
    have mp := s15e_aug_probe P Qd hd (n := n) (by linarith : (1 : ℝ) ≤ h4) G hG0 hI4'
    have mRp := s15e_aug_add Qd (Z₁ := fun w _ => P.dampCharge Dp rb4 t w) (Z₂ := pz)
      (fun w _ => hR0 w) hpz0 mR mp
    have m5Rp := s15e_aug_add Qd (Z₁ := fun w _ => Zc5 w)
      (Z₂ := fun w ρ => P.dampCharge Dp rb4 t w + pz w ρ)
      (fun w _ => le_trans zero_le_one (hZc5.1 w)) (fun w ρ => add_nonneg (hR0 w) (hpz0 w ρ))
      m5 mRp
    have mall := s15e_aug_add Qd (Z₁ := Z8)
      (Z₂ := fun w ρ => Zc5 w + (P.dampCharge Dp rb4 t w + pz w ρ))
      (fun w ρ => le_trans zero_le_one (hZ8.1 w ρ))
      (fun w ρ => add_nonneg (le_trans zero_le_one (hZc5.1 w)) (add_nonneg (hR0 w) (hpz0 w ρ)))
      m8 m5Rp
    exact mall
  refine ⟨Φ, Zc, hΦ1, hΦ16, hcharge, ?_⟩
  intro w hw par hpar m hm l H X D Y bS Z0 u hu
  have hbl : P.bareLiveP t w := by
    obtain ⟨st, hst⟩ := Option.isSome_iff_exists.1 (show (P.run w).isSome = true from hw)
    obtain ⟨bs, hbs, -⟩ := P.live_bare w st hst
    show (P.bareRun w).isSome = true
    rw [hbs]; rfl
  obtain ⟨hYord, hYX, -, hFar, hadm⟩ := H_ret V P w par m L a u
  obtain ⟨-, hact⟩ := hadm ha hu
  obtain ⟨-, -, -, -, -, -, -, -, hdir, -⟩ := H_own V P w hbl
  obtain ⟨B, hB1, hBcore, hBk, hBlag, hN0, hJ0, hlogN, hmom, hdens, hrecip, hZe⟩ :=
    hR5' w hw par hpar m hm u hu
  obtain ⟨-, -, -, hZeLow, -, hHlab⟩ := haux V P w hbl par L m hpar u hu
  have huY : ∀ i ∈ Y, 0 ≤ u i ∧ u i < 1 := fun i hi => by rw [hu.1 i hi]; exact ⟨hp0.le, hp01⟩
  have hcube : u ∈ SCScores.cube X := by
    intro i hi
    by_cases hiY : i ∈ Y
    · rw [hu.1 i hiY]; exact ⟨hp0.le, hp01.le⟩
    · have := hu.2 i (mem_sdiff.2 ⟨hi, hiY⟩); exact ⟨this.1, by linarith⟩
  have ha₁3 : min a (1 / 3) ≤ 1 / 3 := min_le_right _ _
  let vl : (Fin t → Fin mQ) → Fin 4 → V → ℝ := fun ρ j i =>
    if i ∈ Y then p0 d + px j * SCInterp.dirD P Qd w ρ i + py j * SCInterp.dirE P Qd w ρ i
    else u i
  have hvl_mem : ∀ ρ j, ∀ i ∈ Y, 0 ≤ vl ρ j i ∧ vl ρ j i ≤ 1 - min a (1 / 3) := by
    intro ρ j i hi
    simp only [vl, if_pos hi]
    exact s15e_lab_mem hd (hdir Qd ρ i (hYord hi)).1 (hdir Qd ρ i (hYord hi)).2 (hpxy j) hδp
      ha₁3
  have hvl01 : ∀ ρ j, ∀ i ∈ Y, 0 ≤ vl ρ j i ∧ vl ρ j i ≤ 1 := fun ρ j i hi =>
    ⟨(hvl_mem ρ j i hi).1, by linarith [(hvl_mem ρ j i hi).2]⟩
  have hvl_off : ∀ ρ j, ∀ i ∈ X \ Y, vl ρ j i = u i := fun ρ j i hi => by
    simp only [vl, if_neg (mem_sdiff.1 hi).2]
  have hlab_mem : ∀ ρ j k s, 0 ≤ lab w ρ j k s ∧ lab w ρ j k s ≤ 1 - min a (1 / 3) :=
    fun ρ j k s => s15e_lab_mem hd (s15e_dirDs_abs hd Qd ρ k) (s15e_dirEs_abs Qd w ρ k s)
      (hpxy j) hδp ha₁3
  have hslot : ∀ ρ j, ∀ (k : Fin t), ∀ s ∈ sideSlots (letterAt w k), ∀ i ∈ Y,
      slotAt P w k s = some i → lab w ρ j k s = vl ρ j i := by
    intro ρ j k s hs i hi hsl
    obtain ⟨hD, hE⟩ := s15e_dir_of_slot P Qd w ρ (hYord hi) hs hsl
    simp only [lab, vl, if_pos hi, hD, hE]
  -- normalization pieces
  have hU := (P.dampU_bounds Dp hDp01 rb4 bexp4 w hw).1
  have hU0 : 0 < P.dampU Dp rb4 bexp4 t w :=
    lt_of_lt_of_le (Real.rpow_pos_of_pos (by norm_num) _) hU
  have hlam := lamc_pos hd
  have hZS : 0 < CritFPTAS.Z P.G (lamc d) P.S := Z_pos hlam.le _
  have hZE : 0 < CritFPTAS.Z P.G (lamc d) (SCClkRows.extV P l) := Z_pos hlam.le _
  have hqd := qd_pos hd
  have hcst := s15e_cstar_ge_one hd
  have hK : 0 < SCInterp.Kext P Dp rb4 bexp4 w :=
    mul_pos (mul_pos hU0 (pow_pos (inv_pos.2 hqd) t)) (div_pos hZE hZS)
  have hQid : (qd d)⁻¹ ^ t * Ze P l u / (cstar d * CritFPTAS.Z P.G (lamc d) P.S) *
      (cstar d * P.dampU Dp rb4 bexp4 t w) =
        SCInterp.Kext P Dp rb4 bexp4 w * SCScores.labF P l u := by
    unfold Ze SCInterp.Kext
    rw [s15e_Zw_GS P l]
    have hc0 : cstar d ≠ 0 := by linarith
    field_simp [hZS.ne', hc0]
    ring
  -- charges along the path
  have hbS2 : 2 ≤ bS := by
    show 2 ≤ bStar P w par m
    unfold bStar
    have h1 : (0 : ℝ) ≤ (SCInterp.nExc P w : ℝ) := Nat.cast_nonneg _
    have h2 : (0 : ℝ) ≤ ((SCInterp.ordRoots P w \ retainRoots P w par m).card : ℝ) :=
      Nat.cast_nonneg _
    linarith
  have hbias := s15e_biasCharge_nonneg P w
  have hXY : ((X \ Y).card : ℝ) ≤ bS := s15e_card_sdiff_le_bStar P w par m
  have hZ0e : ∀ ρ, Z0 ρ = Z8 w ρ + (Zc5 w + (P.dampCharge Dp rb4 t w + pz w ρ)) + bS +
      AH.biasCharge P t w := fun ρ => rfl
  have hZ05 : ∀ ρ, Zc5 w + bS + AH.biasCharge P t w ≤ Z0 ρ := fun ρ => by
    rw [hZ0e]; linarith [hZ8.1 w ρ, hR0 w, hpz0 w ρ]
  have hZ01 : ∀ ρ, 1 ≤ Z0 ρ := fun ρ => by rw [hZ0e]; linarith [hZ8.1 w ρ, hZc5.1 w, hR0 w, hpz0 w ρ]
  have hZ0bS : ∀ ρ, bS ≤ Z0 ρ := fun ρ => by
    rw [hZ0e]; linarith [hZ8.1 w ρ, hZc5.1 w, hR0 w, hpz0 w ρ]
  have hZ0R : ∀ ρ, P.dampCharge Dp rb4 t w ≤ Z0 ρ := fun ρ => by
    rw [hZ0e]; linarith [hZ8.1 w ρ, hZc5.1 w, hR0 w, hpz0 w ρ]
  have hZ0pz : ∀ ρ, pz w ρ ≤ Z0 ρ := fun ρ => by
    rw [hZ0e]; linarith [hZ8.1 w ρ, hZc5.1 w, hR0 w, hpz0 w ρ]
  have hZ0W : ∀ ρ, Z8 w ρ + ((X \ Y).card : ℝ) ≤ Z0 ρ := fun ρ => by
    rw [hZ0e]; linarith [hZ8.1 w ρ, hZc5.1 w, hR0 w, hpz0 w ρ]
  have hNle : auxN H X d u Y D (ownerIdxNat P w) t ≤
      Real.exp (CA5 * (Zc5 w + bS + AH.biasCharge P t w)) := by
    have h1 := (abs_le.1 hlogN).2
    rw [← Real.exp_log hN0]; exact Real.exp_le_exp.2 h1
  -- the unconditional probe ratios (`chain.md:168`)
  have hUj : ∀ ρ j, nuExp H X d u D
      (fun ω => ‖SCSparse.Fw H X d u Y D ω (SCSparse.cl (vl ρ j))‖) ≤ Real.exp (Kp * Z0 ρ) := by
    intro ρ j
    have hbr := s15e_labFC_div_labF_eq_nu hd H_fwc P l hYX hFar hcube huY
      (y := SCSparse.cl (vl ρ j)) (fun i hi => by simp only [SCSparse.cl, hvl_off ρ j i hi])
    have hL : SCInterp.labFC P l (SCSparse.cl (vl ρ j)) =
        ((SCScores.labF P l (vl ρ j) : ℝ) : ℂ) := SCInterp.labFC_ofReal P l (vl ρ j)
    rw [hL, ← Complex.ofReal_div] at hbr
    have hre := congrArg Complex.re hbr
    rw [Complex.ofReal_re, Complex.re_sum] at hre
    have heq : nuExp H X d u D
        (fun ω => ‖SCSparse.Fw H X d u Y D ω (SCSparse.cl (vl ρ j))‖) =
          SCScores.labF P l (vl ρ j) / SCScores.labF P l u := by
      rw [hre]
      unfold nuExp
      refine sum_congr rfl fun ω _ => ?_
      conv_rhs => rw [s15e_fw_real H X hd u Y D ω hact huY (vl ρ j) (hvl01 ρ j)]
      rw [← Complex.ofReal_mul, Complex.ofReal_re]
    rw [heq]
    have hHl := (hHlab Dp rb4 bexp4 hDp01 (lab w ρ j) (vl ρ j) (hlab_mem ρ j) (hvl_mem ρ j)
      (hvl_off ρ j) (hslot ρ j)).1
    have hrat := s15e_ratio hN0 hZeLow hQid hHl hU hcst hK (hG0 j w ρ)
    have hGle : G j w ρ ≤ Real.exp (pz w ρ) := by
      simp only [pz, if_pos hw]
      rw [Real.exp_log (by linarith [hSG w ρ])]
      have := single_le_sum (fun j (_ : j ∈ (univ : Finset (Fin 4))) => hG0 j w ρ) (mem_univ j)
      linarith
    have hfin : (Cba + CH) * bS + (bexp4 : ℝ) * Real.log 2 * P.dampCharge Dp rb4 t w + pz w ρ +
        CA5 * (Zc5 w + bS + AH.biasCharge P t w) ≤ Kp * Z0 ρ := by
      have e1 := mul_le_mul_of_nonneg_left (hZ0bS ρ) (add_nonneg hCba hCH)
      have e2 := mul_le_mul_of_nonneg_left (hZ0R ρ) (mul_nonneg (Nat.cast_nonneg bexp4) hl2)
      have e3 := mul_le_mul_of_nonneg_left (hZ05 ρ) hCA5
      have e4 := hZ0pz ρ
      rw [hKpdef]; linarith
    calc SCScores.labF P l (vl ρ j) / SCScores.labF P l u
        ≤ Real.exp ((Cba + CH) * bS + (bexp4 : ℝ) * Real.log 2 * P.dampCharge Dp rb4 t w) *
            G j w ρ * auxN H X d u Y D (ownerIdxNat P w) t := hrat
      _ ≤ Real.exp ((Cba + CH) * bS + (bexp4 : ℝ) * Real.log 2 * P.dampCharge Dp rb4 t w) *
            Real.exp (pz w ρ) * Real.exp (CA5 * (Zc5 w + bS + AH.biasCharge P t w)) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left hGle (Real.exp_pos _).le) hNle hN0.le ?_
          exact mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
      _ = Real.exp ((Cba + CH) * bS + (bexp4 : ℝ) * Real.log 2 * P.dampCharge Dp rb4 t w +
            pz w ρ + CA5 * (Zc5 w + bS + AH.biasCharge P t w)) := by
          simp only [Real.exp_add]
      _ ≤ Real.exp (Kp * Z0 ρ) := Real.exp_le_exp.2 hfin
  -- the enlarged `A`
  let A : Finset V → ℝ := fun ω =>
    B ω + ∑ i ∈ Y, ‖SCSparse.gradLog (SCSparse.Fw H X d u Y D ω) i (SCSparse.cl u)‖ ^ 2
  let T : (Fin t → Fin mQ) → Finset V → ℝ := fun ρ ω =>
    Real.log (1 + ∑ j, ‖SCSparse.Fw H X d u Y D ω (SCSparse.cl (vl ρ j))‖)
  let W : (Fin t → Fin mQ) → ℝ := fun ρ => Z8 w ρ + ((X \ Y).card : ℝ)
  let Aext : (Fin t → Fin mQ) → Finset V → ℝ := fun ρ ω => A ω + T ρ ω + W ρ
  have hA0 : ∀ ω, 0 ≤ A ω := fun ω =>
    add_nonneg (le_trans zero_le_one (hB1 ω)) (sum_nonneg fun i _ => sq_nonneg _)
  have hSF : ∀ ρ ω, 0 ≤ ∑ j, ‖SCSparse.Fw H X d u Y D ω (SCSparse.cl (vl ρ j))‖ :=
    fun ρ ω => sum_nonneg fun j _ => norm_nonneg _
  have hT0 : ∀ ρ ω, 0 ≤ T ρ ω := fun ρ ω => Real.log_nonneg (by linarith [hSF ρ ω])
  have hW0 : ∀ ρ, 0 ≤ W ρ := fun ρ =>
    add_nonneg (le_trans zero_le_one (hZ8.1 w ρ)) (Nat.cast_nonneg _)
  have hAext0 : ∀ ρ ω, 0 ≤ Aext ρ ω := fun ρ ω => by
    simp only [Aext]; linarith [hA0 ω, hT0 ρ ω, hW0 ρ]
  have hν0 : ∀ ω, 0 ≤ nuLaw H X d u D ω := fun ω => s15e_nuLaw_nonneg H X u D ω hact
  have hν1 : ∑ ω ∈ D.powerset, nuLaw H X d u D ω = 1 := s15e_nuLaw_sum H X u D hact
  have hnu_ge : ∀ g : Finset V → ℝ, (∀ ω, 1 ≤ g ω) → 1 ≤ nuExp H X d u D g := by
    intro g hg
    unfold nuExp
    calc (1 : ℝ) = ∑ ω ∈ D.powerset, nuLaw H X d u D ω * 1 := by simp [hν1]
      _ ≤ ∑ ω ∈ D.powerset, nuLaw H X d u D ω * g ω :=
        sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (hg ω) (hν0 ω)
  have hact_ge : ∀ g : Finset V → ℝ, (∀ ω, 1 ≤ g ω) →
      1 ≤ nuActExp H X d u Y D (ownerIdxNat P w) t g := by
    intro g hg
    unfold nuActExp
    rw [le_div_iff₀ hN0, one_mul]
    unfold auxN nuExp
    exact sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left
      (le_mul_of_one_le_right (hJ0 ω).le (hg ω)) (hν0 ω)
  have hmomA : nuExp H X d u D (fun ω => Real.exp (cA5 * A ω)) ≤
      Real.exp (CA5 * (Zc5 w + bS + AH.biasCharge P t w)) :=
    s15e_le_exp_of_log_add (hnu_ge _ fun ω => Real.one_le_exp (mul_nonneg hcA5.le (hA0 ω)))
      (hact_ge _ fun ω => Real.one_le_exp (mul_nonneg hcA5.le (hA0 ω))) hmom
  -- the neutral moment of `Aext`
  have hneu : ∀ ρ c, 0 < c → c ≤ cN →
      nuExp H X d u D (fun ω => Real.exp (c * Aext ρ ω)) ≤ Real.exp (Kn * Z0 ρ) := by
    intro ρ c hc hcc
    have hpt : ∀ ω ∈ D.powerset, Real.exp (c * Aext ρ ω) ≤ (Real.exp (c * W ρ) / 2) *
        (Real.exp (cA5 * A ω) +
          (1 + ∑ j, ‖SCSparse.Fw H X d u Y D ω (SCSparse.cl (vl ρ j))‖)) := by
      intro ω _
      have e1 : c * Aext ρ ω = (c * A ω + c * T ρ ω) + c * W ρ := by simp only [Aext]; ring
      rw [e1, Real.exp_add]
      have h1 := s15e_exp_add_le (c * A ω) (c * T ρ ω)
      have h2 : Real.exp (2 * (c * A ω)) ≤ Real.exp (cA5 * A ω) :=
        Real.exp_le_exp.2 (by
          have := mul_le_mul_of_nonneg_right (show 2 * c ≤ cA5 by linarith) (hA0 ω)
          linarith)
      have h3 : Real.exp (2 * (c * T ρ ω)) ≤
          1 + ∑ j, ‖SCSparse.Fw H X d u Y D ω (SCSparse.cl (vl ρ j))‖ := by
        calc Real.exp (2 * (c * T ρ ω)) ≤ Real.exp (T ρ ω) :=
              Real.exp_le_exp.2 (by
                have := mul_le_mul_of_nonneg_right (show 2 * c ≤ 1 by linarith) (hT0 ρ ω)
                linarith)
          _ = 1 + ∑ j, ‖SCSparse.Fw H X d u Y D ω (SCSparse.cl (vl ρ j))‖ :=
              Real.exp_log (by linarith [hSF ρ ω])
      have hW' := Real.exp_pos (c * W ρ)
      calc Real.exp (c * A ω + c * T ρ ω) * Real.exp (c * W ρ)
          ≤ ((Real.exp (cA5 * A ω) +
              (1 + ∑ j, ‖SCSparse.Fw H X d u Y D ω (SCSparse.cl (vl ρ j))‖)) / 2) *
              Real.exp (c * W ρ) := mul_le_mul_of_nonneg_right (by linarith) hW'.le
        _ = _ := by ring
    have hb := s15e_wsum_le (fun ω _ => hν0 ω) hν1 hpt
    set E := Real.exp (K' * Z0 ρ) with hEdef
    have hE1 : 1 ≤ E := Real.one_le_exp (mul_nonneg hK'0 (by linarith [hZ01 ρ]))
    have hEA : ∑ ω ∈ D.powerset, nuLaw H X d u D ω * Real.exp (cA5 * A ω) ≤ E :=
      hmomA.trans (Real.exp_le_exp.2 (by
        have := mul_le_mul hK'1 (hZ05 ρ) (by linarith [hZc5.1 w]) hK'0
        linarith))
    have hEF : ∑ j, ∑ ω ∈ D.powerset, nuLaw H X d u D ω *
        ‖SCSparse.Fw H X d u Y D ω (SCSparse.cl (vl ρ j))‖ ≤ 4 * E := by
      have : ∀ j, ∑ ω ∈ D.powerset, nuLaw H X d u D ω *
          ‖SCSparse.Fw H X d u Y D ω (SCSparse.cl (vl ρ j))‖ ≤ E := fun j =>
        (hUj ρ j).trans (Real.exp_le_exp.2
          (mul_le_mul_of_nonneg_right hK'2 (by linarith [hZ01 ρ])))
      calc _ ≤ ∑ _j : Fin 4, E := sum_le_sum fun j _ => this j
        _ = 4 * E := by simp
    have hcW : Real.exp (c * W ρ) ≤ Real.exp (Z0 ρ) := Real.exp_le_exp.2 (by
      have hWZ : W ρ ≤ Z0 ρ := hZ0W ρ
      have hc1 : c ≤ 1 := by linarith
      have := mul_le_mul_of_nonneg_right hc1 (hW0 ρ)
      linarith)
    have h3 : (3 : ℝ) ≤ Real.exp (2 * Z0 ρ) := by
      have := Real.add_one_le_exp (2 * Z0 ρ)
      linarith [hZ01 ρ]
    have hWp := Real.exp_pos (c * W ρ)
    calc nuExp H X d u D (fun ω => Real.exp (c * Aext ρ ω))
        ≤ Real.exp (c * W ρ) / 2 *
            (∑ ω ∈ D.powerset, nuLaw H X d u D ω * Real.exp (cA5 * A ω) + 1 +
              ∑ j, ∑ ω ∈ D.powerset, nuLaw H X d u D ω *
                ‖SCSparse.Fw H X d u Y D ω (SCSparse.cl (vl ρ j))‖) := hb
      _ ≤ Real.exp (c * W ρ) / 2 * (E + 1 + 4 * E) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ ≤ 3 * Real.exp (c * W ρ) * E := by
          have := mul_le_mul_of_nonneg_left (show (E + 1 + 4 * E) / 2 ≤ 3 * E by linarith) hWp.le
          linarith
      _ ≤ Real.exp (2 * Z0 ρ) * Real.exp (Z0 ρ) * E := by
          refine mul_le_mul_of_nonneg_right ?_ (by linarith)
          exact mul_le_mul h3 hcW hWp.le (Real.exp_pos _).le
      _ = Real.exp (Kn * Z0 ρ) := by
          rw [hEdef, ← Real.exp_add, ← Real.exp_add, hKndef]; ring_nf
  refine ⟨B, Aext, ?_⟩
  intro N
  refine ⟨hB1, fun ρ ω => ?_, hBcore, hBk, hBlag, hN0, hJ0, fun ρ => ?_, fun ρ => ?_, hrecip, hZe,
    fun ρ ω => ?_, fun ρ ω α₁ β₁ γ₁ α₂ β₂ γ₂ h1 h2 h3 h4 h5 h6 => ?_⟩
  · -- `B + Σ|μ|² ≤ Aext`
    show A ω ≤ A ω + T ρ ω + W ρ
    linarith [hT0 ρ ω, hW0 ρ]
  · -- normalization
    have := mul_le_mul (le_refl CA5) (hZ05 ρ) (by linarith [hZc5.1 w]) hCA5
    have h2 : CA5 * Z0 ρ ≤ CA * Z0 ρ :=
      mul_le_mul_of_nonneg_right (by rw [hCAdef]; linarith) (by linarith [hZ01 ρ])
    linarith
  · -- neutral and active moments of `Aext`
    have hn1 := hneu ρ cA hcA hcAN
    have hpos1 : 0 < nuExp H X d u D (fun ω => Real.exp (cA * Aext ρ ω)) :=
      lt_of_lt_of_le one_pos (hnu_ge _ fun ω => Real.one_le_exp (mul_nonneg hcA.le (hAext0 ρ ω)))
    have hpos2 : 0 < nuActExp H X d u Y D (ownerIdxNat P w) t
        (fun ω => Real.exp (cA * Aext ρ ω)) :=
      lt_of_lt_of_le one_pos
        (hact_ge _ fun ω => Real.one_le_exp (mul_nonneg hcA.le (hAext0 ρ ω)))
    have hn2 : nuActExp H X d u Y D (ownerIdxNat P w) t (fun ω => Real.exp (cA * Aext ρ ω)) ≤
        Real.exp ((1 + max Cmom Kn) * Z0 ρ) := by
      unfold nuActExp
      rw [div_le_iff₀ hN0]
      have hpt : ∀ ω ∈ D.powerset, nuLaw H X d u D ω *
          (Jval H X d u Y D (ownerIdxNat P w) t ω * Real.exp (cA * Aext ρ ω)) ≤
          auxN H X d u Y D (ownerIdxNat P w) t * (nuLaw H X d u D ω *
            ((Jval H X d u Y D (ownerIdxNat P w) t ω / auxN H X d u Y D (ownerIdxNat P w) t) ^
              (1 + τ₀) + Real.exp (cN * Aext ρ ω))) := by
        intro ω _
        set J := Jval H X d u Y D (ownerIdxNat P w) t ω
        set Nn := auxN H X d u Y D (ownerIdxNat P w) t
        have hJN : 0 ≤ J / Nn := div_nonneg (hJ0 ω).le hN0.le
        have hy := Real.young_inequality_of_nonneg hJN (Real.exp_pos (cA * Aext ρ ω)).le hpq
        have hy1 : (J / Nn) ^ (1 + τ₀) / (1 + τ₀) ≤ (J / Nn) ^ (1 + τ₀) :=
          div_le_self (Real.rpow_nonneg hJN _) (by linarith)
        have hy2 : Real.exp (cA * Aext ρ ω) ^ q / q ≤ Real.exp (cN * Aext ρ ω) := by
          rw [← Real.exp_mul, show cA * Aext ρ ω * q = cN * Aext ρ ω by rw [← hqcA]; ring]
          exact div_le_self (Real.exp_pos _).le hq1
        have hJe : J * Real.exp (cA * Aext ρ ω) = Nn * (J / Nn * Real.exp (cA * Aext ρ ω)) := by
          field_simp
        rw [hJe]
        have hle : J / Nn * Real.exp (cA * Aext ρ ω) ≤
            (J / Nn) ^ (1 + τ₀) + Real.exp (cN * Aext ρ ω) := by linarith
        calc nuLaw H X d u D ω * (Nn * (J / Nn * Real.exp (cA * Aext ρ ω)))
            = Nn * (nuLaw H X d u D ω * (J / Nn * Real.exp (cA * Aext ρ ω))) := by ring
          _ ≤ Nn * (nuLaw H X d u D ω * ((J / Nn) ^ (1 + τ₀) + Real.exp (cN * Aext ρ ω))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hle (hν0 ω)) hN0.le
      have hsum := sum_le_sum hpt
      rw [← Finset.mul_sum] at hsum
      have hsplit : ∑ ω ∈ D.powerset, nuLaw H X d u D ω *
          ((Jval H X d u Y D (ownerIdxNat P w) t ω / auxN H X d u Y D (ownerIdxNat P w) t) ^
            (1 + τ₀) + Real.exp (cN * Aext ρ ω)) =
          nuExp H X d u D (fun ω =>
            (Jval H X d u Y D (ownerIdxNat P w) t ω / auxN H X d u Y D (ownerIdxNat P w) t) ^
              (1 + τ₀)) + nuExp H X d u D (fun ω => Real.exp (cN * Aext ρ ω)) := by
        unfold nuExp
        rw [← sum_add_distrib]
        exact sum_congr rfl fun ω _ => by ring
      rw [hsplit] at hsum
      have hd1 : nuExp H X d u D (fun ω =>
          (Jval H X d u Y D (ownerIdxNat P w) t ω / auxN H X d u Y D (ownerIdxNat P w) t) ^
            (1 + τ₀)) ≤ Real.exp (max Cmom Kn * Z0 ρ) :=
        hdens.trans (Real.exp_le_exp.2 (mul_le_mul hmx1 (hZ05 ρ) (by linarith [hZc5.1 w])
          (by linarith [hmx1])))
      have hd2 : nuExp H X d u D (fun ω => Real.exp (cN * Aext ρ ω)) ≤
          Real.exp (max Cmom Kn * Z0 ρ) :=
        (hneu ρ cN hcN le_rfl).trans (Real.exp_le_exp.2
          (mul_le_mul_of_nonneg_right hmx2 (by linarith [hZ01 ρ])))
      have h2e : (2 : ℝ) ≤ Real.exp (Z0 ρ) := by
        have := Real.add_one_le_exp (Z0 ρ); linarith [hZ01 ρ]
      have hfin : auxN H X d u Y D (ownerIdxNat P w) t *
          (Real.exp (max Cmom Kn * Z0 ρ) + Real.exp (max Cmom Kn * Z0 ρ)) ≤
          Real.exp ((1 + max Cmom Kn) * Z0 ρ) * auxN H X d u Y D (ownerIdxNat P w) t := by
        rw [show (1 + max Cmom Kn) * Z0 ρ = Z0 ρ + max Cmom Kn * Z0 ρ by ring, Real.exp_add]
        have := mul_le_mul_of_nonneg_right h2e
          (mul_nonneg (Real.exp_pos (max Cmom Kn * Z0 ρ)).le hN0.le)
        linarith
      calc nuExp H X d u D (fun ω =>
            Jval H X d u Y D (ownerIdxNat P w) t ω * Real.exp (cA * Aext ρ ω))
          ≤ auxN H X d u Y D (ownerIdxNat P w) t *
            (nuExp H X d u D (fun ω =>
              (Jval H X d u Y D (ownerIdxNat P w) t ω / auxN H X d u Y D (ownerIdxNat P w) t) ^
                (1 + τ₀)) + nuExp H X d u D (fun ω => Real.exp (cN * Aext ρ ω))) := hsum
        _ ≤ auxN H X d u Y D (ownerIdxNat P w) t *
            (Real.exp (max Cmom Kn * Z0 ρ) + Real.exp (max Cmom Kn * Z0 ρ)) :=
          mul_le_mul_of_nonneg_left (add_le_add hd1 hd2) hN0.le
        _ ≤ _ := hfin
    have l1 := (Real.log_le_iff_le_exp hpos1).2 hn1
    have l2 := (Real.log_le_iff_le_exp hpos2).2 hn2
    have hc : Kn * Z0 ρ + (1 + max Cmom Kn) * Z0 ρ ≤ CA * Z0 ρ := by
      have : 0 ≤ CA5 * Z0 ρ := mul_nonneg hCA5 (by linarith [hZ01 ρ])
      rw [hCAdef]; linarith
    linarith
  · -- (S15) linear bounds
    obtain ⟨-, -, -, -, hS5, -, -⟩ := hBcore ω
    have hInD : ∀ j, SCSparse.InDom τ Y (SCSparse.cl (vl ρ j)) := fun j i hi =>
      ⟨vl ρ j i, (hvl01 ρ j i hi).1, (hvl01 ρ j i hi).2, by simp [SCSparse.cl]; exact hτ.le⟩
    have him : ∀ i ∈ Y, (SCSparse.gradLog (SCSparse.Fw H X d u Y D ω) i (SCSparse.cl u)).im = 0 :=
      fun i _ => s15e_gradLog_im H X u Y D ω i
    have hdiff : ∀ j, ∀ i ∈ Y, SCSparse.cl (vl ρ j) i - SCSparse.cl u i =
        ((px j * SCInterp.dirD P Qd w ρ i + py j * SCInterp.dirE P Qd w ρ i : ℝ) : ℂ) := by
      intro j i hi
      simp only [SCSparse.cl, vl, if_pos hi, hu.1 i hi]
      push_cast; ring
    have hLD := s15e_lin_bound hS5 hδ (SCInterp.dirD P Qd w ρ)
      (fun i hi => (hdir Qd ρ i (hYord hi)).1) (yp := SCSparse.cl (vl ρ 0))
      (ym := SCSparse.cl (vl ρ 1)) (fun i hi => by rw [hdiff 0 i hi]; simp [px, py])
      (fun i hi => by rw [hdiff 1 i hi]; simp [px, py]) (hInD 0) (hInD 1) him
    have hLE := s15e_lin_bound hS5 hδ (SCInterp.dirE P Qd w ρ)
      (fun i hi => (hdir Qd ρ i (hYord hi)).2) (yp := SCSparse.cl (vl ρ 2))
      (ym := SCSparse.cl (vl ρ 3)) (fun i hi => by rw [hdiff 2 i hi]; simp [px, py])
      (fun i hi => by rw [hdiff 3 i hi]; simp [px, py]) (hInD 2) (hInD 3) him
    have hlogT : ∀ j, Real.log (1 + ‖SCSparse.Fw H X d u Y D ω (SCSparse.cl (vl ρ j))‖) ≤
        T ρ ω := by
      intro j
      refine Real.log_le_log (by positivity) ?_
      have := single_le_sum (fun j (_ : j ∈ (univ : Finset (Fin 4))) =>
        norm_nonneg (SCSparse.Fw H X d u Y D ω (SCSparse.cl (vl ρ j)))) (mem_univ j)
      linarith
    have hQD : |∑ i ∈ Y, ∑ j ∈ Y, SCForest.NMat H X d par i j * SCInterp.dirD P Qd w ρ i *
        SCInterp.dirD P Qd w ρ j| ≤ C8 * W ρ := by
      have h := hI8' w hbl ρ par hpar Y hYord 0 1 0 (by norm_num) (by norm_num) (by norm_num)
      have e : ∑ i ∈ Y, ∑ j ∈ Y, SCForest.NMat H X d par i j * SCInterp.dirD P Qd w ρ i *
          SCInterp.dirD P Qd w ρ j = ∑ i ∈ Y, ∑ j ∈ Y,
            (0 + 1 * SCInterp.dirD P Qd w ρ i + 0 * SCInterp.dirE P Qd w ρ i) *
              SCForest.NMat H X d par i j *
              (0 + 1 * SCInterp.dirD P Qd w ρ j + 0 * SCInterp.dirE P Qd w ρ j) :=
        sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
      rw [e]; exact h
    have hQE : |∑ i ∈ Y, ∑ j ∈ Y, SCForest.NMat H X d par i j * SCInterp.dirE P Qd w ρ i *
        SCInterp.dirE P Qd w ρ j| ≤ C8 * W ρ := by
      have h := hI8' w hbl ρ par hpar Y hYord 0 0 1 (by norm_num) (by norm_num) (by norm_num)
      have e : ∑ i ∈ Y, ∑ j ∈ Y, SCForest.NMat H X d par i j * SCInterp.dirE P Qd w ρ i *
          SCInterp.dirE P Qd w ρ j = ∑ i ∈ Y, ∑ j ∈ Y,
            (0 + 0 * SCInterp.dirD P Qd w ρ i + 1 * SCInterp.dirE P Qd w ρ i) *
              SCForest.NMat H X d par i j *
              (0 + 0 * SCInterp.dirD P Qd w ρ j + 1 * SCInterp.dirE P Qd w ρ j) :=
        sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
      rw [e]; exact h
    have hLD' := hLD.trans (by linarith [hlogT 0, hlogT 1] :
      Real.log (1 + ‖SCSparse.Fw H X d u Y D ω (SCSparse.cl (vl ρ 0))‖) +
        Real.log (1 + ‖SCSparse.Fw H X d u Y D ω (SCSparse.cl (vl ρ 1))‖) +
        δ ^ 2 / 2 * |∑ i ∈ Y, ∑ j ∈ Y, SCForest.NMat H X d par i j *
          SCInterp.dirD P Qd w ρ i * SCInterp.dirD P Qd w ρ j| + 2 * (Ccore * A ω * δ ^ 2) ≤
        2 * T ρ ω + δ ^ 2 / 2 * |∑ i ∈ Y, ∑ j ∈ Y, SCForest.NMat H X d par i j *
          SCInterp.dirD P Qd w ρ i * SCInterp.dirD P Qd w ρ j| + 2 * (Ccore * A ω * δ ^ 2))
    have hLE' := hLE.trans (by linarith [hlogT 2, hlogT 3] :
      Real.log (1 + ‖SCSparse.Fw H X d u Y D ω (SCSparse.cl (vl ρ 2))‖) +
        Real.log (1 + ‖SCSparse.Fw H X d u Y D ω (SCSparse.cl (vl ρ 3))‖) +
        δ ^ 2 / 2 * |∑ i ∈ Y, ∑ j ∈ Y, SCForest.NMat H X d par i j *
          SCInterp.dirE P Qd w ρ i * SCInterp.dirE P Qd w ρ j| + 2 * (Ccore * A ω * δ ^ 2) ≤
        2 * T ρ ω + δ ^ 2 / 2 * |∑ i ∈ Y, ∑ j ∈ Y, SCForest.NMat H X d par i j *
          SCInterp.dirE P Qd w ρ i * SCInterp.dirE P Qd w ρ j| + 2 * (Ccore * A ω * δ ^ 2))
    exact s15e_lin_arith hδ hC8 hCcore (hA0 ω) (hT0 ρ ω) (hW0 ρ) hQD hQE hLD' hLE'
  · -- (S15) bilinear bounds
    have hp := s15e_polar Y (SCForest.NMat H X d par) (SCSparseEmit.NMat_symm H X d par)
      (SCInterp.dirD P Qd w ρ) (SCInterp.dirE P Qd w ρ) (C8 * W ρ)
      (fun p₁ p₂ p₃ k1 k2 k3 => hI8' w hbl ρ par hpar Y hYord p₁ p₂ p₃ k1 k2 k3)
      h1 h2 h3 h4 h5 h6
    have hWA : W ρ ≤ Aext ρ ω := by simp only [Aext]; linarith [hA0 ω, hT0 ρ ω]
    calc _ ≤ 3 * (C8 * W ρ) := hp
      _ = (3 * C8) * W ρ := by ring
      _ ≤ CS15 * Aext ρ ω := mul_le_mul hCS3 hWA (hW0 ρ) hCS0

end main

end N
end SCChain
end CritFPTAS
