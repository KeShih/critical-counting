import CritFPTAS.SCScoresDefs
import CritFPTAS.SCClkHardLib
import CritFPTAS.scclkrowsFinal

/-!
# SC-SCORES node `lab_rj` (proof; obligation `scclkhard`)

Proves `SCScores.LabRjStmt d` (`SCScoresDefs.lean:328`, `SCScoresNodes.lean:101`, `proof/scores.md:20`),
providing `N.lab_rj` (PlanSig signature) and unconditional `lab_rj_proof` (verbatim frozen type).
-/

set_option linter.unusedSectionVars false

noncomputable section

namespace CritFPTAS
namespace SCScores
namespace N

open Finset

/-! ## Part 1: `LabRjStmt d` from `LabHessEqStmt d` -/

section fromHess

variable {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}

/-- Nonnegativity of `K = λ_c · d / (d - 1)` (`SCScoresDefs.lean:177`). -/
theorem lab_rj_K_nonneg (hd : 2 ≤ d) :
    0 ≤ lamc d * ((d : ℝ) / ((d : ℝ) - 1)) := by
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  exact mul_nonneg (lamc_pos hd).le (div_nonneg (by linarith) (by linarith))

/-- Lower bound `b(x) = 1 + x / (d - 1) ≥ 1` for `x ≥ 0` (`SCScoresDefs.lean:168`). -/
theorem lab_rj_one_le_labB (hd : 2 ≤ d) {x : ℝ} (hx : 0 ≤ x) : 1 ≤ labB d x := by
  unfold labB
  have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have := div_nonneg hx hd1.le
  linarith

/-- Uniform bound `|a'(x)| ≤ λ_c · d / (d - 1)` for `x ≥ 0` (`SCScoresDefs.lean:177`). -/
theorem lab_rj_abs_labActD_le (hd : 2 ≤ d) {x : ℝ} (hx : 0 ≤ x) :
    |labActD d x| ≤ lamc d * ((d : ℝ) / ((d : ℝ) - 1)) := by
  have hK := lab_rj_K_nonneg hd
  have hb : 1 ≤ labB d x := lab_rj_one_le_labB hd hx
  have hb2 : 1 ≤ labB d x ^ 2 := one_le_pow₀ hb
  unfold labActD
  rw [abs_div, abs_neg, abs_of_nonneg hK, abs_of_pos (by linarith)]
  exact div_le_self hK hb2

/-- Root-to-root squared `ncov` sum is a subsum of `rowsQ` (`SCClkRowsDefs.lean:278`). -/
theorem lab_rj_roots_le_rowsQ (P : DirectedProblem V d) (l : List V)
    (mdl : V → Finset V × (V → ℝ)) :
    ∑ j ∈ SCForest.exX P l, ∑ i ∈ (SCForest.exX P l).erase j,
        SCClkRows.ncov P.GS (mdl j).2 (mdl j).1 j i ^ 2 ≤ SCClkRows.rowsQ P l mdl := by
  unfold SCClkRows.rowsQ
  refine sum_le_sum fun j _ => ?_
  have hj : j ∈ SCClkRows.nbH P l j := mem_insert_self _ _
  refine le_trans ?_ (single_le_sum (f := fun x => ∑ i ∈ (SCForest.exX P l).erase j,
      ∑ y ∈ (SCClkRows.nbH P l i).erase x, SCClkRows.ncov P.GS (mdl x).2 (mdl x).1 x y ^ 2)
    (fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) hj)
  refine sum_le_sum fun i hi => ?_
  have hij : i ≠ j := ne_of_mem_erase hi
  have hi' : i ∈ (SCClkRows.nbH P l i).erase j := mem_erase.2 ⟨hij, mem_insert_self _ _⟩
  exact single_le_sum (f := fun y => SCClkRows.ncov P.GS (mdl j).2 (mdl j).1 j y ^ 2)
    (fun _ _ => sq_nonneg _) hi'

end fromHess

/-- Off-diagonal column square sum bounded by `K⁴` times squared `ncov` row (`proof/scores.md:20`). -/
theorem lab_rj_col_sq_le {d : ℕ} (hd : 2 ≤ d)
    (H_lab_hess_eq : _root_.CritFPTAS.SCScores.LabHessEqStmt d)
    {V : Type} [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (l : List V)
    {u : V → ℝ} (hu : u ∈ cube (SCForest.exX P l)) {j : V} (hj : j ∈ SCForest.exX P l) :
    ∑ i ∈ (SCForest.exX P l).erase j, maH (SCForest.exX P l) (labCoef P l) u i j ^ 2 ≤
      (lamc d * ((d : ℝ) / ((d : ℝ) - 1))) ^ 4 *
        ∑ i ∈ (SCForest.exX P l).erase j,
          SCClkRows.ncov P.GS (labAct P l u) (SCClkRows.extV P l) j i ^ 2 := by
  set K := lamc d * ((d : ℝ) / ((d : ℝ) - 1))
  have hK : 0 ≤ K := lab_rj_K_nonneg hd
  rw [mul_sum]
  refine sum_le_sum fun i hi => ?_
  obtain ⟨hij, hiX⟩ := mem_erase.1 hi
  rw [H_lab_hess_eq V P l u hu i hiX j hj hij, SCClkRows.ncov_symm]
  have h1 : labActD d (u i) ^ 2 ≤ K ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (lab_rj_abs_labActD_le hd (hu i hiX).1) 2
  have h2 : labActD d (u j) ^ 2 ≤ K ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (lab_rj_abs_labActD_le hd (hu j hj).1) 2
  have h12 : labActD d (u i) ^ 2 * labActD d (u j) ^ 2 ≤ K ^ 4 := by
    have hmul := mul_le_mul h1 h2 (sq_nonneg _) (sq_nonneg K)
    linarith [show K ^ 2 * K ^ 2 = K ^ 4 by ring]
  have hsq : (labActD d (u i) * labActD d (u j) *
      SCClkRows.ncov P.GS (labAct P l u) (SCClkRows.extV P l) j i) ^ 2 =
      (labActD d (u i) ^ 2 * labActD d (u j) ^ 2) *
        SCClkRows.ncov P.GS (labAct P l u) (SCClkRows.extV P l) j i ^ 2 := by ring
  rw [hsq]
  exact mul_le_mul_of_nonneg_right h12 (sq_nonneg _)

/-- Frozen node `lab_rj` in round-1 `PlanSig` signature (`SCScoresNodes.lean:101`). -/
theorem lab_rj {d : ℕ} (hd : 2 ≤ d)
    (H_lab_hess_eq : _root_.CritFPTAS.SCScores.LabHessEqStmt d) : LabRjStmt d := by
  set K := lamc d * ((d : ℝ) / ((d : ℝ) - 1))
  have hK : 0 ≤ K := lab_rj_K_nonneg hd
  refine ⟨K ^ 4, pow_nonneg hK 4, fun V _ _ P l ZZ hZZ => ?_⟩
  set X := SCForest.exX P l
  set g : V → (V → ℝ) → ℝ := fun j u =>
    Real.sqrt (∑ i ∈ X.erase j, maH X (labCoef P l) u i j ^ 2)
  have hK4 : 0 ≤ K ^ 4 := pow_nonneg hK 4
  have hZZ0 : 0 ≤ ZZ := SCClkHard.L.rowsLe_nonneg hd hZZ
  have hzero : (fun _ : V => (0 : ℝ)) ∈ cube X := fun _ _ => ⟨le_rfl, zero_le_one⟩
  have hS_ne : ∀ j : V, (g j '' cube X).Nonempty :=
    fun j => ⟨g j (fun _ => 0), (fun _ => 0), hzero, rfl⟩
  have hS_bdd : ∀ j ∈ X, BddAbove (g j '' cube X) := by
    intro j hj
    refine ⟨Real.sqrt (K ^ 4 * ZZ), ?_⟩
    rintro y ⟨u, hu, rfl⟩
    refine Real.sqrt_le_sqrt ?_
    let mdlu : V → Finset V × (V → ℝ) := fun _ => (SCClkRows.extV P l, labAct P l u)
    have hmdl : ∀ x : V, SCClkRows.IsModel P l (mdlu x).1 (mdlu x).2 :=
      fun _ => ⟨subset_rfl, SCClkHard.L.labAct_nonneg_le hd hu⟩
    calc ∑ i ∈ X.erase j, maH X (labCoef P l) u i j ^ 2
        ≤ K ^ 4 * ∑ i ∈ X.erase j,
            SCClkRows.ncov P.GS (labAct P l u) (SCClkRows.extV P l) j i ^ 2 :=
          lab_rj_col_sq_le hd H_lab_hess_eq P l hu hj
      _ ≤ K ^ 4 * ∑ j' ∈ X, ∑ i ∈ X.erase j',
            SCClkRows.ncov P.GS (mdlu j').2 (mdlu j').1 j' i ^ 2 :=
          mul_le_mul_of_nonneg_left
            (single_le_sum (f := fun j' => ∑ i ∈ X.erase j',
                SCClkRows.ncov P.GS (mdlu j').2 (mdlu j').1 j' i ^ 2)
              (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) hj)
            hK4
      _ ≤ K ^ 4 * SCClkRows.rowsQ P l mdlu :=
          mul_le_mul_of_nonneg_left (lab_rj_roots_le_rowsQ P l mdlu) hK4
      _ ≤ K ^ 4 * ZZ := mul_le_mul_of_nonneg_left (hZZ mdlu hmdl) hK4
  have hr_nonneg : ∀ j ∈ X, 0 ≤ maR X (labCoef P l) j := fun j hj =>
    le_trans (Real.sqrt_nonneg _) (le_csSup (hS_bdd j hj) ⟨fun _ => 0, hzero, rfl⟩)
  have hscaled : ∀ θ : ℝ, 0 < θ → θ < 1 →
      θ ^ 2 * ∑ j ∈ X, maR X (labCoef P l) j ^ 2 ≤ K ^ 4 * ZZ := by
    intro θ hθ0 hθ1
    have hex : ∀ j ∈ X, ∃ u ∈ cube X, θ * maR X (labCoef P l) j ≤ g j u := by
      intro j hj
      by_cases h0 : maR X (labCoef P l) j = 0
      · exact ⟨fun _ => 0, hzero, by rw [h0, mul_zero]; exact Real.sqrt_nonneg _⟩
      · have hrpos : 0 < maR X (labCoef P l) j := lt_of_le_of_ne (hr_nonneg j hj) (Ne.symm h0)
        have hlt : θ * maR X (labCoef P l) j < sSup (g j '' cube X) := by
          change θ * maR X (labCoef P l) j < maR X (labCoef P l) j
          nlinarith
        obtain ⟨y, ⟨u, hu, rfl⟩, hy⟩ := exists_lt_of_lt_csSup (hS_ne j) hlt
        exact ⟨u, hu, hy.le⟩
    let uf : V → (V → ℝ) := fun j => if hj : j ∈ X then (hex j hj).choose else fun _ => 0
    have huf_cube : ∀ j ∈ X, uf j ∈ cube X := fun j hj => by
      simp only [uf, dif_pos hj]
      exact (hex j hj).choose_spec.1
    have huf_ge : ∀ j ∈ X, θ * maR X (labCoef P l) j ≤ g j (uf j) := fun j hj => by
      simp only [uf, dif_pos hj]
      exact (hex j hj).choose_spec.2
    let mdl : V → Finset V × (V → ℝ) := fun j =>
      if j ∈ X then (SCClkRows.extV P l, labAct P l (uf j)) else (∅, fun _ => 0)
    have hmdl : ∀ x : V, SCClkRows.IsModel P l (mdl x).1 (mdl x).2 := by
      intro x
      simp only [mdl]
      split_ifs with hx
      · exact ⟨subset_rfl, SCClkHard.L.labAct_nonneg_le hd (huf_cube x hx)⟩
      · exact ⟨empty_subset _, fun _ => ⟨le_rfl, (lamc_pos hd).le⟩⟩
    calc θ ^ 2 * ∑ j ∈ X, maR X (labCoef P l) j ^ 2
        = ∑ j ∈ X, (θ * maR X (labCoef P l) j) ^ 2 := by
          rw [mul_sum]
          exact sum_congr rfl fun j _ => by ring
      _ ≤ ∑ j ∈ X, (g j (uf j)) ^ 2 :=
          sum_le_sum fun j hj =>
            pow_le_pow_left₀ (mul_nonneg hθ0.le (hr_nonneg j hj)) (huf_ge j hj) 2
      _ = ∑ j ∈ X, ∑ i ∈ X.erase j, maH X (labCoef P l) (uf j) i j ^ 2 :=
          sum_congr rfl fun j _ => Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)
      _ ≤ ∑ j ∈ X, K ^ 4 * ∑ i ∈ X.erase j,
            SCClkRows.ncov P.GS (mdl j).2 (mdl j).1 j i ^ 2 :=
          sum_le_sum fun j hj => by
            simpa only [mdl, if_pos hj] using
              lab_rj_col_sq_le hd H_lab_hess_eq P l (huf_cube j hj) hj
      _ = K ^ 4 * ∑ j ∈ X, ∑ i ∈ X.erase j,
            SCClkRows.ncov P.GS (mdl j).2 (mdl j).1 j i ^ 2 := (mul_sum ..).symm
      _ ≤ K ^ 4 * SCClkRows.rowsQ P l mdl :=
          mul_le_mul_of_nonneg_left (lab_rj_roots_le_rowsQ P l mdl) hK4
      _ ≤ K ^ 4 * ZZ := mul_le_mul_of_nonneg_left (hZZ mdl hmdl) hK4
  refine le_of_not_gt fun hlt => ?_
  set S := ∑ j ∈ X, maR X (labCoef P l) j ^ 2
  set B := K ^ 4 * ZZ
  have hB0 : 0 ≤ B := mul_nonneg hK4 hZZ0
  have hSpos : 0 < S := lt_of_le_of_lt hB0 hlt
  set t := B / S
  set θ := (1 + t) / 2
  have ht0 : 0 ≤ t := div_nonneg hB0 hSpos.le
  have ht1 : t < 1 := (div_lt_one hSpos).2 hlt
  have hθ0 : 0 < θ := by dsimp only [θ]; linarith
  have hθ1 : θ < 1 := by dsimp only [θ]; linarith
  have hle := hscaled θ hθ0 hθ1
  have hBS : B = t * S := (div_mul_cancel₀ B hSpos.ne').symm
  have hpos : 0 < ((1 - t) / 2) ^ 2 * S := mul_pos (sq_pos_of_pos (by linarith)) hSpos
  have hdiff : θ ^ 2 * S - B = ((1 - t) / 2) ^ 2 * S := by
    rw [hBS]
    dsimp only [θ]
    ring
  linarith

/-! ## Part 2: Direct proof of `LabHessEqStmt d` -/

section hessEq

variable {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}

/-- Unfolding of `AH.Xsp` on a site (`SCScoresDefs.lean:153`). -/
theorem lab_rj_Xsp_eq (J : Finset V) (k : V) :
    AH.Xsp (d := d) J (some k) = (1 - (if k ∈ J then (1 : ℝ) else 0)) / qd d - 1 := rfl

/-- `X_k(J) = -1` when `k ∈ J` (`SCScoresDefs.lean:153`). -/
theorem lab_rj_Xsp_mem {J : Finset V} {k : V} (hk : k ∈ J) :
    AH.Xsp (d := d) J (some k) = -1 := by
  rw [lab_rj_Xsp_eq, if_pos hk]
  simp

/-- `X_k(J) = 1 / (d - 1)` when `k ∉ J` (`SCScoresDefs.lean:153`). -/
theorem lab_rj_Xsp_not_mem (hd : 2 ≤ d) {J : Finset V} {k : V} (hk : k ∉ J) :
    AH.Xsp (d := d) J (some k) = 1 / ((d : ℝ) - 1) := by
  rw [lab_rj_Xsp_eq, if_neg hk, sub_zero]
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have h1 : (d : ℝ) - 1 ≠ 0 := ne_of_gt (by linarith)
  have h2 : (d : ℝ) ≠ 0 := ne_of_gt (by linarith)
  unfold qd
  field_simp
  ring

/-- Per-configuration activity reweighting (`proof/scores.md:17`). -/
theorem lab_rj_perJ (hd : 2 ≤ d) (P : DirectedProblem V d) (l : List V) {u : V → ℝ}
    (hu : u ∈ cube (SCForest.exX P l)) (J : Finset V) :
    (∏ _v ∈ J, lamc d) * ∏ k ∈ SCForest.exX P l, (1 + u k * AH.Xsp (d := d) J (some k)) =
      (∏ k ∈ SCForest.exX P l, labB d (u k)) * ∏ v ∈ J, labAct P l u v := by
  have hb : ∀ k ∈ SCForest.exX P l, labB d (u k) ≠ 0 := fun k hk =>
    (lt_of_lt_of_le one_pos (lab_rj_one_le_labB hd (hu k hk).1)).ne'
  have h1 : ∀ k ∈ SCForest.exX P l, 1 + u k * AH.Xsp (d := d) J (some k) =
      labB d (u k) * (if k ∈ J then (1 - u k) / labB d (u k) else 1) := by
    intro k hk
    by_cases hkJ : k ∈ J
    · rw [lab_rj_Xsp_mem hkJ, if_pos hkJ]
      have := hb k hk
      field_simp
      ring
    · rw [lab_rj_Xsp_not_mem hd hkJ, if_neg hkJ]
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

/-- Activity representation of `F(u)` (`proof/scores.md:17`). -/
theorem lab_rj_F (hd : 2 ≤ d) (P : DirectedProblem V d) (l : List V) {u : V → ℝ}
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
  exact sum_congr rfl fun J _ => lab_rj_perJ hd P l hu J

/-- Slope uniqueness for an affine function (`SCScoresDefs.lean:345`). -/
theorem lab_rj_deriv_unique {f : ℝ → ℝ} {a b c : ℝ} (hf : ∀ s, f s = a + s * b)
    (h : HasDerivAt f c 0) : c = b := by
  have hfun : f = fun s => a + s * b := funext hf
  subst hfun
  have h2 : HasDerivAt (fun s : ℝ => a + s * b) b 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const b).const_add a
  exact h.unique h2

/-- First derivative formula `∂_i F(u)` (`SCScoresDefs.lean:345`). -/
theorem lab_rj_maDer_one (P : DirectedProblem V d) (l : List V) (u : V → ℝ) {i : V}
    (hi : i ∈ SCForest.exX P l) :
    maDer (SCForest.exX P l) (labCoef P l) {i} u =
      (∑ J ∈ indepSets P.GS (SCClkRows.extV P l), (∏ _v ∈ J, lamc d) *
          (AH.Xsp (d := d) J (some i) * ∏ k ∈ (SCForest.exX P l).erase i,
            (1 + u k * AH.Xsp (d := d) J (some k)))) /
        SCClock.Zw P.GS (fun _ => lamc d) (SCClkRows.extV P l) := by
  have hR : ∀ (s : ℝ) (J : Finset V), ∏ k ∈ SCForest.exX P l,
      (1 + Function.update u i s k * AH.Xsp (d := d) J (some k)) =
      (1 + s * AH.Xsp (d := d) J (some i)) * ∏ k ∈ (SCForest.exX P l).erase i,
        (1 + u k * AH.Xsp (d := d) J (some k)) := by
    intro s J
    rw [← mul_prod_erase _ _ hi, Function.update_self]
    congr 1
    refine prod_congr rfl fun k hk => ?_
    rw [Function.update_of_ne (ne_of_mem_erase hk)]
  refine lab_rj_deriv_unique
    (f := fun s => maDer (SCForest.exX P l) (labCoef P l) ∅ (Function.update u i s))
    (a := (∑ J ∈ indepSets P.GS (SCClkRows.extV P l), (∏ _v ∈ J, lamc d) *
          ∏ k ∈ (SCForest.exX P l).erase i, (1 + u k * AH.Xsp (d := d) J (some k))) /
        SCClock.Zw P.GS (fun _ => lamc d) (SCClkRows.extV P l)) ?_
    (hasDerivAt_maDer (SCForest.exX P l) (labCoef P l) ∅ u (notMem_empty i) 0)
  intro s
  rw [maDer_empty, ← labF_eq_maEval]
  unfold labF SCClock.hcE
  simp_rw [hR s]
  rw [mul_div_assoc', ← add_div, mul_sum, ← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun J _ => ?_
  ring

/-- Second mixed derivative formula `∂_{i,j} F(u)` (`SCScoresDefs.lean:345`). -/
theorem lab_rj_maDer_two (P : DirectedProblem V d) (l : List V) (u : V → ℝ) {i j : V}
    (hi : i ∈ SCForest.exX P l) (hj : j ∈ SCForest.exX P l) (hij : i ≠ j) :
    maDer (SCForest.exX P l) (labCoef P l) {i, j} u =
      (∑ J ∈ indepSets P.GS (SCClkRows.extV P l), (∏ _v ∈ J, lamc d) *
          (AH.Xsp (d := d) J (some i) * AH.Xsp (d := d) J (some j) *
            ∏ k ∈ ((SCForest.exX P l).erase j).erase i,
              (1 + u k * AH.Xsp (d := d) J (some k)))) /
        SCClock.Zw P.GS (fun _ => lamc d) (SCClkRows.extV P l) := by
  have hi_er : i ∈ (SCForest.exX P l).erase j := mem_erase.2 ⟨hij, hi⟩
  have hR : ∀ (s : ℝ) (J : Finset V), ∏ k ∈ (SCForest.exX P l).erase j,
      (1 + Function.update u i s k * AH.Xsp (d := d) J (some k)) =
      (1 + s * AH.Xsp (d := d) J (some i)) * ∏ k ∈ ((SCForest.exX P l).erase j).erase i,
        (1 + u k * AH.Xsp (d := d) J (some k)) := by
    intro s J
    rw [← mul_prod_erase _ _ hi_er, Function.update_self]
    congr 1
    refine prod_congr rfl fun k hk => ?_
    rw [Function.update_of_ne (ne_of_mem_erase hk)]
  refine lab_rj_deriv_unique
    (f := fun s => maDer (SCForest.exX P l) (labCoef P l) {j} (Function.update u i s))
    (a := (∑ J ∈ indepSets P.GS (SCClkRows.extV P l), (∏ _v ∈ J, lamc d) *
          (AH.Xsp (d := d) J (some j) * ∏ k ∈ ((SCForest.exX P l).erase j).erase i,
            (1 + u k * AH.Xsp (d := d) J (some k)))) /
        SCClock.Zw P.GS (fun _ => lamc d) (SCClkRows.extV P l)) ?_
    (hasDerivAt_maDer (SCForest.exX P l) (labCoef P l) {j} u (notMem_singleton.2 hij) 0)
  intro s
  rw [lab_rj_maDer_one P l (Function.update u i s) hj]
  simp_rw [hR s]
  rw [mul_div_assoc', ← add_div, mul_sum, ← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun J _ => ?_
  ring

/-- Filtering `indepSets G T` by `v ∉ J` yields `indepSets G (T.erase v)` (`SCClockHC.lean:87`). -/
theorem lab_rj_filter_not_mem (G : SimpleGraph V) [DecidableRel G.Adj] (T : Finset V) (v : V) :
    (indepSets G T).filter (fun J => ¬ v ∈ J) = indepSets G (T.erase v) := by
  ext J
  rw [mem_filter, SCClock.mem_indepSets, SCClock.mem_indepSets]
  constructor
  · rintro ⟨⟨hJT, hJ⟩, hvJ⟩
    exact ⟨fun x hx => mem_erase.2 ⟨fun h => hvJ (h ▸ hx), hJT hx⟩, hJ⟩
  · rintro ⟨hJT, hJ⟩
    exact ⟨⟨fun x hx => (mem_erase.1 (hJT hx)).2, hJ⟩, fun h => (mem_erase.1 (hJT h)).1 rfl⟩

/-- `delN G (T.erase i) j = (delN G T j).erase i` (`SCClkRowsDefs.lean:199`). -/
theorem lab_rj_delN_erase (G : SimpleGraph V) [DecidableRel G.Adj] (T : Finset V) (i j : V) :
    delN G (T.erase i) j = (delN G T j).erase i := by
  ext u
  simp only [delN, mem_filter, mem_erase]
  tauto

/-- Deletion of `j` from `delN G T i` in `Zw` (`SCClockHC.lean:87`). -/
theorem lab_rj_Zw_delN_erase (G : SimpleGraph V) [DecidableRel G.Adj] (b : V → ℝ)
    {T : Finset V} {i j : V} (hj : j ∈ T) (hij : i ≠ j) :
    SCClock.Zw G b ((delN G T i).erase j) =
      SCClock.Zw G b (delN G T i) -
        b j * (if G.Adj i j then 0 else SCClock.Zw G b (delN G (delN G T i) j)) := by
  by_cases hadj : G.Adj i j
  · have hj_not : j ∉ delN G T i := by simp [delN, hadj]
    rw [erase_eq_of_notMem hj_not, if_pos hadj]
    ring
  · have hj_in : j ∈ delN G T i := by simp [delN, hj, Ne.symm hij, hadj]
    have hdel := SCClock.Zw_delete (G := G) b hj_in
    rw [if_neg hadj]
    linarith

/-- Two-site deletion identity for `Zw G b ((T.erase i).erase j)` (`SCClockHC.lean:87`). -/
theorem lab_rj_Zw_erase_erase (G : SimpleGraph V) [DecidableRel G.Adj] (b : V → ℝ)
    {T : Finset V} {i j : V} (hi : i ∈ T) (hj : j ∈ T) (hij : i ≠ j) :
    SCClock.Zw G b ((T.erase i).erase j) =
      SCClock.Zw G b T - b i * SCClock.Zw G b (delN G T i) - b j * SCClock.Zw G b (delN G T j) +
        b i * b j * (if G.Adj i j then 0 else SCClock.Zw G b (delN G (delN G T i) j)) := by
  have h1 := SCClock.Zw_delete (G := G) b hi
  have hj_er : j ∈ T.erase i := mem_erase.2 ⟨Ne.symm hij, hj⟩
  have h2 := SCClock.Zw_delete (G := G) b hj_er
  rw [lab_rj_delN_erase] at h2
  have h3 := lab_rj_Zw_delN_erase G b hi (Ne.symm hij)
  have hsymm : (if G.Adj j i then (0 : ℝ) else SCClock.Zw G b (delN G (delN G T j) i)) =
      (if G.Adj i j then 0 else SCClock.Zw G b (delN G (delN G T i) j)) := by
    by_cases hadj : G.Adj i j
    · rw [if_pos hadj, if_pos hadj.symm]
    · rw [if_neg hadj, if_neg (fun h => hadj h.symm), SCClkRows.N.delN_comm G T j i]
  rw [hsymm] at h3
  linear_combination -h1 - h2 - b j * h3

/-- First-derivative numerator in activity partition functions (`proof/scores.md:17`). -/
theorem lab_rj_N1 (hd : 2 ≤ d) (P : DirectedProblem V d) (l : List V) {u : V → ℝ}
    (hu : u ∈ cube (SCForest.exX P l)) {i : V} (hi : i ∈ SCForest.exX P l) :
    (∑ J ∈ indepSets P.GS (SCClkRows.extV P l), (∏ _v ∈ J, lamc d) *
        (AH.Xsp (d := d) J (some i) * ∏ k ∈ (SCForest.exX P l).erase i,
          (1 + u k * AH.Xsp (d := d) J (some k)))) =
      (∏ k ∈ SCForest.exX P l, labB d (u k)) *
          (1 / ((d : ℝ) - 1) * SCClock.Zw P.GS (labAct P l u) ((SCClkRows.extV P l).erase i) -
            lamc d * SCClock.Zw P.GS (labAct P l u) (delN P.GS (SCClkRows.extV P l) i)) /
        labB d (u i) := by
  have hiE : i ∈ SCClkRows.extV P l := SCClkHard.L.root_mem_extV hi
  have hb : labB d (u i) ≠ 0 :=
    (lt_of_lt_of_le one_pos (lab_rj_one_le_labB hd (hu i hi).1)).ne'
  rw [eq_div_iff hb]
  have key : ∀ J : Finset V, i ∉ J →
      (∏ _v ∈ J, lamc d) * (∏ k ∈ (SCForest.exX P l).erase i,
          (1 + u k * AH.Xsp (d := d) J (some k))) * labB d (u i) =
        (∏ k ∈ SCForest.exX P l, labB d (u k)) * ∏ v ∈ J, labAct P l u v := by
    intro J hiJ
    rw [← lab_rj_perJ hd P l hu J, ← mul_prod_erase _ _ hi, lab_rj_Xsp_not_mem hd hiJ]
    unfold labB
    ring
  have hRins : ∀ J : Finset V, ∏ k ∈ (SCForest.exX P l).erase i,
      (1 + u k * AH.Xsp (d := d) (insert i J) (some k)) =
        ∏ k ∈ (SCForest.exX P l).erase i, (1 + u k * AH.Xsp (d := d) J (some k)) := by
    intro J
    refine prod_congr rfl fun k hk => ?_
    have hki := ne_of_mem_erase hk
    rw [lab_rj_Xsp_eq, lab_rj_Xsp_eq]
    simp [mem_insert, hki]
  rw [← sum_filter_add_sum_filter_not _ (fun J => i ∈ J), SCClock.sum_filter_mem_eq hiE,
    lab_rj_filter_not_mem, add_mul, sum_mul, sum_mul]
  have hin : ∑ J ∈ indepSets P.GS (delN P.GS (SCClkRows.extV P l) i),
      (∏ _v ∈ insert i J, lamc d) * (AH.Xsp (d := d) (insert i J) (some i) *
        ∏ k ∈ (SCForest.exX P l).erase i, (1 + u k * AH.Xsp (d := d) (insert i J) (some k))) *
          labB d (u i) =
      -(lamc d) * ((∏ k ∈ SCForest.exX P l, labB d (u k)) *
        SCClock.Zw P.GS (labAct P l u) (delN P.GS (SCClkRows.extV P l) i)) := by
    rw [SCClock.Zw, mul_sum, mul_sum]
    refine sum_congr rfl fun J hJ => ?_
    have hiJ : i ∉ J := fun h => by
      have := (SCClock.mem_indepSets.1 hJ).1 h
      unfold delN at this
      exact (mem_erase.1 (mem_filter.1 this).1).1 rfl
    rw [prod_insert hiJ, lab_rj_Xsp_mem (mem_insert_self i J), hRins J]
    linear_combination (-(lamc d)) * key J hiJ
  have hout : ∑ J ∈ indepSets P.GS ((SCClkRows.extV P l).erase i),
      (∏ _v ∈ J, lamc d) * (AH.Xsp (d := d) J (some i) *
        ∏ k ∈ (SCForest.exX P l).erase i, (1 + u k * AH.Xsp (d := d) J (some k))) *
          labB d (u i) =
      1 / ((d : ℝ) - 1) * ((∏ k ∈ SCForest.exX P l, labB d (u k)) *
        SCClock.Zw P.GS (labAct P l u) ((SCClkRows.extV P l).erase i)) := by
    rw [SCClock.Zw, mul_sum, mul_sum]
    refine sum_congr rfl fun J hJ => ?_
    have hiJ : i ∉ J := fun h => notMem_erase i _ ((SCClock.mem_indepSets.1 hJ).1 h)
    rw [lab_rj_Xsp_not_mem hd hiJ]
    linear_combination (1 / ((d : ℝ) - 1)) * key J hiJ
  rw [hin, hout]
  ring

/-- Field identity for the first score representation (`proof/scores.md:17`). -/
theorem lab_rj_z_alg {dd lam x b Pb Z0 N W A B : ℝ} (he : dd - 1 ≠ 0) (hb : b ≠ 0) (hPb : Pb ≠ 0)
    (hZ0 : Z0 ≠ 0) (hW : W ≠ 0) (hx : x = (dd - 1) * (b - 1)) (hA : A = W - lam * (1 - x) / b * B)
    (hN : N = Pb * (1 / (dd - 1) * A - lam * B) / b) :
    N / Z0 / (Pb * W / Z0) = 1 / (dd - 1) / b + -(lam * (dd / (dd - 1))) / b ^ 2 * (B / W) := by
  subst hN
  subst hA
  subst hx
  field_simp
  ring

/-- Score representation `z_i(u) = 1/((d-1)b_i) + a'_i · Z_i / Z` (`proof/scores.md:17`). -/
theorem lab_rj_z_eq (hd : 2 ≤ d) (P : DirectedProblem V d) (l : List V) {u : V → ℝ}
    (hu : u ∈ cube (SCForest.exX P l)) {i : V} (hi : i ∈ SCForest.exX P l) :
    maZ (SCForest.exX P l) (labCoef P l) u i =
      1 / ((d : ℝ) - 1) / labB d (u i) +
        labActD d (u i) *
          (SCClock.Zw P.GS (labAct P l u) (delN P.GS (SCClkRows.extV P l) i) /
            SCClock.Zw P.GS (labAct P l u) (SCClkRows.extV P l)) := by
  have hiE : i ∈ SCClkRows.extV P l := SCClkHard.L.root_mem_extV hi
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have he : (d : ℝ) - 1 ≠ 0 := ne_of_gt (by linarith)
  have hbpos : 0 < labB d (u i) := lt_of_lt_of_le one_pos (lab_rj_one_le_labB hd (hu i hi).1)
  have hPb : (∏ k ∈ SCForest.exX P l, labB d (u k)) ≠ 0 :=
    (prod_pos fun k hk => lt_of_lt_of_le one_pos (lab_rj_one_le_labB hd (hu k hk).1)).ne'
  have hZ0 : SCClock.Zw P.GS (fun _ => lamc d) (SCClkRows.extV P l) ≠ 0 :=
    (SCClock.Zw_pos (fun _ => (lamc_pos hd).le) _).ne'
  have hW : SCClock.Zw P.GS (labAct P l u) (SCClkRows.extV P l) ≠ 0 :=
    (SCClock.Zw_pos (fun v => (SCClkHard.L.labAct_nonneg_le hd hu v).1) _).ne'
  have hdel := SCClock.Zw_delete (G := P.GS) (labAct P l u) hiE
  have hai : labAct P l u i = lamc d * (1 - u i) / labB d (u i) := by
    unfold labAct
    rw [if_pos hi]
  unfold maZ maT
  rw [lab_rj_maDer_one P l u hi, lab_rj_F hd P l hu]
  unfold labActD
  refine lab_rj_z_alg (x := u i) he hbpos.ne' hPb hZ0 hW ?_ ?_ (lab_rj_N1 hd P l hu hi)
  · unfold labB
    field_simp
    ring
  · rw [hdel, hai]
    ring

/-- Second-derivative numerator in activity partition functions (`proof/scores.md:19`). -/
theorem lab_rj_N2 (hd : 2 ≤ d) (P : DirectedProblem V d) (l : List V) {u : V → ℝ}
    (hu : u ∈ cube (SCForest.exX P l)) {i j : V}
    (hi : i ∈ SCForest.exX P l) (hj : j ∈ SCForest.exX P l) (hij : i ≠ j) :
    (∑ J ∈ indepSets P.GS (SCClkRows.extV P l), (∏ _v ∈ J, lamc d) *
        (AH.Xsp (d := d) J (some i) * AH.Xsp (d := d) J (some j) *
          ∏ k ∈ ((SCForest.exX P l).erase j).erase i,
            (1 + u k * AH.Xsp (d := d) J (some k)))) =
      (∏ k ∈ SCForest.exX P l, labB d (u k)) *
          ((1 / ((d : ℝ) - 1)) * (1 / ((d : ℝ) - 1)) *
              SCClock.Zw P.GS (labAct P l u) (((SCClkRows.extV P l).erase i).erase j) +
            (1 / ((d : ℝ) - 1)) * (-(lamc d)) *
              SCClock.Zw P.GS (labAct P l u) ((delN P.GS (SCClkRows.extV P l) j).erase i) +
            (-(lamc d)) * (1 / ((d : ℝ) - 1)) *
              SCClock.Zw P.GS (labAct P l u) ((delN P.GS (SCClkRows.extV P l) i).erase j) +
            (-(lamc d)) * (-(lamc d)) *
              (if P.GS.Adj i j then 0
               else SCClock.Zw P.GS (labAct P l u)
                 (delN P.GS (delN P.GS (SCClkRows.extV P l) i) j))) /
        (labB d (u i) * labB d (u j)) := by
  set X := SCForest.exX P l
  set E := SCClkRows.extV P l
  set e := 1 / ((d : ℝ) - 1)
  set Pb := ∏ k ∈ X, labB d (u k)
  set a := labAct P l u
  set bi := labB d (u i)
  set bj := labB d (u j)
  have hiE : i ∈ E := SCClkHard.L.root_mem_extV hi
  have hjE : j ∈ E := SCClkHard.L.root_mem_extV hj
  have hbi : bi ≠ 0 := (lt_of_lt_of_le one_pos (lab_rj_one_le_labB hd (hu i hi).1)).ne'
  have hbj : bj ≠ 0 := (lt_of_lt_of_le one_pos (lab_rj_one_le_labB hd (hu j hj).1)).ne'
  rw [eq_div_iff (mul_ne_zero hbi hbj)]
  have hi_er : i ∈ X.erase j := mem_erase.2 ⟨hij, hi⟩
  have key2 : ∀ J : Finset V, i ∉ J → j ∉ J →
      (∏ _v ∈ J, lamc d) *
          (∏ k ∈ (X.erase j).erase i, (1 + u k * AH.Xsp (d := d) J (some k))) * (bi * bj) =
        Pb * ∏ v ∈ J, a v := by
    intro J hiJ hjJ
    have hper := lab_rj_perJ hd P l hu J
    rw [← mul_prod_erase _ _ hj, ← mul_prod_erase _ _ hi_er,
      lab_rj_Xsp_not_mem hd hiJ, lab_rj_Xsp_not_mem hd hjJ] at hper
    have hbi_def : 1 + u i * (1 / ((d : ℝ) - 1)) = bi := by unfold bi labB; ring
    have hbj_def : 1 + u j * (1 / ((d : ℝ) - 1)) = bj := by unfold bj labB; ring
    rw [hbi_def, hbj_def] at hper
    linear_combination hper
  have hRins_i : ∀ J : Finset V,
      ∏ k ∈ (X.erase j).erase i, (1 + u k * AH.Xsp (d := d) (insert i J) (some k)) =
        ∏ k ∈ (X.erase j).erase i, (1 + u k * AH.Xsp (d := d) J (some k)) := by
    intro J
    refine prod_congr rfl fun k hk => ?_
    have hki := ne_of_mem_erase hk
    rw [lab_rj_Xsp_eq, lab_rj_Xsp_eq]
    simp [mem_insert, hki]
  have hRins_j : ∀ J : Finset V,
      ∏ k ∈ (X.erase j).erase i, (1 + u k * AH.Xsp (d := d) (insert j J) (some k)) =
        ∏ k ∈ (X.erase j).erase i, (1 + u k * AH.Xsp (d := d) J (some k)) := by
    intro J
    refine prod_congr rfl fun k hk => ?_
    have hkj := ne_of_mem_erase (mem_of_mem_erase hk)
    rw [lab_rj_Xsp_eq, lab_rj_Xsp_eq]
    simp [mem_insert, hkj]
  set g : Finset V → ℝ := fun J =>
    (∏ _v ∈ J, lamc d) * (AH.Xsp (d := d) J (some i) * AH.Xsp (d := d) J (some j) *
      ∏ k ∈ (X.erase j).erase i, (1 + u k * AH.Xsp (d := d) J (some k))) * (bi * bj)
  rw [sum_mul]
  change ∑ J ∈ indepSets P.GS E, g J = _
  rw [← sum_filter_add_sum_filter_not _ (fun J => i ∈ J), SCClock.sum_filter_mem_eq hiE,
    lab_rj_filter_not_mem]
  have hj_er : j ∈ E.erase i := mem_erase.2 ⟨Ne.symm hij, hjE⟩
  have h0 : ∑ J ∈ indepSets P.GS (E.erase i), g J =
      e * (-(lamc d)) * (Pb * SCClock.Zw P.GS a ((delN P.GS E j).erase i)) +
        e * e * (Pb * SCClock.Zw P.GS a ((E.erase i).erase j)) := by
    rw [← sum_filter_add_sum_filter_not _ (fun J => j ∈ J), SCClock.sum_filter_mem_eq hj_er,
      lab_rj_filter_not_mem, lab_rj_delN_erase]
    congr 1
    · rw [SCClock.Zw, mul_sum, mul_sum]
      refine sum_congr rfl fun J hJ => ?_
      have hiJ : i ∉ J := fun h => notMem_erase i _ ((SCClock.mem_indepSets.1 hJ).1 h)
      have hjJ : j ∉ J := fun h => by
        have := mem_of_mem_erase ((SCClock.mem_indepSets.1 hJ).1 h)
        unfold delN at this
        exact (mem_erase.1 (mem_filter.1 this).1).1 rfl
      have hi_ins : i ∉ insert j J := by simp [mem_insert, hij, hiJ]
      simp only [g]
      rw [prod_insert hjJ, lab_rj_Xsp_not_mem hd hi_ins, lab_rj_Xsp_mem (mem_insert_self j J),
        hRins_j J]
      linear_combination (e * -(lamc d)) * key2 J hiJ hjJ
    · rw [SCClock.Zw, mul_sum, mul_sum]
      refine sum_congr rfl fun J hJ => ?_
      have hjJ : j ∉ J := fun h => notMem_erase j _ ((SCClock.mem_indepSets.1 hJ).1 h)
      have hiJ : i ∉ J := fun h => notMem_erase i _ (mem_of_mem_erase ((SCClock.mem_indepSets.1 hJ).1 h))
      simp only [g]
      rw [lab_rj_Xsp_not_mem hd hiJ, lab_rj_Xsp_not_mem hd hjJ]
      linear_combination (e * e) * key2 J hiJ hjJ
  have h10_fn : ∀ J ∈ indepSets P.GS ((delN P.GS E i).erase j),
      g (insert i J) = (-(lamc d)) * e * (Pb * ∏ v ∈ J, a v) := by
    intro J hJ
    have hjJ : j ∉ J := fun h => notMem_erase j _ ((SCClock.mem_indepSets.1 hJ).1 h)
    have hiJ : i ∉ J := fun h => by
      have := mem_of_mem_erase ((SCClock.mem_indepSets.1 hJ).1 h)
      unfold delN at this
      exact (mem_erase.1 (mem_filter.1 this).1).1 rfl
    have hj_ins : j ∉ insert i J := by simp [mem_insert, Ne.symm hij, hjJ]
    simp only [g]
    rw [prod_insert hiJ, lab_rj_Xsp_mem (mem_insert_self i J), lab_rj_Xsp_not_mem hd hj_ins,
      hRins_i J]
    linear_combination (-(lamc d) * e) * key2 J hiJ hjJ
  have h1 : ∑ J ∈ indepSets P.GS (delN P.GS E i), g (insert i J) =
      (-(lamc d)) * (-(lamc d)) *
          (Pb * (if P.GS.Adj i j then 0 else SCClock.Zw P.GS a (delN P.GS (delN P.GS E i) j))) +
        (-(lamc d)) * e * (Pb * SCClock.Zw P.GS a ((delN P.GS E i).erase j)) := by
    by_cases hadj : P.GS.Adj i j
    · have hj_not : j ∉ delN P.GS E i := by simp [delN, hadj]
      rw [if_pos hadj, erase_eq_of_notMem hj_not, mul_zero, mul_zero, zero_add,
        SCClock.Zw, mul_sum, mul_sum]
      refine sum_congr rfl fun J hJ => ?_
      have hJ' : J ∈ indepSets P.GS ((delN P.GS E i).erase j) := by
        rwa [erase_eq_of_notMem hj_not]
      exact h10_fn J hJ'
    · have hj_del : j ∈ delN P.GS E i := by simp [delN, hjE, Ne.symm hij, hadj]
      rw [if_neg hadj, ← sum_filter_add_sum_filter_not _ (fun J => j ∈ J),
        SCClock.sum_filter_mem_eq hj_del, lab_rj_filter_not_mem]
      refine congrArg₂ (fun a b : ℝ => a + b) ?_ ?_
      · rw [SCClock.Zw, mul_sum, mul_sum]
        refine sum_congr rfl fun J hJ => ?_
        have hJ_sub := (SCClock.mem_indepSets.1 hJ).1
        have hjJ : j ∉ J := fun h => by
          have := hJ_sub h
          unfold delN at this
          exact (mem_erase.1 (mem_filter.1 this).1).1 rfl
        have hiJ : i ∉ J := fun h => by
          have := hJ_sub h
          unfold delN at this
          have := mem_of_mem_erase (mem_filter.1 this).1
          exact (mem_erase.1 (mem_filter.1 this).1).1 rfl
        have hi_ins : i ∉ insert j J := by simp [mem_insert, hij, hiJ]
        have hj_in : j ∈ insert i (insert j J) := mem_insert_of_mem (mem_insert_self j J)
        simp only [g]
        rw [prod_insert hi_ins, prod_insert hjJ,
          lab_rj_Xsp_mem (mem_insert_self i _), lab_rj_Xsp_mem hj_in, hRins_i _, hRins_j J]
        linear_combination (-(lamc d) * -(lamc d)) * key2 J hiJ hjJ
      · rw [SCClock.Zw, mul_sum, mul_sum]
        exact sum_congr rfl h10_fn
  rw [h1, h0]
  ring

/-- Closing field identity for the off-diagonal label Hessian (`proof/scores.md:19`). -/
theorem lab_rj_hess_alg {dd lam ui uj bi bj Pb Z0 Z Zi Zj Zij : ℝ}
    (he : dd - 1 ≠ 0) (hbi : bi ≠ 0) (hbj : bj ≠ 0) (hPb : Pb ≠ 0) (hZ0 : Z0 ≠ 0) (hZ : Z ≠ 0)
    (hui : ui = (dd - 1) * (bi - 1)) (huj : uj = (dd - 1) * (bj - 1)) :
    (Pb *
        (1 / (dd - 1) * (1 / (dd - 1)) *
            (Z - lam * (1 - ui) / bi * Zi - lam * (1 - uj) / bj * Zj +
              lam * (1 - ui) / bi * (lam * (1 - uj) / bj) * Zij) +
          1 / (dd - 1) * (-lam) * (Zj - lam * (1 - ui) / bi * Zij) +
          (-lam) * (1 / (dd - 1)) * (Zi - lam * (1 - uj) / bj * Zij) +
          (-lam) * (-lam) * Zij) /
        (bi * bj)) / Z0 / (Pb * Z / Z0) -
      (1 / (dd - 1) / bi + -(lam * (dd / (dd - 1))) / bi ^ 2 * (Zi / Z)) *
        (1 / (dd - 1) / bj + -(lam * (dd / (dd - 1))) / bj ^ 2 * (Zj / Z)) =
      -(lam * (dd / (dd - 1))) / bi ^ 2 * (-(lam * (dd / (dd - 1))) / bj ^ 2) *
        ((Zij * Z - Zi * Zj) / Z ^ 2) := by
  subst hui
  subst huj
  field_simp
  ring

end hessEq

/-- Direct proof of `LabHessEqStmt d` (`SCScoresNodes.lean:89`, `proof/scores.md:19`). -/
theorem lab_rj_hess_eq {d : ℕ} (hd : 2 ≤ d) : LabHessEqStmt d := by
  intro V _ _ P l u hu i hi j hj hij
  set X := SCForest.exX P l
  set E := SCClkRows.extV P l
  set a := labAct P l u
  have hiE : i ∈ E := SCClkHard.L.root_mem_extV hi
  have hjE : j ∈ E := SCClkHard.L.root_mem_extV hj
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have he : (d : ℝ) - 1 ≠ 0 := ne_of_gt (by linarith)
  have hbi : labB d (u i) ≠ 0 :=
    (lt_of_lt_of_le one_pos (lab_rj_one_le_labB hd (hu i hi).1)).ne'
  have hbj : labB d (u j) ≠ 0 :=
    (lt_of_lt_of_le one_pos (lab_rj_one_le_labB hd (hu j hj).1)).ne'
  have hPb : (∏ k ∈ X, labB d (u k)) ≠ 0 :=
    (prod_pos fun k hk => lt_of_lt_of_le one_pos (lab_rj_one_le_labB hd (hu k hk).1)).ne'
  have hZ0 : SCClock.Zw P.GS (fun _ => lamc d) E ≠ 0 :=
    (SCClock.Zw_pos (fun _ => (lamc_pos hd).le) _).ne'
  have hZ : SCClock.Zw P.GS a E ≠ 0 :=
    (SCClock.Zw_pos (fun v => (SCClkHard.L.labAct_nonneg_le hd hu v).1) _).ne'
  have hai : a i = lamc d * (1 - u i) / labB d (u i) := by unfold a labAct; rw [if_pos hi]
  have haj : a j = lamc d * (1 - u j) / labB d (u j) := by unfold a labAct; rw [if_pos hj]
  have hui : u i = ((d : ℝ) - 1) * (labB d (u i) - 1) := by unfold labB; field_simp; ring
  have huj : u j = ((d : ℝ) - 1) * (labB d (u j) - 1) := by unfold labB; field_simp; ring
  have hdel_ij := lab_rj_Zw_delN_erase P.GS a hjE hij
  have hdel_ji := lab_rj_Zw_delN_erase P.GS a hiE (Ne.symm hij)
  have hsymm : (if P.GS.Adj j i then (0 : ℝ) else SCClock.Zw P.GS a (delN P.GS (delN P.GS E j) i)) =
      (if P.GS.Adj i j then 0 else SCClock.Zw P.GS a (delN P.GS (delN P.GS E i) j)) := by
    by_cases hadj : P.GS.Adj i j
    · rw [if_pos hadj, if_pos hadj.symm]
    · rw [if_neg hadj, if_neg (fun h => hadj h.symm), SCClkRows.N.delN_comm P.GS E j i]
  rw [hsymm] at hdel_ji
  have her_ij := lab_rj_Zw_erase_erase P.GS a hiE hjE hij
  unfold maH maT SCClkRows.ncov
  rw [if_neg hij, if_pos ⟨hiE, hjE, hij⟩, lab_rj_maDer_two P l u hi hj hij,
    lab_rj_N2 hd P l hu hi hj hij, lab_rj_F hd P l hu, lab_rj_z_eq hd P l hu hi,
    lab_rj_z_eq hd P l hu hj]
  change _ - _ = labActD d (u i) * labActD d (u j) * _
  unfold labActD
  rw [her_ij, hdel_ji, hdel_ij, hai, haj]
  exact lab_rj_hess_alg he hbi hbj hPb hZ0 hZ hui huj

end N

/-- Frozen node `lab_rj` in the skeleton namespace (`SCScoresNodes.lean:101`, `proof/scores.md:20`). -/
theorem lab_rj_proof {d : ℕ} (hd : 2 ≤ d) : LabRjStmt d :=
  N.lab_rj hd (N.lab_rj_hess_eq hd)

end SCScores
end CritFPTAS
