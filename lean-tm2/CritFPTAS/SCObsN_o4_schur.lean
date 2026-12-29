import CritFPTAS.SCObsDefsPlan

/-!
# SC-OBS (obligation `scobs`): node `o4_schur` (node file, sorry-free)

Frozen statement: `CritFPTAS.SCObs.o4_schur : O4SchurStmt` (`lean/CritFPTAS/SCObsSubNodes.lean:61`;
proposition `O4SchurStmt`, `lean/CritFPTAS/SCObsDefsPlan.lean:232`); report
`formalization/reports/SCOBS-design.md` §11.3 (node table, hint) and §12.o4_schur.
May assume: `o4_pin`, entering as the explicit hypothesis `H_o4_pin : O4PinStmt` (proposition of
the sorry-free `SCObsDefsPlan.lean:220`); only its first conjunct (the pinning identity
`p_z u_i^z = Cov(σ_i, σ_z)`) is used.

**Source** (observations.md §2): "The covariance bound now follows from symmetry and the Schur test
with test vector `√w` on the positive coordinates."

**Proof.** Write `C_{ij} = Cov(σ_i, σ_j)` and `p_i = P(σ_i = 1) ∈ [0,1]`.
* Rows: `o4_pin` (1) at `z := i` gives `C_{ji} = p_i u_j^i`, hence
  `Σ_j w_j |C_{ji}| = p_i Σ_j w_j |u_j^i| ≤ Σ_j w_j |u_j^i| ≤ C₁` (`p_i ≤ 1`, the sum is `≥ 0`);
  by the symmetry `C_{ij} = C_{ji}` also `Σ_j w_j |C_{ij}| ≤ C₁`.
* Schur test: `(√w_i x_i)(√w_j x_j) C_{ij} ≤ ½(x_i² w_j + x_j² w_i)|C_{ij}|` (AM-GM), and summing,
  `Σ_{ij} ≤ ½Σ_i x_i² Σ_j w_j|C_{ij}| + ½Σ_j x_j² Σ_i w_i|C_{ij}| ≤ C₁ Σ_i x_i²`.

Main theorem `CritFPTAS.SCObs.N.o4_schur` (§11.2 convention); `N.o4_schur_proof` is the same theorem
under the name requested by the prover task. Both have the type
`O4PinStmt → O4SchurStmt`.

Reuse (exact names): `CritFPTAS.SCClock.Zw_pos`, `CritFPTAS.SCClock.Zw`, `CritFPTAS.SCClock.hcE`,
`CritFPTAS.SCClock.hcCov`, `CritFPTAS.SCClock.occ` (root `SCClockHC`); the occupancy-in-`[0,1]`
argument is the `hocc01` block of `N.lr_terminal` (`SCObsN_done.lean:363`), restated as a lemma;
Mathlib `Real.mul_self_sqrt`, `Finset.sum_comm`, `Finset.mul_sum`, `Finset.sum_mul`,
`Finset.sum_add_distrib`, `mul_le_of_le_one_left`, `abs_mul`, `abs_of_nonneg`, `abs_le`.
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace CritFPTAS.SCObs.N

open Finset SimpleGraph Walks SCGreen SCClock

/-- Helper: occupancies lie in `[0,1]` at nonnegative activities (the `hocc01` block of
`N.lr_terminal`, `SCObsN_done.lean:363`, as a lemma). -/
theorem o4_schur_hcOcc_mem {V : Type} [Fintype V] [DecidableEq V] (H : SimpleGraph V)
    [DecidableRel H.Adj] {b : V → ℝ} (hb : ∀ v, 0 ≤ b v) (T : Finset V) (i : V) :
    0 ≤ hcOcc H b T i ∧ hcOcc H b T i ≤ 1 := by
  unfold hcOcc hcE
  have hZ := Zw_pos (G := H) hb T
  have hn0 : 0 ≤ ∑ J ∈ indepSets H T, (∏ v ∈ J, b v) * SCClock.occ i J :=
    sum_nonneg fun J _ =>
      mul_nonneg (prod_nonneg fun v _ => hb v) (by unfold SCClock.occ; split_ifs <;> norm_num)
  have hn1 : ∑ J ∈ indepSets H T, (∏ v ∈ J, b v) * SCClock.occ i J ≤ Zw H b T := by
    unfold Zw
    refine sum_le_sum fun J _ => ?_
    have h0 := prod_nonneg (s := J) fun v _ => hb v
    unfold SCClock.occ; split_ifs <;> nlinarith
  exact ⟨div_nonneg hn0 hZ.le, (div_le_one hZ).mpr hn1⟩

/-- Helper: symmetry of the covariance. -/
theorem o4_schur_hcCov_comm {V : Type} [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (b : V → ℝ) (T : Finset V) (f g : Finset V → ℝ) :
    hcCov H b T f g = hcCov H b T g f := by
  unfold hcCov
  rw [show (fun J => f J * g J) = (fun J => g J * f J) from funext fun J => mul_comm _ _,
    mul_comm (hcE H b T f)]

/-- Helper (AM-GM): `|(√a x)(√c y)| ≤ (x² c + y² a)/2` for `a, c ≥ 0`. -/
theorem o4_schur_amgm {a c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (x y : ℝ) :
    |(Real.sqrt a * x) * (Real.sqrt c * y)| ≤ (x ^ 2 * c + y ^ 2 * a) / 2 := by
  have e1 : (Real.sqrt c * x - Real.sqrt a * y) ^ 2 = (Real.sqrt c * Real.sqrt c) * x ^ 2 -
      2 * ((Real.sqrt a * x) * (Real.sqrt c * y)) + (Real.sqrt a * Real.sqrt a) * y ^ 2 := by ring
  have e2 : (Real.sqrt c * x + Real.sqrt a * y) ^ 2 = (Real.sqrt c * Real.sqrt c) * x ^ 2 +
      2 * ((Real.sqrt a * x) * (Real.sqrt c * y)) + (Real.sqrt a * Real.sqrt a) * y ^ 2 := by ring
  rw [Real.mul_self_sqrt hc, Real.mul_self_sqrt ha] at e1 e2
  have s1 := sq_nonneg (Real.sqrt c * x - Real.sqrt a * y)
  have s2 := sq_nonneg (Real.sqrt c * x + Real.sqrt a * y)
  rw [abs_le]
  constructor <;> nlinarith

/-- **O4-SCHUR** (observations.md §2: "The covariance bound now follows from symmetry and the Schur
test with test vector `√w` on the positive coordinates"), from **O4-PIN** (1). -/
theorem o4_schur (H_o4_pin : O4PinStmt) : O4SchurStmt := by
  intro V _ _ H _ b T w C₁ hb hw hrow x
  set C : V → V → ℝ := fun i j => hcCov H b T (occ i) (occ j) with hC
  -- column sums: `Σ_j w_j |C_{ji}| = p_i Σ_j w_j |u_j^i| ≤ C₁`
  have hcol : ∀ i, ∑ j, w j * |C j i| ≤ C₁ := by
    intro i
    have hp := o4_schur_hcOcc_mem H hb T i
    have hS0 : 0 ≤ ∑ j, w j * |inflObs H b T i j| :=
      sum_nonneg fun j _ => mul_nonneg (hw j) (abs_nonneg _)
    calc ∑ j, w j * |C j i| = hcOcc H b T i * ∑ j, w j * |inflObs H b T i j| := by
          rw [mul_sum]
          refine sum_congr rfl fun j _ => ?_
          simp only [hC]
          rw [← (H_o4_pin H b hb T i j).1, abs_mul, abs_of_nonneg hp.1]
          ring
      _ ≤ ∑ j, w j * |inflObs H b T i j| := mul_le_of_le_one_left hS0 hp.2
      _ ≤ C₁ := hrow i
  -- symmetry gives the row sums
  have hsymm : ∀ i j, C i j = C j i := fun i j => o4_schur_hcCov_comm H b T (occ i) (occ j)
  have hrowC : ∀ i, ∑ j, w j * |C i j| ≤ C₁ := by
    intro i
    calc ∑ j, w j * |C i j| = ∑ j, w j * |C j i| :=
          sum_congr rfl fun j _ => by rw [hsymm]
      _ ≤ C₁ := hcol i
  -- the Schur test
  calc ∑ i, ∑ j, (Real.sqrt (w i) * x i) * (Real.sqrt (w j) * x j) * hcCov H b T (occ i) (occ j)
      ≤ ∑ i, ∑ j, ((1 / 2) * (x i ^ 2 * (w j * |C i j|)) +
          (1 / 2) * (x j ^ 2 * (w i * |C i j|))) := by
        refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
        have hab := o4_schur_amgm (hw i) (hw j) (x i) (x j)
        calc (Real.sqrt (w i) * x i) * (Real.sqrt (w j) * x j) * hcCov H b T (occ i) (occ j)
            ≤ |(Real.sqrt (w i) * x i) * (Real.sqrt (w j) * x j)| * |C i j| := by
              rw [← abs_mul]; exact le_abs_self _
          _ ≤ ((x i ^ 2 * w j + x j ^ 2 * w i) / 2) * |C i j| :=
              mul_le_mul_of_nonneg_right hab (abs_nonneg _)
          _ = _ := by ring
    _ = (1 / 2) * ∑ i, x i ^ 2 * ∑ j, w j * |C i j| +
          (1 / 2) * ∑ j, x j ^ 2 * ∑ i, w i * |C i j| := by
        rw [sum_congr rfl fun i _ => sum_add_distrib, sum_add_distrib]
        congr 1
        · rw [mul_sum]
          refine sum_congr rfl fun i _ => ?_
          rw [mul_sum, mul_sum]
        · rw [sum_comm, mul_sum]
          refine sum_congr rfl fun j _ => ?_
          rw [mul_sum, mul_sum]
    _ ≤ (1 / 2) * ∑ i, x i ^ 2 * C₁ + (1 / 2) * ∑ j, x j ^ 2 * C₁ := by
        gcongr with i _ j _
        · exact hrowC i
        · exact hcol j
    _ = C₁ * ∑ i, x i ^ 2 := by
        rw [← sum_mul]
        ring

/-- The node theorem under the name requested by the prover task (same type as `N.o4_schur`). -/
theorem o4_schur_proof (H_o4_pin : O4PinStmt) : O4SchurStmt :=
  o4_schur H_o4_pin

end CritFPTAS.SCObs.N
