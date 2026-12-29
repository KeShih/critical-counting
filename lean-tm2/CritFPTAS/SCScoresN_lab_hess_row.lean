import CritFPTAS.SCScoresDefs
import CritFPTAS.SCClkHardLib

/-!
# SC-SCORES node `lab_hess_row` (proof; obligation `scclkhard`, round 1)

Proves the frozen statement `SCScores.LabHessRowStmt d` (`SCScoresDefs.lean`, frozen sha256
`39cf4de5a63d4dfd6524e2d25e1cd8de0fdd055ebfe40c5ca64d0f5f3b4bb6ab`; node `lab_hess_row` of
`SCScoresNodes.lean:95`, interface `SCClkRows.CovSumStmt d`, frozen
`frozen/scclkrows/SCClkRowsDefsStmt.lean`, sha256
`a3bc18364e35ddaa3f9c40fa6bbfd4d4f94859c8dc38120d454b5af931c9d118`) from the two frozen node
statements of `may_assume`, taken as explicit hypotheses: `H_lab_score : LabScoreStmt d` and
`H_lab_hess_eq : LabHessEqStmt d` (both in `SCScoresDefs.lean`). The signature is exactly the plan
signature `PlanSig.lab_hess_row` (`plan/nodes.tsv`); `lab_hess_row_proof` is the same theorem under
the name of the prover task.

Source: scores.md: "Use the row and column sums in its §2" (CLOCKS-ROWS covsum; exterior.tex Lemma
`covsum` at radius `a = 0`, the roots `X` lying in `𝓑_0`). For a root `i ∈ X` and `u` in the cube:
* diagonal: `(H₂)_{ii} = −z_i²` (definition `maH`), and `|z_i| ≤ C_s` (`H_lab_score`), so
  `|(H₂)_{ii}| ≤ C_s²`;
* off-diagonal: `(H₂)_{ij} = a′_i a′_j N(i,j)` (`H_lab_hess_eq`) with `N` the normalized covariance on
  `G[V(H)]` at activities `a(u)`; `|a′(x)| = λ_c·(d/(d−1))/b(x)² ≤ K := λ_c·d/(d−1)` since `b ≥ 1` on
  the cube; the model `(V(H), a(u))` is a covrows model (`a(u) ∈ [0, λ_c]`,
  `SCClkHard.L.labAct_nonneg_le`), so covsum at radius `0` (row form, `x = i`) bounds
  `Σ_{j ∈ X∖{i}} |N(i,j)| ≤ Σ_{j ∈ 𝓑_0∖{i}} |N(i,j)| ≤ C_0`.
Hence `Σ_{j∈X} |(H₂)_{ij}| ≤ C_s² + K² C_0`, a constant chosen before all inputs.

Reused: `SCClkHard.L.labAct_nonneg_le` (`SCClkHardLib.lean`), the pattern of
`Check.exX_subset_ballX0` (frozen `scclkrows/ConsumerCheck.scratch.lean`, re-proved here because the
scratch file is not a module), `CritFPTAS.lamc_pos`, Mathlib `Finset.add_sum_erase`,
`Finset.sum_le_sum_of_subset_of_nonneg`, `Finset.erase_subset_erase`, `Finset.mul_sum`,
`div_le_self`, `one_le_pow₀`, `pow_le_pow_left₀`.
-/

set_option linter.unusedSectionVars false

noncomputable section

namespace CritFPTAS.SCScores.N

open Finset

/-- The roots lie in `𝓑_0` (the trivial walk); pattern `Check.exX_subset_ballX0` of the frozen
scclkrows consumer check. -/
theorem lab_hess_row_exX_subset_ballX0 {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}
    (P : DirectedProblem V d) (l : List V) :
    SCForest.exX P l ⊆ SCClkRows.ballX P l 0 := by
  intro i hi
  classical
  simp only [SCClkRows.ballX, mem_filter, mem_univ, true_and]
  exact ⟨i, hi, SimpleGraph.Walk.nil, le_rfl⟩

/-- The constant `K = λ_c·d/(d−1)` bounding `|a′|` on the cube is nonnegative. -/
theorem lab_hess_row_K_nonneg {d : ℕ} (hd : 2 ≤ d) :
    0 ≤ lamc d * ((d : ℝ) / ((d : ℝ) - 1)) := by
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  exact mul_nonneg (lamc_pos hd).le (div_nonneg (by linarith) (by linarith))

/-- `|a′(x)| = λ_c·(d/(d−1))/b(x)² ≤ λ_c·d/(d−1)` for `x ≥ 0` (`b(x) = 1 + x/(d−1) ≥ 1`). -/
theorem lab_hess_row_abs_labActD_le {d : ℕ} (hd : 2 ≤ d) {x : ℝ} (hx : 0 ≤ x) :
    |labActD d x| ≤ lamc d * ((d : ℝ) / ((d : ℝ) - 1)) := by
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  have hK := lab_hess_row_K_nonneg hd
  have hb : 1 ≤ labB d x := by
    unfold labB
    have := div_nonneg hx hd1.le
    linarith
  have hb2 : 1 ≤ labB d x ^ 2 := one_le_pow₀ hb
  unfold labActD
  rw [abs_div, abs_neg, abs_of_nonneg hK, abs_of_pos (by linarith)]
  exact div_le_self hK hb2

/-- **lab_hess_row** (frozen `LabHessRowStmt`; plan signature `PlanSig.lab_hess_row`). scores.md:
"Use the row and column sums in its §2". -/
theorem lab_hess_row {d : ℕ} (hd : 2 ≤ d) (hsum : SCClkRows.CovSumStmt d)
    (H_lab_score : _root_.CritFPTAS.SCScores.LabScoreStmt d)
    (H_lab_hess_eq : _root_.CritFPTAS.SCScores.LabHessEqStmt d) : LabHessRowStmt d := by
  obtain ⟨Cs, hCs, Hs⟩ := H_lab_score
  obtain ⟨Cv, hCv, Hv⟩ := hsum 0
  have hK := lab_hess_row_K_nonneg hd
  refine ⟨Cs ^ 2 + (lamc d * ((d : ℝ) / ((d : ℝ) - 1))) ^ 2 * Cv,
    add_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) hCv), ?_⟩
  intro V _ _ P t w hw u hu i hi
  have hmodel : SCClkRows.IsModel P (SCGreen.barePath P w) (SCClkRows.extV P (SCGreen.barePath P w))
      (labAct P (SCGreen.barePath P w) u) :=
    ⟨subset_rfl, fun v => SCClkHard.L.labAct_nonneg_le hd hu v⟩
  have hrow := (Hv V P t w hw _ _ hmodel).1 i
  rw [← Finset.add_sum_erase _ _ hi]
  have hdiag : |maH (SCForest.exX P (SCGreen.barePath P w)) (labCoef P (SCGreen.barePath P w)) u i i|
      ≤ Cs ^ 2 := by
    unfold maH
    rw [if_pos rfl, abs_neg, abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (Hs V P (SCGreen.barePath P w) u hu i hi) 2
  have hoff : ∑ j ∈ (SCForest.exX P (SCGreen.barePath P w)).erase i,
      |maH (SCForest.exX P (SCGreen.barePath P w)) (labCoef P (SCGreen.barePath P w)) u i j| ≤
        (lamc d * ((d : ℝ) / ((d : ℝ) - 1))) ^ 2 * Cv := by
    calc ∑ j ∈ (SCForest.exX P (SCGreen.barePath P w)).erase i,
          |maH (SCForest.exX P (SCGreen.barePath P w)) (labCoef P (SCGreen.barePath P w)) u i j|
        ≤ ∑ j ∈ (SCForest.exX P (SCGreen.barePath P w)).erase i,
            (lamc d * ((d : ℝ) / ((d : ℝ) - 1))) ^ 2 *
              |SCClkRows.ncov P.GS (labAct P (SCGreen.barePath P w) u)
                (SCClkRows.extV P (SCGreen.barePath P w)) i j| := by
          refine sum_le_sum fun j hj => ?_
          obtain ⟨hji, hjX⟩ := mem_erase.1 hj
          rw [H_lab_hess_eq V P (SCGreen.barePath P w) u hu i hi j hjX (Ne.symm hji), abs_mul,
            abs_mul]
          have h1 := lab_hess_row_abs_labActD_le hd (hu i hi).1
          have h2 := lab_hess_row_abs_labActD_le hd (hu j hjX).1
          have h12 : |labActD d (u i)| * |labActD d (u j)| ≤
              (lamc d * ((d : ℝ) / ((d : ℝ) - 1))) ^ 2 := by
            rw [sq]
            exact mul_le_mul h1 h2 (abs_nonneg _) hK
          exact mul_le_mul_of_nonneg_right h12 (abs_nonneg _)
      _ = (lamc d * ((d : ℝ) / ((d : ℝ) - 1))) ^ 2 *
            ∑ j ∈ (SCForest.exX P (SCGreen.barePath P w)).erase i,
              |SCClkRows.ncov P.GS (labAct P (SCGreen.barePath P w) u)
                (SCClkRows.extV P (SCGreen.barePath P w)) i j| := by
          rw [mul_sum]
      _ ≤ (lamc d * ((d : ℝ) / ((d : ℝ) - 1))) ^ 2 *
            ∑ j ∈ (SCClkRows.ballX P (SCGreen.barePath P w) 0).erase i,
              |SCClkRows.ncov P.GS (labAct P (SCGreen.barePath P w) u)
                (SCClkRows.extV P (SCGreen.barePath P w)) i j| :=
          mul_le_mul_of_nonneg_left
            (sum_le_sum_of_subset_of_nonneg
              (erase_subset_erase i (lab_hess_row_exX_subset_ballX0 P _))
              fun _ _ _ => abs_nonneg _)
            (sq_nonneg _)
      _ ≤ (lamc d * ((d : ℝ) / ((d : ℝ) - 1))) ^ 2 * Cv :=
          mul_le_mul_of_nonneg_left hrow (sq_nonneg _)
  linarith

/-- **lab_hess_row**, under the name of the prover task (the same theorem). -/
theorem lab_hess_row_proof {d : ℕ} (hd : 2 ≤ d) (hsum : SCClkRows.CovSumStmt d)
    (H_lab_score : _root_.CritFPTAS.SCScores.LabScoreStmt d)
    (H_lab_hess_eq : _root_.CritFPTAS.SCScores.LabHessEqStmt d) : LabHessRowStmt d :=
  lab_hess_row hd hsum H_lab_score H_lab_hess_eq

end CritFPTAS.SCScores.N
