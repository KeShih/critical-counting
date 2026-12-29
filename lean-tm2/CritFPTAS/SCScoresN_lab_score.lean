import CritFPTAS.SCScoresSubDefs
import CritFPTAS.SCClkHardLib
import CritFPTAS.SCClkRowsRd

/-!
# SC-SCORES node `lab_score` (proof; obligation `scclkhard`, round 1)

Proves the frozen statement `SCScores.LabScoreStmt d` (`SCScoresDefs.lean`, frozen sha256
`39cf4de5a63d4dfd6524e2d25e1cd8de0fdd055ebfe40c5ca64d0f5f3b4bb6ab`; node `lab_score` of
`SCScoresNodes.lean`, frozen sha256
`d3b0ca860bbff2beed3ae010f97da5d36b711c632eba55ac42bb074f00a688c3`) from the shared sub-node
`lab_repr` (`SCScores.LabReprStmt d`, `SCScoresSubDefs.lean`, frozen sha256
`3d22a5d15823e17b8f0ab709e064d2bfaa3973789e0f306408aab90b7724ed90`; theorem `lab_repr` of
`SCScoresSubNodes.lean`), taken as the explicit hypothesis `H_lab_repr` (`may_assume`).

Source: scores.md: "The activity score is the vacancy probability on the closed neighborhood and is
at most one", whence `‖z‖_∞ ≤ C`. By `lab_repr` (b),
`z_i(u) = (1/(d−1))/b_i + a_i′(u_i) · Zw(a(u); V(H) − N[i]) / Zw(a(u); V(H))`. On the cube
`b_i ≥ 1`, the activities `a(u)` are nonnegative, so the vacancy ratio lies in `[0,1]`
(`delN ⊆ V(H)`), and `|a_i′| = λ_c·(d/(d−1))/b_i² ≤ λ_c·d/(d−1)`. Hence
`|z_i(u)| ≤ 1/(d−1) + λ_c·d/(d−1)`, a constant depending on `d` only.

Imports only sorry-free modules (design report §11.3): `SCScoresSubDefs`, the shared helper module
`SCClkHardLib` (for `SCClkHard.L.labAct_nonneg_le`), and the root module `SCClkRowsRd` (for
`SCClkRows.NP.rd_Zw_mono`).

Reused: `SCClkHard.L.labAct_nonneg_le` (activities in `[0, λ_c]` on the cube),
`SCClkRows.NP.rd_Zw_mono` (monotonicity of `Zw` in the vertex set), `SCClock.Zw_pos`,
`CritFPTAS.lamc_pos`, `Finset.filter_subset`, `Finset.erase_subset`, Mathlib `abs_add_le`, `abs_mul`,
`div_le_one_of_le₀`, `div_le_self`, `one_le_pow₀`.
-/

set_option linter.unusedSectionVars false

noncomputable section

namespace CritFPTAS.SCScores.N

open Finset

/-- On the cube `b(u_i) = 1 + u_i/(d−1) ≥ 1`. -/
theorem lab_score_labB_ge_one {d : ℕ} (hd : 2 ≤ d) {x : ℝ} (hx : 0 ≤ x) : 1 ≤ labB d x := by
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  unfold labB
  have := div_nonneg hx hd1.le
  linarith

/-- `|a′(x)| ≤ λ_c·d/(d−1)` for `x ≥ 0`. -/
theorem lab_score_abs_labActD_le {d : ℕ} (hd : 2 ≤ d) {x : ℝ} (hx : 0 ≤ x) :
    |labActD d x| ≤ lamc d * ((d : ℝ) / ((d : ℝ) - 1)) := by
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  have hK : 0 ≤ lamc d * ((d : ℝ) / ((d : ℝ) - 1)) :=
    mul_nonneg (lamc_pos hd).le (div_nonneg (by linarith) hd1.le)
  have hB := lab_score_labB_ge_one hd hx
  have hB0 : 0 < labB d x := lt_of_lt_of_le one_pos hB
  unfold labActD
  rw [abs_div, abs_neg, abs_of_nonneg hK, abs_of_pos (pow_pos hB0 2)]
  exact div_le_self hK (one_le_pow₀ hB)

/-- **lab_score** (frozen `LabScoreStmt`), from the shared sub-node `lab_repr` (frozen
`LabReprStmt`); signature exactly `PlanSig.lab_score` (design report §11.3). scores.md: "The activity
score is the vacancy probability on the closed neighborhood and is at most one." -/
theorem lab_score {d : ℕ} (hd : 2 ≤ d) (H_lab_repr : _root_.CritFPTAS.SCScores.LabReprStmt d) :
    LabScoreStmt d := by
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  have hK : 0 ≤ lamc d * ((d : ℝ) / ((d : ℝ) - 1)) :=
    mul_nonneg (lamc_pos hd).le (div_nonneg (by linarith) hd1.le)
  have hc1 : 0 ≤ 1 / ((d : ℝ) - 1) := div_nonneg zero_le_one hd1.le
  refine ⟨1 / ((d : ℝ) - 1) + lamc d * ((d : ℝ) / ((d : ℝ) - 1)), add_nonneg hc1 hK, ?_⟩
  intro V _ _ P l u hu i hi
  obtain ⟨-, hz⟩ := H_lab_repr V P l u hu
  rw [hz i hi]
  obtain ⟨hu0, -⟩ := hu i hi
  have hB := lab_score_labB_ge_one hd hu0
  have hB0 : 0 < labB d (u i) := lt_of_lt_of_le one_pos hB
  have hact : ∀ v, 0 ≤ labAct P l u v := fun v => (SCClkHard.L.labAct_nonneg_le hd hu v).1
  have hsub : delN P.GS (SCClkRows.extV P l) i ⊆ SCClkRows.extV P l := by
    intro x hx
    unfold delN at hx
    exact Finset.erase_subset _ _ (Finset.filter_subset _ _ hx)
  have hr0 : 0 ≤ SCClock.Zw P.GS (labAct P l u) (delN P.GS (SCClkRows.extV P l) i) /
      SCClock.Zw P.GS (labAct P l u) (SCClkRows.extV P l) :=
    div_nonneg (SCClock.Zw_pos hact _).le (SCClock.Zw_pos hact _).le
  have hr1 : SCClock.Zw P.GS (labAct P l u) (delN P.GS (SCClkRows.extV P l) i) /
      SCClock.Zw P.GS (labAct P l u) (SCClkRows.extV P l) ≤ 1 :=
    div_le_one_of_le₀ (SCClkRows.NP.rd_Zw_mono P.GS hact hsub) (SCClock.Zw_pos hact _).le
  have h1 : |1 / ((d : ℝ) - 1) / labB d (u i)| ≤ 1 / ((d : ℝ) - 1) := by
    rw [abs_of_nonneg (div_nonneg hc1 hB0.le)]
    exact div_le_self hc1 hB
  have h2 := lab_score_abs_labActD_le hd hu0
  calc |1 / ((d : ℝ) - 1) / labB d (u i) + labActD d (u i) *
          (SCClock.Zw P.GS (labAct P l u) (delN P.GS (SCClkRows.extV P l) i) /
            SCClock.Zw P.GS (labAct P l u) (SCClkRows.extV P l))|
        ≤ |1 / ((d : ℝ) - 1) / labB d (u i)| + |labActD d (u i) *
          (SCClock.Zw P.GS (labAct P l u) (delN P.GS (SCClkRows.extV P l) i) /
            SCClock.Zw P.GS (labAct P l u) (SCClkRows.extV P l))| := abs_add_le _ _
    _ = |1 / ((d : ℝ) - 1) / labB d (u i)| + |labActD d (u i)| *
          (SCClock.Zw P.GS (labAct P l u) (delN P.GS (SCClkRows.extV P l) i) /
            SCClock.Zw P.GS (labAct P l u) (SCClkRows.extV P l)) := by
        rw [abs_mul, abs_of_nonneg hr0]
    _ ≤ 1 / ((d : ℝ) - 1) + lamc d * ((d : ℝ) / ((d : ℝ) - 1)) * 1 :=
        add_le_add h1 (mul_le_mul h2 hr1 hr0 hK)
    _ = 1 / ((d : ℝ) - 1) + lamc d * ((d : ℝ) / ((d : ℝ) - 1)) := by rw [mul_one]

/-- The node lemma under the name of the prover task (`lab_score_proof`); same statement as
`N.lab_score`. -/
theorem lab_score_proof {d : ℕ} (hd : 2 ≤ d) (H_lab_repr : _root_.CritFPTAS.SCScores.LabReprStmt d) :
    LabScoreStmt d :=
  lab_score hd H_lab_repr

end CritFPTAS.SCScores.N
