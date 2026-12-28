import CritFPTAS.SCScoresDefs

/-!
# SC-SCORES node `lab_pos` (proof; obligation `scclkhard`, round 0)

Proves the frozen statement `SCScores.LabPosStmt d` (`SCScoresDefs.lean`, frozen sha256
`39cf4de5a63d4dfd6524e2d25e1cd8de0fdd055ebfe40c5ca64d0f5f3b4bb6ab`; node `lab_pos` of
`SCScoresNodes.lean`). Imports only the sorry-free definitions module.

Source: scores.tex (eq:F): `F(u) = E_H∏_{i∈X}[1+u_i((1−σ_i)/q−1)]`; each factor is `≥ 1 − u_i ≥ 0`, and
the empty configuration contributes `∏_i (1 + u_i(1/q − 1)) ≥ 1`.

Reused: `SCScores.labF_eq_maEval`, `SCClock.Zw_pos`, `SCClock.empty_mem_indepSets`,
`Finset.single_le_sum`.
-/

set_option linter.unusedSectionVars false

noncomputable section

namespace CritFPTAS.SCScores.N

open Finset

/-- **lab_pos** (frozen `LabPosStmt`). -/
theorem lab_pos {d : ℕ} (hd : 2 ≤ d) : LabPosStmt d := by
  intro V _ _ P l u hu
  rw [← labF_eq_maEval]
  unfold labF SCClock.hcE
  have hlam := lamc_pos hd
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hq0 : 0 < qd d := by unfold qd; exact div_pos (by linarith) (by linarith)
  have hq1 : qd d ≤ 1 := by unfold qd; rw [div_le_one (by linarith)]; linarith
  have hinv : 1 ≤ 1 / qd d := by rw [le_div_iff₀ hq0]; linarith
  have hX : ∀ (J : Finset V) (i : V), -1 ≤ AH.Xsp (d := d) J (some i) := by
    intro J i
    have e : AH.Xsp (d := d) J (some i) = (1 - (if i ∈ J then (1 : ℝ) else 0)) / qd d - 1 := rfl
    rw [e]
    split_ifs
    · simp
    · have : (0 : ℝ) ≤ (1 - 0) / qd d := by rw [sub_zero]; positivity
      linarith
  have hfac : ∀ (J : Finset V), ∀ i ∈ SCForest.exX P l,
      0 ≤ 1 + u i * AH.Xsp (d := d) J (some i) := by
    intro J i hi
    obtain ⟨hu0, hu1⟩ := hu i hi
    have := mul_le_mul_of_nonneg_left (hX J i) hu0
    nlinarith
  have hterm : ∀ J ∈ indepSets P.GS (SCClkRows.extV P l),
      0 ≤ (∏ v ∈ J, (fun _ => lamc d) v) *
        ∏ i ∈ SCForest.exX P l, (1 + u i * AH.Xsp (d := d) J (some i)) :=
    fun J _ => mul_nonneg (Finset.prod_nonneg fun _ _ => hlam.le)
      (Finset.prod_nonneg fun i hi => hfac J i hi)
  have hempty : 0 < (∏ v ∈ (∅ : Finset V), (fun _ => lamc d) v) *
      ∏ i ∈ SCForest.exX P l, (1 + u i * AH.Xsp (d := d) ∅ (some i)) := by
    rw [Finset.prod_empty, one_mul]
    refine Finset.prod_pos fun i hi => ?_
    obtain ⟨hu0, -⟩ := hu i hi
    have h0 : AH.Xsp (d := d) (∅ : Finset V) (some i) = 1 / qd d - 1 := by
      have e : AH.Xsp (d := d) (∅ : Finset V) (some i) =
          (1 - (if i ∈ (∅ : Finset V) then (1 : ℝ) else 0)) / qd d - 1 := rfl
      rw [e]
      simp
    rw [h0]
    have : 0 ≤ u i * (1 / qd d - 1) := mul_nonneg hu0 (by linarith)
    linarith
  refine div_pos ?_ (SCClock.Zw_pos (fun _ => hlam.le) _)
  exact lt_of_lt_of_le hempty
    (Finset.single_le_sum hterm (SCClock.empty_mem_indepSets _))

end CritFPTAS.SCScores.N
