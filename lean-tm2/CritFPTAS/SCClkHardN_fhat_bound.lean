import CritFPTAS.SCClkHardDefs

/-!
# CLOCKS-HARD node `fhat_bound` (proof; obligation `scclkhard`, round 0)

Proves the frozen statement `SCClkHard.FHatBoundStmt d` (`SCClkHardDefs.lean`, frozen sha256
`97f3f8a2960432259d41bd8377f6d143664dd137fe081fed99a1b5dc7afea8a8`; node `fhat_bound` of
`SCClkHardNodes.lean`). Imports only the sorry-free definitions module.

Source: clocks.md §10.2, "This is bounded by a constant depending on `α,d`."

Reused: `DirectedProblem.GS_degree_le`, `SimpleGraph.card_neighborFinset_eq_degree`,
`Finset.abs_prod`, `Finset.prod_le_prod₀`, `pow_le_pow_right₀`, `one_le_pow₀`, `div_le_self`,
`abs_add_le`.
-/

set_option linter.unusedSectionVars false

noncomputable section

namespace CritFPTAS.SCClkHard.N

open Finset SCScores

/-- `|B_i| ≤ d + 2`: `B_i = N_H[i]` and `H ≤ G[S]` has maximum degree `≤ d + 1`. -/
theorem card_nbH_le {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ} (P : DirectedProblem V d)
    (l : List V) (i : V) : (SCClkRows.nbH P l i).card ≤ d + 2 := by
  unfold SCClkRows.nbH
  refine (Finset.card_insert_le _ _).trans ?_
  have hsub : (SCForest.exH P l).neighborFinset i ⊆ P.GS.neighborFinset i := by
    intro v hv
    rw [SimpleGraph.mem_neighborFinset] at hv ⊢
    exact (show P.GS.Adj i v ∧ _ from hv).1
  have h1 := Finset.card_le_card hsub
  have h2 : (P.GS.neighborFinset i).card = P.GS.degree i :=
    SimpleGraph.card_neighborFinset_eq_degree _ _
  have := P.GS_degree_le i
  omega

/-- **fhat_bound** (frozen `FHatBoundStmt`). -/
theorem fhat_bound {d : ℕ} (hd : 2 ≤ d) : FHatBoundStmt d := by
  intro V _ _ P l u hu pK hpK _ i hi A
  have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hlam := (lamc_pos hd).le
  obtain ⟨hu0, -⟩ := hu i hi
  have hb1 : 1 ≤ labB d (u i) := by
    unfold labB
    have := div_nonneg hu0 hd1.le
    linarith
  have hb0 : 0 < labB d (u i) := by linarith
  have hinv : 0 ≤ 1 / pK := by positivity
  have hK1 : 1 ≤ 1 + 1 / pK := by linarith
  have hfac : ∀ v ∈ SCClkRows.nbH P l i,
      |1 - (if v ∈ A then (1 : ℝ) else 0) / pK| ≤ 1 + 1 / pK := by
    intro v _
    split_ifs
    · exact abs_le.mpr ⟨by linarith, by linarith⟩
    · rw [zero_div, sub_zero, abs_one]; exact hK1
  have hprod : |∏ v ∈ SCClkRows.nbH P l i, (1 - (if v ∈ A then (1 : ℝ) else 0) / pK)| ≤
      (1 + 1 / pK) ^ (d + 2) := by
    rw [Finset.abs_prod]
    calc ∏ v ∈ SCClkRows.nbH P l i, |1 - (if v ∈ A then (1 : ℝ) else 0) / pK|
        ≤ ∏ _v ∈ SCClkRows.nbH P l i, (1 + 1 / pK) :=
          Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) hfac
      _ = (1 + 1 / pK) ^ (SCClkRows.nbH P l i).card := Finset.prod_const _
      _ ≤ (1 + 1 / pK) ^ (d + 2) := pow_le_pow_right₀ hK1 (card_nbH_le P l i)
  have h1 : |1 / ((d : ℝ) - 1) / labB d (u i)| ≤ 1 / ((d : ℝ) - 1) := by
    rw [abs_of_nonneg (by positivity)]
    exact div_le_self (by positivity) hb1
  have h2 : |labActD d (u i)| ≤ lamc d * ((d : ℝ) / ((d : ℝ) - 1)) := by
    unfold labActD
    have hc : 0 ≤ lamc d * ((d : ℝ) / ((d : ℝ) - 1)) := by positivity
    rw [abs_div, abs_neg, abs_of_nonneg hc, abs_of_pos (by positivity)]
    exact div_le_self hc (one_le_pow₀ hb1)
  unfold fHat
  calc |1 / ((d : ℝ) - 1) / labB d (u i) +
        labActD d (u i) * ∏ v ∈ SCClkRows.nbH P l i, (1 - (if v ∈ A then 1 else 0) / pK)|
      ≤ |1 / ((d : ℝ) - 1) / labB d (u i)| +
          |labActD d (u i)| * |∏ v ∈ SCClkRows.nbH P l i, (1 - (if v ∈ A then 1 else 0) / pK)| := by
        rw [← abs_mul]; exact abs_add_le _ _
    _ ≤ 1 / ((d : ℝ) - 1) + lamc d * ((d : ℝ) / ((d : ℝ) - 1)) * (1 + 1 / pK) ^ (d + 2) :=
        add_le_add h1 (mul_le_mul h2 hprod (abs_nonneg _) (by positivity))

end CritFPTAS.SCClkHard.N
