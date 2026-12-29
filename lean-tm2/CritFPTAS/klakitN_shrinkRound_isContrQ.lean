import CritFPTAS.klakitDefsLA
import CritFPTAS.LinOracleTDil

/-!
# klakit node `shrinkRound_isContrQ` (shrink-and-round keeps a contraction)

Frozen statement: `KLANodes.lean:210` (`CritFPTAS.KLA.shrinkRound_isContrQ`); design report
`formalization/reports/KLA-design.md` §12.5–§12.6 (node 19).  `may_assume`: none.

Source: compress.md §4.7, "`‖F_κ‖ ≤ (1−κ₀)(1 + 3ε_B) + D/N_o ≤ 1` when `3ε_B + D/N_o ≤ κ₀/2`".

## Proof

Write `F = shrinkRound γ N A = (1 − γ)A + E`.  By the proved rounding lemma `shrinkRound_err`
(`klakitDefsLA`), `|E_ij| ≤ 1/N`.  Coordinatewise, `ratOp F x = E·x + (1 − γ)·ratOp A x`.  The
first term has norm `≤ r·(1/N)·‖x‖` by the root lemma `LOT.norm_mulVec_le` (row-wise
Cauchy–Schwarz, `LinOracleTDil.lean`); the second has norm `≤ (1 − γ)(1 + β)‖x‖`, using `γ ≤ 1`
(so `|1 − γ| = 1 − γ`) and `ContinuousLinearMap.le_opNorm` with `hA`.  The sum is
`((1 − γ)(1 + β) + r/N)‖x‖ ≤ ‖x‖` by `hsum`.

The hypothesis `hγ` is needed: `γ = 3`, `A = 1`, `β = 0`, `N = r = 1` satisfies `hA` and `hsum`
(`(−2)·1 + 1 ≤ 1`) but `shrinkRound 3 1 1 = −2`, which is not a contraction.

Reuse (exact names): `CritFPTAS.KLA.shrinkRound_err` (klakitDefsLA, proved v0 node);
`CritFPTAS.LOT.norm_mulVec_le`, `CritFPTAS.LOT.ratOp_eq_ratOpI`, `CritFPTAS.LOT.ratOpI_apply`
(root module `LinOracleTDil`); Mathlib `ContinuousLinearMap.le_opNorm`, `norm_add_le`,
`norm_smul`, `Fintype.card_fin`.
-/

namespace CritFPTAS.KLA.N

open Matrix Finset
open CriticalCounting.Ising.Cost
open CriticalCounting.Walks.Solve (schur qf_cons qf_schur schur_posDef)

/-- Coordinate decomposition `ratOp F x = E x + (1 − γ) • ratOp A x`, with `E` the real rounding
error matrix. -/
private theorem shrinkRound_isContrQ_decomp {r : ℕ} (γ : ℚ) (N : ℕ)
    (A : Matrix (Fin r) (Fin r) ℚ) (x : EuclideanSpace ℝ (Fin r)) :
    ratOp (shrinkRound γ N A) x =
      (WithLp.toLp 2 ((fun i j => ((shrinkRound γ N A i j : ℚ) : ℝ) - (1 - (γ : ℝ)) * (A i j : ℝ))
          *ᵥ x.ofLp) : EuclideanSpace ℝ (Fin r)) + (1 - (γ : ℝ)) • ratOp A x := by
  ext i
  simp only [LOT.ratOp_eq_ratOpI, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, LOT.ratOpI_apply, Matrix.mulVec, dotProduct, sub_mul,
    Finset.sum_sub_distrib, Finset.mul_sum, mul_assoc]
  ring

/-- **[PROVED] Shrink-and-round keeps a contraction** (compress.md §4.7: "`‖F_κ‖ ≤ (1−κ₀)(1 + 3ε_B)
+ D/N_o ≤ 1` when `3ε_B + D/N_o ≤ κ₀/2`"): if `‖A‖ ≤ 1 + β` and `(1 − γ)(1 + β) + r/N ≤ 1` then the
rounded matrix is a rational contraction (hence certified by `contrCertOfLDL_complete`). -/
theorem shrinkRound_isContrQ {r : ℕ} (γ β : ℚ) {N : ℕ} (hN : 1 ≤ N) (hγ : γ ≤ 1)
    (A : Matrix (Fin r) (Fin r) ℚ) (hA : ‖ratOp A‖ ≤ 1 + β)
    (hsum : (1 - γ) * (1 + β) + r / N ≤ 1) : IsContrQ (shrinkRound γ N A) := by
  intro x
  have hNr : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hg : (0 : ℝ) ≤ 1 - (γ : ℝ) := by
    have : (γ : ℝ) ≤ 1 := by exact_mod_cast hγ
    linarith
  have hsumR : (1 - (γ : ℝ)) * (1 + (β : ℝ)) + (r : ℝ) / N ≤ 1 := by
    have h := (Rat.cast_le (K := ℝ)).mpr hsum
    push_cast at h
    exact h
  -- the rounding error matrix
  have hE : ∀ i j, |((shrinkRound γ N A i j : ℚ) : ℝ) - (1 - (γ : ℝ)) * (A i j : ℝ)| ≤ 1 / N := by
    intro i j
    have h := shrinkRound_err γ hN A i j
    have h' : ((|shrinkRound γ N A i j - (1 - γ) * A i j| : ℚ) : ℝ) ≤ ((1 / N : ℚ) : ℝ) := by
      exact_mod_cast h
    push_cast at h'
    exact h'
  have h1 := LOT.norm_mulVec_le
    (fun i j => ((shrinkRound γ N A i j : ℚ) : ℝ) - (1 - (γ : ℝ)) * (A i j : ℝ))
    (by positivity : (0 : ℝ) ≤ 1 / N) hE x
  rw [Fintype.card_fin] at h1
  have h2 : ‖(1 - (γ : ℝ)) • ratOp A x‖ ≤ (1 - (γ : ℝ)) * ((1 + (β : ℝ)) * ‖x‖) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hg]
    refine mul_le_mul_of_nonneg_left ?_ hg
    exact ((ratOp A).le_opNorm x).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hA) (norm_nonneg x))
  rw [shrinkRound_isContrQ_decomp]
  refine (norm_add_le _ _).trans ?_
  have hx := norm_nonneg x
  calc _ ≤ (r : ℝ) * (1 / N) * ‖x‖ + (1 - (γ : ℝ)) * ((1 + (β : ℝ)) * ‖x‖) := add_le_add h1 h2
    _ = ((1 - (γ : ℝ)) * (1 + (β : ℝ)) + (r : ℝ) / N) * ‖x‖ := by ring
    _ ≤ 1 * ‖x‖ := mul_le_mul_of_nonneg_right hsumR hx
    _ = ‖x‖ := one_mul _

/-- **[PROVED]** The node under the prover-task name (same statement, verbatim). -/
theorem shrinkRound_isContrQ_proof {r : ℕ} (γ β : ℚ) {N : ℕ} (hN : 1 ≤ N) (hγ : γ ≤ 1)
    (A : Matrix (Fin r) (Fin r) ℚ) (hA : ‖ratOp A‖ ≤ 1 + β)
    (hsum : (1 - γ) * (1 + β) + r / N ≤ 1) : IsContrQ (shrinkRound γ N A) :=
  shrinkRound_isContrQ γ β hN hγ A hA hsum

end CritFPTAS.KLA.N
