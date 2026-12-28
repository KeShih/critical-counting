import CritFPTAS.klakitDefsLA

/-!
# klakit node `invQ_unitUpper` (statement review P4)

Node file of the klakit v1 parallel plan (`reports/KLA-design.md` §12.5–§12.6; node-file
convention §12.5): namespace `CritFPTAS.KLA.N`, main theorem `invQ_unitUpper` with the binders and
conclusion of the frozen statement `CritFPTAS.KLA.invQ_unitUpper` (`KLANodes.lean:127`) copied
verbatim; no `may_assume` entries, hence no `H_` hypotheses.  `invQ_unitUpper_proof` is the same
statement under the name requested by the prover task.

Statement: **`invQ` inverts a unit upper-triangular matrix** (the transposed factor `Lᵀ` of the
exact `LDLᵀ`; source: contact.md §5.1 "core `Ĉ_{j,κ} ← round( D̂_j L_j^{-1} Γ̃_{j,κ} L_{j−1}^{-T}
D̂_{j−1} )`"; learner.md Lemma 13 "Put `B̃ := B L^{-T} diag(1/s)`").

## Proof

`solveQ = Walks.Solve.solve`.  For a unit upper-triangular `U` of size `n + 1` the pivot is
`U 0 0 = 1 ≠ 0`, so `solve_succ_of_ne` applies; since `U (i+1) 0 = 0` the factor
`U (i+1) 0 / U 0 0` vanishes and `schur U = U.submatrix Fin.succ Fin.succ`, which is again unit
upper triangular (`Fin.succ_lt_succ_iff`).  The induction hypothesis solves the Schur system, and
the rows of `U` are solved by `pivot_row_zero` (row `0`) and `pivot_row_succ` (rows `i+1`), exactly
as in `Walks.Solve.solve_posDef`.  Then `U * invQ n U = 1` column by column, as in the last lines
of `invQ_mul`.  No positive definiteness or symmetry is used.

Reuse: `CriticalCounting.Walks.Solve.solve_succ_of_ne`, `CriticalCounting.Walks.Solve.pivot_row_zero`,
`CriticalCounting.Walks.Solve.pivot_row_succ`, `CriticalCounting.Walks.Solve.schur`,
`CriticalCounting.Walks.Solve.schurRhs` (`Walks/Solve.lean`); the column step copies the proof of
`CritFPTAS.KLA.invQ_mul` (`klakitDefsLA.lean`); Mathlib `Fin.succ_pos`, `Fin.succ_lt_succ_iff`,
`Matrix.mul_apply`, `Matrix.one_apply`.
-/

namespace CritFPTAS.KLA.N

open Matrix Finset
open CriticalCounting.Ising.Cost
open CriticalCounting.Walks.Solve (schur qf_cons qf_schur schur_posDef)

/-- The Schur complement of a unit upper-triangular matrix is its trailing principal submatrix:
the multipliers `U (i+1) 0 / U 0 0` are `0`. -/
theorem invQ_unitUpper_schur {n : ℕ} (U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ)
    (h0 : ∀ i j, j < i → U i j = 0) : schur U = U.submatrix Fin.succ Fin.succ := by
  funext i l
  simp [schur, h0 i.succ 0 (Fin.succ_pos _)]

/-- `solve` solves every system with a unit upper-triangular matrix. -/
theorem invQ_unitUpper_solve : ∀ {n : ℕ} (U : Matrix (Fin n) (Fin n) ℚ),
    (∀ i, U i i = 1) → (∀ i j, j < i → U i j = 0) →
      ∀ y, U *ᵥ CriticalCounting.Walks.Solve.solve n U y = y
  | 0, _, _, _, _ => funext fun i => i.elim0
  | n + 1, U, h1, h0, y => by
    have hp : U 0 0 ≠ 0 := by rw [h1]; exact one_ne_zero
    have hS := invQ_unitUpper_schur U h0
    have ih := invQ_unitUpper_solve (schur U)
      (fun i => by rw [hS]; exact h1 _)
      (fun i j hij => by rw [hS]; exact h0 _ _ (Fin.succ_lt_succ_iff.mpr hij))
      (CriticalCounting.Walks.Solve.schurRhs U y)
    rw [CriticalCounting.Walks.Solve.solve_succ_of_ne U y hp]
    funext i
    refine Fin.cases ?_ (fun i => ?_) i
    · exact CriticalCounting.Walks.Solve.pivot_row_zero U y hp _
    · have := CriticalCounting.Walks.Solve.pivot_row_succ U y hp
        (CriticalCounting.Walks.Solve.solve n (schur U)
          (CriticalCounting.Walks.Solve.schurRhs U y)) i
      rw [ih] at this
      exact sub_eq_zero.mp (this.trans (sub_self _))

/-- **Inverse of a unit upper-triangular matrix** (statement review P4; the transposed factor `Lᵀ`
of the sources contact.md §5.1 "core `Ĉ_{j,κ} ← round( D̂_j L_j^{-1} Γ̃_{j,κ} L_{j−1}^{-T}
D̂_{j−1} )`" and learner.md Lemma 13 "Put `B̃ := B L^{-T} diag(1/s)`").  Frozen statement
`CritFPTAS.KLA.invQ_unitUpper`, verbatim. -/
theorem invQ_unitUpper {n : ℕ} (U : Matrix (Fin n) (Fin n) ℚ) (h1 : ∀ i, U i i = 1)
    (h0 : ∀ i j, j < i → U i j = 0) : U * invQ n U = 1 := by
  ext i j
  have h := congrFun (invQ_unitUpper_solve U h1 h0 (unitQ n j)) i
  rw [Matrix.mul_apply]
  simp only [mulVec, dotProduct] at h
  rw [show ∑ k, U i k * invQ n U k j = ∑ k, U i k * solveQ n U (unitQ n j) k from rfl]
  rw [show (∑ k, U i k * solveQ n U (unitQ n j) k)
      = ∑ k, U i k * CriticalCounting.Walks.Solve.solve n U (unitQ n j) k from rfl, h]
  simp [unitQ, Matrix.one_apply, Fin.val_inj]

/-- The same theorem under the name requested by the node task (type verbatim the frozen
`CritFPTAS.KLA.invQ_unitUpper`). -/
theorem invQ_unitUpper_proof {n : ℕ} (U : Matrix (Fin n) (Fin n) ℚ) (h1 : ∀ i, U i i = 1)
    (h0 : ∀ i j, j < i → U i j = 0) : U * invQ n U = 1 :=
  invQ_unitUpper U h1 h0

end CritFPTAS.KLA.N
