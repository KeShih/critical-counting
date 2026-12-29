import CritFPTAS.klakitDefsLA

/-!
# klakit node `invQ_unitLower` (inverse of a unit lower-triangular matrix)

Frozen statement: `KLANodes.lean` (`CritFPTAS.KLA.invQ_unitLower`, new in v1, statement review
P4); design report `formalization/reports/KLA-design.md` §12.5–§12.6.  `may_assume`: none.

Source: contact.md §5.1 "core `Ĉ_{j,κ} ← round( D̂_j L_j^{-1} Γ̃_{j,κ} L_{j−1}^{-T} D̂_{j−1} )`";
learner.md Lemma 13 "Put `B̃ := B L^{-T} diag(1/s)`".

## Proof

Reuse (previous project, `CriticalCounting.Walks.Solve`): `solve_succ_of_ne`, `schur`,
`schurRhs`, `backVal`, `pivot_row_zero`, `pivot_row_succ`, and the induction pattern of
`solve_posDef`; the closing lines are those of `CritFPTAS.KLA.invQ_mul` (`klakitDefsLA.lean`).

* `invQ_unitLower_schur`: for a unit lower-triangular `L` of size `n + 1`, the first row is
  `L 0 l.succ = 0`, so `schur L = L.submatrix Fin.succ Fin.succ`, again unit lower-triangular.
* `invQ_unitLower_solve`: by induction on `n`, `L *ᵥ solveQ n L y = y` (the pivot `L 0 0 = 1 ≠ 0`
  at every level).
* `invQ_unitLower`: column `j` of `invQ n L` is `solveQ n L (unitQ n j)`.
-/

namespace CritFPTAS.KLA.N

open Matrix Finset
open CriticalCounting.Ising.Cost
open CriticalCounting.Walks.Solve (schur qf_cons qf_schur schur_posDef)

/-- The Schur complement of a unit lower-triangular matrix is its trailing principal submatrix
(the first row vanishes off the diagonal). -/
theorem invQ_unitLower_schur {n : ℕ} (L : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ)
    (h0 : ∀ i j, i < j → L i j = 0) : schur L = L.submatrix Fin.succ Fin.succ := by
  funext i l
  have hz : L 0 l.succ = 0 := h0 0 l.succ (Fin.succ_pos _)
  simp [schur, hz]

/-- `solveQ` solves every unit lower-triangular system. -/
theorem invQ_unitLower_solve : ∀ {n : ℕ} (L : Matrix (Fin n) (Fin n) ℚ),
    (∀ i, L i i = 1) → (∀ i j, i < j → L i j = 0) → ∀ y, L *ᵥ solveQ n L y = y
  | 0, _, _, _, _ => funext fun i => i.elim0
  | n + 1, L, h1, h0, y => by
    have hp : L 0 0 ≠ 0 := by rw [h1 0]; exact one_ne_zero
    have hS := invQ_unitLower_schur L h0
    have hS1 : ∀ i, schur L i i = 1 := fun i => by rw [hS, submatrix_apply, h1]
    have hS0 : ∀ i j, i < j → schur L i j = 0 := fun i j hij => by
      rw [hS, submatrix_apply]; exact h0 _ _ (Fin.succ_lt_succ_iff.mpr hij)
    have ih := invQ_unitLower_solve (schur L) hS1 hS0
      (CriticalCounting.Walks.Solve.schurRhs L y)
    unfold solveQ at ih ⊢
    rw [CriticalCounting.Walks.Solve.solve_succ_of_ne L y hp]
    funext i
    refine Fin.cases ?_ (fun i => ?_) i
    · exact CriticalCounting.Walks.Solve.pivot_row_zero L y hp _
    · have := CriticalCounting.Walks.Solve.pivot_row_succ L y hp
        (CriticalCounting.Walks.Solve.solve n (schur L)
          (CriticalCounting.Walks.Solve.schurRhs L y)) i
      rw [ih] at this
      exact sub_eq_zero.mp (this.trans (sub_self _))

/-- **[PROVED] (v1, statement review P4) Inverse of a unit lower-triangular matrix** (source:
contact.md §5.1 "core `Ĉ_{j,κ} ← round( D̂_j L_j^{-1} Γ̃_{j,κ} L_{j−1}^{-T} D̂_{j−1} )`"; learner.md
Lemma 13 "Put `B̃ := B L^{-T} diag(1/s)`").  Frozen statement of `CritFPTAS.KLA.invQ_unitLower`,
verbatim. -/
theorem invQ_unitLower {n : ℕ} (L : Matrix (Fin n) (Fin n) ℚ) (h1 : ∀ i, L i i = 1)
    (h0 : ∀ i j, i < j → L i j = 0) : L * invQ n L = 1 := by
  ext i j
  have h := congrFun (invQ_unitLower_solve L h1 h0 (unitQ n j)) i
  rw [Matrix.mul_apply]
  simp only [mulVec, dotProduct] at h
  rw [show ∑ k, L i k * invQ n L k j = ∑ k, L i k * solveQ n L (unitQ n j) k from rfl, h]
  simp [unitQ, Matrix.one_apply, Fin.val_inj]

/-- The same theorem under the name requested by the round-1 task (`invQ_unitLower_proof`). -/
theorem invQ_unitLower_proof {n : ℕ} (L : Matrix (Fin n) (Fin n) ℚ) (h1 : ∀ i, L i i = 1)
    (h0 : ∀ i j, i < j → L i j = 0) : L * invQ n L = 1 :=
  invQ_unitLower L h1 h0

end CritFPTAS.KLA.N
