import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# sncube round-1 node 5: `det_diag_add` (DET-DIAG-SPLIT) — PROVED

Frozen statement: `CritFPTAS.SCCube.det_diag_add` (`SCCubeDet.lean:190`, frozen round 1; design log
`reports/SCCUBE-design.md` §10.2 row 5).  Source (`proof/projection.md:167`): "Indeed expand in
principal minors … Split off fixed points of its permutation as diagonal terms."

`det (diagonal d + A) = Σ_{s ⊆ n} (∏_{i ∉ s} d_i) · det A[s, s]`.

No `may_assume` nodes; no hypotheses.  Imports only Mathlib (no skeleton).

Proof (pattern of Mathlib's `Matrix.coeff_det_one_add_X_smul_eq_sum_minors`): the rows of
`A + diagonal d` are `A i + (diagonal d) i`; multilinearity of `Matrix.detRowAlternating`
(`AlternatingMap.map_add_univ`) gives `Σ_s det(rows in s from A, the others from diagonal d)`.
Row `i ∉ s` of the latter is `d i • (1 : Matrix) i`, so `AlternatingMap.map_smul_univ` pulls out
`∏_i (if i ∈ s then 1 else d i) = ∏_{i ∈ sᶜ} d i` (`Finset.prod_compl_mul_prod`), and the remaining
determinant is the principal minor by `Matrix.det_piecewise_one_eq_submatrix_det`.

Reused (exact names): `Matrix.detRowAlternating`, `AlternatingMap.map_add_univ`,
`AlternatingMap.map_smul_univ`, `Matrix.det_piecewise_one_eq_submatrix_det`,
`Finset.prod_compl_mul_prod`, `Finset.prod_congr`, `Finset.prod_const_one`.
-/

namespace CritFPTAS.SCCube

-- Same `variable` line as the skeleton `SCCubeDet.lean` (unused here): it makes the elaborated
-- universe parameters `u_3, u_4`, exactly those of the frozen `det_diag_add`.
variable {Q ι : Type*} [Fintype Q] [DecidableEq Q] [DecidableEq ι]

/-- **Node DET-DIAG-SPLIT** (`projection.md:167`: "Indeed expand in principal minors … Split off
fixed points of its permutation as diagonal terms."): the principal-minor expansion
`det(diag d + A) = Σ_s (∏_{i ∉ s} d_i) det A[s,s]`.  Template signature (§10.1). -/
theorem det_diag_add_node {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R] (d : n → R)
    (A : Matrix n n R) :
    (Matrix.diagonal d + A).det =
      ∑ s : Finset n, (∏ i ∈ sᶜ, d i) * (A.submatrix (Subtype.val : s → n) Subtype.val).det := by
  let D := (Matrix.detRowAlternating : (n → R) [⋀^n]→ₗ[R] R)
  -- the determinant as the row-alternating map on the rows `A i + (diagonal d) i`
  have hsplit : (Matrix.diagonal d + A).det =
      D ((fun i => A i) + (fun i => Matrix.diagonal d i)) := by
    rw [add_comm]; rfl
  -- multilinear expansion over the set `s` of rows taken from `A`
  rw [hsplit, D.map_add_univ]
  refine Finset.sum_congr rfl fun s _ => ?_
  -- rows outside `s` are `d i • e_i`; rows inside `s` are `1 • A i`
  have h_smul : s.piecewise (fun i => A i) (fun i => Matrix.diagonal d i) =
      fun i => (if i ∈ s then (1 : R) else d i) • s.piecewise A.row (1 : Matrix n n R).row i := by
    funext i j
    by_cases hi : i ∈ s
    · simp [Finset.piecewise, hi, Matrix.row]
    · simp [Finset.piecewise, hi, Matrix.row, Matrix.diagonal_apply, Matrix.one_apply]
  rw [h_smul, D.map_smul_univ, smul_eq_mul]
  congr 1
  · -- `∏_i (if i ∈ s then 1 else d i) = ∏_{i ∈ sᶜ} d i`
    rw [← Finset.prod_compl_mul_prod s]
    rw [Finset.prod_congr rfl (fun i hi => if_neg (Finset.mem_compl.1 hi)),
      Finset.prod_congr rfl (fun i hi => if_pos hi), Finset.prod_const_one, mul_one]
  · -- rows of `A` on `s`, identity rows elsewhere: the principal minor `A[s, s]`
    exact Matrix.det_piecewise_one_eq_submatrix_det A s

/-- `det_diag_add` with its type verbatim the frozen statement (`SCCubeDet.lean:190`). -/
theorem det_diag_add_proof {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R] (d : n → R)
    (A : Matrix n n R) :
    (Matrix.diagonal d + A).det =
      ∑ s : Finset n, (∏ i ∈ sᶜ, d i) * (A.submatrix (Subtype.val : s → n) Subtype.val).det :=
  det_diag_add_node d A

end CritFPTAS.SCCube
