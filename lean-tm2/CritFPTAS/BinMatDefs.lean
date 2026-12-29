import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Algebra.Field.ZMod

/-!
# Binary matrices: definitions and basic linear algebra

Support for Lemma 1 (`lem:blocks`) and Lemma 4 (`lem:consecutive`) of `intersection.md`.

* `bc A`: the maximal rank of a cut submatrix `A[L, R]` with `L ∩ R = ∅` (the `b(·)` of the note,
  for any finite index type);
* `nu K`: the number of `0/1` diagonals `y` with `det (K + diag y) = 1` over `𝔽₂`;
* `Npm M`: the number of index sets `S` with `det M[S, S] = 1` (the `N(·)` of the note).
-/

namespace CritFPTAS.BinMat

open Matrix Finset

section Defs

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {F : Type*} [Field F]

/-- `b(A) = max_{L ∩ R = ∅} rank A[L, R]`. -/
noncomputable def bc (A : Matrix ι ι F) : ℕ :=
  (univ.filter (fun LR : Finset ι × Finset ι => Disjoint LR.1 LR.2)).sup
    (fun LR => (A.submatrix (Subtype.val : LR.1 → ι) (Subtype.val : LR.2 → ι)).rank)

/-- The number of `0/1` diagonals making `K` nonsingular over `𝔽₂`. -/
noncomputable def nu (K : Matrix ι ι (ZMod 2)) : ℕ :=
  (univ.filter (fun y : ι → ZMod 2 => (K + diagonal y).det = 1)).card

/-- `N(M) = #{S : det M[S,S] = 1}` (the empty determinant is `1`). -/
noncomputable def Npm (M : Matrix ι ι (ZMod 2)) : ℕ :=
  (univ.filter (fun S : Finset ι =>
    Matrix.det (M.submatrix (Subtype.val : S → ι) (Subtype.val : S → ι)) = 1)).card

end Defs

end CritFPTAS.BinMat
