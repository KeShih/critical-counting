import CritFPTAS.SCSparseDefsNodes

/-!
# SPARSE-CORE node [BILIN] `bilin` (PROVED)

`BilinStmt` (frozen, `SCSparseDefsNodes.lean`; sparse.md §6 "`F_ω∂_{ij}F_ω − ∂_iF_ω∂_jF_ω` is independent
of both"). Proof: with the four corner values `a = F(0,0)`, `b = F(1,0)`, `c = F(0,1)`, `e = F(1,1)` (in
the coordinates `(y_i, y_j)`, the others fixed), the affine property at `i` and then at `j` gives
`F = a + y_j(c−a) + y_i((b + y_j(e−b)) − (a + y_j(c−a)))`, `∂_iF = (b + y_j(e−b)) − (a + y_j(c−a))`,
`∂_jF = (c + y_i(e−c)) − (a + y_i(b−a))`, `∂_ijF = (e − b) − (c − a)`, and
`F∂_ijF − ∂_iF∂_jF = ae − bc` by `ring`; the corner values depend only on the coordinates off `{i,j}`.
-/

noncomputable section

namespace CritFPTAS
namespace SCSparse

open Finset

section

variable {V : Type} [DecidableEq V]

/-- The corner value `F(y_i ← s, y_j ← t)`. -/
private def corner (F : (V → ℂ) → ℂ) (i j : V) (y : V → ℂ) (s t : ℂ) : ℂ :=
  F (Function.update (Function.update y i s) j t)

private theorem bilin_expand (Y' : Finset V) (F : (V → ℂ) → ℂ) (hF : IsMultiAffine Y' F)
    {i j : V} (hi : i ∈ Y') (hj : j ∈ Y') (hij : i ≠ j) (y : V → ℂ) :
    F y * d2Part F i j y - dPart F i y * dPart F j y =
      corner F i j y 0 0 * corner F i j y 1 1 - corner F i j y 1 0 * corner F i j y 0 1 := by
  have aff := hF.2
  -- updates commute at distinct coordinates
  have hc : ∀ (z : V → ℂ) (s t : ℂ),
      Function.update (Function.update z j t) i s = Function.update (Function.update z i s) j t :=
    fun z s t => Function.update_comm hij.symm t s z
  -- `F` along `j` at a point with `y_i` set
  have hFj : ∀ s : ℂ, F (Function.update y i s) =
      corner F i j y s 0 + y j * (corner F i j y s 1 - corner F i j y s 0) := by
    intro s
    have h := aff j hj (Function.update y i s)
    rw [Function.update_of_ne hij.symm] at h
    rw [h]
    rfl
  -- `F` along `i` at a point with `y_j` set
  have hFi : ∀ t : ℂ, F (Function.update y j t) =
      corner F i j y 0 t + y i * (corner F i j y 1 t - corner F i j y 0 t) := by
    intro t
    have h := aff i hi (Function.update y j t)
    rw [Function.update_of_ne hij] at h
    rw [h]
    unfold dPart corner
    rw [hc y 0 t, hc y 1 t]
  have hF0 : F y = F (Function.update y i 0) + y i * (F (Function.update y i 1) -
      F (Function.update y i 0)) := aff i hi y
  have hdi : dPart F i y = F (Function.update y i 1) - F (Function.update y i 0) := rfl
  have hdj : dPart F j y = F (Function.update y j 1) - F (Function.update y j 0) := rfl
  have hd2 : d2Part F i j y = (corner F i j y 1 1 - corner F i j y 1 0) -
      (corner F i j y 0 1 - corner F i j y 0 0) := rfl
  rw [hF0, hdi, hdj, hd2, hFj 0, hFj 1, hFi 0, hFi 1]
  ring

/-- **[BILIN]** (sparse.md §6). -/
theorem bilin_proof : BilinStmt := by
  intro V _ Y' F hF i hi j hj hij y y' hyy'
  rw [bilin_expand Y' F hF hi hj hij y, bilin_expand Y' F hF hi hj hij y']
  have hcor : ∀ s t : ℂ, corner F i j y s t = corner F i j y' s t := by
    intro s t
    unfold corner
    congr 1
    funext v
    by_cases hvj : v = j
    · subst hvj; simp
    · by_cases hvi : v = i
      · subst hvi; simp [Function.update_of_ne hvj]
      · simp [Function.update_of_ne hvj, Function.update_of_ne hvi, hyy' v hvi hvj]
  rw [hcor 0 0, hcor 1 1, hcor 1 0, hcor 0 1]

end

end SCSparse
end CritFPTAS
