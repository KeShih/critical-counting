import CritFPTAS.Imports
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Contractions with prescribed images (the Gram constraint of the linear oracle)

Source: `proof/algorithm.md` §4 ("the diagonal constraints imply the map taking each preceding
aggregate vector to its prescribed image is well-defined and contractive on their span. Extend by
zero"), and packet D3 of `paper/audit/brief.md`.

For finitely many vectors `x_i` in a real inner product space `E` and prescribed images `y_i` in
`F`, a linear contraction `A` with `A x_i = y_i` exists if and only if the Gram matrix of the
images is dominated by that of the sources:
`⟨x_i,x_j⟩ - ⟨y_i,y_j⟩` is positive semidefinite, i.e. `‖∑ c_i y_i‖ ≤ ‖∑ c_i x_i‖` for all `c`.
This is the exactness step behind the semidefinite constraint `H_j[i,i] ⪯ G_{j-1}`.
-/

namespace CritFPTAS

open RealInnerProductSpace

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {m : ℕ}

/-- Expansion of the squared norm of a linear combination through the Gram matrix. -/
private lemma gram_norm_sq {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    (x : Fin m → G) (c : Fin m → ℝ) :
    ‖∑ i, c i • x i‖ ^ 2 = ∑ i, c i * ∑ j, ⟪x i, x j⟫ * c j := by
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [real_inner_smul_left, inner_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [real_inner_smul_right, mul_comm]

/-- **Extension of contractions.** -/
theorem exists_contraction_iff (x : Fin m → E) (y : Fin m → F) :
    (∃ A : E →L[ℝ] F, ‖A‖ ≤ 1 ∧ ∀ i, A (x i) = y i) ↔
      ∀ c : Fin m → ℝ, ‖∑ i, c i • y i‖ ≤ ‖∑ i, c i • x i‖ := by
  constructor
  · rintro ⟨A, hA, hAx⟩ c
    have hAc : A (∑ i, c i • x i) = ∑ i, c i • y i := by simp [map_sum, map_smul, hAx]
    rw [← hAc]
    calc ‖A (∑ i, c i • x i)‖ ≤ ‖A‖ * ‖∑ i, c i • x i‖ := A.le_opNorm _
      _ ≤ 1 * ‖∑ i, c i • x i‖ := by gcongr
      _ = _ := one_mul _
  · intro h
    classical
    set S : (Fin m → ℝ) →ₗ[ℝ] E := Fintype.linearCombination ℝ x with hS
    set T : (Fin m → ℝ) →ₗ[ℝ] F := Fintype.linearCombination ℝ y with hT
    have hST : ∀ c, ‖T c‖ ≤ ‖S c‖ := fun c => by
      simpa [hS, hT, Fintype.linearCombination_apply] using h c
    set K : Submodule ℝ E := LinearMap.range S with hK
    obtain ⟨g, hg⟩ :=
      S.rangeRestrict.exists_rightInverse_of_surjective (LinearMap.range_rangeRestrict S)
    have hg' : ∀ k : K, S (g k) = k := fun k => by
      have := congrArg Subtype.val (LinearMap.congr_fun hg k)
      simpa using this
    let B : K →ₗ[ℝ] F := T ∘ₗ g
    let Bc : K →L[ℝ] F := LinearMap.toContinuousLinearMap B
    have hBc : ‖Bc‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun k => ?_
      rw [one_mul]
      calc ‖Bc k‖ = ‖T (g k)‖ := rfl
        _ ≤ ‖S (g k)‖ := hST _
        _ = ‖k‖ := by rw [hg' k]; rfl
    refine ⟨Bc ∘L K.orthogonalProjectionOnto, ?_, fun i => ?_⟩
    · calc ‖Bc ∘L K.orthogonalProjectionOnto‖
          ≤ ‖Bc‖ * ‖K.orthogonalProjectionOnto‖ := ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ 1 * 1 := by
          gcongr
          exact K.orthogonalProjectionOnto_norm_le
        _ = 1 := one_mul 1
    · have hxi : S (Pi.single i 1) = x i := by simp [hS]
      have hyi : T (Pi.single i 1) = y i := by simp [hT]
      have hmem : x i ∈ K := hxi ▸ LinearMap.mem_range_self S _
      have hP : K.orthogonalProjectionOnto (x i) = ⟨x i, hmem⟩ :=
        K.orthogonalProjectionOnto_mem_subspace_eq_self ⟨x i, hmem⟩
      rw [ContinuousLinearMap.comp_apply, hP]
      show T (g ⟨x i, hmem⟩) = y i
      rw [← hyi, ← sub_eq_zero, ← map_sub]
      have hle := hST (g ⟨x i, hmem⟩ - Pi.single i 1)
      rw [map_sub S, hg', hxi] at hle
      simpa using hle

/-- The quadratic-form condition is positive semidefiniteness of the difference of Gram matrices. -/
theorem norm_le_iff_posSemidef (x : Fin m → E) (y : Fin m → F) :
    (∀ c : Fin m → ℝ, ‖∑ i, c i • y i‖ ≤ ‖∑ i, c i • x i‖) ↔
      (Matrix.of fun i j => ⟪x i, x j⟫ - ⟪y i, y j⟫).PosSemidef := by
  set M : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun i j => ⟪x i, x j⟫ - ⟪y i, y j⟫ with hM
  have hherm : M.IsHermitian := by
    ext i j
    simp [hM, Matrix.conjTranspose_apply, real_inner_comm]
  have hquad : ∀ c : Fin m → ℝ,
      dotProduct (star c) (Matrix.mulVec M c) = ‖∑ i, c i • x i‖ ^ 2 - ‖∑ i, c i • y i‖ ^ 2 := by
    intro c
    rw [gram_norm_sq, gram_norm_sq, ← Finset.sum_sub_distrib]
    simp only [dotProduct, Matrix.mulVec, star_trivial, hM, Matrix.of_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  constructor
  · intro h
    refine ⟨hherm, fun c => ?_⟩
    rw [hquad, sub_nonneg]
    exact pow_le_pow_left₀ (norm_nonneg _) (h c) 2
  · rintro ⟨-, h⟩ c
    have hc := h c
    rw [hquad, sub_nonneg] at hc
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hc

/-- **Gram form of the extension lemma.** -/
theorem exists_contraction_iff_posSemidef (x : Fin m → E) (y : Fin m → F) :
    (∃ A : E →L[ℝ] F, ‖A‖ ≤ 1 ∧ ∀ i, A (x i) = y i) ↔
      (Matrix.of fun i j => ⟪x i, x j⟫ - ⟪y i, y j⟫).PosSemidef :=
  (exists_contraction_iff x y).trans (norm_le_iff_posSemidef x y)

end CritFPTAS
