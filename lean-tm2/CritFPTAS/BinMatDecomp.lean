import CritFPTAS.BinMatBasic
import CritFPTAS.Intersection
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# `N(M)` as a sum of diagonal counts

`intersection.md` §1, (4)–(5), in counting form. Over `𝔽₂`, with `D = M + I`:

* `N(M) = #{y : det (I + D diag y) = 1}` (`Npm_eq_card`);
* a principal basis `R` of the symmetric `D` gives `D = U C Uᵀ` with `C = D[R, R]` nonsingular
  symmetric and `U[R, ·] = I` (`gram_decomp`);
* by `det (I + AB) = det (I + BA)`, `det (I + U C Uᵀ diag y) = det (C⁻¹ + diag y_R + Vᵀ diag y_B V)`
  with `V = U[B, ·]`, `B` the complement of `R`; splitting `y = (y_R, y_B)` gives
  `#{y : …} = Σ_{z : B → 𝔽₂} ν(C⁻¹ + Vᵀ diag z V)` (`card_eq_sum_nu`).
-/

namespace CritFPTAS.BinMat

open Matrix Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma det_indicator (D : Matrix ι ι (ZMod 2)) (S : Finset ι) :
    (1 + D * diagonal (fun i => if i ∈ S then (1 : ZMod 2) else 0)).det =
      ((D + 1).submatrix (Subtype.val : S → ι) (Subtype.val : S → ι)).det := by
  set M := 1 + D * diagonal (fun i => if i ∈ S then (1 : ZMod 2) else 0)
  have hM : ∀ i j, M i j = (if i = j then 1 else 0) + if j ∈ S then D i j else 0 := by
    intro i j; simp [M, Matrix.one_apply, Matrix.mul_diagonal]
  rw [← Matrix.det_submatrix_equiv_self (Equiv.sumCompl (fun i => i ∈ S)) M]
  have : M.submatrix (Equiv.sumCompl (fun i => i ∈ S)) (Equiv.sumCompl (fun i => i ∈ S)) =
      fromBlocks ((D + 1).submatrix (Subtype.val : S → ι) (Subtype.val : S → ι)) 0
        (M.submatrix (Subtype.val : {i // i ∉ S} → ι) (Subtype.val : S → ι)) 1 := by
    ext (i | i) (j | j)
    · simp only [submatrix_apply, Equiv.sumCompl_apply_inl, fromBlocks_apply₁₁]
      rw [hM, if_pos j.2, Matrix.add_apply, Matrix.one_apply, add_comm]
    · have hj := j.2
      simp only [submatrix_apply, Equiv.sumCompl_apply_inl, Equiv.sumCompl_apply_inr,
        fromBlocks_apply₁₂, Matrix.zero_apply]
      rw [hM, if_neg hj, if_neg (fun h : (i : ι) = j => hj (h ▸ i.2)), add_zero]
    · simp
    · simp only [submatrix_apply, Equiv.sumCompl_apply_inr, fromBlocks_apply₂₂]
      rw [hM, if_neg j.2, add_zero]
      simp [Matrix.one_apply, Subtype.ext_iff]
  rw [this, det_fromBlocks_zero₁₂, det_one, mul_one]

theorem Npm_eq_card (D : Matrix ι ι (ZMod 2)) :
    Npm (D + 1) = (univ.filter (fun y : ι → ZMod 2 => (1 + D * diagonal y).det = 1)).card := by
  have h01 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  unfold Npm
  refine Finset.card_bij' (fun S _ => fun i => if i ∈ S then (1 : ZMod 2) else 0)
    (fun y _ => univ.filter (fun i => y i = 1)) ?_ ?_ ?_ ?_
  · intro S hS
    simp only [mem_filter, mem_univ, true_and] at hS ⊢
    rw [det_indicator, hS]
  · intro y hy
    simp only [mem_filter, mem_univ, true_and] at hy ⊢
    have : y = fun i => if i ∈ univ.filter (fun i => y i = 1) then (1 : ZMod 2) else 0 := by
      funext i
      rcases h01 (y i) with h | h <;> simp [h]
    rw [this, det_indicator] at hy
    exact hy
  · intro S _
    ext i
    by_cases h : i ∈ S <;> simp [h]
  · intro y _
    funext i
    rcases h01 (y i) with h | h <;> simp [h]

theorem gram_decomp (D : Matrix ι ι (ZMod 2)) (hD : D.IsSymm) :
    ∃ (R : Finset ι) (C : Matrix R R (ZMod 2)) (U : Matrix ι R (ZMod 2)),
      R.card = D.rank ∧ C.det ≠ 0 ∧ C.IsSymm ∧
      (∀ i j : R, U i j = if i = j then 1 else 0) ∧ D = U * C * Uᵀ := by
  obtain ⟨R, -, hcard, hdet, hspan⟩ := symm_principal_basis D hD ∅ linearIndependent_empty_type
  have hc : ∀ i, ∃ c : R → ZMod 2, ∑ r, c r • D r = D i := fun i =>
    (Submodule.mem_span_range_iff_exists_fun _).1 (hspan i)
  choose c hc using hc
  let U : Matrix ι R (ZMod 2) := Matrix.of fun i r =>
    if h : i ∈ R then (if r = ⟨i, h⟩ then 1 else 0) else c i r
  have hUrow : ∀ i, ∑ r, U i r • D r = D i := by
    intro i
    by_cases h : i ∈ R
    · simp [U, h]
    · simp only [U, of_apply, dif_neg h]; exact hc i
  have h1 : D = U * D.submatrix (Subtype.val : R → ι) id := by
    ext i j
    rw [Matrix.mul_apply]
    have := congrFun (hUrow i) j
    simpa [Finset.sum_apply] using this.symm
  have h3 : D = D.submatrix id (Subtype.val : R → ι) * Uᵀ := by
    calc D = Dᵀ := hD.eq.symm
    _ = (U * D.submatrix (Subtype.val : R → ι) id)ᵀ := by rw [← h1]
    _ = _ := by rw [transpose_mul, transpose_submatrix, hD.eq]
  have h2 : D.submatrix (Subtype.val : R → ι) id =
      D.submatrix (Subtype.val : R → ι) (Subtype.val : R → ι) * Uᵀ := by
    ext r j
    conv_lhs => rw [h3]
    simp [Matrix.mul_apply]
  refine ⟨R, D.submatrix Subtype.val Subtype.val, U, hcard, hdet, hD.submatrix _, ?_, ?_⟩
  · intro i j
    simp [U, eq_comm]
  · rw [Matrix.mul_assoc, ← h2]
    exact h1

theorem card_eq_sum_nu {R : Finset ι} (C : Matrix R R (ZMod 2)) (U : Matrix ι R (ZMod 2))
    (hC : C.det ≠ 0) (hU : ∀ i j : R, U i j = if i = j then 1 else 0) :
    (univ.filter (fun y : ι → ZMod 2 => (1 + (U * C * Uᵀ) * diagonal y).det = 1)).card =
      ∑ z : ({i // i ∉ R} → ZMod 2),
        nu (C⁻¹ + (U.submatrix (Subtype.val : {i // i ∉ R} → ι) id)ᵀ * diagonal z *
          U.submatrix (Subtype.val : {i // i ∉ R} → ι) id) := by
  set V := U.submatrix (Subtype.val : {i // i ∉ R} → ι) id with hV
  have hCdet : C.det = 1 := by
    have h01 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
    rcases h01 C.det with h | h
    · exact absurd h hC
    · exact h
  have hCu : IsUnit C.det := isUnit_iff_ne_zero.mpr hC
  have step1 : ∀ y : ι → ZMod 2,
      (1 + (U * C * Uᵀ) * diagonal y).det = (C⁻¹ + Uᵀ * diagonal y * U).det := by
    intro y
    rw [Matrix.mul_assoc, Matrix.mul_assoc, det_one_add_mul_comm]
    have : 1 + C * (Uᵀ * diagonal y) * U = C * (C⁻¹ + Uᵀ * diagonal y * U) := by
      simp only [Matrix.mul_add, Matrix.mul_nonsing_inv _ hCu, Matrix.mul_assoc]
    rw [this, det_mul, hCdet, one_mul]
  have step2 : ∀ y : ι → ZMod 2, Uᵀ * diagonal y * U =
      diagonal (fun r : R => y r) + Vᵀ * diagonal (fun b : {i // i ∉ R} => y b) * V := by
    intro y
    ext r s
    rw [Matrix.mul_apply, Matrix.add_apply, Matrix.mul_apply]
    simp only [mul_diagonal, transpose_apply, hV, submatrix_apply, id]
    rw [← Fintype.sum_subtype_add_sum_subtype (· ∈ R)]
    congr 1
    simp only [hU, diagonal_apply]
    rcases eq_or_ne r s with rfl | h
    · simp [ite_mul, Finset.sum_ite_eq']
    · simp [ite_mul, Finset.sum_ite_eq', h, Ne.symm h]
  have key : ∀ y : ι → ZMod 2, (1 + (U * C * Uᵀ) * diagonal y).det =
      (C⁻¹ + Vᵀ * diagonal (fun b : {i // i ∉ R} => y b) * V + diagonal (fun r : R => y r)).det := by
    intro y
    rw [step1, step2, ← add_assoc, add_right_comm]
  rw [Finset.card_filter]
  simp_rw [key]
  rw [← (Equiv.piEquivPiSubtypeProd (· ∈ R) (fun _ => ZMod 2)).symm.sum_comp,
    Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [nu, Finset.card_filter]
  refine Finset.sum_congr rfl fun x _ => ?_
  have h1 : (fun b : {i // i ∉ R} =>
      (Equiv.piEquivPiSubtypeProd (· ∈ R) (fun _ => ZMod 2)).symm (x, z) b) = z := by
    funext b
    simp [Equiv.piEquivPiSubtypeProd_symm_apply, b.2]
  have h2 : (fun r : R =>
      (Equiv.piEquivPiSubtypeProd (· ∈ R) (fun _ => ZMod 2)).symm (x, z) r) = x := by
    funext r
    simp [Equiv.piEquivPiSubtypeProd_symm_apply, r.2]
  rw [h1, h2]

theorem rank_add_nullity (D : Matrix ι ι (ZMod 2)) :
    D.rank + CritFPTAS.Intersection.nullity D = Fintype.card ι := by
  rw [← Matrix.finrank_range_mulVecLin, CritFPTAS.Intersection.nullity, LinearMap.finrank_range_add_finrank_ker,
    Module.finrank_fintype_fun_eq_card]

end CritFPTAS.BinMat
