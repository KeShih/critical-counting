import CritFPTAS.IntegT4Base

/-!
# Satisfiability of `ContactIntSpecT`: node TENSOR (proved, round 1)

Design: `formalization/reports/I4-design.md`.

**TENSOR `tensor_unitData`** (algorithm.md §4, "The error is uniform by tensoring the known and
unknown contractions"): for a well-formed joint term, the joint data `(u ⊗ uK, v ⊗ vK, (M or 1) ⊗ A)`
on `TSp E r = ℓ²(Fin r; E)` are unit data.

The only non-routine step is the **vector-valued contraction inequality**
`∑_p ‖∑_q A_pq y_q‖² ≤ ∑_q ‖y_q‖²` (`sum_norm_sq_matVec_le`) for a contractive rational matrix and
arbitrary vectors `y_q` of a real inner-product space: expand in an orthonormal basis of the
(finite-dimensional) span of the `y_q` and apply the scalar inequality coordinatewise.
-/

set_option linter.unusedSectionVars false

namespace CritFPTAS

namespace I4

open Finset
open scoped RealInnerProductSpace

section Tensor

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem tensorOp_apply {r : ℕ} (T : E →L[ℝ] E) (A : Matrix (Fin r) (Fin r) ℚ) (y : TSp E r)
    (p : Fin r) : tensorOp T A y p = ∑ q, ((A p q : ℚ) : ℝ) • T (y q) := by
  simp [tensorOp]

theorem norm_sq_tvec {r : ℕ} (u : E) (x : Fin r → ℚ) :
    ‖tvec u x‖ ^ 2 = (∑ p, ((x p : ℚ) : ℝ) ^ 2) * ‖u‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Finset.sum_mul]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp only [tvec, PiLp.toLp_apply, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]

/-- The scalar contraction inequality. -/
theorem sum_sq_mulVec_le {r : ℕ} {A : Matrix (Fin r) (Fin r) ℚ} (hA : IsContrQ A) (c : Fin r → ℝ) :
    ∑ p, (∑ q, ((A p q : ℚ) : ℝ) * c q) ^ 2 ≤ ∑ q, c q ^ 2 := by
  have h := hA (WithLp.toLp 2 c)
  have h2 : ‖ratOp A (WithLp.toLp 2 c)‖ ^ 2 ≤ ‖(WithLp.toLp 2 c : EuclideanSpace ℝ (Fin r))‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq] at h2
  convert h2 using 2
  simp [ratOp, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]


/-- **The vector-valued contraction inequality**: `∑_p ‖∑_q A_pq y_q‖² ≤ ∑_q ‖y_q‖²` for a
contractive rational matrix and vectors `y_q` of any real inner-product space (orthonormal basis of
the span of the `y_q`, then the scalar inequality coordinatewise). -/
theorem sum_norm_sq_matVec_le {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {r : ℕ}
    {A : Matrix (Fin r) (Fin r) ℚ} (hA : IsContrQ A) (y : Fin r → F) :
    ∑ p, ‖∑ q, ((A p q : ℚ) : ℝ) • y q‖ ^ 2 ≤ ∑ q, ‖y q‖ ^ 2 := by
  set W : Submodule ℝ F := Submodule.span ℝ (Set.range y) with hW
  have : FiniteDimensional ℝ W := FiniteDimensional.span_of_finite ℝ (Set.finite_range y)
  let b := stdOrthonormalBasis ℝ W
  have hmem : ∀ q, y q ∈ W := fun q => Submodule.subset_span ⟨q, rfl⟩
  have key : ∀ z ∈ W, ‖z‖ ^ 2 = ∑ k, ⟪(b k : F), z⟫ ^ 2 := by
    intro z hz
    have := b.sum_sq_inner_right ⟨z, hz⟩
    rw [Submodule.coe_norm] at this
    rw [← this]
    rfl
  have hz : ∀ p, ∑ q, ((A p q : ℚ) : ℝ) • y q ∈ W := fun p =>
    Submodule.sum_mem _ fun q _ => Submodule.smul_mem _ _ (hmem q)
  calc ∑ p, ‖∑ q, ((A p q : ℚ) : ℝ) • y q‖ ^ 2
      = ∑ k, ∑ p, (∑ q, ((A p q : ℚ) : ℝ) * ⟪(b k : F), y q⟫) ^ 2 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [key _ (hz p)]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [inner_sum]
        simp only [inner_smul_right]
    _ ≤ ∑ k, ∑ q, ⟪(b k : F), y q⟫ ^ 2 := Finset.sum_le_sum fun k _ => sum_sq_mulVec_le hA _
    _ = ∑ q, ‖y q‖ ^ 2 := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun q _ => (key _ (hmem q)).symm

theorem norm_tensorOp_le {r : ℕ} {T : E →L[ℝ] E} {A : Matrix (Fin r) (Fin r) ℚ} (hT : ‖T‖ ≤ 1)
    (hA : IsContrQ A) : ‖tensorOp T A‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y => ?_
  rw [one_mul]
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  simp only [tensorOp_apply]
  refine (sum_norm_sq_matVec_le hA fun q => T (y q)).trans (Finset.sum_le_sum fun q _ => ?_)
  refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
  calc ‖T (y q)‖ ≤ 1 * ‖y q‖ := T.le_of_opNorm_le hT _
    _ = ‖y q‖ := one_mul _

theorem norm_tvec_le {r : ℕ} {u : E} {x : Fin r → ℚ} (hu : ‖u‖ ≤ 1) (hx : ∑ i, x i ^ 2 ≤ 1) :
    ‖tvec u x‖ ≤ 1 := by
  have hx' : ∑ i, ((x i : ℚ) : ℝ) ^ 2 ≤ 1 := by exact_mod_cast hx
  have hu2 : ‖u‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg u]
  have h : ‖tvec u x‖ ^ 2 ≤ 1 ^ 2 := by
    rw [norm_sq_tvec, one_pow]
    have h0 : 0 ≤ ∑ i, ((x i : ℚ) : ℝ) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    nlinarith [sq_nonneg ‖u‖]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) zero_le_one two_ne_zero).1 h

/-- **Node TENSOR (proved) — the joint data are unit data** (algorithm.md §4).

Source: "The error is uniform by tensoring the known and unknown contractions".

`‖u ⊗ uK‖ = ‖u‖·|uK| ≤ 1`, and `‖(M or 1) ⊗ A‖ ≤ 1` on `ℓ²(Fin r; E)` by the vector-valued
contraction inequality `sum_norm_sq_matVec_le`. -/
theorem tensor_unitData {V : Type} [DecidableEq V] {d : ℕ} (τ : JTerm V d) (hτ : τ.Contr)
    {u v : E} {M : TKey V d → E →L[ℝ] E} (h : UnitData u v M) : UnitData (tvec u τ.uK) (tvec v τ.vK) (τ.ops M) := by
  refine ⟨norm_tvec_le h.1 hτ.2.2.1, norm_tvec_le h.2.1 hτ.2.2.2.1, fun κ => ?_⟩
  unfold JTerm.ops
  refine norm_tensorOp_le ?_ (hτ.1 κ)
  split_ifs
  · exact h.2.2 _
  · exact ContinuousLinearMap.norm_id_le

end Tensor

end I4

end CritFPTAS
