import CritFPTAS.LOPercLemmas

/-!
# loperc node A13a `valR_nonneg` (the value is nonnegative on the PSD cone)

Frozen statement: `LOPercNodes.lean:261` (`CritFPTAS.LOPerc.valR_nonneg`, v1 sub-node, statement
review P6; skeleton sha256 `d8536ef442a378380abcddab6b7e60ac46d85bd814727564318dcc2c0d69f3d9`);
design report `formalization/reports/LOPERC-design.md` §4, §12.  `may_assume`: none.

Source: learner.md §5.3 step 2, "Since `Val(H^s) ≥ 0`, this costs `≤ √(λ'·9c⁴) = η₀/8`"; review P6:
"`Val = (V_{t−1}ᵀe)ᵀ H_{t−1}(V_{t−1}ᵀe)` for `t ≥ 1`, and `(e·f)²` for `t = 0`".

## Proof

* **`valR` is the quadratic form of `G_t` at `e`** (`valRnn_eq_quad`): unfolding `dotProduct` and
  `mulVec`, `Σ_p e_p Σ_{p'} G_t[p,p'] e_{p'} = e ⬝ᵥ (G_t *ᵥ e)`.
* **Every `G_j` is QPSD** (`valRnn_gR_qpsd`): `G_0 = f fᵀ` has quadratic form `(Σ_p x_p f_p)² ≥ 0`;
  for `j < t`, `G_{j+1} = V_j * H_j * V_jᵀ` (`dif_pos`, then `Finset.sum_comm`), whose quadratic
  form at `x` is `(V_jᵀx) ⬝ᵥ (H_j *ᵥ V_jᵀx) ≥ 0` by `hH j` (Mathlib `Matrix.mulVec_mulVec`,
  `Matrix.dotProduct_mulVec`, `Matrix.mulVec_transpose`); for `j ≥ t`, `G_{j+1} = 0`.  No symmetry
  of `H_j` is used (QPSD is the quadratic-form notion).
* Apply the second fact at `j = t` and `x = e`.

Reused: Mathlib `Matrix.mulVec_mulVec`, `Matrix.dotProduct_mulVec`, `Matrix.mulVec_transpose`,
`Matrix.mul_apply`, `Matrix.transpose_apply`, `Finset.sum_comm`, `Finset.mul_sum`,
`Finset.sum_mul`, `sq_nonneg`; the `G_j`-is-QPSD argument is adapted (copied under a private prefix,
not imported: node files never import each other) from the parallel node file
`lopercN_valR_le_B.lean` (`valB_gR_qpsd`).  Mathlib's `Matrix.PosSemidef` API
(`PosSemidef.dotProduct_mulVec_nonneg`, `PosSemidef.mul_mul_conjTranspose_same`) is not used
because it needs Hermitian matrices and `QPSD` does not.

No hypothesis beyond the frozen statement; no source input.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.LOPerc.N

open Matrix
open CritFPTAS.KLA
open scoped RealInnerProductSpace
open CriticalCounting.Ising.Cost

section Obj

variable {V : Type} [DecidableEq V] {d : ℕ}

/-- **`valR` is the quadratic form of `G_t` at `e`.** -/
theorem valRnn_eq_quad (o : ObjRepT V d) (t : ℕ) (H : PtR o t) :
    valR o t H =
      (fun p => ((o.e p : ℚ) : ℝ)) ⬝ᵥ (gR o t H t *ᵥ fun p => ((o.e p : ℚ) : ℝ)) := by
  simp only [valR, dotProduct, mulVec]

/-- **Every `G_j` of a point with QPSD layers is QPSD** (`G_0 = f fᵀ`, `G_{j+1} = V_j H_j V_jᵀ`,
and `G_{j+1} = 0` past the horizon).  Adapted from `valB_gR_qpsd` of `lopercN_valR_le_B.lean`. -/
theorem valRnn_gR_qpsd (o : ObjRepT V d) (t : ℕ) (H : PtR o t) (hH : ∀ j, QPSD (H j)) :
    ∀ j, QPSD (gR o t H j)
  | 0 => fun x => by
    have : x ⬝ᵥ (gR o t H 0 *ᵥ x) = (∑ p, x p * ((o.f p : ℚ) : ℝ)) ^ 2 := by
      simp only [dotProduct, mulVec, gR]
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p' _ => ?_
      ring
    rw [this]
    exact sq_nonneg _
  | j + 1 => fun x => by
    by_cases h : j < t
    · have hG : gR o t H (j + 1) = vmatR o j * H ⟨j, h⟩ * (vmatR o j)ᵀ := by
        show (if h : j < t then _ else 0) = _
        refine (dif_pos h).trans ?_
        ext p p'
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul,
          mul_assoc]
        exact Finset.sum_comm
      rw [hG, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
        ← Matrix.mulVec_transpose]
      exact hH _ _
    · have hG : gR o t H (j + 1) = 0 := by
        show (if h : j < t then _ else 0) = _
        exact dif_neg h
      rw [hG]
      simp

/-- **[PROVED] A13a. The value is nonnegative on the PSD cone** (frozen statement
`CritFPTAS.LOPerc.valR_nonneg`, `LOPercNodes.lean:261`, verbatim; learner.md §5.3 step 2: "Since
`Val(H^s) ≥ 0`"). -/
theorem valR_nonneg_proof (o : ObjRepT V d) (t : ℕ) (H : PtR o t) (hH : ∀ j, QPSD (H j)) :
    0 ≤ valR o t H := by
  rw [valRnn_eq_quad]
  exact valRnn_gR_qpsd o t H hH t _

end Obj

end CritFPTAS.LOPerc.N
