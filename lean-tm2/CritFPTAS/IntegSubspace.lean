import CritFPTAS.IntegDefs

/-!
# Deterministic integration §3: finite subspaces from scalar integrals (I16)–(I17)

Source: `proof/integration.md` §3 (lines 79–108).

The columns of `V` are `θ^{|S|/2} 1_{S ⊆ D(P)}`, with kernel `K(P,W) = (1+θ)^{|D(P)∩D(W)|}`; the
truncation `K₀` to counts `≤ J₀ = C⌈log((n+2)/δ)⌉` has `‖K - K₀‖_HS ≤ δ` by (I12) and bound
`B = (1+θ)^{J₀}` polynomial in `n/δ`.

* `gram_herding` **(I16)**: `m = poly(n/δ)` columns assembled in `Y` with
  `‖Y Yᵀ − K₀ K₀ᵀ‖_HS ≤ δ²`, built by herding rank-one terms (each conditional expectation is of
  type (I10)).
* `residual_projection` **(I17)**: with `U = Y(YᵀY + δ²I)^{-1/2}` and `R = I − U Uᵀ`,
  `0 ≤ R ≤ I` and `‖R V‖² = ‖R K R‖ ≤ (1+√2)δ`.
* `reg_gram_quad_bounds` **(proved leaf)**: the regularized Gram matrix `YᵀY + δ²I` has spectrum in
  `[δ², B²+δ²]` (`proof/integration.md` line 108), stated as the two-sided quadratic-form bound.

`hsNormSq M = ∑_{i,j} M i j ²` is the squared Hilbert–Schmidt norm (used to state (I16)/(I17)
without fixing a matrix-norm instance).
-/

namespace CritFPTAS

open Finset Matrix

/-- Squared Hilbert–Schmidt norm `∑_{i,j} M i j ²`. -/
def hsNormSq {ι : Type*} [Fintype ι] (M : Matrix ι ι ℝ) : ℝ := ∑ i, ∑ j, (M i j) ^ 2

/-- Gram matrix of the columns of `Y : Matrix ι (Fin m) ℝ`: `(Y Yᵀ) i j = ∑_k Y i k · Y j k`. -/
def gramCols {ι : Type*} [Fintype ι] {m : ℕ} (Y : Matrix ι (Fin m) ℝ) : Matrix ι ι ℝ :=
  Y * Yᵀ

/-! ## The regularized-Gram spectrum bound (proved leaf) -/

/-- **§3 regularized-inverse spectrum bound** (`proof/integration.md` line 108: "its regularization
has spectrum in `[δ², B²+δ²]`").  For a positive semidefinite Gram matrix `G` with operator bound
`B²` (`xᵀGx ≤ B² ‖x‖²`), the regularization `G + δ²I` has quadratic form between `δ²‖x‖²` and
`(B²+δ²)‖x‖²`, i.e. spectrum in `[δ², B²+δ²]`. -/
theorem reg_gram_quad_bounds {m : ℕ} (G : Matrix (Fin m) (Fin m) ℝ) (hG : G.PosSemidef) {B δ : ℝ}
    (hB : ∀ x : Fin m → ℝ, x ⬝ᵥ (G *ᵥ x) ≤ B ^ 2 * (x ⬝ᵥ x)) (x : Fin m → ℝ) :
    δ ^ 2 * (x ⬝ᵥ x) ≤ x ⬝ᵥ ((G + δ ^ 2 • (1 : Matrix (Fin m) (Fin m) ℝ)) *ᵥ x) ∧
      x ⬝ᵥ ((G + δ ^ 2 • (1 : Matrix (Fin m) (Fin m) ℝ)) *ᵥ x) ≤ (B ^ 2 + δ ^ 2) * (x ⬝ᵥ x) := by
  have hGx : 0 ≤ x ⬝ᵥ (G *ᵥ x) := by
    have h := hG.dotProduct_mulVec_nonneg x
    rwa [star_trivial] at h
  have hsplit : x ⬝ᵥ ((G + δ ^ 2 • (1 : Matrix (Fin m) (Fin m) ℝ)) *ᵥ x) =
      x ⬝ᵥ (G *ᵥ x) + δ ^ 2 * (x ⬝ᵥ x) := by
    rw [Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_smul, smul_eq_mul]
  rw [hsplit]
  exact ⟨by nlinarith [hGx], by nlinarith [hB x]⟩

/-! ## (I16): finitely many columns realizing the truncated kernel -/

-- `gram_herding` (superseded legacy statement) was moved verbatim to `lean/LegacyStated.lean`
-- on 2026-12-23; it is outside the root import closure (see that file's header).

/-! ## (I17): the residual projection bound -/

-- `residual_projection` (superseded legacy statement) was moved verbatim to `lean/LegacyStated.lean`
-- on 2026-12-23; it is outside the root import closure (see that file's header).

end CritFPTAS
