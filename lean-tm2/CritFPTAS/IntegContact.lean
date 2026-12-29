import CritFPTAS.IntegDefs
import CritFPTAS.IntegVector
import CritFPTAS.IntegSubspace

/-!
# Deterministic integration §4: integration against an unknown contraction product

Source: `proof/integration.md` §4 (lines 111–124).

We construct a **signed rational matrix product** on the enlarged alphabet whose value against
*every* contraction product approximates the true live integral to additive error `η`.

* `wordApply` / `trueLiveIntegral`: for a contraction product `A` on the enlarged alphabet `Fin m`
  over `k` cuts and the live weights `wt` on enlarged-letter words, the true integral is
  `∑_ℓ wt(ℓ) ⟨v, A_0(ℓ₀)⋯A_{k-1}(ℓ_{k-1}) u⟩`.  The signed product value is
  `mpObjective (cast Crat) f e k A u v` (`CritFPTAS.mpObjective`, GramSDP), which expands to
  `∑_ℓ (eᵀ ∏_j C_j(ℓ_j) f) ⟨v, A_0(ℓ₀)⋯ u⟩` — the same word sum with the scalar coefficients
  `eᵀ ∏ C f` in place of `wt(ℓ)`.
* `contact_integration` **(§4 main node)**: there is a rational core family `Crat` (and unit
  endpoints `f, e`) of polynomial width and bit length such that the signed product agrees with the
  true integral to `η` uniformly over all contraction products `A` (any test space, any width).
  Dependencies: (I14) `continuation_vector_decomp`, (I17) `residual_projection`, (I10)
  `scalar_integral_poly` (entries), INTERSECTION via (I12).
-/

namespace CritFPTAS

open Finset Matrix
open scoped RealInnerProductSpace

variable {m k : ℕ}

/-- The contraction product applied along one enlarged-letter word `ℓ`:
`A_0(ℓ₀) (A_1(ℓ₁) (⋯ (A_{k-1}(ℓ_{k-1}) u)))`. -/
noncomputable def wordApply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (A : ℕ → Fin m → E →L[ℝ] E) (ℓ : Fin k → Fin m) (u : E) : E :=
  ((List.finRange k).map (fun j : Fin k => A (j : ℕ) (ℓ j))).foldr (fun T w => T w) u

/-- The true live integral of a contraction product `A` against the live weights `wt`:
`∑_ℓ wt(ℓ) ⟨v, A_0(ℓ₀)⋯A_{k-1}(ℓ_{k-1}) u⟩`. -/
noncomputable def trueLiveIntegral {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (wt : (Fin k → Fin m) → ℝ) (A : ℕ → Fin m → E →L[ℝ] E) (u v : E) : ℝ :=
  ∑ ℓ : Fin k → Fin m, wt ℓ * ⟪v, wordApply A ℓ u⟫

-- `contact_integration` (superseded legacy statement) was moved verbatim to `lean/LegacyStated.lean`
-- on 2026-12-23; it is outside the root import closure (see that file's header).

end CritFPTAS
