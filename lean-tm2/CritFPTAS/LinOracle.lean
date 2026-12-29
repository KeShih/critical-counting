import CritFPTAS.IntegDefs
import Mathlib.Topology.Order.Compact
import Mathlib.Analysis.InnerProductSpace.Continuous

/-!
# SDP linear-oracle precision (algorithm.md §4.1)

Source: `proof/algorithm.md` §4 (the semidefinite oracle) and §4.1 (precision).  The exactness of
the oracle — the best linear value over contraction products equals `√(Gram program)`, attained at
width `m·r + 1` — is already formal (`CritFPTAS.mpObjective_le_sqrt_sdp`,
`CritFPTAS.sqrt_sdp_le_mpObjective`, SDP-EXACT).  This file adds the **precision** half (SDP-PREC).

* `lin_oracle_exists` **(proved leaf)**: the information-theoretic content of the oracle — over a
  compact convex feasible set the linear objective (A5) `y ↦ 2⟨Lx+c, Ly⟩` attains its maximum; an
  exact maximizer exists.  (The algorithmic content is the polynomial-time rational computation
  below.)
* `sdp_strict_feasibility` **(I/obligation)**: reachability gives full row ranks, hence a rational
  strictly feasible point (diagonal blocks `G_{j-1}/2`) of polynomial bit length with `2^{-poly}`
  eigenvalue/slack margins — so the body contains a ball of radius `2^{-poly}` and lies in one of
  radius `2^{poly}`.
* `ellipsoid_output` **(obligation; Mathlib lacks the ellipsoid method)**: from such a ball-in /
  ball-out guarantee, a rational feasible point is computable to additive accuracy `η₀²/64` in the
  squared objective, in polynomial bit time.  Stated hypothesis-free (a clean obligation node).
* `lin_oracle_poly` **(SDP-PREC main node)**: assembling the above with the rounding of contractions
  (total operator error `η₀/(4B₀)`), the rational linear oracle returns a contraction product whose
  objective is within `η₀` of the optimum, in polynomial time.
-/

namespace CritFPTAS

open Finset Matrix
open scoped RealInnerProductSpace

/-! ## The exact linear maximizer over a compact convex set (proved leaf) -/

/-- **Linear-oracle existence** (`proof/algorithm.md` §4: the objective (A5) is a linear functional
over the compact convex `𝒦`).  For continuous linear `L`, a vector `c`, a point `x`, and a nonempty
compact feasible set `𝒦`, the objective `y ↦ 2⟨L x + c, L y⟩` attains its maximum on `𝒦`. -/
theorem lin_oracle_exists {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] (L : E →L[ℝ] F) (c : F) (x : E)
    (𝒦 : Set E) (hcomp : IsCompact 𝒦) (hne : 𝒦.Nonempty) :
    ∃ y ∈ 𝒦, ∀ z ∈ 𝒦, 2 * ⟪L x + c, L z⟫ ≤ 2 * ⟪L x + c, L y⟫ := by
  have hcont : Continuous (fun z : E => 2 * ⟪L x + c, L z⟫) :=
    (continuous_const.inner L.continuous).const_mul 2
  obtain ⟨y, hy, hmax⟩ := hcomp.exists_isMaxOn hne hcont.continuousOn
  exact ⟨y, hy, fun z hz => hmax hz⟩

/-! ## Rational precision of the SDP oracle (§4.1) -/

-- `sdp_strict_feasibility` (superseded legacy statement) was moved verbatim to `lean/LegacyStated.lean`
-- on 2026-12-23; it is outside the root import closure (see that file's header).

-- `ellipsoid_output` (superseded legacy statement) was moved verbatim to `lean/LegacyStated.lean`
-- on 2026-12-23; it is outside the root import closure (see that file's header).

-- `lin_oracle_poly` (superseded legacy statement) was moved verbatim to `lean/LegacyStated.lean`
-- on 2026-12-23; it is outside the root import closure (see that file's header).

end CritFPTAS
