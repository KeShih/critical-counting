import CritFPTAS.UADA
import CritFPTAS.LinOracle
import CritFPTAS.IntegContact
import CritFPTAS.IntegCompress
import CritFPTAS.FWConverge

/-!
# The learner bridge: HYP-FIT (algorithm.md §4)

Source: `proof/algorithm.md` §4 and the Frank–Wolfe machinery of `CritFPTAS.FWConverge`.

This file ties together the deterministic-integration obligations into the node **HYP-FIT**: on
every directed problem the convex fitting returns predictions `(a, v)` with `a(∅) = 1` whose
quadratic residual loss is `≤ 2 C N s² + δ`, which is exactly the hypothesis `conditional_counting`
/ `conditional_counting_loss` (Main.lean) consume.

Pieces:
* `fw_poly_iterations` **(proved leaf)**: the Frank–Wolfe iteration-count arithmetic — after
  `⌈γ⁻¹ log(8 h₀/(5δ))⌉` iterations the gap is `≤ δ` (`CritFPTAS.fw_iterations` at the explicit
  count).  With `γ⁻¹ = 8K²B²/δ` this is the polynomial iteration count of §4.2.
* `learner_cost_mul_poly` **(proved leaf — the polynomial-cost composition)**: one Frank–Wolfe
  iteration costs a polynomial number of `TimeM` steps (Gram inversions by
  `CriticalCounting.Walks.solveM`, bound `solveM_time_le`; herdings by `CriticalCounting.Walks.herd`,
  `norm_herd_sub_le`); multiplying by the polynomial iteration count keeps the total polynomial
  (`poly · poly = poly`).
* `learner_near_minimizer` **(obligation)**: the Frank–Wolfe learner over the gauge ball (linear
  oracle `LinOracle`, integration `IntegContact`, compression `IntegCompress`) reaches within `δ` of
  the loss minimum; since the UA→DA reference `(a₀, v₀)` is feasible, the output has
  `loss ≤ loss(a₀, v₀) + δ`.
* `hyp_fit` **(HYP-FIT, proved assembly)**: composes `ua_to_da` (APPROX-HYP + HYP-M),
  `learner_near_minimizer` and `hypfit_of_near_minimizer` into the loss bound, with `MomentBound`.
-/

namespace CritFPTAS

open Finset

/-! ## The Frank–Wolfe iteration-count arithmetic (proved leaf) -/

/-- **FW iteration count** (`proof/algorithm.md` §4.2).  If the gap satisfies
`h k ≤ (1-γ)^k h₀ + 3δ/8` then after `⌈γ⁻¹ log(8 h₀/(5δ))⌉` iterations it is `≤ δ`. -/
theorem fw_poly_iterations {γ δ h0 : ℝ} (h : ℕ → ℝ) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (hδ : 0 < δ)
    (hh0 : 0 ≤ h0) (hbound : ∀ k, h k ≤ (1 - γ) ^ k * h0 + 3 * δ / 8) :
    h (Nat.ceil (Real.log (8 * h0 / (5 * δ)) / γ)) ≤ δ :=
  fw_iterations h hγ0 hγ1 hδ hh0 hbound _ (Nat.le_ceil _)

/-! ## Polynomial cost composition (proved leaf) -/

/-- **Polynomial cost of the learner** (the "polynomial cost" obligation, `proof/algorithm.md` §4).
One Frank–Wolfe iteration performs a bounded number of Gram solves (cost `n · levelBound n σ` by
`CriticalCounting.Walks.solveM_time_le`) and herdings (`CriticalCounting.Walks.herd`), so its
`TimeM` step count `perIter` is polynomial in `(n, 1/ε)`; `fw_poly_iterations` bounds the iteration
count `iters` polynomially.  The whole learner then costs `iters · perIter`, polynomial by
`poly · poly = poly`. -/
theorem learner_cost_mul_poly {n invε iters perIter c₁ c₂ : ℕ}
    (h1 : iters ≤ (n + invε + 2) ^ c₁) (h2 : perIter ≤ (n + invε + 2) ^ c₂) :
    iters * perIter ≤ (n + invε + 2) ^ (c₁ + c₂) := by
  calc iters * perIter ≤ (n + invε + 2) ^ c₁ * (n + invε + 2) ^ c₂ := Nat.mul_le_mul h1 h2
    _ = (n + invε + 2) ^ (c₁ + c₂) := (pow_add _ _ _).symm

/-! ## The learner obligation (orchestrator audit, 2026-12-22)

An earlier draft stated a node `fw_returns_near_minimizer` for **arbitrary** radii `Rcomp`, `Rout`.
As stated it was **false**: for `Rout < 1` no `a` with `a(∅) = 1` has gauge `Rout`
(`InGauge.abs_le`). With `Rcomp ≤ Rout` and `1 ≤ Rout` it is true but carries no information about the
algorithm, because a near-infimum point of `K_{Rcomp}` exists by the completeness of `ℝ`. The node
was removed (GAPS.md P15).

The learner's real obligation is about the **concrete** algorithm: the Frank–Wolfe iterate computed
by the actual linear oracle, integration and compression procedures is a near-minimizer of the loss
over `K_R`. That statement needs the concrete learner as a definition. It belongs to the Milestone A
algorithm design (DAG node `ALG-LEARNER`), where `zhat` is the algorithm's output and not a choice. -/

/-! ## HYP-FIT -/

-- `hyp_fit` (superseded legacy statement) was moved verbatim to `lean/LegacyStated.lean`
-- on 2026-12-23; it is outside the root import closure (see that file's header).

/-! ## Bridge to the conditional counting theorem -/

-- `fitting_of_hyp_fit` (superseded legacy statement) was moved verbatim to `lean/LegacyStated.lean`
-- on 2026-12-23; it is outside the root import closure (see that file's header).

end CritFPTAS
