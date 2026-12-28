import CritFPTAS.ApproxHyp

/-!
# UA → DA, DAz conversion (algorithm.md §3)

Source: `proof/algorithm.md` §3 (lines 42–53).

From the approximation of `UA` (APPROX-HYP) we obtain an approximation of `DA` (and of the companion
`DAz`) for the learned local factor `b = tableFactor tab` of HYP-M:

* **Cutoff.** `H₀ = C log((2n+2)/s)`; Hölder gives `‖DA · 1_{H > H₀}‖_{2,μ_t} ≤ s/2`
  (`H` has a fixed exponential moment by SCALE-U / HYP-M).
* **Multiplier.** A multiplier equal to `D/U` on `H ≤ H₀`, vanishing above `H₀+2`, between `0` and
  `D/U` elsewhere, has gauge `e^{O(H₀)}`; two partial-sum counters (for `H` and `log(D/U)`, rounded)
  realise it as a contraction.  Shrinking the hypothesis accuracy by `e^{-O(H₀)}` gives gauge
  `e^{O(L)}` and error `≤ s` for `DA`.
* **Companion `DAz`.** Use a permutation with a live slot first and (A1) `DAz = q (DA)₁/b₁`
  (or `DA/(1+λ)` with no live child); the loss in norm is bounded.  The initial condition
  `a(∅) = 1` is imposed.

* `ua_to_da` **(UA-DA node)**: produces the HYP-M table `tab`, its moment bound `MomentBound`, and
  — in every directed problem and at every level — predictions `(a, v)` with `a(∅) = 1`, both of
  gauge `e^{O(L)}`, that are a level-`s` approximation (`LevelApprox`) of the exact pair
  `(DA, DAz) = (exactA b, exactV b)` for `b = tableFactor tab`.  Depends on HYP-M (`HYPM`), SCALE-U
  (the `H`/`D/U` moments, carried inside `HYPM`), and APPROX-HYP (`ApproxHyp`).
-/

namespace CritFPTAS

open Finset

-- `ua_to_da` (superseded legacy statement) was moved verbatim to `lean/LegacyStated.lean`
-- on 2026-12-23; it is outside the root import closure (see that file's header).

end CritFPTAS
