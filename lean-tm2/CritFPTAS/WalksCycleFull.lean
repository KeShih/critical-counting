import CritFPTAS.WalksCycle

/-!
# walks.md (14), full form: the D-part and the H-part together

Source: `proof/walks.md` §2, Theorem (14):
"Uniformly over the graph, `sup_a Σ_v G(a,v)(D(v)+H(v)) ≤ C_d`."

Lean names for the charges:

* `D(v)` is `cycD G d v = ½ Σ_{u ~ v} d⁻¹ greenTail G d 2 u v`. This is the cycle charge;
  `cycleSum` unfolds to the same expression (`green_cycle_bound` in `ScaleLocal.lean`).
* `H(v)` is `Hc G d v = Σ_{2 ≤ j < |V|} 2^{-j} offJ G d j v`. This is the charge of ordered pairs of
  distinct simple paths at dyadic scale `r = 2^j ≥ 4` with weight `1/r`; see `WalksCycleA.lean`
  and `WalksCycleB.lean`.

`green_cycle_H_bound` combines three proved results:

* the D-part `green_cycle_bound_explicit` (`WalksCycle.lean`);
* (18) `sum_green_Hc_le`, which says `Σ_v G(a,v) H(v) ≤ 32 B² Σ_y G(a,y) D(y)` (`WalksCycleB.lean`);
* the square-row bound `green_square_sum`, which gives `B = max_x Σ_y G(x,y)² ≤ C_d`.

The constant is `C + 32 B² C`, where `C` and `B` are the two constants of those theorems.
-/

namespace CritFPTAS
namespace Walks

open Finset

/-- **walks.md (14), full form.** For maximum degree `≤ d + 1` and every start `a`:
`Σ_v G(a,v) (D(v) + H(v)) ≤ C_d`. The constant comes before the graph. -/
theorem green_cycle_H_bound {d : ℕ} (hd : 2 ≤ d) : ∃ C : ℝ, ∀ (V : Type) [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj], (∀ v, G.degree v ≤ d + 1) →
      ∀ a : V, ∑ v, greenFn G d a v * (cycD G d v + Hc G d v) ≤ C := by
  obtain ⟨C, hC⟩ := green_cycle_bound_explicit hd
  obtain ⟨B, hB⟩ := green_square_sum.{0} d hd
  refine ⟨C + 32 * B ^ 2 * C, fun V _ _ G _ hdeg a => ?_⟩
  have hD : ∑ v, greenFn G d a v * cycD G d v ≤ C := by
    simpa [cycD] using hC V G hdeg a
  have hH := sum_green_Hc_le (G := G) hd (hB V G hdeg) a
  have hB2 : 0 ≤ 32 * B ^ 2 := by positivity
  have hDB := mul_le_mul_of_nonneg_left hD hB2
  have hsplit : ∑ v, greenFn G d a v * (cycD G d v + Hc G d v)
      = ∑ v, greenFn G d a v * cycD G d v + ∑ v, greenFn G d a v * Hc G d v := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ => by ring
  rw [hsplit]
  linarith

end Walks
end CritFPTAS
