import CritFPTAS.WalksCycleD

/-!
# walks.md (14), D-part: an absolute bound for cycles at all lengths

Source: `proof/walks.md` §2 (lines 108–204), `paper/parts/green.tex` Theorem `thm:green`
(second assertion of `eq:bubble`) and §§`sec:splice`, `sec:cycleproof`.

**Statement.** For `d ≥ 2` there is `C_d` such that on every finite simple graph of maximum degree
at most `d+1` and from every vertex `a`,
`Σ_v G(a,v) D(v) ≤ C_d`, where `G` is the simple path Green function at weight `1/d`
(`greenFn`) and `D(v) = Σ_{C ∋ v} d^{-|C|}` is the unoriented simple cycle sum at all lengths,
written as `½ Σ_{u ∼ v} d^{-1} G_{[2,∞)}(u,v)` (a neighbour `u` and a simple path `u → v` of length
`≥ 2` close an oriented cycle through `v`; each unoriented cycle is counted twice).
This is exactly `Σ_v greenFn G d a v * cycleSum G d v` of `ScaleLocal.lean` after unfolding
`cycleSum`.

**Proof map** (all in the files `WalksCycleA–D`):
* (T1) `B = max_x Σ_y G(x,y)² ≤ C_d`: `green_square_sum` (`Walks.lean`).
* (16) splice: `splice_sq`; (17) distinct pairs: `Hc_le`; (18): `sum_green_Hc_le`
  (`WalksCycleB.lean`).
* (20) same failed target: `sum_tail_le` (`WalksCycleC.lean`).
* (19) charging cycles to the first failure, `D = U + V`, and the combination
  `F ≤ 27/8 + 27/4 (17√B + 6√B √(32B²F))`: `cycle_main` (`WalksCycleD.lean`).
* Conclusion from `F ≤ K₁ + K₂ √F` (here `F` is finite on each finite graph, and the bound is
  obtained from the same start `a`): `F ≤ 2K₁ + K₂²` (`le_of_le_add_sqrt`).
-/

namespace CritFPTAS
namespace Walks

open Finset

/-- `x ≤ K₁ + K₂ √x` with `x ≥ 0` implies `x ≤ 2K₁ + K₂²`. -/
lemma le_of_le_add_sqrt {x K₁ K₂ : ℝ} (hx : 0 ≤ x) (h : x ≤ K₁ + K₂ * Real.sqrt x) :
    x ≤ 2 * K₁ + K₂ ^ 2 := by
  have hs := Real.sq_sqrt hx
  nlinarith [sq_nonneg (Real.sqrt x - K₂)]

/-- **walks.md (14), D-part** (green.tex Theorem `thm:green`, `‖G c_G‖_∞ ≤ C_d`): uniformly over
finite simple graphs of maximum degree at most `d+1`, `sup_a Σ_v G(a,v) D(v) ≤ C_d`, with the
cycle sum `D(v)` written out as in `cycleSum` (`ScaleLocal.lean`). -/
theorem green_cycle_bound_explicit {d : ℕ} (hd : 2 ≤ d) : ∃ C : ℝ, ∀ (V : Type) [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj], (∀ v, G.degree v ≤ d + 1) →
      ∀ a : V, ∑ v, greenFn G d a v *
        ((1 / 2) * ∑ u ∈ Finset.univ.filter (G.Adj v), (d : ℝ)⁻¹ * greenTail G d 2 u v) ≤ C := by
  obtain ⟨B, hB⟩ := green_square_sum.{0} d hd
  refine ⟨2 * (27 / 8 + 27 / 4 * (17 * Real.sqrt B)) +
    (27 / 4 * (6 * Real.sqrt B * Real.sqrt (32 * B ^ 2))) ^ 2, ?_⟩
  intro V _ _ G _ hdeg a
  have hBV := hB V G hdeg
  have hB0 : 0 ≤ B := le_trans (sum_nonneg fun y _ => sq_nonneg _) (hBV a)
  change ∑ v, greenFn G d a v * cycD G d v ≤ _
  set F := ∑ v, greenFn G d a v * cycD G d v with hF
  have hF0 : 0 ≤ F := sum_nonneg fun v _ => mul_nonneg (greenFn_nonneg G d a v) (cycD_nonneg d v)
  have hmain := cycle_main hd hdeg hBV a
  rw [← hF] at hmain
  rw [Real.sqrt_mul (by positivity) F] at hmain
  refine le_of_le_add_sqrt hF0 (le_trans hmain (le_of_eq ?_))
  ring

end Walks
end CritFPTAS
