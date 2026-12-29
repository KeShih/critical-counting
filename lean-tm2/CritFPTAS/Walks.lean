import CritFPTAS.WalksTail
import CritFPTAS.WalksCore

/-!
# walks.md (T1): the squared simple path Green rows are bounded (FROZEN STATEMENTS)

Source: `proof/walks.md` (T1) (line 8) and §2 line 1 (Green tail); `paper/parts/green.tex`
Theorem `thm:green` (first assertion, eq. `eq:bubble`) and §`sec:splice`
(`G_{[l,∞)}(x,y) ≤ B_*/l`).

## Conventions (faithfulness)

* `greenFn G d x y = Σ_{p : G.Path x y} d^{-length p}` (`WalksDefs.lean`): vertex-simple paths
  (Mathlib `SimpleGraph.Path`), all lengths `l ≥ 0`, the trivial path included, weight `d^{-l}`.
  This is `G = Σ_l G_l` of walks.md line 3 / green.tex line 7 verbatim.
* The graph is an arbitrary finite simple graph on a type `V : Type u` with
  `G.degree v ≤ d + 1` for every `v` ("maximum degree at most `d+1`"); no regularity,
  connectivity, girth or expansion assumption; `d ≥ 2` as in walks.md line 3.
* The constant depends only on `d` (it is chosen before the graph): `∃ C, ∀ V G, …`.
* Slots, padding and incoming darts are conventions of the *stopped walk*, not of `G`; they enter
  only the proof (`WalksModel.lean`: `h_a(y) = d G(a,y)/(d+1)` off the start for a vertex start).
  From a dart start the visitation probabilities are `≤ G` termwise; this comparison is what
  scale.md and walks.md §2 use, and it needs no statement here.
* Downstream use (scale.md Lemma 2, via V1-moments.md §4): `G_{[l,∞)}(x,y) ≤ B_*/l` where
  `B_* = max_x Σ_y G(x,y)²`. This is `green_tail_le` (unconditional, from any bound `B` on the
  squared rows) and `green_tail_bound` (with the constant of `green_square_sum`).
-/

namespace CritFPTAS
namespace Walks

universe u

/-- **(T1), first part** (walks.md (T1); green.tex Theorem `thm:green`, `eq:bubble`):
`max_x Σ_y G(x,y)² ≤ C_d` uniformly over finite simple graphs of maximum degree `≤ d+1`. -/
theorem green_square_sum (d : ℕ) (hd : 2 ≤ d) :
    ∃ C : ℝ, ∀ (V : Type u) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) → ∀ x : V, ∑ y, greenFn G d x y ^ 2 ≤ C := by
  obtain ⟨C, hC⟩ := visit_square_bound.{u} d hd
  refine ⟨(((d : ℝ) + 1) / d) ^ 2 * C, fun V _ _ G _ hdeg x => ?_⟩
  exact (green_sq_le_visit_sq G d (by omega) x).trans
    (mul_le_mul_of_nonneg_left (hC V G hdeg x) (by positivity))

/-- **Green tail, unconditional form** (walks.md §2, green.tex §`sec:splice`): on any finite
simple graph, if all squared Green rows are at most `B` then `l · G_{[l,∞)}(x,y) ≤ B`. -/
theorem green_tail_le {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (d : ℕ) (B : ℝ) (hB : ∀ x, ∑ y, greenFn G d x y ^ 2 ≤ B)
    (l : ℕ) (x y : V) : (l : ℝ) * greenTail G d l x y ≤ B :=
  tail_le_of_sq_bound G d B hB l x y

/-- **Green tail with a uniform constant**: `G_{[l,∞)}(x,y) ≤ C_d / l`. This is the form used by
scale.md Lemma 2 ("the chance of a simple continuation of this length reaching z is
`O_d(1/N)`"). -/
theorem green_tail_bound (d : ℕ) (hd : 2 ≤ d) :
    ∃ C : ℝ, ∀ (V : Type u) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) → ∀ (l : ℕ) (x y : V), (l : ℝ) * greenTail G d l x y ≤ C := by
  obtain ⟨C, hC⟩ := green_square_sum.{u} d hd
  exact ⟨C, fun V _ _ G _ hdeg l x y => green_tail_le G d C (hC V G hdeg) l x y⟩

end Walks
end CritFPTAS
