import CritFPTAS.Imports
import Mathlib.Combinatorics.SimpleGraph.Walk.Counting
import Mathlib.Combinatorics.SimpleGraph.Paths

/-!
# The simple path Green function at weight `1/d` (walks.md §1, green.tex §"sec:green")

Source: `proof/walks.md` lines 3–9 (definitions and (T1)), `paper/parts/green.tex` lines 5–15
(Theorem `thm:green`) and §`sec:splice` (the Green tail `G_{[l,∞)}(x,y) ≤ B_*/l`).

* `G_l(x,y)` is the sum of `d^{-l}` over **vertex-simple** paths of length `l` from `x` to `y`,
  with `G_0 = I`; `G = Σ_l G_l`; `G_J = Σ_{l∈J} G_l`.
* A vertex-simple path is Mathlib's `SimpleGraph.Path` (a walk with no repeated vertex).
  On a simple graph a path is determined by its vertex sequence, so summing over
  `G.Path x y` is the same as summing over lists of distinct vertices with consecutive
  adjacency from `x` to `y`. The trivial path (length `0`, weight `1`) is included when `x = y`.
* No slots, ports, padding or darts enter the definition of `G`: these conventions only
  enter the *stopped walk* used in the proof, whose visitation probabilities are compared with
  `G` (`h_a(y) = d·G(a,y)/(d+1)` off the start for a vertex start, and `≤ G(x,y)` from any start).
-/

namespace CritFPTAS
namespace Walks

open Finset SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The simple path Green function `G(x,y) = Σ_{simple paths x → y} d^{-length}`
(walks.md line 3, green.tex line 7). -/
noncomputable def greenFn (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) (x y : V) : ℝ :=
  ∑ p : G.Path x y, ((d : ℝ)⁻¹) ^ p.1.length

/-- The Green tail `G_{[l,∞)}(x,y)`: the same sum restricted to paths of length at least `l`
(walks.md §2 line 1, green.tex §`sec:splice`). -/
noncomputable def greenTail (G : SimpleGraph V) [DecidableRel G.Adj] (d l : ℕ) (x y : V) : ℝ :=
  ∑ p ∈ (univ : Finset (G.Path x y)).filter (fun p => l ≤ p.1.length), ((d : ℝ)⁻¹) ^ p.1.length

/-- `G_l(x,y)`: paths of length exactly `l`. -/
noncomputable def greenLen (G : SimpleGraph V) [DecidableRel G.Adj] (d l : ℕ) (x y : V) : ℝ :=
  ∑ p ∈ (univ : Finset (G.Path x y)).filter (fun p => p.1.length = l), ((d : ℝ)⁻¹) ^ p.1.length

section basic

variable (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ)

lemma greenFn_nonneg (x y : V) : 0 ≤ greenFn G d x y :=
  Finset.sum_nonneg fun _ _ => pow_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) _

lemma greenTail_nonneg (l : ℕ) (x y : V) : 0 ≤ greenTail G d l x y :=
  Finset.sum_nonneg fun _ _ => pow_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) _

lemma greenTail_le_greenFn (l : ℕ) (x y : V) : greenTail G d l x y ≤ greenFn G d x y :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    fun _ _ _ => pow_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) _

/-- Reversal of paths: `G(x,y) = G(y,x)`. -/
lemma greenFn_symm (x y : V) : greenFn G d x y = greenFn G d y x := by
  unfold greenFn
  refine Fintype.sum_equiv
    ⟨Path.reverse, Path.reverse, fun p => by ext1; simp, fun p => by ext1; simp⟩ _ _ ?_
  intro p
  simp [Path.reverse]

/-- The trivial path: `G(x,x) ≥ 1`. -/
lemma one_le_greenFn_self (x : V) : 1 ≤ greenFn G d x x := by
  unfold greenFn
  have := Finset.single_le_sum (f := fun p : G.Path x x => ((d : ℝ)⁻¹) ^ (p : G.Walk x x).length)
    (fun _ _ => pow_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) _) (Finset.mem_univ Path.nil)
  simpa using this

end basic

end Walks
end CritFPTAS
