import CritFPTAS.SCPos0

/-!
# POS-0 (obligation `scforest`): monotonicity of `e` in the graph (v2, statement review)

Design report: `formalization/reports/SCFOREST-design.md` §10 (statement review item "POS-0
consumer gap"). Source (`proof/positive.md` §1, proof of (F1)): "`F_J(x) ≤ a_x e_J(x) ≤ 1 − a_x`",
with `1 − a_x = e(x) a_x`. POSITIVE uses the charge `e_J` of a subgraph `J`, so it needs
`e_J ≤ e`: the charge is monotone in the graph.

## Statements (all proved here; no `sorry`)

For `H ≤ G` on the same finite vertex type:
* `greenLen_mono_graph`: `G^H_l ≤ G_l` termwise (a simple path of `H` is a simple path of `G` of the
  same length);
* `greenTail_mono_graph`: the same for the tails `G_{[l,∞)}`;
* `cycleSum_mono_graph`: `D^H ≤ D` (fewer neighbours and fewer closing paths);
* `posE_mono_graph`: `e^H ≤ e`, and `posE'_mono_graph`: `e'^H ≤ e'`.

## Reused (exact names)

The injection pattern of `SCGreen.greenLe_mono_graph` ([GA-MONO], `SCGreenSplice.lean`):
`SimpleGraph.Walk.mapLe`, `SimpleGraph.Walk.isPath_mapLe`, `SimpleGraph.Walk.map_injective_of_injective`;
`Walks.greenLen`, `Walks.greenTail`, `CritFPTAS.cycleSum`, `SCPos0.posE`, `SCPos0.posE'`,
`SCPos0.greenLen_nonneg`, `SCPos0.cycleSum_nonneg`, `SCPos0.posE_nonneg`, `Walks.greenTail_nonneg`.
-/

set_option linter.unusedSectionVars false

namespace CritFPTAS
namespace SCPos0

open Finset Walks SimpleGraph

section mono

variable {V : Type*} [Fintype V] [DecidableEq V] {G H : SimpleGraph V} [DecidableRel G.Adj]
  [DecidableRel H.Adj]

/-- Sum over the simple paths of `H` of a functional of their length is at most the same sum over
the simple paths of `G`, for a nonnegative functional (the [GA-MONO] injection). -/
lemma path_sum_mono_graph (hHG : H ≤ G) (x y : V) (φ : ℕ → ℝ) (hφ : ∀ k, 0 ≤ φ k) :
    ∑ p : H.Path x y, φ p.1.length ≤ ∑ q : G.Path x y, φ q.1.length := by
  let f : H.Path x y → G.Path x y := fun p => ⟨p.1.mapLe hHG, (Walk.isPath_mapLe hHG).2 p.2⟩
  have hf : Function.Injective f := by
    intro p q hpq
    have h1 : (p.1.mapLe hHG) = (q.1.mapLe hHG) := congrArg Subtype.val hpq
    exact Subtype.ext (Walk.map_injective_of_injective Function.injective_id _ _ h1)
  calc ∑ p : H.Path x y, φ p.1.length
      = ∑ q ∈ (Finset.univ.image f), φ q.1.length := by
        rw [Finset.sum_image (fun p _ q _ hpq => hf hpq)]
        refine Finset.sum_congr rfl fun p _ => ?_
        simp [f]
    _ ≤ ∑ q : G.Path x y, φ q.1.length :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun q _ _ => hφ _

/-- `G^H_l ≤ G_l` termwise for `H ≤ G`. -/
lemma greenLen_mono_graph (hHG : H ≤ G) (d l : ℕ) (x y : V) :
    greenLen H d l x y ≤ greenLen G d l x y := by
  unfold greenLen
  rw [Finset.sum_filter, Finset.sum_filter]
  exact path_sum_mono_graph hHG x y (fun k => if k = l then ((d : ℝ)⁻¹) ^ k else 0)
    fun k => by split_ifs <;> positivity

/-- `G^H_{[l,∞)} ≤ G_{[l,∞)}` termwise for `H ≤ G`. -/
lemma greenTail_mono_graph (hHG : H ≤ G) (d l : ℕ) (x y : V) :
    greenTail H d l x y ≤ greenTail G d l x y := by
  unfold greenTail
  rw [Finset.sum_filter, Finset.sum_filter]
  exact path_sum_mono_graph hHG x y (fun k => if l ≤ k then ((d : ℝ)⁻¹) ^ k else 0)
    fun k => by split_ifs <;> positivity

/-- `D^H ≤ D` for `H ≤ G` (cycles of `H` are cycles of `G`). -/
lemma cycleSum_mono_graph (hHG : H ≤ G) (d : ℕ) (v : V) : cycleSum H d v ≤ cycleSum G d v := by
  unfold cycleSum
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  calc ∑ u ∈ univ.filter (H.Adj v), (d : ℝ)⁻¹ * greenTail H d 2 u v
      ≤ ∑ u ∈ univ.filter (H.Adj v), (d : ℝ)⁻¹ * greenTail G d 2 u v :=
        Finset.sum_le_sum fun u _ =>
          mul_le_mul_of_nonneg_left (greenTail_mono_graph hHG d 2 u v)
            (inv_nonneg.2 (Nat.cast_nonneg _))
    _ ≤ ∑ u ∈ univ.filter (G.Adj v), (d : ℝ)⁻¹ * greenTail G d 2 u v := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun u _ _ =>
          mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) (greenTail_nonneg G d 2 u v)
        intro u hu
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
        exact hHG hu

/-- **`e_J ≤ e`** (positive.md §1, proof of (F1): "`F_J(x) ≤ a_x e_J(x) ≤ 1 − a_x`"): the discounted
cycle charge is monotone in the graph. -/
theorem posE_mono_graph (hHG : H ≤ G) (d : ℕ) (x : V) : posE H d x ≤ posE G d x := by
  unfold posE
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun l _ => Finset.sum_le_sum fun z _ => ?_)
    (by norm_num)
  have hp : (0 : ℝ) ≤ ((d : ℝ)⁻¹) ^ l := pow_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) _
  exact mul_le_mul (mul_le_mul_of_nonneg_left (greenLen_mono_graph hHG d l x z) hp)
    (cycleSum_mono_graph hHG d z) (cycleSum_nonneg H d z)
    (mul_nonneg hp (greenLen_nonneg G d l x z))

/-- `e'_J ≤ e'` (fewer neighbours, each with a smaller charge). -/
theorem posE'_mono_graph (hHG : H ≤ G) (d : ℕ) (x : V) : posE' H d x ≤ posE' G d x := by
  unfold posE'
  refine add_le_add (posE_mono_graph hHG d x) ?_
  calc ∑ y ∈ univ.filter (H.Adj x), posE H d y
      ≤ ∑ y ∈ univ.filter (H.Adj x), posE G d y :=
        Finset.sum_le_sum fun y _ => posE_mono_graph hHG d y
    _ ≤ ∑ y ∈ univ.filter (G.Adj x), posE G d y := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun y _ _ => posE_nonneg G d y
        intro y hy
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
        exact hHG hy

end mono

end SCPos0
end CritFPTAS
