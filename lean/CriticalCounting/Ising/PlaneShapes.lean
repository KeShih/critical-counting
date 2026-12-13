import CriticalCounting.Ising.Cycles.Trees
import Mathlib.Data.Fintype.BigOperators

/-!
# Plane shapes in the ordered-tree expansion (§1.4)

Erase cycle labels and site separators; keep ordered children. A binary code
of length exactly twice the number of vertices enumerates every such plane
forest. In particular the trees in `H.trees ord W x k` have k descendants
and can be grouped into at most 4^k shape fibers. **The erasure is not
injective on labeled forests**; every object in a fiber is summed.

Indexing: `layer k` holds the shapes behind `[z^{k+1}] B` (trees with `k + 1` cycles,
`k` descendants); if every component is discounted by `ξ`, the restoring factor is
`ξ^{−(k+1)}`. The fiber sums depend on the admissible order `ord` (erasing the slot
separators makes the flattened child order orientation-dependent); only their total is
independent of `ord`, so a device must use the same `ord` as its proposal. Only the
outer regrouping is formalized; that a fiber sum is the paper's product of retained
component masses with ancestor masks enforced is not (see `Ising/AncestorMask.lean`).
The consumers `TapeBridge.reps_le_of_shapes` and `WalkNorm.RetainedBudget.shapes_le`
still take the `4^k` count as a hypothesis; `card_layer_le` discharges it for `layer`.

Contributed through the Dot helper handoff budget-and-cost-20261213; rechecked here.
-/

noncomputable section
open Finset PowerSeries
namespace CriticalCounting.Ising

/-- First child / next sibling, with no edge labels or slot separators. -/
inductive PlaneShape where
  | nil : PlaneShape
  | branch : PlaneShape → PlaneShape → PlaneShape
  deriving DecidableEq

namespace PlaneShape

def nodes : PlaneShape → ℕ
  | .nil => 0
  | .branch t u => nodes t + nodes u + 1

def erase {E : Type*} : CycleForest E → PlaneShape
  | .nil => .nil
  | .skip F => erase F
  | .cons _ K F => .branch (erase K) (erase F)

@[simp] theorem nodes_erase {E : Type*} (F : CycleForest E) : (erase F).nodes = F.size := by
  induction F <;> simp_all [erase, nodes, CycleForest.size]

/-- One opening and one closing bit for each nonempty branch. -/
def code : PlaneShape → List Bool
  | .nil => []
  | .branch t u => true :: (code t ++ (false :: code u))

@[simp] theorem length_code (t : PlaneShape) : t.code.length = 2 * t.nodes := by
  induction t with
  | nil => simp [code, nodes]
  | branch t u ht hu =>
    simp only [code, nodes, List.length_cons, List.length_append, ht, hu]
    omega

/-- Parse one forest followed by a closing bit, leaving the remaining input. -/
def parse : ℕ → List Bool → Option (PlaneShape × List Bool)
  | 0, _ => none
  | _ + 1, [] => none
  | _ + 1, false :: z => some (.nil, z)
  | n + 1, true :: z =>
    (parse n z).bind fun p => (parse n p.2).map fun q => (.branch p.1 q.1, q.2)

theorem parse_code (t : PlaneShape) (n : ℕ) (hn : t.nodes < n) (rest : List Bool) :
    parse n (t.code ++ false :: rest) = some (t, rest) := by
  induction t generalizing n rest with
  | nil =>
    cases n with
    | zero => omega
    | succ n => rfl
  | branch t u ht hu =>
    cases n with
    | zero => omega
    | succ n =>
      rw [nodes] at hn
      have h₁ := ht n (by omega) (u.code ++ false :: rest)
      have h₂ := hu n (by omega) rest
      simp [code, List.append_assoc, parse, h₁, h₂]

theorem code_injective : Function.Injective code := by
  intro t u h
  have ht := parse_code t (t.nodes + u.nodes + 1) (by omega) []
  have hu := parse_code u (t.nodes + u.nodes + 1) (by omega) []
  rw [h, hu] at ht
  exact (Prod.mk.inj (Option.some.inj ht)).1.symm

/-- Invalid codes are sent to the empty shape. The size filter below
prevents any extra shape from appearing. -/
def read (n : ℕ) (b : List.Vector Bool (2*n)) : PlaneShape :=
  ((parse (n+1) (b.1 ++ [false])).getD (.nil, [])).1

/-- An explicit enumeration from at most `4^n` bit strings, independent of G. -/
def layer (n : ℕ) : Finset PlaneShape :=
  (univ.image (read n)).filter fun t => t.nodes = n

@[simp] theorem mem_layer {n : ℕ} {t : PlaneShape} : t ∈ layer n ↔ t.nodes = n := by
  refine ⟨fun h => (mem_filter.mp h).2, fun ht => mem_filter.mpr ⟨?_, ht⟩⟩
  let b : List.Vector Bool (2*n) := ⟨t.code, by rw [length_code, ht]⟩
  refine mem_image.mpr ⟨b, mem_univ _, ?_⟩
  change ((parse (n+1) (t.code ++ false :: [])).getD (.nil, [])).1 = t
  rw [parse_code t (n+1) (by omega)]
  rfl

theorem card_layer_le (n : ℕ) : (layer n).card ≤ 4^n := by
  unfold layer
  refine (card_filter_le _ _).trans (card_image_le.trans ?_)
  rw [card_univ, card_vector, Fintype.card_bool, pow_mul]
  norm_num

/-- One emitted object per shape, even if distinct shapes yield equal outputs. -/
theorem plan_length {α : Type*} (emit : PlaneShape → α) (n : ℕ) :
    ((layer n).toList.map emit).length ≤ 4^n := by
  rw [List.length_map, length_toList]
  exact card_layer_le n

/-- Fiberwise regrouping needs no choice of one labeled representative.
It applies equally to restricted or unrestricted finite support. -/
theorem group_by_shape {α : Type*} (A : Finset α) (n : ℕ) (shape : α → PlaneShape)
    (h : ∀ a ∈ A, (shape a).nodes = n) (weight : α → ℝ) :
    (∑ a ∈ A, weight a) =
      ∑ s ∈ layer n, ∑ a ∈ A with shape a = s, weight a := by
  exact (sum_fiberwise_of_maps_to (g := shape) (t := layer n) (s := A)
    (fun a ha => mem_layer.mpr (h a ha)) weight).symm

variable {V E : Type*} (H : WeightedMultigraph V E) [Fintype V] [DecidableEq V]
  [Fintype E] [DecidableEq E] (ord : V → Finset E → List V)

/-- Existing coefficient identity with the outer sum now indexed by the
enumerated shapes of the descendant forest. A fixed outer root makes
the total number of cycles `k+1`, not `k`. -/
theorem coeff_by_shape (hord : H.IsOrientation ord) (W : Finset V) (x : V) (k : ℕ) :
    coeff (k+1) (H.Bser W x) =
      ∑ s ∈ layer k, ∑ T ∈ H.trees ord W x k with erase T.2 = s,
        (∏ e ∈ T.1, H.t e) * T.2.signedWeight H.t := by
  rw [H.coeff_succ_Bser_eq_sum_trees ord hord]
  refine group_by_shape (H.trees ord W x k) k (fun T => erase T.2) ?_
    (fun T => (∏ e ∈ T.1, H.t e) * T.2.signedWeight H.t)
  intro T hT
  rw [nodes_erase]
  exact ((H.mem_trees ord).mp hT).2.2

end PlaneShape
end CriticalCounting.Ising
end
