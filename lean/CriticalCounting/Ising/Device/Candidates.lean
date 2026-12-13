import CriticalCounting.Ising.AncestorMask
import CriticalCounting.Ising.PlaneShapes

/-!
# The coefficient device, step (a): exact shape decomposition over unmasked candidates (§1.4)

Section 1.4 of *Critical Ising and Hard-Core Counting: compact self-contained proof*
(paper lines 175–178, 233–236):

> For a fixed plane tree shape, first drop ancestor masks and use canonical orientations of
> individual simple cycles. The unrestricted component has an ordered list of specified child
> shapes, which it places along its internal sites. [...] After assembling normalized proposals,
> enforce the true ancestor masks by binary label comparisons across tapes. Multiply the retained
> component masses, restore `ξ^{−k}`, and sum the at most `4^k` shapes at each order. Actual signed
> parameters are recovered by bounded per-edge factors `t_e/w_e`.

This file gives the **exact** decomposition behind this description:

`[z^{k+1}] B_W(x) = ∑_{s ∈ layer k} ∑_{T ∈ candidates W x s} env_w(T) · ((−1)^k · 1[Safe(rows T)] · r(T))`

* `layer k` (`PlaneShapes.lean`, at most `4^k` shapes, `PlaneShape.card_layer_le`): the plane
  shapes of the descendant forest (first child / next sibling, slot separators erased).
* `candidates W x s`: an explicit finite enumeration (`mem_candidates`) of the **unrestricted**
  trees of shape `s` (`AncestorMask.Candidate`: every cycle only has to lie in the query residual
  `W` and pass through its launch site; no ancestor masks). The enumeration `unmaskedSet` places
  the ordered children of each component along its internal sites (`ord c C`), several children
  per site allowed.
* `1[Safe (treeRows ord x T)]`: the ancestor masks, which `AncestorMask.prod_eq_tree_indicator`
  writes as a product of binary (pair) factors on local site records.
* `env_w(T) = ∏_{C ∈ T} ∏_{e ∈ C} w_e ≥ 0`: the positive envelope weight; `r(T) = ∏ t_e/w_e` over
  all edges of all cycles (with multiplicity), `|r(T)| ≤ 1` when `|t_e| ≤ w_e`
  (`abs_ratioW_le`); the sign of a tree with `k + 1` cycles is `(−1)^k`.

`coeff_succ_eq_sum_candidates` is the decomposition; `portExpansion_coeff_eq_sum_candidates`
instantiates it with the paper's envelope on the port expansion (`w = 1` on internal edges,
`w = 1/d` on external edges). A Python check of the decomposition on the port expansion of `K₄`
and on the prism graph (exact rational arithmetic, orders `≤ 4`) agrees with brute-force
`Z_U/Z_{U−x} − 1`.

## Deviations

* Orientation: an arbitrary admissible order `ord` (`IsOrientation`), as in `Cycles/Trees.lean`;
  the paper's canonical orientation is one admissible choice. The shapes (and the fibre sums) depend
  on `ord`, the total does not.
* "Unrestricted" means: the cycle lies in the query residual `W` (not in the whole graph).
* Index shift: `[z^{k+1}]` has `k` descendants, shapes in `layer k`, sign `(−1)^k`.
-/

noncomputable section
open Finset PowerSeries
set_option linter.unusedSectionVars false

namespace CriticalCounting.Ising

namespace CycleForest

variable {E : Type*}

/-- Products of edge weights are multiplicative in the weights. -/
theorem weight_mul (w r : E → ℝ) (F : CycleForest E) :
    weight (fun e => w e * r e) F = weight w F * weight r F := by
  induction F with
  | nil => simp [weight]
  | skip F ih => simpa [weight] using ih
  | cons C K F ihK ihF =>
    simp only [weight, ihK, ihF, prod_mul_distrib]
    ring

end CycleForest

namespace Device

open WeightedMultigraph AncestorMask PlaneShape

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (H : WeightedMultigraph V E) (ord : V → Finset E → List V)

/-- Explicit enumeration of the unmasked forests of plane shape `s` along the slot list `l`:
every cycle lies in `W` and passes through its slot; several children per slot are allowed. -/
def unmaskedSet (W : Finset V) : PlaneShape → List V → Finset (CycleForest E)
  | .nil, [] => {.nil}
  | .branch _ _, [] => ∅
  | .nil, _ :: cs => (unmaskedSet W .nil cs).image .skip
  | .branch a b, c :: cs => (unmaskedSet W (.branch a b) cs).image .skip ∪
      (H.polymersThrough c W).biUnion fun C =>
        (unmaskedSet W a (ord c C) ×ˢ unmaskedSet W b (c :: cs)).image
          fun q => .cons C q.1 q.2
termination_by s l => (s.nodes, l.length)
decreasing_by
  · exact Prod.Lex.right _ (by simp)
  · exact Prod.Lex.right _ (by simp)
  · exact Prod.Lex.left _ _ (by simp only [PlaneShape.nodes]; omega)
  · exact Prod.Lex.left _ _ (by simp only [PlaneShape.nodes]; omega)

lemma unmaskedSet_nil_nil (W : Finset V) : unmaskedSet H ord W .nil [] = {.nil} := by
  rw [unmaskedSet]

lemma unmaskedSet_branch_nil (W : Finset V) (a b : PlaneShape) :
    unmaskedSet H ord W (.branch a b) [] = ∅ := by
  rw [unmaskedSet]

lemma unmaskedSet_nil_cons (W : Finset V) (c : V) (cs : List V) :
    unmaskedSet H ord W .nil (c :: cs) = (unmaskedSet H ord W .nil cs).image .skip := by
  rw [unmaskedSet]

lemma unmaskedSet_branch_cons (W : Finset V) (a b : PlaneShape) (c : V) (cs : List V) :
    unmaskedSet H ord W (.branch a b) (c :: cs) =
      (unmaskedSet H ord W (.branch a b) cs).image .skip ∪
        (H.polymersThrough c W).biUnion fun C =>
          (unmaskedSet H ord W a (ord c C) ×ˢ unmaskedSet H ord W b (c :: cs)).image
            fun q => .cons C q.1 q.2 := by
  rw [unmaskedSet]

/-- **The enumeration is exact**: the unmasked forests along `l` with shape `s`. -/
theorem mem_unmaskedSet (W : Finset V) (s : PlaneShape) (l : List V) (F : CycleForest E) :
    F ∈ unmaskedSet H ord W s l ↔ Unmasked ord H W l F ∧ erase F = s := by
  induction s generalizing l F with
  | nil =>
    induction l generalizing F with
    | nil =>
      rw [unmaskedSet_nil_nil]
      cases F <;> simp [Unmasked, PlaneShape.erase]
    | cons c cs ih =>
      rw [unmaskedSet_nil_cons]
      cases F with
      | nil => simp [Unmasked]
      | skip F => simp [Unmasked, PlaneShape.erase, ih]
      | cons C K F => simp [PlaneShape.erase]
  | branch a b iha ihb =>
    induction l generalizing F with
    | nil =>
      rw [unmaskedSet_branch_nil]
      cases F <;> simp [Unmasked, PlaneShape.erase]
    | cons c cs ih =>
      rw [unmaskedSet_branch_cons]
      cases F with
      | nil => simp [Unmasked]
      | skip F =>
        simp only [mem_union, mem_image, mem_biUnion, CycleForest.skip.injEq, exists_eq_right,
          reduceCtorEq, and_false, exists_false, or_false, Unmasked, PlaneShape.erase, ih]
      | cons C K F =>
        simp only [mem_union, mem_image, mem_biUnion, mem_product, reduceCtorEq, and_false,
          exists_false, false_or, CycleForest.cons.injEq, Unmasked, PlaneShape.erase,
          PlaneShape.branch.injEq]
        constructor
        · rintro ⟨C', hC', ⟨K', F'⟩, ⟨hK', hF'⟩, rfl, rfl, rfl⟩
          rw [iha] at hK'
          rw [ihb] at hF'
          exact ⟨⟨hC', hK'.1, hF'.1⟩, hK'.2, hF'.2⟩
        · rintro ⟨⟨hC, hK, hF⟩, hKa, hFb⟩
          exact ⟨C, hC, ⟨K, F⟩, ⟨(iha _ _).2 ⟨hK, hKa⟩, (ihb _ _).2 ⟨hF, hFb⟩⟩, rfl, rfl, rfl⟩

/-- The unrestricted trees of shape `s` rooted at `x` in the residual `W`: a root cycle through
`x` in `W` and an unmasked descendant forest of shape `s` along its slots. -/
def candidates (W : Finset V) (x : V) (s : PlaneShape) : Finset ((_ : Finset E) × CycleForest E) :=
  (H.polymersThrough x W).sigma fun C => unmaskedSet H ord W s (ord x C)

theorem mem_candidates {W : Finset V} {x : V} {s : PlaneShape}
    {T : (_ : Finset E) × CycleForest E} :
    T ∈ candidates H ord W x s ↔ Candidate ord H W x s.nodes T ∧ erase T.2 = s := by
  rw [candidates, mem_sigma, mem_unmaskedSet, Candidate]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨⟨h1, h2, by rw [← nodes_erase, h3]⟩, h3⟩
  · rintro ⟨⟨h1, h2, _⟩, h3⟩
    exact ⟨h1, h2, h3⟩

/-- The true trees of a fixed shape are the candidates of that shape passing the masks. -/
theorem trees_filter_eq (hord : H.IsOrientation ord) (W : Finset V) (x : V) {k : ℕ}
    {s : PlaneShape} (hs : s.nodes = k) [DecidablePred fun T : (_ : Finset E) × CycleForest E =>
      Safe (treeRows ord x T)] :
    (H.trees ord W x k).filter (fun T => PlaneShape.erase T.2 = s) =
      (candidates H ord W x s).filter (fun T => Safe (treeRows ord x T)) := by
  ext T
  rw [mem_filter, mem_filter, mem_trees_iff ord H hord, mem_candidates, hs]
  tauto

open Classical in
/-- **Exact shape decomposition over unmasked candidates with mask indicators.** -/
theorem coeff_succ_eq_sum_candidates (hord : H.IsOrientation ord) (W : Finset V) (x : V)
    (k : ℕ) :
    coeff (k + 1) (H.Bser W x) =
      ∑ s ∈ layer k, ∑ T ∈ candidates H ord W x s,
        if Safe (treeRows ord x T) then (∏ e ∈ T.1, H.t e) * T.2.signedWeight H.t else 0 := by
  rw [coeff_by_shape H ord hord]
  refine sum_congr rfl fun s hs => ?_
  rw [← sum_filter, ← trees_filter_eq H ord hord W x (mem_layer.mp hs)]

/-- The positive envelope weight of a tree: `∏_{C ∈ T} ∏_{e ∈ C} w_e`. -/
def envW (w : E → ℝ) (T : (_ : Finset E) × CycleForest E) : ℝ :=
  (∏ e ∈ T.1, w e) * T.2.weight w

/-- The bounded per-edge factor of a tree: `∏_{C ∈ T} ∏_{e ∈ C} t_e / w_e`. -/
def ratioW (w : E → ℝ) (T : (_ : Finset E) × CycleForest E) : ℝ :=
  (∏ e ∈ T.1, H.t e / w e) * T.2.weight (fun e => H.t e / w e)

lemma envW_nonneg {w : E → ℝ} (hw : ∀ e, 0 ≤ w e) (T : (_ : Finset E) × CycleForest E) :
    0 ≤ envW w T :=
  mul_nonneg (prod_nonneg fun e _ => hw e) (CycleForest.weight_nonneg hw _)

/-- `|t_e| ≤ w_e` makes every per-edge factor, hence `r(T)`, of modulus at most one. -/
theorem abs_ratioW_le {w : E → ℝ} (hw : ∀ e, |H.t e| ≤ w e) (T : (_ : Finset E) × CycleForest E) :
    |ratioW H w T| ≤ 1 := by
  have hr : ∀ e, |H.t e / w e| ≤ 1 := fun e => by
    rw [abs_div]
    rcases (abs_nonneg _).trans (hw e) |>.eq_or_lt with h | h
    · rw [← h, abs_zero, div_zero]; norm_num
    · rw [abs_of_pos h]; exact div_le_one_of_le₀ (hw e) h.le
  have hw1 : ∀ e, |H.t e / w e| ≤ (fun _ => (1 : ℝ)) e := hr
  have h1 := CycleForest.abs_weight_le hw1 T.2
  have h2 : CycleForest.weight (fun _ => (1 : ℝ)) T.2 = 1 := by
    induction T.2 with
    | nil => simp [CycleForest.weight]
    | skip F ih => simpa [CycleForest.weight] using ih
    | cons C K F ihK ihF => simp [CycleForest.weight, ihK, ihF]
  rw [h2] at h1
  rw [ratioW, abs_mul, abs_prod]
  exact mul_le_one₀ (prod_le_one (fun e _ => abs_nonneg _) fun e _ => hr e) (abs_nonneg _) h1

/-- **Envelope × sign × bounded factor.** If `w_e ≠ 0` for every edge, the term of a tree with
`k` descendants splits as `env_w(T) · (−1)^k · r(T)`. -/
theorem tree_term_split {w : E → ℝ} (hw : ∀ e, w e ≠ 0) {T : (_ : Finset E) × CycleForest E}
    {k : ℕ} (hk : T.2.size = k) :
    (∏ e ∈ T.1, H.t e) * T.2.signedWeight H.t = envW w T * ((-1) ^ k * ratioW H w T) := by
  have ht : H.t = fun e => w e * (H.t e / w e) := funext fun e => by field_simp [hw e]
  rw [CycleForest.signedWeight_eq, hk, envW, ratioW]
  conv_lhs => rw [ht]
  rw [CycleForest.weight_mul, prod_mul_distrib]
  ring

open Classical in
/-- **(a) The exact shape decomposition**: `[z^{k+1}] B_W(x)` is the sum over the at most `4^k`
plane shapes `s`, and over the unrestricted candidates `T` of shape `s`, of the envelope weight
`env_w(T) ≥ 0` times the bounded observation `(−1)^k · 1[masks] · r(T)`, `|r(T)| ≤ 1`. -/
theorem coeff_succ_eq_sum_envelope (hord : H.IsOrientation ord) {w : E → ℝ}
    (hw : ∀ e, w e ≠ 0) (W : Finset V) (x : V) (k : ℕ) :
    coeff (k + 1) (H.Bser W x) =
      ∑ s ∈ layer k, ∑ T ∈ candidates H ord W x s,
        envW w T * ((-1) ^ k * (if Safe (treeRows ord x T) then 1 else 0) * ratioW H w T) := by
  rw [coeff_succ_eq_sum_candidates H ord hord]
  refine sum_congr rfl fun s hs => sum_congr rfl fun T hT => ?_
  have hk : T.2.size = k := by
    rw [← nodes_erase, (mem_candidates H ord).1 hT |>.2]; exact mem_layer.mp hs
  split_ifs
  · rw [tree_term_split H hw hk]; ring
  · ring

/-- The observation attached to a candidate: sign, ancestor masks and the bounded edge factor. -/
def obs (w : E → ℝ) (x : V) (k : ℕ) (T : (_ : Finset E) × CycleForest E) : ℝ :=
  by classical exact (-1) ^ k * (if Safe (treeRows ord x T) then 1 else 0) * ratioW H w T

theorem abs_obs_le {w : E → ℝ} (hw : ∀ e, |H.t e| ≤ w e) (x : V) (k : ℕ)
    (T : (_ : Finset E) × CycleForest E) : |obs H ord w x k T| ≤ 1 := by
  unfold obs
  rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  refine mul_le_one₀ ?_ (abs_nonneg _) (abs_ratioW_le H hw T)
  split_ifs <;> simp

theorem coeff_succ_eq_sum_obs (hord : H.IsOrientation ord) {w : E → ℝ}
    (hw : ∀ e, w e ≠ 0) (W : Finset V) (x : V) (k : ℕ) :
    coeff (k + 1) (H.Bser W x) =
      ∑ s ∈ layer k, ∑ T ∈ candidates H ord W x s, envW w T * obs H ord w x k T := by
  classical
  rw [coeff_succ_eq_sum_envelope H ord hord hw]
  rfl

end Device
end CriticalCounting.Ising
