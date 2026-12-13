import CriticalCounting.Ising.Stability.Lists
import CriticalCounting.Ising.Stability.Limit
import CriticalCounting.Ising.Stability.Orient
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Unrestricted trees of cycles: child-mass majorization and the marked child (§1.4)

Section 1.4 of *Critical Ising and Hard-Core Counting: compact self-contained proof*
(paper lines 175–199):

> For a fixed plane tree shape, first drop ancestor masks and use canonical orientations of
> individual simple cycles. The unrestricted component has an ordered list of specified child
> shapes, which it places along its internal sites. Discount each component by a fixed `ξ > 0`.
> Choose `ξ` small enough that the monotone iteration
> `T_new(x) = ξ ∑_{C∋x} w(C) ∏_{v∈C} (1 − T(v))^{−1}` has a limit with `M(T)` a sufficiently small
> constant. [...] The extra inverse factors majorize arbitrary ordered child lists, so all child
> masses are bounded by `T`.
>
> [...] Inserting a loss `a(v)` at one child costs at most a constant times
> `∑_{C∋x} w(C) e^{2∑_C T} ∑_C a`, by placing the marked child and summing all the other ordered
> placements.

## Definitions

* `sites c`: the internal sites of an oriented cycle word `c` rooted at `x` (heads of all darts
  but the last; the last dart enters `x`), in cycle order.
* `nodeW κ ξ f (c, kids) = ξ · κ(c) · w(c) · ∏_{sites} ∏_{children} f`: one component with
  envelope weight `w(c)` (`wordWeight`), discounted by `ξ`, orientation weight `κ(c)`
  (`Orient.lean`: `κ = ½` on both orientations, or the indicator of a canonical orientation),
  and one ordered child list per internal site.
* `NodeValid Q x (c, kids)`: `c` is an oriented simple cycle of the residual through `x`
  (`OCyc`), and every child in the list at an internal site `v` is admissible at `v` (`Q v`).
* `Tree D n`: ordered trees of cycles of depth `≤ n` (depth counted in components): a tree of
  depth `≤ n + 1` is a root cycle word with one ordered list of subtrees of depth `≤ n` at each
  internal site. `Tree.Valid n x t`: every component is an oriented simple cycle of the residual
  `U` through its attachment site (the tree's root `x` for the root component); **no ancestor
  masks** (children may meet their ancestors arbitrarily). `Tree.weight κ ξ n t`: the product of
  the component weights `ξ · κ(C) · w(C)`. `Tree.lift` embeds depth `≤ n` into depth `≤ n + 1`
  preserving weight and validity (`Tree.weight_lift`, `Tree.valid_lift`), so the families of
  all trees of depth `≤ n` increase to the family of all finite trees.

## Main results

* `sum_nodeW_le`: if all finite families of admissible children at every residual site `v` have
  mass `≤ T v`, with `T ≥ 0`, `M(T) ≤ 1/8`, then every finite family of valid components at `x`
  has mass `≤ stepMass ξ T x` (the extra inverse factors majorize the ordered child lists).
* **Deliverable (b)** `tree_mass_le_Tstar`: every finite family of valid unrestricted trees
  rooted at `x` (any depth `n`, hence also any family of trees with at most `n` components) has
  total weight `≤ T*(x)`; `tree_mass_le_iter` sharpens this to the `n`-th iterate;
  `tree_mass_summable`, `tree_mass_tsum_le`: the total over all valid trees of depth `≤ n` is
  summable with sum `≤ T*(x)`; `tree_mass_le_Tstar_canon`: the same with canonical orientations.
* `sum_nodeW_sub_le`: lowering the children's masses from `f` to `g` (`0 ≤ g ≤ f`) with total loss
  `≤ a v` at each site lowers the mass of every finite family of components at `x` by at most
  `2ξ · marked T a x = ξ ∑_{C∋x} w(C) e^{2∑_C T} ∑_C a` (half-sum over oriented words).
* **Deliverable (c)** `tree_loss`: the same for trees, with `T = T*`; `stepMass_loss`: the
  functional form (`m ≤ T*` lowered to `m − a`); `loss_link`, `loss_link_inject`: with
  `loss_propagation` (4), `M(parent loss) ≤ 32 ξ C_Δ M(a) (+ M(injected loss))`, i.e. a constant
  factor `≤ 1` per tree link when `ξ C_Δ ≤ 1/32`.

## Deviations

* Children are placed only at internal sites `v ≠ x`; the iteration's product also contains the
  factor `(1 − T(x))⁻¹ ≥ 1` at the root (as displayed in the paper), which is only used as an
  upper bound.
* Masses of infinite families are expressed through arbitrary finite families (equivalently, as
  `tsum`s of nonnegative terms, `tree_mass_tsum_le`).
* The loss is stated for an arbitrary approximation `g` of the children's masses with
  `0 ≤ g ≤ f` (the paper's positive approximations dominated by the true unrestricted measures);
  the per-site loss bound `a v` is a hypothesis on all finite admissible families. The constant
  of the paper's "a constant times" is `2` (`(1 − T v)⁻¹ ≤ 2` for the marked site).
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset

namespace CriticalCounting.Ising.Stability

open CriticalCounting.Ising.Proposal WeightedMultigraph CriticalCounting.Ising.WalkNorm
open CriticalCounting.Ising.WalkNorm.Loss

universe u

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] {Δ : ℕ}
variable (H : WeightedMultigraph V E) (pf ps : E → Fin Δ)
  (hΔ : 2 ≤ Δ) (hinj : Function.Injective (H.endPort pf ps)) (U : Finset (V × Fin Δ))

local notation "K" => propChain H pf ps hΔ hinj U
local notation "X" => H.expand Δ pf ps

/-! ### One component with ordered child lists -/

/-- The internal sites of an oriented cycle word rooted at `x`: the heads of all darts but the
last (the last dart enters `x`), in cycle order. -/
def sites (c : List (XDart V E Δ)) : List (V × Fin Δ) := c.dropLast.map (dartHead X)

/-- The weight of one component with child weights `f`:
`ξ · κ(c) · w(c) · ∏_{sites} ∏_{children} f`. -/
def nodeW {α : Type*} (κ : List (XDart V E Δ) → ℝ) (ξ : ℝ) (f : α → ℝ)
    (p : List (XDart V E Δ) × List (List α)) : ℝ :=
  ξ * (κ p.1 * (wordWeight p.1 * kprod f p.2))

/-- A valid component rooted at `x`: an oriented simple cycle of the residual through `x`, with
one ordered list of admissible children at each internal site. -/
def NodeValid {α : Type*} (Q : V × Fin Δ → α → Prop) (x : V × Fin Δ)
    (p : List (XDart V E Δ) × List (List α)) : Prop :=
  p.1 ∈ OCyc H pf ps U x ∧ SiteLists Q (sites H pf ps p.1) p.2

lemma mem_U_of_mem_sites {x : V × Fin Δ} {c : List (XDart V E Δ)} (hc : c ∈ OCyc H pf ps U x)
    {v : V × Fin Δ} (hv : v ∈ sites H pf ps c) : v ∈ U := by
  obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hv
  exact (((mem_OCyc H pf ps).mp hc).present f (List.mem_of_mem_dropLast hf)).2

lemma massProduct_eq_sites {x : V × Fin Δ} {c : List (XDart V E Δ)}
    (hc : c ∈ OCyc H pf ps U x) (T : V × Fin Δ → ℝ) :
    massProduct H pf ps T c =
      ((sites H pf ps c).map fun v => (1 - T v)⁻¹).prod * (1 - T x)⁻¹ := by
  have h := (mem_OCyc H pf ps).mp hc
  conv_lhs => rw [← List.dropLast_append_getLast h.ne_nil]
  rw [massProduct, List.map_append, List.prod_append, sites, List.map_map]
  simp [h.head_getLast, Function.comp_def]

lemma load_eq_sites {x : V × Fin Δ} {c : List (XDart V E Δ)}
    (hc : c ∈ OCyc H pf ps U x) (a : V × Fin Δ → ℝ) :
    load H pf ps a c = ((sites H pf ps c).map a).sum + a x := by
  have h := (mem_OCyc H pf ps).mp hc
  conv_lhs => rw [← List.dropLast_append_getLast h.ne_nil]
  rw [load, List.map_append, List.sum_append, sites, List.map_map]
  simp [h.head_getLast, Function.comp_def]

lemma load_nonneg_of_mem {x : V × Fin Δ} {c : List (XDart V E Δ)}
    (hc : c ∈ OCyc H pf ps U x) (a : V × Fin Δ → ℝ) (ha : ∀ v ∈ U, 0 ≤ a v) :
    0 ≤ load H pf ps a c :=
  List.sum_nonneg fun y hy => by
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hy
    exact ha _ (((mem_OCyc H pf ps).mp hc).present f hf).2

lemma sum_inv_le_two (T a : V × Fin Δ → ℝ) (l : List (V × Fin Δ))
    (h : ∀ v ∈ l, 0 ≤ a v ∧ 0 ≤ T v ∧ T v ≤ 1 / 2) :
    (l.map fun v => a v * (1 - T v)⁻¹).sum ≤ 2 * (l.map a).sum := by
  induction l with
  | nil => simp
  | cons v l ih =>
    obtain ⟨ha, hT0, hT1⟩ := h v List.mem_cons_self
    have hi : (1 - T v)⁻¹ ≤ 2 := by
      rw [← one_div, div_le_iff₀ (by linarith)]
      linarith
    have := mul_le_mul_of_nonneg_left hi ha
    simp only [List.map_cons, List.sum_cons]
    have := ih fun w hw => h w (List.mem_cons_of_mem _ hw)
    linarith

/-- The `M`-ball bounds `T` at residual sites. -/
lemma le_of_ball {T : V × Fin Δ → ℝ} (hT : ∀ v, 0 ≤ T v) (hMT : (K).M T ≤ 1 / 8)
    {v : V × Fin Δ} (hv : v ∈ U) : T v ≤ 1 / 8 :=
  (le_M_of_mem H pf ps hΔ hinj U hT hv).trans hMT

/-- The components of a finite family, grouped by their cycle word. -/
lemma sum_fiber_nodeW {α : Type*} (κ : List (XDart V E Δ) → ℝ) (ξ : ℝ) (f : α → ℝ)
    (c : List (XDart V E Δ)) (S : Finset (List (XDart V E Δ) × List (List α)))
    [DecidableEq (List (XDart V E Δ))] [DecidableEq (List (List α))] :
    ∑ p ∈ S with p.1 = c, nodeW κ ξ f p =
      ξ * (κ c * (wordWeight c * ∑ k ∈ (S.filter (·.1 = c)).image Prod.snd, kprod f k)) := by
  rw [sum_image]
  · simp only [nodeW, mul_sum]
    refine sum_congr rfl fun p hp => ?_
    rw [(mem_filter.mp hp).2]
  · intro p hp q hq hpq
    exact Prod.ext ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm) hpq

lemma sum_fiber_nodeW_sub {α : Type*} (κ : List (XDart V E Δ) → ℝ) (ξ : ℝ) (f g : α → ℝ)
    (c : List (XDart V E Δ)) (S : Finset (List (XDart V E Δ) × List (List α)))
    [DecidableEq (List (XDart V E Δ))] [DecidableEq (List (List α))] :
    ∑ p ∈ S with p.1 = c, (nodeW κ ξ f p - nodeW κ ξ g p) =
      ξ * (κ c * (wordWeight c *
        ∑ k ∈ (S.filter (·.1 = c)).image Prod.snd, (kprod f k - kprod g k))) := by
  rw [sum_image]
  · simp only [nodeW, mul_sum]
    refine sum_congr rfl fun p hp => ?_
    rw [(mem_filter.mp hp).2]
    ring
  · intro p hp q hq hpq
    exact Prod.ext ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm) hpq

lemma siteLists_of_fiber {α : Type*} (Q : V × Fin Δ → α → Prop) {x : V × Fin Δ}
    {c : List (XDart V E Δ)} {S : Finset (List (XDart V E Δ) × List (List α))}
    [DecidableEq (List (XDart V E Δ))] [DecidableEq (List (List α))]
    (hS : ∀ p ∈ S, NodeValid H pf ps U Q x p) :
    ∀ k ∈ (S.filter (·.1 = c)).image Prod.snd, SiteLists Q (sites H pf ps c) k := by
  intro k hk
  obtain ⟨p, hp, rfl⟩ := mem_image.mp hk
  have h := (hS p (mem_filter.mp hp).1).2
  rwa [(mem_filter.mp hp).2] at h

/-- **The extra inverse factors majorize arbitrary ordered child lists.** If, at every residual
site `v`, every finite family of admissible children has total mass `≤ T v`, where `T ≥ 0` and
`M(T) ≤ 1/8`, then every finite family of valid components rooted at `x` (admissible orientation
weights `κ`) has total mass `≤ stepMass ξ T x = ξ ∑_{C∋x} w(C) ∏_{v∈C} (1 − T v)⁻¹`. -/
theorem sum_nodeW_le {α : Type*} (Q : V × Fin Δ → α → Prop) (κ : List (XDart V E Δ) → ℝ)
    (f : α → ℝ) (T : V × Fin Δ → ℝ) {ξ : ℝ} (hξ : 0 ≤ ξ) (hT : ∀ v, 0 ≤ T v)
    (hMT : (K).M T ≤ 1 / 8) (hf : ∀ v a, Q v a → 0 ≤ f a)
    (hF : ∀ v ∈ U, ∀ F : Finset α, (∀ a ∈ F, Q v a) → ∑ a ∈ F, f a ≤ T v)
    (x : V × Fin Δ) (hκ : OrientOK H pf ps U κ x)
    (S : Finset (List (XDart V E Δ) × List (List α)))
    (hS : ∀ p ∈ S, NodeValid H pf ps U Q x p) :
    ∑ p ∈ S, nodeW κ ξ f p ≤ stepMass H pf ps U ξ T x := by
  classical
  have key : ∀ c ∈ OCyc H pf ps U x, ∑ p ∈ S with p.1 = c, nodeW κ ξ f p ≤
      ξ * (κ c * (wordWeight c * massProduct H pf ps T c)) := by
    intro c hc
    have hU := fun v (hv : v ∈ sites H pf ps c) => mem_U_of_mem_sites H pf ps U hc hv
    have hT1 := fun v hv => le_of_ball H pf ps hΔ hinj U hT hMT (hU v hv)
    have hsum := sum_kprod_le Q f T (sites H pf ps c) (fun v _ => hf v)
      (fun v hv => by linarith [hT1 v hv]) (fun v hv => hF v (hU v hv))
      _ (siteLists_of_fiber H pf ps U Q hS)
    have hx : x ∈ U := root_mem_of_mem_OCyc H pf ps U hc
    have hxT := le_of_ball H pf ps hΔ hinj U hT hMT hx
    have hprod : ((sites H pf ps c).map fun v => (1 - T v)⁻¹).prod ≤
        massProduct H pf ps T c := by
      rw [massProduct_eq_sites H pf ps U hc]
      refine le_mul_of_one_le_right ?_ ((one_le_inv₀ (by linarith)).mpr (by linarith [hT x]))
      exact List.prod_nonneg fun y hy => by
        obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hy
        exact inv_nonneg.mpr (by linarith [hT1 v hv])
    rw [sum_fiber_nodeW]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (hsum.trans hprod) (wordWeight_nonneg hΔ c)) (hκ.1 c)) hξ
  have hinv : ∀ c ∈ OCyc H pf ps U x,
      0 ≤ wordWeight c * massProduct H pf ps T c ∧
        wordWeight (revW c) * massProduct H pf ps T (revW c) =
          wordWeight c * massProduct H pf ps T c := fun c hc =>
    ⟨mul_nonneg (wordWeight_nonneg hΔ c) (product_pair H pf ps hΔ hinj U T T hT
      (fun _ => le_rfl) hMT c ((mem_OCyc H pf ps).mp hc).present).1,
      by rw [wordWeight_revW, massProduct_revW H pf ps U hc]⟩
  calc ∑ p ∈ S, nodeW κ ξ f p
      = ∑ c ∈ OCyc H pf ps U x, ∑ p ∈ S with p.1 = c, nodeW κ ξ f p :=
        (sum_fiberwise_of_maps_to (g := Prod.fst) (fun p hp => (hS p hp).1) _).symm
    _ ≤ ∑ c ∈ OCyc H pf ps U x, ξ * (κ c * (wordWeight c * massProduct H pf ps T c)) :=
        sum_le_sum key
    _ = ξ * ∑ c ∈ OCyc H pf ps U x, κ c * (wordWeight c * massProduct H pf ps T c) := by
        rw [mul_sum]
    _ ≤ ξ * ((1 / 2) * ∑ c ∈ OCyc H pf ps U x, wordWeight c * massProduct H pf ps T c) :=
        mul_le_mul_of_nonneg_left (hκ.2 _ hinv) hξ
    _ = stepMass H pf ps U ξ T x := rfl

/-- **The marked child.** Lowering the children's masses from `f` to `g` (`0 ≤ g ≤ f` on
admissible children), where at every residual site `v` every finite admissible family has
`f`-mass `≤ T v` and loss `∑ (f − g) ≤ a v`, lowers the mass of every finite family of valid
components rooted at `x` by at most `2ξ · marked T a x = ξ ∑_{C∋x} w(C) e^{2∑_C T} ∑_C a`. -/
theorem sum_nodeW_sub_le {α : Type*} (Q : V × Fin Δ → α → Prop) (κ : List (XDart V E Δ) → ℝ)
    (f g : α → ℝ) (T a : V × Fin Δ → ℝ) {ξ : ℝ} (hξ : 0 ≤ ξ) (hT : ∀ v, 0 ≤ T v)
    (hMT : (K).M T ≤ 1 / 8) (hfg : ∀ v t, Q v t → 0 ≤ g t ∧ g t ≤ f t)
    (hF : ∀ v ∈ U, ∀ F : Finset α, (∀ t ∈ F, Q v t) → ∑ t ∈ F, f t ≤ T v)
    (hD : ∀ v ∈ U, ∀ F : Finset α, (∀ t ∈ F, Q v t) → ∑ t ∈ F, (f t - g t) ≤ a v)
    (x : V × Fin Δ) (hκ : OrientOK H pf ps U κ x)
    (S : Finset (List (XDart V E Δ) × List (List α)))
    (hS : ∀ p ∈ S, NodeValid H pf ps U Q x p) :
    ∑ p ∈ S, (nodeW κ ξ f p - nodeW κ ξ g p) ≤ 2 * ξ * marked H pf ps U T a x := by
  classical
  have ha : ∀ v ∈ U, 0 ≤ a v := fun v hv => by simpa using hD v hv ∅ (by simp)
  have key : ∀ c ∈ OCyc H pf ps U x, ∑ p ∈ S with p.1 = c, (nodeW κ ξ f p - nodeW κ ξ g p) ≤
      ξ * (κ c * (2 * (wexp H pf ps (fun v => 2 * T v) c * load H pf ps a c))) := by
    intro c hc
    have hcO := (mem_OCyc H pf ps).mp hc
    have hU := fun v (hv : v ∈ sites H pf ps c) => mem_U_of_mem_sites H pf ps U hc hv
    have hT1 := fun v hv => le_of_ball H pf ps hΔ hinj U hT hMT (hU v hv)
    have hsum := sum_kprod_sub_le Q f g T a (sites H pf ps c) (fun v _ => hfg v)
      (fun v hv => by linarith [hT1 v hv]) (fun v hv => hF v (hU v hv))
      (fun v hv => hD v (hU v hv)) _ (siteLists_of_fiber H pf ps U Q hS)
    have hx : x ∈ U := root_mem_of_mem_OCyc H pf ps U hc
    have hxT := le_of_ball H pf ps hΔ hinj U hT hMT hx
    have hpair := product_pair H pf ps hΔ hinj U T T hT (fun _ => le_rfl) hMT c hcO.present
    have hP0 : 0 ≤ ((sites H pf ps c).map fun v => (1 - T v)⁻¹).prod :=
      List.prod_nonneg fun y hy => by
        obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hy
        exact inv_nonneg.mpr (by linarith [hT1 v hv])
    have hprod : ((sites H pf ps c).map fun v => (1 - T v)⁻¹).prod ≤
        Real.exp (load H pf ps (fun v => 2 * T v) c) := by
      refine le_trans ?_ hpair.2.2.1
      rw [massProduct_eq_sites H pf ps U hc]
      exact le_mul_of_one_le_right hP0 ((one_le_inv₀ (by linarith)).mpr (by linarith [hT x]))
    have hS1 : ((sites H pf ps c).map fun v => a v * (1 - T v)⁻¹).sum ≤
        2 * load H pf ps a c := by
      refine (sum_inv_le_two T a _ fun v hv =>
        ⟨ha v (hU v hv), hT v, by linarith [hT1 v hv]⟩).trans ?_
      rw [load_eq_sites H pf ps U hc]
      linarith [ha x hx]
    have hb := mul_le_mul hS1 hprod hP0 (by linarith [load_nonneg_of_mem H pf ps U hc a ha])
    rw [sum_fiber_nodeW_sub]
    calc ξ * (κ c * (wordWeight c * ∑ k ∈ (S.filter (·.1 = c)).image Prod.snd,
          (kprod f k - kprod g k)))
        ≤ ξ * (κ c * (wordWeight c * (2 * load H pf ps a c *
            Real.exp (load H pf ps (fun v => 2 * T v) c)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (hsum.trans hb) (wordWeight_nonneg hΔ c))
            (hκ.1 c)) hξ
      _ = ξ * (κ c * (2 * (wexp H pf ps (fun v => 2 * T v) c * load H pf ps a c))) := by
          simp only [wexp, load]
          ring
  have hinv : ∀ c ∈ OCyc H pf ps U x,
      0 ≤ wexp H pf ps (fun v => 2 * T v) c * load H pf ps a c ∧
        wexp H pf ps (fun v => 2 * T v) (revW c) * load H pf ps a (revW c) =
          wexp H pf ps (fun v => 2 * T v) c * load H pf ps a c := fun c hc =>
    ⟨mul_nonneg (wexp_nonneg H pf ps hΔ _ c) (load_nonneg_of_mem H pf ps U hc a ha),
      by rw [wexp_reverse H pf ps ((mem_OCyc H pf ps).mp hc), load_revW H pf ps U hc]⟩
  calc ∑ p ∈ S, (nodeW κ ξ f p - nodeW κ ξ g p)
      = ∑ c ∈ OCyc H pf ps U x, ∑ p ∈ S with p.1 = c, (nodeW κ ξ f p - nodeW κ ξ g p) :=
        (sum_fiberwise_of_maps_to (g := Prod.fst) (fun p hp => (hS p hp).1) _).symm
    _ ≤ ∑ c ∈ OCyc H pf ps U x,
          ξ * (κ c * (2 * (wexp H pf ps (fun v => 2 * T v) c * load H pf ps a c))) :=
        sum_le_sum key
    _ = 2 * ξ * ∑ c ∈ OCyc H pf ps U x,
          κ c * (wexp H pf ps (fun v => 2 * T v) c * load H pf ps a c) := by
        rw [mul_sum]
        exact sum_congr rfl fun c _ => by ring
    _ ≤ 2 * ξ * ((1 / 2) * ∑ c ∈ OCyc H pf ps U x,
          wexp H pf ps (fun v => 2 * T v) c * load H pf ps a c) :=
        mul_le_mul_of_nonneg_left (hκ.2 _ hinv) (by positivity)
    _ = 2 * ξ * marked H pf ps U T a x := rfl

/-! ### Trees of cycles -/

/-- **Ordered trees of cycles of depth at most `n`** (depth counted in components). A tree of
depth `≤ n + 1` is a root cycle word together with one ordered list of subtrees of depth `≤ n`
at each internal site; there are no trees of depth `0`. -/
def Tree (D : Type u) : ℕ → Type u
  | 0 => PEmpty
  | n + 1 => List D × List (List (Tree D n))

/-- **Validity** of an unrestricted tree rooted at `x`: every component is an oriented simple
cycle of the residual `U` through its attachment site, children sit at the internal sites of
their parent, and no ancestor masks are imposed. -/
def Tree.Valid : (n : ℕ) → V × Fin Δ → Tree (XDart V E Δ) n → Prop
  | 0, _, _ => False
  | n + 1, x, t => NodeValid H pf ps U (Tree.Valid n) x t

/-- **The unrestricted weight** of a tree: the product over its components of
`ξ · κ(C) · w(C)` (envelope weights, each component discounted by `ξ`). -/
def Tree.weight (κ : List (XDart V E Δ) → ℝ) (ξ : ℝ) :
    (n : ℕ) → Tree (XDart V E Δ) n → ℝ
  | 0, _ => 0
  | n + 1, t => nodeW κ ξ (Tree.weight κ ξ n) t

lemma Tree.weight_succ (κ : List (XDart V E Δ) → ℝ) (ξ : ℝ) (n : ℕ)
    (t : Tree (XDart V E Δ) (n + 1)) :
    Tree.weight κ ξ (n + 1) t = nodeW κ ξ (Tree.weight κ ξ n) t := rfl

lemma Tree.valid_succ (n : ℕ) (x : V × Fin Δ) (t : Tree (XDart V E Δ) (n + 1)) :
    Tree.Valid H pf ps U (n + 1) x t ↔ NodeValid H pf ps U (Tree.Valid H pf ps U n) x t :=
  Iff.rfl

include hΔ in
theorem Tree.weight_nonneg {κ : List (XDart V E Δ) → ℝ} (hκ0 : ∀ c, 0 ≤ κ c) {ξ : ℝ}
    (hξ : 0 ≤ ξ) : ∀ (n : ℕ) (t : Tree (XDart V E Δ) n), 0 ≤ Tree.weight κ ξ n t
  | 0, _ => le_rfl
  | n + 1, t => by
    rw [Tree.weight_succ]
    unfold nodeW
    exact mul_nonneg hξ (mul_nonneg (hκ0 _) (mul_nonneg (wordWeight_nonneg hΔ _)
      (kprod_nonneg' (Tree.weight_nonneg hκ0 hξ n) _)))

/-- The embedding of trees of depth `≤ n` into trees of depth `≤ n + 1`. -/
def Tree.lift {D : Type u} : (n : ℕ) → Tree D n → Tree D (n + 1)
  | 0, t => PEmpty.elim t
  | n + 1, t => ((t : List D × List (List (Tree D n))).1,
      (t : List D × List (List (Tree D n))).2.map (List.map (Tree.lift n)))

theorem Tree.weight_lift (κ : List (XDart V E Δ) → ℝ) (ξ : ℝ) :
    ∀ (n : ℕ) (t : Tree (XDart V E Δ) n),
      Tree.weight κ ξ (n + 1) (Tree.lift n t) = Tree.weight κ ξ n t
  | 0, t => PEmpty.elim t
  | n + 1, t => by
    have e : (Tree.weight κ ξ (n + 1) ∘ Tree.lift n) = Tree.weight κ ξ n :=
      funext fun s => Tree.weight_lift κ ξ n s
    rw [Tree.weight_succ, Tree.weight_succ]
    simp only [Tree.lift, nodeW, kprod_map, e]

theorem Tree.valid_lift : ∀ (n : ℕ) (x : V × Fin Δ) (t : Tree (XDart V E Δ) n),
    Tree.Valid H pf ps U (n + 1) x (Tree.lift n t) ↔ Tree.Valid H pf ps U n x t
  | 0, _, t => PEmpty.elim t
  | n + 1, x, t => by
    rw [Tree.valid_succ, Tree.valid_succ]
    simp only [Tree.lift, NodeValid, SiteLists, List.forall₂_map_right_iff, List.forall_mem_map,
      Tree.valid_lift n]

section Majorization

variable {ξ : ℝ} (hΔ3 : 3 ≤ Δ) (hξ : 0 ≤ ξ) (hξC : ξ * constWalk Δ ≤ 1 / 32)
  (κ : List (XDart V E Δ) → ℝ) (hκ : ∀ x, OrientOK H pf ps U κ x)
include hΔ hinj hΔ3 hξ hξC hκ

/-- The unrestricted trees of depth `≤ n` are majorized by the `n`-th iterate: every finite
family of valid trees rooted at `x` has total weight `≤ T_n(x)`. -/
theorem tree_mass_le_iter (n : ℕ) :
    ∀ (x : V × Fin Δ) (S : Finset (Tree (XDart V E Δ) n)),
      (∀ t ∈ S, Tree.Valid H pf ps U n x t) →
      ∑ t ∈ S, Tree.weight κ ξ n t ≤ iter H pf ps U ξ n x := by
  induction n with
  | zero =>
    intro x S hS
    rw [sum_eq_zero fun t ht => (hS t ht).elim]
    simp
  | succ n ih =>
    intro x S hS
    have hball := iter_ball H pf ps hΔ hinj U hΔ3 hξ hξC n
    exact sum_nodeW_le H pf ps hΔ hinj U (Tree.Valid H pf ps U n) κ (Tree.weight κ ξ n)
      (iter H pf ps U ξ n) hξ hball.1 hball.2
      (fun _ t _ => Tree.weight_nonneg hΔ (hκ x).1 hξ n t) (fun v _ F hF => ih v F hF) x (hκ x)
      S hS

/-- **Deliverable (b): all child masses are bounded by `T*`.** For every depth `n`, every
finite family of valid unrestricted trees of cycles rooted at `x` (in particular every finite
family of trees with at most `n` components) has total weight `≤ T*(x)`. -/
theorem tree_mass_le_Tstar (n : ℕ) (x : V × Fin Δ) (S : Finset (Tree (XDart V E Δ) n))
    (hS : ∀ t ∈ S, Tree.Valid H pf ps U n x t) :
    ∑ t ∈ S, Tree.weight κ ξ n t ≤ Tstar H pf ps U ξ x :=
  (tree_mass_le_iter H pf ps hΔ hinj U hΔ3 hξ hξC κ hκ n x S hS).trans
    (iter_le_Tstar H pf ps hΔ hinj U hΔ3 hξ hξC n x)

/-- The weights of all valid trees of depth `≤ n` rooted at `x` are summable. -/
theorem tree_mass_summable (n : ℕ) (x : V × Fin Δ) :
    Summable fun t : {t : Tree (XDart V E Δ) n // Tree.Valid H pf ps U n x t} =>
      Tree.weight κ ξ n t.1 := by
  refine summable_of_sum_le (c := Tstar H pf ps U ξ x)
    (fun t => Tree.weight_nonneg hΔ (hκ x).1 hξ n t.1) fun u => ?_
  calc ∑ t ∈ u, Tree.weight κ ξ n t.1
      = ∑ t ∈ u.map (Function.Embedding.subtype _), Tree.weight κ ξ n t := by rw [sum_map]; rfl
    _ ≤ Tstar H pf ps U ξ x := by
      refine tree_mass_le_Tstar H pf ps hΔ hinj U hΔ3 hξ hξC κ hκ n x _ fun t ht => ?_
      obtain ⟨s, -, rfl⟩ := mem_map.mp ht
      exact s.2

/-- **The total unrestricted mass** of all valid trees of depth `≤ n` rooted at `x` is at most
`T*(x)`. -/
theorem tree_mass_tsum_le (n : ℕ) (x : V × Fin Δ) :
    ∑' t : {t : Tree (XDart V E Δ) n // Tree.Valid H pf ps U n x t}, Tree.weight κ ξ n t.1 ≤
      Tstar H pf ps U ξ x := by
  refine Real.tsum_le_of_sum_le (fun t => Tree.weight_nonneg hΔ (hκ x).1 hξ n t.1) fun u => ?_
  calc ∑ t ∈ u, Tree.weight κ ξ n t.1
      = ∑ t ∈ u.map (Function.Embedding.subtype _), Tree.weight κ ξ n t := by rw [sum_map]; rfl
    _ ≤ Tstar H pf ps U ξ x := by
      refine tree_mass_le_Tstar H pf ps hΔ hinj U hΔ3 hξ hξC κ hκ n x _ fun t ht => ?_
      obtain ⟨s, -, rfl⟩ := mem_map.mp ht
      exact s.2

/-- **Deliverable (c): one-link loss insertion for trees.** Let `g` approximate the weights of
the subtrees of depth `≤ n` from below (`0 ≤ g ≤ weight` on valid trees), with total loss
`∑_F (weight − g) ≤ a v` over every finite family `F` of valid trees rooted at each residual
site `v`. Then the components built from the approximate children lose, over every finite family
of valid trees of depth `≤ n + 1` rooted at `x`, at most
`2ξ · marked T* a x = ξ ∑_{C∋x} w(C) e^{2∑_C T*} ∑_C a`. -/
theorem tree_loss (n : ℕ) (g : Tree (XDart V E Δ) n → ℝ)
    (hg : ∀ v t, Tree.Valid H pf ps U n v t → 0 ≤ g t ∧ g t ≤ Tree.weight κ ξ n t)
    (a : V × Fin Δ → ℝ)
    (ha : ∀ v ∈ U, ∀ F : Finset (Tree (XDart V E Δ) n), (∀ t ∈ F, Tree.Valid H pf ps U n v t) →
      ∑ t ∈ F, (Tree.weight κ ξ n t - g t) ≤ a v)
    (x : V × Fin Δ) (S : Finset (Tree (XDart V E Δ) (n + 1)))
    (hS : ∀ t ∈ S, Tree.Valid H pf ps U (n + 1) x t) :
    ∑ t ∈ S, (Tree.weight κ ξ (n + 1) t - nodeW κ ξ g t) ≤
      2 * ξ * marked H pf ps U (Tstar H pf ps U ξ) a x :=
  sum_nodeW_sub_le H pf ps hΔ hinj U (Tree.Valid H pf ps U n) κ (Tree.weight κ ξ n) g
    (Tstar H pf ps U ξ) a hξ (Tstar_nonneg H pf ps hΔ hinj U hΔ3 hξ hξC)
    (M_Tstar_le H pf ps hΔ hinj U hΔ3 hξ hξC) hg
    (fun v _ F hF => tree_mass_le_Tstar H pf ps hΔ hinj U hΔ3 hξ hξC κ hκ n v F hF) ha x (hκ x)
    S hS

end Majorization

include hΔ hinj in
/-- Deliverable (b) for both orientations with weight `½` each. -/
theorem tree_mass_le_Tstar_half (hΔ3 : 3 ≤ Δ) {ξ : ℝ} (hξ : 0 ≤ ξ)
    (hξC : ξ * constWalk Δ ≤ 1 / 32) (n : ℕ) (x : V × Fin Δ) (S : Finset (Tree (XDart V E Δ) n))
    (hS : ∀ t ∈ S, Tree.Valid H pf ps U n x t) :
    ∑ t ∈ S, Tree.weight (fun _ => 1 / 2) ξ n t ≤ Tstar H pf ps U ξ x :=
  tree_mass_le_Tstar H pf ps hΔ hinj U hΔ3 hξ hξC _ (orientOK_half H pf ps U) n x S hS

include hΔ hinj in
/-- Deliverable (b) for canonical orientations (each simple cycle once, weight `1`; trees using a
non-canonical component get weight `0`). -/
theorem tree_mass_le_Tstar_canon (hΔ3 : 3 ≤ Δ) {ξ : ℝ} (hξ : 0 ≤ ξ)
    (hξC : ξ * constWalk Δ ≤ 1 / 32) (n : ℕ) (x : V × Fin Δ) (S : Finset (Tree (XDart V E Δ) n))
    (hS : ∀ t ∈ S, Tree.Valid H pf ps U n x t) :
    ∑ t ∈ S, Tree.weight (canOr canon) ξ n t ≤ Tstar H pf ps U ξ x :=
  tree_mass_le_Tstar H pf ps hΔ hinj U hΔ3 hξ hξC _ (orientOK_canon H pf ps U) n x S hS

/-! ### The loss per tree link -/

include hΔ in
lemma wexp_mono {R R' : V × Fin Δ → ℝ} (h : ∀ v, R v ≤ R' v) (c : List (XDart V E Δ)) :
    wexp H pf ps R c ≤ wexp H pf ps R' c := by
  unfold wexp
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (wordWeight_nonneg hΔ c)
  induction c with
  | nil => simp
  | cons f c ih => simp only [List.map_cons, List.sum_cons]; linarith [h (dartHead X f)]

include hΔ in
lemma marked_nonneg (T a : V × Fin Δ → ℝ) (ha : ∀ v, 0 ≤ a v) (x : V × Fin Δ) :
    0 ≤ marked H pf ps U T a x :=
  mul_nonneg (by norm_num) (sum_nonneg fun c _ =>
    mul_nonneg (wexp_nonneg H pf ps hΔ _ c) (load_nonneg H pf ps a ha c))

include hΔ in
lemma marked_mono {T T' : V × Fin Δ → ℝ} (h : ∀ v, T v ≤ T' v) (a : V × Fin Δ → ℝ)
    (ha : ∀ v, 0 ≤ a v) (x : V × Fin Δ) :
    marked H pf ps U T a x ≤ marked H pf ps U T' a x := by
  unfold marked
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun c _ => ?_) (by norm_num)
  exact mul_le_mul_of_nonneg_right (wexp_mono H pf ps hΔ (fun v => by linarith [h v]) c)
    (load_nonneg H pf ps a ha c)

/-- **The functional form of the loss insertion**: lowering child masses `m ≤ T` (with `T ≥ 0`,
`M(T) ≤ 1/8`) to `m − a`, `0 ≤ a ≤ m`, lowers the stability map by at most `2ξ · marked T a`. -/
theorem stepMass_loss {ξ : ℝ} (hξ : 0 ≤ ξ) (T m a : V × Fin Δ → ℝ) (hT : ∀ v, 0 ≤ T v)
    (hMT : (K).M T ≤ 1 / 8) (hm : ∀ v, m v ≤ T v) (ha : ∀ v, 0 ≤ a v) (ham : ∀ v, a v ≤ m v)
    (x : V × Fin Δ) :
    stepMass H pf ps U ξ m x - stepMass H pf ps U ξ (fun v => m v - a v) x ≤
      2 * ξ * marked H pf ps U T a x := by
  have hMm : (K).M m ≤ 1 / 8 :=
    ((K).M_le_mul (R := m) (f := T) (b := 1) hT (by norm_num) (fun v => by simp [hm v])).trans
      (by linarith)
  have hp := stepMass_pair H pf ps hΔ hinj U hξ (fun v => m v - a v) m
    (fun v => sub_nonneg.mpr (ham v)) (fun v => by linarith [ha v]) hMm x
  have e : (fun v => m v - (m v - a v)) = a := by funext v; ring
  rw [e] at hp
  exact hp.2.2.2.trans (mul_le_mul_of_nonneg_left (marked_mono H pf ps hΔ U hm a ha x)
    (by positivity))

/-- **A constant factor per tree link.** If the parent's loss `a'` is bounded by
`2ξ · marked T a` (as given by `tree_loss`, `sum_nodeW_sub_le`, `stepMass_loss`), then by loss
propagation (4), `M(a') ≤ 32 ξ C_Δ M(a)`. -/
theorem loss_link (hΔ3 : 3 ≤ Δ) {ξ : ℝ} (hξ : 0 ≤ ξ) (T a a' : V × Fin Δ → ℝ)
    (hT : ∀ v, 0 ≤ T v) (ha : ∀ v, 0 ≤ a v) (hMT : (K).M T ≤ 1 / 8)
    (ha' : ∀ x, a' x ≤ 2 * ξ * marked H pf ps U T a x) :
    (K).M a' ≤ 32 * ξ * constWalk Δ * (K).M a := by
  have hL := loss_propagation H pf ps hΔ hinj U hΔ3 T a hT ha hMT
  calc (K).M a' ≤ 2 * ξ * (K).M (marked H pf ps U T a) :=
        (K).M_le_mul (marked_nonneg H pf ps hΔ U T a ha) (by positivity) ha'
    _ ≤ 2 * ξ * (16 * constWalk Δ * (K).M a) := mul_le_mul_of_nonneg_left hL (by positivity)
    _ = 32 * ξ * constWalk Δ * (K).M a := by ring

/-- **One tree link with injected local loss**: if `a' ≤ 2ξ · marked T a + b` with `b ≥ 0`, then
`M(a') ≤ 32 ξ C_Δ M(a) + M(b)`; for `ξ C_Δ ≤ 1/32`, `M(a') ≤ M(a) + M(b)`. -/
theorem loss_link_inject (hΔ3 : 3 ≤ Δ) {ξ : ℝ} (hξ : 0 ≤ ξ) (T a b a' : V × Fin Δ → ℝ)
    (hT : ∀ v, 0 ≤ T v) (ha : ∀ v, 0 ≤ a v) (hb : ∀ v, 0 ≤ b v) (hMT : (K).M T ≤ 1 / 8)
    (ha' : ∀ x, a' x ≤ 2 * ξ * marked H pf ps U T a x + b x) :
    (K).M a' ≤ 32 * ξ * constWalk Δ * (K).M a + (K).M b ∧
      (ξ * constWalk Δ ≤ 1 / 32 → (K).M a' ≤ (K).M a + (K).M b) := by
  have hL := loss_propagation H pf ps hΔ hinj U hΔ3 T a hT ha hMT
  have h1 : (K).M a' ≤ 2 * ξ * (K).M (marked H pf ps U T a) + 1 * (K).M b :=
    (K).M_le_lin (marked_nonneg H pf ps hΔ U T a ha) hb (by positivity) (by norm_num)
      fun x => by linarith [ha' x]
  have h2 : (K).M a' ≤ 32 * ξ * constWalk Δ * (K).M a + (K).M b := by
    have := mul_le_mul_of_nonneg_left hL (by positivity : (0 : ℝ) ≤ 2 * ξ)
    linarith
  refine ⟨h2, fun hξC => h2.trans ?_⟩
  have hMa := (K).M_nonneg ha
  have : 32 * ξ * constWalk Δ ≤ 1 := by linarith
  nlinarith

end CriticalCounting.Ising.Stability

end
