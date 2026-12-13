import CriticalCounting.Ising.Stability.Trees

/-!
# Losses along tree links (§1.4)

Section 1.4 of *Critical Ising and Hard-Core Counting: compact self-contained proof*
(paper lines 188–203):

> For positive approximations take slightly downward rounded unnormalized masses and use their
> retained conditional laws. They are dominated by the true unrestricted measures: at a parent
> this follows by the product of dominated child measures, truncation, and downward rounding.
> Thus the loss equals a nonnegative mass-deficit function. Inserting a loss `a(v)` at one child
> costs at most a constant times `∑_{C∋x} w(C) e^{2∑_C T} ∑_C a` [...] (4)
> [...] Thus loss propagation has a constant factor per tree link, not a factor for path length.

This file composes the one-link estimates of `Stability/Trees.lean` over all depths. The
approximate measures are arbitrary functions `g n` on the trees of depth `≤ n`, dominated by the
true unrestricted weights (`0 ≤ g n ≤ weight`), such that the parent's approximation loses at
most `b n x` against the product of the approximate children (`nodeW κ ξ (g n)`, "the product of
dominated child measures") on every finite family of valid trees rooted at `x` — `b` is the
locally injected loss (truncation, rounding).

## Main results

* `chainLoss`: the loss bound `a₀ = 0`, `a_{n+1} = 2ξ · marked T* a_n + b_n`.
* `tree_loss_chain`: every finite family of valid trees of depth `≤ n` rooted at `x` has total
  mass deficit `∑ (weight − g n) ≤ a_n(x)`.
* `M_chainLoss_le`: `M(a_n) ≤ ∑_{k<n} M(b_k)` when `ξ C_Δ ≤ 1/32` (a factor `32 ξ C_Δ ≤ 1` per
  link, from loss propagation (4)); hence `tree_loss_total`: the deficit at a residual root is at
  most `∑_{k<n} M(b_k)`, with no dependence on path lengths.

## Deviations

* The depth `n` counts components along a root path (trees of depth `≤ n`); the paper's
  "`O(K)` nodes" enters only through the number of injected terms `b_k`.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset

namespace CriticalCounting.Ising.Stability

open CriticalCounting.Ising.Proposal WeightedMultigraph CriticalCounting.Ising.WalkNorm
open CriticalCounting.Ising.WalkNorm.Loss

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] {Δ : ℕ}
variable (H : WeightedMultigraph V E) (pf ps : E → Fin Δ)
  (hΔ : 2 ≤ Δ) (hinj : Function.Injective (H.endPort pf ps)) (U : Finset (V × Fin Δ))

local notation "K" => propChain H pf ps hΔ hinj U

/-- The accumulated loss bound along tree links: no trees (and no loss) at depth `0`; at each
link, the propagated loss `2ξ · marked T a` plus the injected loss `b n`. -/
def chainLoss (T : V × Fin Δ → ℝ) (ξ : ℝ) (b : ℕ → V × Fin Δ → ℝ) : ℕ → V × Fin Δ → ℝ
  | 0 => fun _ => 0
  | n + 1 => fun x => 2 * ξ * marked H pf ps U T (chainLoss T ξ b n) x + b n x

include hΔ in
lemma chainLoss_nonneg (T : V × Fin Δ → ℝ) {ξ : ℝ} (hξ : 0 ≤ ξ) (b : ℕ → V × Fin Δ → ℝ)
    (hb : ∀ n v, 0 ≤ b n v) : ∀ n v, 0 ≤ chainLoss H pf ps U T ξ b n v
  | 0, _ => le_rfl
  | n + 1, v => add_nonneg (mul_nonneg (by positivity)
      (marked_nonneg H pf ps hΔ U T _ (chainLoss_nonneg T hξ b hb n) v)) (hb n v)

/-- **A constant factor per tree link**: `M(a_n) ≤ ∑_{k<n} M(b_k)`. -/
theorem M_chainLoss_le (hΔ3 : 3 ≤ Δ) {ξ : ℝ} (hξ : 0 ≤ ξ) (hξC : ξ * constWalk Δ ≤ 1 / 32)
    (T : V × Fin Δ → ℝ) (hT : ∀ v, 0 ≤ T v) (hMT : (K).M T ≤ 1 / 8)
    (b : ℕ → V × Fin Δ → ℝ) (hb : ∀ n v, 0 ≤ b n v) :
    ∀ n, (K).M (chainLoss H pf ps U T ξ b n) ≤ ∑ k ∈ range n, (K).M (b k)
  | 0 => by
    have := (K).M_le_mul (R := fun _ => (0 : ℝ)) (f := fun _ => (0 : ℝ)) (b := 0)
      (fun _ => le_rfl) le_rfl (fun _ => by simp)
    simpa [chainLoss] using this
  | n + 1 => by
    have h := (loss_link_inject H pf ps hΔ hinj U hΔ3 hξ T (chainLoss H pf ps U T ξ b n) (b n)
      (chainLoss H pf ps U T ξ b (n + 1)) hT (chainLoss_nonneg H pf ps hΔ U T hξ b hb n)
      (hb n) hMT fun _ => le_rfl).2 hξC
    have ih := M_chainLoss_le hΔ3 hξ hξC T hT hMT b hb n
    rw [sum_range_succ]
    linarith

section Trees

variable {ξ : ℝ} (hΔ3 : 3 ≤ Δ) (hξ : 0 ≤ ξ) (hξC : ξ * constWalk Δ ≤ 1 / 32)
  (κ : List (XDart V E Δ) → ℝ) (hκ : ∀ x, OrientOK H pf ps U κ x)
include hΔ hinj hΔ3 hξ hξC hκ

/-- **Mass deficits along the tree.** If the approximations `g n` are dominated by the true
unrestricted weights and every parent loses at most `b n x` against the product of its
approximate children, then every finite family of valid trees of depth `≤ n` rooted at `x` has
total deficit at most `chainLoss T* ξ b n x`. -/
theorem tree_loss_chain (g : ∀ n, Tree (XDart V E Δ) n → ℝ)
    (hg : ∀ n v t, Tree.Valid H pf ps U n v t → 0 ≤ g n t ∧ g n t ≤ Tree.weight κ ξ n t)
    (b : ℕ → V × Fin Δ → ℝ)
    (hb : ∀ n x (S : Finset (Tree (XDart V E Δ) (n + 1))),
      (∀ t ∈ S, Tree.Valid H pf ps U (n + 1) x t) →
        ∑ t ∈ S, (nodeW κ ξ (g n) t - g (n + 1) t) ≤ b n x) :
    ∀ n x (S : Finset (Tree (XDart V E Δ) n)), (∀ t ∈ S, Tree.Valid H pf ps U n x t) →
      ∑ t ∈ S, (Tree.weight κ ξ n t - g n t) ≤
        chainLoss H pf ps U (Tstar H pf ps U ξ) ξ b n x := by
  intro n
  induction n with
  | zero =>
    intro x S hS
    rw [sum_eq_zero fun t ht => (hS t ht).elim]
    exact le_rfl
  | succ n ih =>
    intro x S hS
    have h1 := tree_loss H pf ps hΔ hinj U hΔ3 hξ hξC κ hκ n (g n) (fun v t ht => hg n v t ht)
      (chainLoss H pf ps U (Tstar H pf ps U ξ) ξ b n) (fun v _ F hF => ih v F hF) x S hS
    have h2 := hb n x S hS
    calc ∑ t ∈ S, (Tree.weight κ ξ (n + 1) t - g (n + 1) t)
        = ∑ t ∈ S, (Tree.weight κ ξ (n + 1) t - nodeW κ ξ (g n) t) +
            ∑ t ∈ S, (nodeW κ ξ (g n) t - g (n + 1) t) := by
          rw [← sum_add_distrib]
          exact sum_congr rfl fun t _ => by ring
      _ ≤ 2 * ξ * marked H pf ps U (Tstar H pf ps U ξ)
            (chainLoss H pf ps U (Tstar H pf ps U ξ) ξ b n) x + b n x := add_le_add h1 h2
      _ = chainLoss H pf ps U (Tstar H pf ps U ξ) ξ b (n + 1) x := rfl

/-- **Total loss at a residual root**: under the hypotheses of `tree_loss_chain`, with injected
losses `b ≥ 0`, every finite family of valid trees of depth `≤ n` rooted at a residual port `x`
has total deficit at most `∑_{k<n} M(b_k)` — a constant factor `≤ 1` per tree link and no
factor for path length. -/
theorem tree_loss_total (g : ∀ n, Tree (XDart V E Δ) n → ℝ)
    (hg : ∀ n v t, Tree.Valid H pf ps U n v t → 0 ≤ g n t ∧ g n t ≤ Tree.weight κ ξ n t)
    (b : ℕ → V × Fin Δ → ℝ) (hb0 : ∀ n v, 0 ≤ b n v)
    (hb : ∀ n x (S : Finset (Tree (XDart V E Δ) (n + 1))),
      (∀ t ∈ S, Tree.Valid H pf ps U (n + 1) x t) →
        ∑ t ∈ S, (nodeW κ ξ (g n) t - g (n + 1) t) ≤ b n x)
    (n : ℕ) {x : V × Fin Δ} (hx : x ∈ U) (S : Finset (Tree (XDart V E Δ) n))
    (hS : ∀ t ∈ S, Tree.Valid H pf ps U n x t) :
    ∑ t ∈ S, (Tree.weight κ ξ n t - g n t) ≤ ∑ k ∈ range n, (K).M (b k) := by
  have h0 := chainLoss_nonneg H pf ps hΔ U (Tstar H pf ps U ξ) hξ b hb0 n
  refine (tree_loss_chain H pf ps hΔ hinj U hΔ3 hξ hξC κ hκ g hg b hb n x S hS).trans ?_
  exact (le_M_of_mem H pf ps hΔ hinj U h0 hx).trans
    (M_chainLoss_le H pf ps hΔ hinj U hΔ3 hξ hξC _ (Tstar_nonneg H pf ps hΔ hinj U hΔ3 hξ hξC)
      (M_Tstar_le H pf ps hΔ hinj U hΔ3 hξ hξC) b hb0 n)

end Trees

end CriticalCounting.Ising.Stability

end
