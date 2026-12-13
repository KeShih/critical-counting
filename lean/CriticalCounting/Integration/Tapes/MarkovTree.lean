import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Real.Basic
import Mathlib.Logic.Function.DependsOn

/-!
# Markov trees and their exact integrals (Appendix A, "Fixed-arity Markov integral")

This file sets up target (a) for the paragraph "Fixed-arity Markov integral" of Appendix A
("Deterministic integration of tapes") of *Critical Ising and Hard-Core Counting: compact
self-contained proof*:

> A Markov tree is sampled from a root law and independent child transitions given each parent
> state. … A fixed-arity factor reads a fixed number of states, not necessarily consecutive, and
> has modulus at most one.

## Definitions

* `MarkovForest N σ`: nodes `Fin N`, a parent map `par` with `par v = some p → p < v` (so the
  index order is a topological order, parents first), and transition kernels
  `κ v y s = P(x_v = s | parent state y)`, nonnegative with rows summing to one. The parent state
  is `y : Option σ`; `y = none` is used at roots, so `κ r none` is the root law of a root `r`.
* `pst v x = (par v).map x`: the parent state of `v` in the configuration `x : Fin N → σ`.
* `law x = ∏_v κ v (pst v x) (x v)`: the joint law of the Markov forest.
* `integral F = ∑_x law x * F x`: the exact integral `E[F]`.
* `Factor N σ`: a function of the configuration that reads only the nodes of a finite set `supp`
  and has `|φ| ≤ 1`; its arity is `supp.card`. `integralFactors fs = E[∏_k φ_k]` for a finite
  list `fs : Fin K → Factor N σ`.

## Basic results

* `sum_sum_update`: `∑_x ∑_s G (update x u s) = |σ| ∑_x G x` (one-coordinate Fubini).
* `integral_eq_plaw`: the marginal law of the first `t` nodes is the product of their kernels.
* `integral_cond`: **conditioning on a node.** If `Φ` reads only nodes `≤ t`, then
  `E Φ = E[∑_s κ t (pst t x) s Φ(update x t s)]`.
* `integral_const`, `sum_law`, `law_nonneg`.

## Deviations from the paper

* One common finite alphabet `σ` for all nodes (node-specific alphabets embed into it, with the
  kernels supported on the sub-alphabets). A forest is allowed (several roots).
* Real-valued factors (the paper's "modulus at most one" is read as `|φ| ≤ 1`).
* Only the rows of `κ` that are used matter; we ask every row to be a probability vector.
-/

open Finset Function

set_option linter.unusedSectionVars false

namespace CriticalCounting.Integration.Tapes

/-! ### One-coordinate Fubini -/

/-- Summing `G` over all one-coordinate updates of all configurations counts every
configuration `|β|` times. -/
theorem sum_sum_update {ι β : Type*} [Fintype ι] [DecidableEq ι] [Fintype β]
    (G : (ι → β) → ℝ) (u : ι) :
    ∑ x, ∑ s, G (update x u s) = (Fintype.card β : ℝ) * ∑ x, G x := by
  let e : (ι → β) × β ≃ (ι → β) × β :=
    { toFun := fun p => (update p.1 u p.2, p.1 u)
      invFun := fun p => (update p.1 u p.2, p.1 u)
      left_inv := fun p => by simp
      right_inv := fun p => by simp }
  calc ∑ x, ∑ s, G (update x u s) = ∑ p : (ι → β) × β, G (e p).1 := by
        rw [Fintype.sum_prod_type]; rfl
    _ = ∑ p : (ι → β) × β, G p.1 := Equiv.sum_comp e (fun p => G p.1)
    _ = ∑ x, ∑ _s : β, G x := Fintype.sum_prod_type _
    _ = (Fintype.card β : ℝ) * ∑ x, G x := by
        simp [Finset.sum_const, Finset.mul_sum, nsmul_eq_mul]

/-! ### Markov forests -/

/-- A Markov forest on the nodes `Fin N` with common state alphabet `σ`. Parents have smaller
indices. `κ v y` is the law of `x v` given the parent state `y` (`y = none` at a root). -/
structure MarkovForest (N : ℕ) (σ : Type*) [Fintype σ] where
  par : Fin N → Option (Fin N)
  par_lt : ∀ v p, par v = some p → p < v
  κ : Fin N → Option σ → σ → ℝ
  κ_nonneg : ∀ v y s, 0 ≤ κ v y s
  κ_sum : ∀ v y, ∑ s, κ v y s = 1

/-- A factor: a function of the configuration reading only the nodes in `supp`, with modulus at
most one. Its arity is `supp.card`. -/
structure Factor (N : ℕ) (σ : Type*) where
  supp : Finset (Fin N)
  φ : (Fin N → σ) → ℝ
  dependsOn : DependsOn φ (supp : Set (Fin N))
  abs_le : ∀ x, |φ x| ≤ 1

/-- The arity of a factor: the number of states it reads. -/
def Factor.arity {N : ℕ} {σ : Type*} (f : Factor N σ) : ℕ := f.supp.card

/-- The product of a finite list of factors. -/
def prodFactors {N K : ℕ} {σ : Type*} (fs : Fin K → Factor N σ) (x : Fin N → σ) : ℝ :=
  ∏ k, (fs k).φ x

theorem abs_prodFactors_le {N K : ℕ} {σ : Type*} (fs : Fin K → Factor N σ) (x : Fin N → σ) :
    |prodFactors fs x| ≤ 1 := by
  rw [prodFactors, Finset.abs_prod]
  exact Finset.prod_le_one (fun k _ => abs_nonneg _) (fun k _ => (fs k).abs_le x)

namespace MarkovForest

variable {N : ℕ} {σ : Type*} [Fintype σ] (T : MarkovForest N σ)

/-- The parent state of `v` in the configuration `x` (`none` at a root). -/
def pst (v : Fin N) (x : Fin N → σ) : Option σ := (T.par v).map x

/-- The joint law of the Markov forest. -/
def law (x : Fin N → σ) : ℝ := ∏ v, T.κ v (T.pst v x) (x v)

/-- The exact integral `E[F]`. -/
def integral (F : (Fin N → σ) → ℝ) : ℝ := ∑ x, T.law x * F x

/-- The exact integral of a product of factors, `E[∏_k φ_k]`. -/
def integralFactors {K : ℕ} (fs : Fin K → Factor N σ) : ℝ := T.integral (prodFactors fs)

/-- The law of the first `t` nodes (as a function of the whole configuration). -/
def plaw (t : ℕ) (x : Fin N → σ) : ℝ :=
  ∏ v ∈ univ.filter (fun v : Fin N => v.val < t), T.κ v (T.pst v x) (x v)

theorem law_nonneg (x : Fin N → σ) : 0 ≤ T.law x :=
  Finset.prod_nonneg fun _ _ => T.κ_nonneg _ _ _

theorem plaw_nonneg (t : ℕ) (x : Fin N → σ) : 0 ≤ T.plaw t x :=
  Finset.prod_nonneg fun _ _ => T.κ_nonneg _ _ _

theorem par_val_lt {v p : Fin N} (h : T.par v = some p) : p.val < v.val := T.par_lt v p h

/-- `pst v` reads only the parent of `v`. -/
theorem pst_congr {v : Fin N} {x x' : Fin N → σ} (h : ∀ p, T.par v = some p → x p = x' p) :
    T.pst v x = T.pst v x' := by
  unfold pst
  cases hp : T.par v with
  | none => rfl
  | some p => simp [h p hp]

theorem pst_update_of_ne {v u : Fin N} (x : Fin N → σ) (s : σ) (h : T.par v ≠ some u) :
    T.pst v (update x u s) = T.pst v x := by
  apply T.pst_congr
  intro p hp
  have : p ≠ u := fun e => h (e ▸ hp)
  simp [this]

/-- The partial law of the first `t` nodes reads only those nodes. -/
theorem plaw_dependsOn (t : ℕ) : DependsOn (T.plaw t) {i : Fin N | i.val < t} := by
  intro x x' h
  unfold plaw
  refine Finset.prod_congr rfl fun v hv => ?_
  have hvt : v.val < t := (Finset.mem_filter.1 hv).2
  rw [h v hvt, T.pst_congr (x := x) (x' := x') fun p hp => h p (lt_trans (T.par_val_lt hp) hvt)]

theorem plaw_update {t : ℕ} {u : Fin N} (hu : t ≤ u.val) (x : Fin N → σ) (s : σ) :
    T.plaw t (update x u s) = T.plaw t x := by
  apply T.plaw_dependsOn t
  intro i hi
  have : i ≠ u := fun e => by subst e; exact absurd hi (not_lt.2 hu)
  simp [this]

theorem plaw_N (x : Fin N → σ) : T.plaw N x = T.law x := by
  unfold plaw law
  congr 1
  ext v
  simp

theorem plaw_zero (x : Fin N → σ) : T.plaw 0 x = 1 := by
  simp [plaw]

theorem plaw_succ (t : Fin N) (x : Fin N → σ) :
    T.plaw (t.val + 1) x = T.plaw t.val x * T.κ t (T.pst t x) (x t) := by
  unfold plaw
  have hs : univ.filter (fun v : Fin N => v.val < t.val + 1) =
      insert t (univ.filter (fun v : Fin N => v.val < t.val)) := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · intro h
      rcases Nat.lt_succ_iff_lt_or_eq.1 h with h | h
      · exact Or.inr h
      · exact Or.inl (Fin.ext h)
    · rintro (h | h)
      · subst h; exact Nat.lt_succ_self _
      · exact Nat.lt_succ_of_lt h
  rw [hs, Finset.prod_insert (by simp), mul_comm]

theorem pst_update_self (t : Fin N) (x : Fin N → σ) (s : σ) :
    T.pst t (update x t s) = T.pst t x :=
  T.pst_update_of_ne x s fun h => (lt_irrefl t) (T.par_lt t t h)

section Nonempty

variable [Nonempty σ]


theorem card_ne_zero' : (Fintype.card σ : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero

/-- One step of summing out node `t` from the partial law of the first `t + 1` nodes. -/
theorem sum_plaw_succ (t : Fin N) (Φ : (Fin N → σ) → ℝ) :
    ∑ x, T.plaw (t.val + 1) x * Φ x =
      (Fintype.card σ : ℝ)⁻¹ *
        ∑ x, T.plaw t.val x * ∑ s, T.κ t (T.pst t x) s * Φ (update x t s) := by
  set G : (Fin N → σ) → ℝ := fun x => T.plaw t.val x * T.κ t (T.pst t x) (x t) * Φ x with hG
  have h1 : ∑ x, T.plaw (t.val + 1) x * Φ x = ∑ x, G x := by
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [hG, T.plaw_succ]
  have h2 := sum_sum_update G t
  have h3 : ∀ x s, G (update x t s) = T.plaw t.val x * (T.κ t (T.pst t x) s * Φ (update x t s)) := by
    intro x s
    simp only [hG, T.plaw_update (le_refl t.val), T.pst_update_self, update_self]
    ring
  simp only [h3, ← Finset.mul_sum] at h2
  rw [h1, h2, ← mul_assoc, inv_mul_cancel₀ (card_ne_zero' (σ := σ)), one_mul]

theorem integral_eq_plaw_aux (k : ℕ) : ∀ t, t + k = N → ∀ Φ : (Fin N → σ) → ℝ,
    DependsOn Φ {i : Fin N | i.val < t} →
    T.integral Φ = ((Fintype.card σ : ℝ)⁻¹) ^ k * ∑ x, T.plaw t x * Φ x := by
  induction k with
  | zero =>
    intro t ht Φ _
    simp only [Nat.add_zero] at ht
    subst ht
    simp only [pow_zero, one_mul, integral]
    exact Finset.sum_congr rfl fun x _ => by rw [T.plaw_N]
  | succ k ih =>
    intro t ht Φ hΦ
    have hΦ1 : DependsOn Φ {i : Fin N | i.val < t + 1} :=
      hΦ.mono fun i (hi : i.val < t) => (Nat.lt_succ_of_lt hi : i.val < t + 1)
    rw [ih (t + 1) (by omega) Φ hΦ1]
    have hsucc := T.sum_plaw_succ ⟨t, by omega⟩ Φ
    simp only at hsucc
    rw [hsucc, pow_succ, mul_assoc]
    congr 2
    refine Finset.sum_congr rfl fun x _ => ?_
    have hup : ∀ s, Φ (update x ⟨t, by omega⟩ s) = Φ x := fun s => by
      apply hΦ
      intro i (hi : i.val < t)
      have : i ≠ ⟨t, by omega⟩ := fun e => by rw [e] at hi; exact lt_irrefl _ hi
      simp [this]
    simp only [hup, ← Finset.sum_mul, T.κ_sum, one_mul]

/-- **Marginal of the first `t` nodes.** If `Φ` reads only nodes `< t`, then
`E Φ = |σ|^{-(N-t)} ∑_x plaw t x Φ x`. -/
theorem integral_eq_plaw (t : ℕ) (ht : t ≤ N) (Φ : (Fin N → σ) → ℝ)
    (hΦ : DependsOn Φ {i : Fin N | i.val < t}) :
    T.integral Φ = ((Fintype.card σ : ℝ)⁻¹) ^ (N - t) * ∑ x, T.plaw t x * Φ x :=
  T.integral_eq_plaw_aux (N - t) t (by omega) Φ hΦ

/-- **Conditioning on node `t`.** If `Φ` reads only nodes `≤ t`, then node `t` may be summed
against its kernel given the parent state:
`E Φ = E[∑_s κ t (pst t x) s · Φ(update x t s)]`. -/
theorem integral_cond (t : Fin N) (Φ : (Fin N → σ) → ℝ)
    (hΦ : DependsOn Φ {i : Fin N | i.val ≤ t.val}) :
    T.integral Φ = T.integral (fun x => ∑ s, T.κ t (T.pst t x) s * Φ (update x t s)) := by
  have hΦ1 : DependsOn Φ {i : Fin N | i.val < t.val + 1} :=
    hΦ.mono fun i (hi : i.val ≤ t.val) => (Nat.lt_succ_of_le hi : i.val < t.val + 1)
  have hΨ : DependsOn (fun x => ∑ s, T.κ t (T.pst t x) s * Φ (update x t s))
      {i : Fin N | i.val < t.val} := by
    intro x x' h
    have hp : T.pst t x = T.pst t x' :=
      T.pst_congr fun p hp => h p (T.par_val_lt hp)
    simp only [hp]
    refine Finset.sum_congr rfl fun s _ => ?_
    congr 1
    apply hΦ
    intro i (hi : i.val ≤ t.val)
    by_cases hit : i = t
    · subst hit; simp
    · have : i.val < t.val := lt_of_le_of_ne hi fun e => hit (Fin.ext e)
      simp [hit, h i this]
  rw [T.integral_eq_plaw (t.val + 1) (by omega) Φ hΦ1, T.integral_eq_plaw t.val (by omega) _ hΨ,
    T.sum_plaw_succ, ← mul_assoc, ← pow_succ]
  congr 2
  omega

/-- The integral of a constant. -/
theorem integral_const (c : ℝ) : T.integral (fun _ => c) = c := by
  rw [T.integral_eq_plaw 0 (Nat.zero_le N) _ (fun _ _ _ => rfl)]
  simp only [T.plaw_zero, one_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
    Fintype.card_fin, nsmul_eq_mul, Nat.sub_zero, Nat.cast_pow]
  rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ card_ne_zero', one_pow, one_mul]

theorem sum_law : ∑ x, T.law x = 1 := by
  have := T.integral_const 1
  simpa [integral] using this

end Nonempty

end MarkovForest

end CriticalCounting.Integration.Tapes
