import CriticalCounting.Walks.Ising.Departures.Basic
import Mathlib.Analysis.MeanInequalities

/-!
# Walks/Ising/PropagateWalk: weighted sums over raw prefixes, Hölder, and the law `µ_h`

Paper: *Critical Ising and hard-core counting by compressing walks* (December 2026), §2.1–§2.2
(`paper/critical-counting-walks.pdf`).

> (§2.2) Iterating follows a raw walk up to its first repeat. ...
> At depth `h` in (2.7) the preceding set has law dominated by `µ_h`, and the multiplier uses only
> the first `h − 1` turns. ... Hölder's inequality ...
>
> (§2.1, Compression) Let `µ_h` be the law of the set consisting of `x` and the first `h − 1`
> arrivals of the raw `Q`-walk starting on `b_0`. ... Allow repeats and keep only surviving
> prefixes, without renormalizing.

Instead of explicit sums over dart lists, the unrolled form of (2.7) is expressed through a
recursively defined weighted prefix sum `TurnNet.wsum W k f S a`: run `k` turns from the state
`(S, a)` (frozen set `S`, arrival dart `a`) with turn kernel `W S a b`, stopping (value `0`) as soon
as the head of the current arrival is already frozen, adding `head a` to the frozen set at each
turn, and pay `f` at the final state.  Thus `wsum W k f S a` is the sum over raw prefixes with
distinct new heads of `∏ W · f(final state)`.

## Main results

* `holder_step`: a three-weight finite Hölder inequality (the only analytic input).
* `wsum_holder`: Hölder's inequality for prefix sums, proved by induction on the length (one
  finite Hölder step per turn) — this replaces the paper's Hölder inequality over prefixes.
* `wsum_card`: after `k` turns the frozen set has exactly `card S + k` elements.
* `Valid.wsum_Q_le_setLaw`: **the domination by `µ_h`** — for a nonnegative payoff `f`,
  the raw prefix sum of `f` over `j` turns from `({x}, b₀)` is at most
  `∑_S µ_{j+1}(S) ∑_a f(S, a)` (summing the prefix masses over the arrival dart uses the row
  bound `∑_b Q_ab ≤ 1`).
* `Valid.moment_eq_wsum`: `moment z h = wsum (Q (1 − p)^{−z}) h 1`.

## Deviations from the paper

* The domination statement sums the payoff over all arrival darts `a` at the final state; this is
  exactly what is used (the payoff is a sum over turns `(a, b)` anyway).
-/

noncomputable section

open Finset

namespace CriticalCounting.Walks.Ising

namespace TurnNet

variable {V D : Type*} [DecidableEq V] [Fintype V] [Fintype D] [DecidableEq D]
variable {N : TurnNet V D ℝ} {d : ℕ}

/-- A finite Hölder inequality with three weights: if `W₀ ≤ W₁^{1/r} W₂^{1/q}` and
`X₀ ≤ X₁^{1/r} X₂^{1/q}` termwise (all nonnegative), then
`∑ W₀ X₀ ≤ (∑ W₁ X₁)^{1/r} (∑ W₂ X₂)^{1/q}`. -/
theorem holder_step {ι : Type*} (s : Finset ι) {r q : ℝ} (hrq : r.HolderConjugate q)
    {W₀ W₁ W₂ X₀ X₁ X₂ : ι → ℝ} (hW₁ : ∀ i, 0 ≤ W₁ i) (hW₂ : ∀ i, 0 ≤ W₂ i)
    (hX₀ : ∀ i, 0 ≤ X₀ i) (hX₁ : ∀ i, 0 ≤ X₁ i) (hX₂ : ∀ i, 0 ≤ X₂ i)
    (hW : ∀ i, W₀ i ≤ W₁ i ^ (1 / r) * W₂ i ^ (1 / q))
    (hX : ∀ i, X₀ i ≤ X₁ i ^ (1 / r) * X₂ i ^ (1 / q)) :
    ∑ i ∈ s, W₀ i * X₀ i ≤ (∑ i ∈ s, W₁ i * X₁ i) ^ (1 / r) * (∑ i ∈ s, W₂ i * X₂ i) ^ (1 / q) := by
  have hr := hrq.pos
  have hq := hrq.symm.pos
  calc ∑ i ∈ s, W₀ i * X₀ i
      ≤ ∑ i ∈ s, (W₁ i * X₁ i) ^ (1 / r) * (W₂ i * X₂ i) ^ (1 / q) := by
        refine sum_le_sum fun i _ => ?_
        rw [Real.mul_rpow (hW₁ i) (hX₁ i), Real.mul_rpow (hW₂ i) (hX₂ i)]
        calc W₀ i * X₀ i ≤ (W₁ i ^ (1 / r) * W₂ i ^ (1 / q)) * (X₁ i ^ (1 / r) * X₂ i ^ (1 / q)) :=
              mul_le_mul (hW i) (hX i) (hX₀ i)
                (mul_nonneg (Real.rpow_nonneg (hW₁ i) _) (Real.rpow_nonneg (hW₂ i) _))
          _ = _ := by ring
    _ ≤ (∑ i ∈ s, ((W₁ i * X₁ i) ^ (1 / r)) ^ r) ^ (1 / r) *
          (∑ i ∈ s, ((W₂ i * X₂ i) ^ (1 / q)) ^ q) ^ (1 / q) :=
        Real.inner_le_Lp_mul_Lq_of_nonneg s hrq
          (fun i _ => Real.rpow_nonneg (mul_nonneg (hW₁ i) (hX₁ i)) _)
          (fun i _ => Real.rpow_nonneg (mul_nonneg (hW₂ i) (hX₂ i)) _)
    _ = (∑ i ∈ s, W₁ i * X₁ i) ^ (1 / r) * (∑ i ∈ s, W₂ i * X₂ i) ^ (1 / q) := by
        congr 2
        · refine sum_congr rfl fun i _ => ?_
          rw [← Real.rpow_mul (mul_nonneg (hW₁ i) (hX₁ i)), one_div_mul_cancel hr.ne',
            Real.rpow_one]
        · refine sum_congr rfl fun i _ => ?_
          rw [← Real.rpow_mul (mul_nonneg (hW₂ i) (hX₂ i)), one_div_mul_cancel hq.ne',
            Real.rpow_one]

variable (N) in
/-- Weighted sums over raw prefixes with distinct new heads: `k` turns with kernel `W` from the
state `(S, a)`, then the payoff `f` at the final state.  A turn from `(S, a)` is only allowed if
`head a ∉ S`; it moves to `(S ∪ {head a}, b)` with weight `W S a b`. -/
def wsum (W : Finset V → D → D → ℝ) : ℕ → (Finset V → D → ℝ) → Finset V → D → ℝ
  | 0, f, S, a => f S a
  | k + 1, f, S, a =>
    if N.head a ∈ S then 0 else ∑ b, W S a b * wsum W k f (insert (N.head a) S) b

omit [Fintype V] [DecidableEq D] in
theorem wsum_zero (W : Finset V → D → D → ℝ) (f : Finset V → D → ℝ) (S : Finset V) (a : D) :
    N.wsum W 0 f S a = f S a := rfl

omit [Fintype V] [DecidableEq D] in
theorem wsum_succ (W : Finset V → D → D → ℝ) (k : ℕ) (f : Finset V → D → ℝ) (S : Finset V)
    (a : D) : N.wsum W (k + 1) f S a =
      if N.head a ∈ S then 0 else ∑ b, W S a b * N.wsum W k f (insert (N.head a) S) b := rfl

omit [Fintype V] [DecidableEq D] in
theorem wsum_nonneg {W : Finset V → D → D → ℝ} {f : Finset V → D → ℝ}
    (hW : ∀ S a b, 0 ≤ W S a b) (hf : ∀ S a, 0 ≤ f S a) (k : ℕ) (S : Finset V) (a : D) :
    0 ≤ N.wsum W k f S a := by
  induction k generalizing S a with
  | zero => exact hf S a
  | succ k ih =>
    rw [wsum_succ]
    split_ifs
    · exact le_rfl
    · exact sum_nonneg fun b _ => mul_nonneg (hW _ _ _) (ih _ _)

omit [Fintype V] [DecidableEq D] in
theorem wsum_mono {W₁ W₂ : Finset V → D → D → ℝ} {f₁ f₂ : Finset V → D → ℝ}
    (hW₁ : ∀ S a b, 0 ≤ W₁ S a b) (hW : ∀ S a b, W₁ S a b ≤ W₂ S a b)
    (hf₁ : ∀ S a, 0 ≤ f₁ S a) (hf : ∀ S a, f₁ S a ≤ f₂ S a) (k : ℕ) (S : Finset V) (a : D) :
    N.wsum W₁ k f₁ S a ≤ N.wsum W₂ k f₂ S a := by
  induction k generalizing S a with
  | zero => exact hf S a
  | succ k ih =>
    rw [wsum_succ, wsum_succ]
    split_ifs
    · exact le_rfl
    · exact sum_le_sum fun b _ => mul_le_mul (hW _ _ _) (ih _ _) (wsum_nonneg hW₁ hf₁ _ _ _)
        ((hW₁ _ _ _).trans (hW _ _ _))

omit [Fintype V] [DecidableEq D] in
theorem wsum_add (W : Finset V → D → D → ℝ) (f g : Finset V → D → ℝ) (k : ℕ) (S : Finset V)
    (a : D) : N.wsum W k (fun S a => f S a + g S a) S a = N.wsum W k f S a + N.wsum W k g S a := by
  induction k generalizing S a with
  | zero => rfl
  | succ k ih =>
    rw [wsum_succ, wsum_succ, wsum_succ]
    split_ifs
    · simp
    · rw [← sum_add_distrib]
      exact sum_congr rfl fun b _ => by rw [ih, mul_add]

omit [Fintype V] [DecidableEq D] in
/-- **Hölder's inequality for prefix sums**, by induction on the number of turns. -/
theorem wsum_holder {r q : ℝ} (hrq : r.HolderConjugate q) {W₀ W₁ W₂ : Finset V → D → D → ℝ}
    {f₀ f₁ f₂ : Finset V → D → ℝ} (hW₀ : ∀ S a b, 0 ≤ W₀ S a b) (hW₁ : ∀ S a b, 0 ≤ W₁ S a b)
    (hW₂ : ∀ S a b, 0 ≤ W₂ S a b)
    (hW : ∀ S a b, W₀ S a b ≤ W₁ S a b ^ (1 / r) * W₂ S a b ^ (1 / q))
    (hf₀ : ∀ S a, 0 ≤ f₀ S a) (hf₁ : ∀ S a, 0 ≤ f₁ S a) (hf₂ : ∀ S a, 0 ≤ f₂ S a)
    (hf : ∀ S a, f₀ S a ≤ f₁ S a ^ (1 / r) * f₂ S a ^ (1 / q)) (k : ℕ) (S : Finset V) (a : D) :
    N.wsum W₀ k f₀ S a ≤ N.wsum W₁ k f₁ S a ^ (1 / r) * N.wsum W₂ k f₂ S a ^ (1 / q) := by
  induction k generalizing S a with
  | zero => exact hf S a
  | succ k ih =>
    rw [wsum_succ, wsum_succ, wsum_succ]
    split_ifs
    · exact mul_nonneg (Real.rpow_nonneg le_rfl _) (Real.rpow_nonneg le_rfl _)
    · exact holder_step univ hrq (fun b => hW₁ _ _ b) (fun b => hW₂ _ _ b)
        (fun b => wsum_nonneg hW₀ hf₀ _ _ _) (fun b => wsum_nonneg hW₁ hf₁ _ _ _)
        (fun b => wsum_nonneg hW₂ hf₂ _ _ _) (fun b => hW _ _ b) (fun b => ih _ b)

omit [Fintype V] [DecidableEq D] in
/-- After `k` turns the frozen set has exactly `card S + k` elements: the payoff may be
restricted to such sets. -/
theorem wsum_card (W : Finset V → D → D → ℝ) (f : Finset V → D → ℝ) (k : ℕ) (S : Finset V)
    (a : D) : N.wsum W k f S a =
      N.wsum W k (fun S' a' => if S'.card = S.card + k then f S' a' else 0) S a := by
  induction k generalizing S a with
  | zero => simp [wsum_zero]
  | succ k ih =>
    rw [wsum_succ, wsum_succ]
    split_ifs with ha
    · rfl
    · refine sum_congr rfl fun b _ => ?_
      rw [ih (insert (N.head a) S) b, card_insert_of_notMem ha]
      congr 2
      funext S' a'
      rw [show S.card + 1 + k = S.card + (k + 1) by omega]

namespace Valid

/-- The departure moment is a prefix sum with kernel `Q_ab (1 − p_ab(S))^{−z}` and payoff `1`. -/
theorem moment_eq_wsum (z : ℝ) (h : ℕ) (S : Finset V) (a : D) :
    N.moment z h S a =
      N.wsum (fun S a b => N.Q a b * (1 - N.retry S a b) ^ (-z)) h (fun _ _ => 1) S a := by
  induction h generalizing S a with
  | zero => rfl
  | succ h ih =>
    rw [moment, wsum_succ]
    split_ifs
    · rfl
    · exact sum_congr rfl fun b _ => by rw [ih]

omit [Fintype V] [DecidableEq D] in
theorem setLawAux_nonneg (hN : N.Valid d) (k : ℕ) (a : D) (T S' : Finset V) :
    0 ≤ N.setLawAux k a T S' := by
  induction k generalizing a T with
  | zero =>
    simp only [setLawAux]
    split_ifs <;> norm_num
  | succ k ih =>
    simp only [setLawAux]
    exact sum_nonneg fun b _ => mul_nonneg (hN.Q_nonneg a b) (ih _ _)

omit [Fintype V] [DecidableEq D] in
theorem setLaw_nonneg (hN : N.Valid d) (x : V) (b₀ : D) (h : ℕ) (S : Finset V) :
    0 ≤ N.setLaw x b₀ h S := by
  match h with
  | 0 => simp [setLaw]
  | 1 =>
    simp only [setLaw]
    split_ifs <;> norm_num
  | h + 2 => exact hN.setLawAux_nonneg h b₀ _ S

omit [DecidableEq D] in
/-- Domination of raw prefix sums by `setLawAux` (forward form of `µ_h`). -/
theorem wsum_Q_le_setLawAux (hN : N.Valid d) {f : Finset V → D → ℝ} (hf : ∀ S a, 0 ≤ f S a)
    (k : ℕ) (S : Finset V) (a : D) :
    N.wsum (fun _ a b => N.Q a b) (k + 1) f S a ≤
      ∑ S', N.setLawAux k a (insert (N.head a) S) S' * ∑ a', f S' a' := by
  have hF : ∀ S', 0 ≤ ∑ a', f S' a' := fun S' => sum_nonneg fun a' _ => hf S' a'
  induction k generalizing S a with
  | zero =>
    have hR : ∑ S', N.setLawAux 0 a (insert (N.head a) S) S' * ∑ a', f S' a' =
        ∑ a', f (insert (N.head a) S) a' := by
      simp only [setLawAux, ite_mul, one_mul, zero_mul]
      rw [sum_ite_eq']
      simp
    rw [hR, wsum_succ]
    split_ifs
    · exact hF _
    · exact sum_le_sum fun b _ => by
        rw [wsum_zero]
        exact mul_le_of_le_one_left (hf _ _) (hN.Q_le_one a b)
  | succ k ih =>
    rw [wsum_succ]
    split_ifs
    · exact sum_nonneg fun S' _ => mul_nonneg (hN.setLawAux_nonneg _ _ _ _) (hF S')
    · calc ∑ b, N.Q a b * N.wsum (fun _ a b => N.Q a b) (k + 1) f (insert (N.head a) S) b
          ≤ ∑ b, N.Q a b * ∑ S', N.setLawAux k b (insert (N.head b) (insert (N.head a) S)) S' *
              ∑ a', f S' a' :=
            sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (ih _ _) (hN.Q_nonneg a b)
        _ = ∑ S', N.setLawAux (k + 1) a (insert (N.head a) S) S' * ∑ a', f S' a' := by
            have e1 : ∀ b, N.Q a b * ∑ S', N.setLawAux k b (insert (N.head b) (insert (N.head a) S))
                S' * ∑ a', f S' a' = ∑ S', N.Q a b *
                N.setLawAux k b (insert (N.head b) (insert (N.head a) S)) S' * ∑ a', f S' a' :=
              fun b => by
                rw [mul_sum]
                exact sum_congr rfl fun S' _ => by ring
            rw [sum_congr rfl fun b _ => e1 b, sum_comm]
            refine sum_congr rfl fun S' _ => ?_
            symm
            simp only [setLawAux]
            rw [sum_mul]

omit [DecidableEq D] in
/-- **Domination by `µ_h`**: for a nonnegative payoff `f`, the raw prefix sum over `j` turns
from `({x}, b₀)` is at most `∑_S µ_{j+1}(S) ∑_a f(S, a)`. -/
theorem wsum_Q_le_setLaw (hN : N.Valid d) {f : Finset V → D → ℝ} (hf : ∀ S a, 0 ≤ f S a)
    (x : V) (b₀ : D) (j : ℕ) :
    N.wsum (fun _ a b => N.Q a b) j f {x} b₀ ≤ ∑ S', N.setLaw x b₀ (j + 1) S' * ∑ a', f S' a' := by
  match j with
  | 0 =>
    have hR : ∑ S', N.setLaw x b₀ 1 S' * ∑ a', f S' a' = ∑ a', f {x} a' := by
      simp only [setLaw, ite_mul, one_mul, zero_mul]
      rw [sum_ite_eq']
      simp
    rw [hR, wsum_zero]
    exact single_le_sum (f := fun a' => f {x} a') (fun a' _ => hf _ a') (mem_univ b₀)
  | k + 1 =>
    have := hN.wsum_Q_le_setLawAux hf k {x} b₀
    have hpair : (insert (N.head b₀) {x} : Finset V) = {x, N.head b₀} := pair_comm _ _
    rw [hpair] at this
    exact this

end Valid

end TurnNet

end CriticalCounting.Walks.Ising
