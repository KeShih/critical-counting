import CriticalCounting.Walks.Ising.Departures.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Walks/Ising/Departures: Lemma 2.2 (counting departures)

Paper: *Critical Ising and hard-core counting by compressing walks* (December 2026), §2.2
(`paper/critical-counting-walks.pdf`).

> **Lemma 2.2.** Take a raw prefix with distinct vertices `x, v_1, …, v_h` including a choice of
> departure at `v_h`. Write `p_i` for the retry probability at its `i`th turn with the preceding
> vertices frozen. For `r = 1 + 1/d`,
>   `E_raw[1_distinct ∏_{i=1}^h (1 − p_i)^{−r}] ≤ d²`.
>
> *Proof.* By convexity `(1 − p)^r ≥ 1 − rp > 0`. Multiply the raw probability of a given prefix
> by `∏_i (1 − r p_i)^{−1}`. This counts, in expectation, departures from depth `h` with exactly
> that stack and its stored turns, weighting by `r` each successful retry ... Sum over prefixes and
> use (2.2) to obtain `∑_{k≥0} (r(1 − 1/d))^k = d²`.

The left side is `TurnNet.moment (1 + 1/d) h S a` (defined in `Net.lean`).

## Proof (algebraic, no stochastic process)

The departure count is replaced by the function `Tz` of `Departures/Basic.lean`:
`Tz S a = 1` if `head a ∈ S`, otherwise
`Tz S a = (1 − ∑_b Q_ab) + ∑_b Q_ab (1 − z ρ_b)⁻¹ Tz (S+v) b` with
`ρ_b = ∑_{c≠a} Q_cb [Fz_b(S+v)]_c` the `z`-marked retry sum.  `Valid.Fz_main` proves
`1 ≤ Tz ≤ κ − (κ − 1)‖Fz‖₁ ≤ κ`, `κ = (1 − z(1 − 1/d))⁻¹` (this is where the paper's geometric series
`∑_k (r(1 − 1/d))^k` lives).  Here we show `Fp ≤ Fz` entrywise (`Valid.Fp_le_Fz`), hence
`p_ab(S) ≤ ρ_b`, and with Bernoulli's inequality `(1 − p)^{−z} ≤ (1 − z p)^{−1} ≤ (1 − z ρ_b)^{−1}`,
so `moment z h S a ≤ Tz S a` by induction on `h` (`Valid.moment_le_Tz`).  For `z = 1 + 1/d`,
`κ = d²`.

## Deviations from the paper

* The hypothesis `tail a ∈ S` (the predecessor is frozen) is **not needed**: `Valid.moment_le_sq`
  holds for every frozen set and arrival.  `Valid.lemma_2_2` states the paper's form.
* The general exponent version `Valid.moment_le_kappa` holds for every `1 ≤ z` with
  `z (1 − 1/d) < 1`, with bound `(1 − z(1 − 1/d))⁻¹`.
-/

noncomputable section

open Finset

namespace CriticalCounting.Walks.Ising

namespace TurnNet

variable {V D : Type*} [DecidableEq V] [Fintype V] [Fintype D] [DecidableEq D]
variable {N : TurnNet V D ℝ} {d : ℕ}

namespace Valid

/-- Monotonicity in the retry weight: `Fp ≤ Fz z` entrywise for `1 ≤ z`, `z(1 − 1/d) < 1`. -/
theorem Fp_le_Fz (hN : N.Valid d) {z : ℝ} (hz : 1 ≤ z) (hzq : z * (1 - 1 / (d : ℝ)) < 1)
    (S : Finset V) (a e : D) : N.Fp S a e ≤ N.Fz z S a e := by
  revert a e
  refine frozen_induction (P := fun S => ∀ a e, N.Fp S a e ≤ N.Fz z S a e) (fun S ih => ?_) S
  intro a e
  by_cases ha : N.head a ∈ S
  · rw [Fp_eq_Fz, N.Fz_of_mem 1 ha, N.Fz_of_mem z ha]
  · have ih' := ih (N.head a) ha
    rw [Fp_eq_Fz, N.Fz_apply_of_notMem 1 ha, N.Fz_apply_of_notMem z ha]
    refine sum_le_sum fun b _ => ?_
    by_cases hab : N.Q a b = 0
    · simp [hab]
    · refine mul_le_mul_of_nonneg_left ?_ (hN.Q_nonneg a b)
      have hρ1z : N.retrySum (fun _ => 1) 1 S a b ≤ N.retrySum (fun _ => 1) z S a b := by
        rw [retrySum_one_eq, retrySum_one_eq]
        exact sum_le_sum fun c _ => mul_le_mul_of_nonneg_left (ih' b c) (hN.Q_nonneg c b)
      obtain ⟨hFz0, hFz1, -, -⟩ := hN.Fz_main hz hzq (insert (N.head a) S) b
      obtain ⟨hρz0, hρzφ, hφz⟩ := hN.retrySum_facts hab hFz0 hFz1
      rw [← retrySum_one_eq] at hρz0 hρzφ
      obtain ⟨hF10, hF11, -, -⟩ := hN.Fz_main le_rfl hN.one_mul_q_lt (insert (N.head a) S) b
      obtain ⟨hρ10, -, -⟩ := hN.retrySum_facts hab hF10 hF11
      rw [← retrySum_one_eq] at hρ10
      have hq0 := hN.q_nonneg
      have hzρ : z * N.retrySum (fun _ => 1) z S a b ≤ z * (1 - 1 / (d : ℝ)) :=
        mul_le_mul_of_nonneg_left (hρzφ.trans (by nlinarith)) (by linarith)
      have hw : 0 < 1 - z * N.retrySum (fun _ => 1) z S a b := by linarith
      have hle : 1 * N.retrySum (fun _ => 1) 1 S a b ≤ z * N.retrySum (fun _ => 1) z S a b := by
        nlinarith
      refine mul_le_mul (inv_anti₀ hw (by linarith)) ?_ ?_ (inv_nonneg.2 hw.le)
      · rw [projS_apply, projS_apply]
        split_ifs
        · exact ih' b e
        · exact le_rfl
      · rw [projS_apply]
        split_ifs
        · exact hF10 e
        · exact le_rfl

/-- `p_ab(S) ≤ ρ_b = ∑_{c≠a} Q_cb [Fz_b(S+v)]_c`. -/
theorem retry_le_retrySum (hN : N.Valid d) {z : ℝ} (hz : 1 ≤ z)
    (hzq : z * (1 - 1 / (d : ℝ)) < 1) (S : Finset V) (a b : D) :
    N.retry S a b ≤ N.retrySum (fun _ => 1) z S a b := by
  rw [retrySum_one_eq]
  exact sum_le_sum fun c _ =>
    mul_le_mul_of_nonneg_left (hN.Fp_le_Fz hz hzq _ b c) (hN.Q_nonneg c b)

/-- The departure moment is nonnegative. -/
theorem moment_nonneg (hN : N.Valid d) (r : ℝ) (h : ℕ) (S : Finset V) (a : D) :
    0 ≤ N.moment r h S a := by
  induction h generalizing S a with
  | zero => simp [moment]
  | succ h ih =>
    rw [moment]
    split_ifs
    · exact le_rfl
    · exact sum_nonneg fun b _ => mul_nonneg (mul_nonneg (hN.Q_nonneg a b)
        (Real.rpow_nonneg (by linarith [hN.retry_le_one S a b]) _)) (ih _ _)

/-- The departure moment is bounded by the departure count: `moment z h S a ≤ Tz z S a`. -/
theorem moment_le_Tz (hN : N.Valid d) {z : ℝ} (hz : 1 ≤ z) (hzq : z * (1 - 1 / (d : ℝ)) < 1)
    (h : ℕ) (S : Finset V) (a : D) : N.moment z h S a ≤ N.Tz z S a := by
  induction h generalizing S a with
  | zero => simpa [moment] using (hN.Fz_main hz hzq S a).2.2.1
  | succ h ih =>
    rw [moment]
    split_ifs with ha
    · exact zero_le_one.trans (hN.Fz_main hz hzq S a).2.2.1
    · rw [Tz_eq, if_neg ha]
      have hrow : 0 ≤ 1 - ∑ b, N.Q a b := sub_nonneg.2 (hN.row_le a)
      suffices hs : ∑ b, N.Q a b * (1 - N.retry S a b) ^ (-z) *
          N.moment z h (insert (N.head a) S) b ≤ ∑ b, N.Q a b *
          ((1 - z * N.retrySum (fun _ => 1) z S a b)⁻¹ * N.Tz z (insert (N.head a) S) b) by
        linarith
      refine sum_le_sum fun b _ => ?_
      by_cases hab : N.Q a b = 0
      · simp [hab]
      · rw [mul_assoc]
        refine mul_le_mul_of_nonneg_left (mul_le_mul ?_ (ih _ _) (hN.moment_nonneg z h _ _) ?_)
          (hN.Q_nonneg a b)
        · -- `(1 − p)^{−z} ≤ (1 − z ρ)⁻¹` (Bernoulli and `p ≤ ρ`)
          obtain ⟨hFz0, hFz1, -, -⟩ := hN.Fz_main hz hzq (insert (N.head a) S) b
          obtain ⟨-, hρzφ, hφz⟩ := hN.retrySum_facts hab hFz0 hFz1
          rw [← retrySum_one_eq] at hρzφ
          have hq0 := hN.q_nonneg
          have hzρ : z * N.retrySum (fun _ => 1) z S a b ≤ z * (1 - 1 / (d : ℝ)) :=
            mul_le_mul_of_nonneg_left (hρzφ.trans (by nlinarith)) (by linarith)
          have hw : 0 < 1 - z * N.retrySum (fun _ => 1) z S a b := by linarith
          have hp0 := hN.retry_nonneg S a b
          have hp1 := hN.retry_le_one S a b
          have hpρ := hN.retry_le_retrySum hz hzq S a b
          rw [Real.rpow_neg (by linarith)]
          refine inv_anti₀ hw ?_
          have hb := one_add_mul_self_le_rpow_one_add (s := -N.retry S a b) (by linarith) hz
          rw [← sub_eq_add_neg] at hb
          nlinarith
        · obtain ⟨hFz0, hFz1, -, -⟩ := hN.Fz_main hz hzq (insert (N.head a) S) b
          obtain ⟨-, hρzφ, hφz⟩ := hN.retrySum_facts hab hFz0 hFz1
          rw [← retrySum_one_eq] at hρzφ
          have hq0 := hN.q_nonneg
          have hzρ : z * N.retrySum (fun _ => 1) z S a b ≤ z * (1 - 1 / (d : ℝ)) :=
            mul_le_mul_of_nonneg_left (hρzφ.trans (by nlinarith)) (by linarith)
          have hw : 0 < 1 - z * N.retrySum (fun _ => 1) z S a b := by linarith
          exact inv_nonneg.2 hw.le

/-- The departure moment with a general exponent `z`: for `1 ≤ z`, `z(1 − 1/d) < 1`,
`moment z h S a ≤ (1 − z(1 − 1/d))⁻¹`. -/
theorem moment_le_kappa (hN : N.Valid d) {z : ℝ} (hz : 1 ≤ z) (hzq : z * (1 - 1 / (d : ℝ)) < 1)
    (h : ℕ) (S : Finset V) (a : D) :
    N.moment z h S a ≤ (1 - z * (1 - 1 / (d : ℝ)))⁻¹ := by
  refine (hN.moment_le_Tz hz hzq h S a).trans ?_
  obtain ⟨-, -, -, hT⟩ := hN.Fz_main hz hzq S a
  have hw : 0 < 1 - z * (1 - 1 / (d : ℝ)) := by linarith
  have hκ : 1 ≤ (1 - z * (1 - 1 / (d : ℝ)))⁻¹ := by
    have := hN.q_nonneg
    exact (one_le_inv₀ hw).2 (by nlinarith)
  have := l1_nonneg (N.Fz z S a)
  nlinarith

omit [DecidableEq V] [Fintype V] [DecidableEq D] in
theorem r_mul_q_lt (hN : N.Valid d) : (1 + 1 / (d : ℝ)) * (1 - 1 / (d : ℝ)) < 1 := by
  have hd := hN.d_pos
  have : (1 + 1 / (d : ℝ)) * (1 - 1 / (d : ℝ)) = 1 - 1 / (d : ℝ) ^ 2 := by
    field_simp
    ring
  rw [this]
  have : 0 < 1 / (d : ℝ) ^ 2 := by positivity
  linarith

omit [DecidableEq V] [Fintype V] [DecidableEq D] in
theorem kappa_r_eq (hN : N.Valid d) : (1 - (1 + 1 / (d : ℝ)) * (1 - 1 / (d : ℝ)))⁻¹ = (d : ℝ) ^ 2 := by
  have hd := hN.d_pos
  have : 1 - (1 + 1 / (d : ℝ)) * (1 - 1 / (d : ℝ)) = ((d : ℝ) ^ 2)⁻¹ := by
    field_simp
    ring
  rw [this, inv_inv]

/-- **Lemma 2.2** (for every frozen set and arrival): `moment (1 + 1/d) h S a ≤ d²`. -/
theorem moment_le_sq (hN : N.Valid d) (h : ℕ) (S : Finset V) (a : D) :
    N.moment (1 + 1 / (d : ℝ)) h S a ≤ (d : ℝ) ^ 2 := by
  have h1 : (1 : ℝ) ≤ 1 + 1 / (d : ℝ) := by
    have := hN.d_pos
    have : 0 < 1 / (d : ℝ) := by positivity
    linarith
  have := hN.moment_le_kappa h1 hN.r_mul_q_lt h S a
  rwa [hN.kappa_r_eq] at this

/-- **Lemma 2.2** in the paper's form (the predecessor `tail a` is frozen). -/
theorem lemma_2_2 (hN : N.Valid d) (h : ℕ) {S : Finset V} {a : D} (_ : N.tail a ∈ S) :
    N.moment (1 + 1 / (d : ℝ)) h S a ≤ (d : ℝ) ^ 2 :=
  hN.moment_le_sq h S a

end Valid

end TurnNet

end CriticalCounting.Walks.Ising
