import CriticalCounting.HardCore.Forecast.NeutralDecay
import CriticalCounting.Walks.HardCore.Hist

/-!
# Walks paper §9.2: where to stop a run, (eq:neutral) (blueprint B4.2.6, graph-free part of B4.2.7)

Paper (*Critical Ising and hard-core counting by compressing walks*, §9.2, "Where to stop a run"):

> If an angle `Y` is computed by true descent with failure at a missing or erased site, then for
> any `k`
>   `|Y − y_*|² ≲ (k+1)^{−1} + P(failure by depth k)`.                              (eq:neutral)
> Integrating the derivative loss after (eq:derivative) from the constant tuple gives
> `|F(y) − y_*|² ≤ g(E_i|y_i − y_*|²)`, where `g(t) = t − ct²` is increasing and 1-Lipschitz on the
> bounded range for small `c`. Iterate using `g^{∘k}(C) = O(1/(k+1))`, charging an initial failure
> in full. In particular on the event `Π = 1` the two real failure probabilities by depth
> `R_0 = ⌈Cb²⌉ + 3` sum to at least `4λ_0` with `λ_0 = c'/b²`, by including the first slot and
> taking `C` large, `c'` small.

Blueprint B4.2.6: `|Y(ν) − y_*|² ≤ C/(k+1) + C f_k(ν)` for all `k ≥ 0`, `f_k(ν)` the probability that
the uniform slot path of the true descent tree of `ν` is dead by depth `k` (`f_k = 1` if `ν` itself is
deleted).

## What is proved

The scalar recursion and its iteration are already in the repository
(`HardCore/Forecast/NeutralDecay.lean`: `AngularLoss.neutral_drift`, `decay_step`,
`PortNumbering.stAngle_decay`, `angle_first_failure`, the Appendix D (U2) of the compact paper, with
the explicit constant `decayDen d = 8 · 45 cosh⁴2 · d`). This file restates them in the language of
the walks paper (live law `Hist.mu`, true angles `Hist.Y`) and adds the step "including the first
slot" of B4.2.7:

* `failureRate_eq`: the death probability by depth `k` of the raw slot word is
  `1 − Σ_w µ_k(w)` (`Hist.mu`).
* `neutral`: **(eq:neutral)** for a good directed state `s` (vertex alive, predecessor erased):
  `(Y_0 − y_*)² ≤ decayDen d/(k+1) + 4 (1 − Σ_w µ_k(w))` (`Y_0 = Hist.Y P s 0 w₀` = the true angle).
* `neutral_C`: the same with one constant `C = decayDen d` in front of both terms.
* `neutral_opt`: the version for an optional state (`none` = deleted node, angle `0`, failure `1`).
* `failure_ge_of_child`: if the child at slot `i` (dead or alive) has `(y_i − y_*)² ≥ ε` and
  `decayDen d/(k+1) ≤ ε/2`, then the parent's death probability by depth `k + 1` is `≥ ε/(8d)`.
  With `ε = 1/(2b²)` and `k + 1 ≥ 4 decayDen d · b²` this is B4.2.7's
  `f_{R_0}(ν) ≥ 1/(16 d b²)` for the recursion in which the child is far from `y_*`.

* `failureRate_mono`, `failureRate_mono'`: the failure probability is nondecreasing in the depth.
* `failure_ge_of_child_b`: the same with `ε = 1/(2b²)` and any depth `R ≥ 4 decayDen d · b² + 1`:
  failure probability `≥ 1/(16 d b²)` (B4.2.7 with `C_R = 4 decayDen d`, `c_λ = 1/(64 d)` after
  `λ_0 = c_λ/b²`, `4λ_0 ≤ 1/(16 d b²)`).

## Deviations

* "Failure" is the death of the raw slot word under the ordered deletion rule (`runF` returns
  `none`): a missing slot or an erased arrival. This is the paper's law when the port numbering is
  injective (`PortInj`); the inequality holds for every port numbering.
* The constant is explicit (`decayDen d`, and `4` in front of the failure term).
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset Real

namespace CriticalCounting.Walks.Prop31.Predict

open CriticalCounting CriticalCounting.AngularLoss CriticalCounting.Walks.HardCore

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {d : ℕ} (P : PortNumbering G d)

/-- The death probability by depth `k` is one minus the live mass `Σ_w µ_k(w)`. -/
lemma failureRate_eq (hd : 0 < d) (s : HState V d) (k : ℕ) :
    P.failureRate (some s) k = 1 - ∑ w, Hist.mu P s k w := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hdk : (d : ℝ) ^ k ≠ 0 := by positivity
  unfold PortNumbering.failureRate Hist.mu
  simp only [Option.bind_some]
  have hone : ∑ _w : Word d k, ((d : ℝ) ^ k)⁻¹ = 1 := by
    rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
      nsmul_eq_mul]
    push_cast
    exact mul_inv_cancel₀ hdk
  conv_rhs => rw [← hone]
  rw [← sum_sub_distrib, sum_div]
  refine sum_congr rfl fun w _ => ?_
  split_ifs
  · rw [inv_pow]; ring
  · rw [one_div]; ring

omit [Fintype V] [DecidableRel G.Adj] in
lemma failureRate_le_one (hd : 0 < d) (o : Option (HState V d)) (k : ℕ) :
    P.failureRate o k ≤ 1 := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  unfold PortNumbering.failureRate
  rw [div_le_one (by positivity)]
  calc ∑ w : Fin k → Fin d, (if (o.bind fun s => P.runF s k w).isSome then (0 : ℝ) else 1)
      ≤ ∑ _w : Fin k → Fin d, (1 : ℝ) := sum_le_sum fun _ _ => by split_ifs <;> norm_num
    _ = (d : ℝ) ^ k := by simp

/-- **(eq:neutral)** (B4.2.6) for an optional state; `none` is a deleted node (angle `0`). -/
theorem neutral_opt (hd : 2 ≤ d) (k : ℕ) (o : Option (HState V d))
    (ho : ∀ s, o = some s → P.Good s) :
    (PortNumbering.stAngle G (lamC d) o - yStar d) ^ 2 ≤
      decayDen d / ((k : ℝ) + 1) + 4 * P.failureRate o k :=
  P.stAngle_decay hd k o ho

/-- **(eq:neutral)** (B4.2.6): for a good directed state, the true angle satisfies
`(Y − y_*)² ≤ decayDen d/(k+1) + 4 · P(dead by depth k)`. -/
theorem neutral (hd : 2 ≤ d) {s : HState V d} (hs : P.Good s) (k : ℕ) (w₀ : Word d 0) :
    (Hist.Y P s 0 w₀ - yStar d) ^ 2 ≤
      decayDen d / ((k : ℝ) + 1) + 4 * (1 - ∑ w, Hist.mu P s k w) := by
  have h := P.stAngle_decay hd k (some s) (by intro s' h; cases h; exact hs)
  rw [failureRate_eq P (by omega)] at h
  have hY : Hist.Y P s 0 w₀ = PortNumbering.stAngle G (lamC d) (some s) := by
    simp [Hist.Y, PortNumbering.Yt, PortNumbering.runF]
  rw [hY]
  exact h

/-- **(eq:neutral)** with one constant: `(Y − y_*)² ≤ C/(k+1) + C · P(dead by depth k)`,
`C = decayDen d`. -/
theorem neutral_C (hd : 2 ≤ d) {s : HState V d} (hs : P.Good s) (k : ℕ) (w₀ : Word d 0) :
    (Hist.Y P s 0 w₀ - yStar d) ^ 2 ≤
      decayDen d / ((k : ℝ) + 1) + decayDen d * (1 - ∑ w, Hist.mu P s k w) := by
  have h := neutral P hd hs k w₀
  have hf : 0 ≤ 1 - ∑ w, Hist.mu P s k w := by
    have := Hist.sum_mu_le_one P s (by omega) k; linarith
  have := mul_le_mul_of_nonneg_right (four_le_decayDen hd) hf
  linarith

/-- **B4.2.7, the first-slot step**: if the child at slot `i` (dead or alive) is at squared distance
`≥ ε` from `y_*` and `decayDen d/(k+1) ≤ ε/2`, the parent is dead by depth `k+1` with probability
`≥ ε/(8d)`. -/
theorem failure_ge_of_child (hd : 2 ≤ d) (s : HState V d) (i : Fin d)
    {ε : ℝ} (k : ℕ) (hk : decayDen d / ((k : ℝ) + 1) ≤ ε / 2)
    (hε : ε ≤ (PortNumbering.stAngle G (lamC d) (P.child s i) - yStar d) ^ 2) :
    ε / (8 * d) ≤ P.failureRate (some s) (k + 1) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hc := neutral_opt P hd k (P.child s i) (fun _ h => P.child_good h)
  have hfi : ε / 8 ≤ P.failureRate (P.child s i) k := by linarith
  rw [P.failureRate_succ]
  unfold slotAvg
  have hsum : P.failureRate (P.child s i) k ≤ ∑ j, P.failureRate (P.child s j) k :=
    single_le_sum (f := fun j => P.failureRate (P.child s j) k)
      (fun j _ => P.failureRate_nonneg _ _) (mem_univ i)
  rw [div_mul_eq_div_div, div_le_div_iff_of_pos_right hd0]
  linarith

/-- The same in the live-law language: `1 − Σ_w µ_{k+1}(w) ≥ ε/(8d)`. -/
theorem failure_ge_of_child_mu (hd : 2 ≤ d) (s : HState V d) (i : Fin d)
    {ε : ℝ} (k : ℕ) (hk : decayDen d / ((k : ℝ) + 1) ≤ ε / 2)
    (hε : ε ≤ (PortNumbering.stAngle G (lamC d) (P.child s i) - yStar d) ^ 2) :
    ε / (8 * d) ≤ 1 - ∑ w, Hist.mu P s (k + 1) w := by
  rw [← failureRate_eq P (by omega)]
  exact failure_ge_of_child P hd s i k hk hε

omit [Fintype V] [DecidableRel G.Adj] in
/-- Death is absorbing: the failure probability is nondecreasing in the depth. -/
lemma failureRate_mono (hd : 2 ≤ d) : ∀ (k : ℕ) (o : Option (HState V d)),
    P.failureRate o k ≤ P.failureRate o (k + 1) := by
  intro k
  induction k with
  | zero =>
    intro o
    cases o with
    | none => rw [P.failureRate_none hd, P.failureRate_none hd]
    | some s =>
      have h0 : P.failureRate (some s) 0 = 0 := by
        simp [PortNumbering.failureRate, PortNumbering.runF]
      rw [h0]; exact P.failureRate_nonneg _ _
  | succ k ih =>
    intro o
    cases o with
    | none => rw [P.failureRate_none hd, P.failureRate_none hd]
    | some s =>
      rw [P.failureRate_succ, P.failureRate_succ]
      exact slotAvg_mono fun i => ih (P.child s i)

omit [Fintype V] [DecidableRel G.Adj] in
lemma failureRate_mono' (hd : 2 ≤ d) (o : Option (HState V d)) {k k' : ℕ} (h : k ≤ k') :
    P.failureRate o k ≤ P.failureRate o k' := by
  induction k', h using Nat.le_induction with
  | base => exact le_rfl
  | succ k' _ ih => exact ih.trans (failureRate_mono P hd k' o)

/-- **B4.2.7, first-slot step with the probe depth**: if the child at slot `i` has
`(y_i − y_*)² ≥ 1/(2b²)` and `R ≥ 4 decayDen d · b² + 1`, the parent dies by depth `R` with
probability `≥ 1/(16 d b²)`. -/
theorem failure_ge_of_child_b (hd : 2 ≤ d) (s : HState V d) (i : Fin d) {b : ℝ} (hb : 0 < b)
    {R : ℕ} (hR : 4 * decayDen d * b ^ 2 + 1 ≤ R)
    (hfar : 1 / (2 * b ^ 2) ≤ (PortNumbering.stAngle G (lamC d) (P.child s i) - yStar d) ^ 2) :
    1 / (16 * d * b ^ 2) ≤ P.failureRate (some s) R := by
  have hD := four_le_decayDen hd
  have hb2 : 0 < b ^ 2 := by positivity
  have hR1 : 1 ≤ R := by
    have : (1 : ℝ) ≤ R := by nlinarith
    exact_mod_cast this
  obtain ⟨k, rfl⟩ : ∃ k, R = k + 1 := ⟨R - 1, by omega⟩
  have hk : decayDen d / ((k : ℝ) + 1) ≤ 1 / (2 * b ^ 2) / 2 := by
    push_cast at hR
    rw [div_le_iff₀ (by positivity)]
    rw [show 1 / (2 * b ^ 2) / 2 * ((k : ℝ) + 1) = ((k : ℝ) + 1) / (4 * b ^ 2) by
      field_simp; ring]
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  have h := failure_ge_of_child P hd s i k hk hfar
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  calc 1 / (16 * d * b ^ 2) = 1 / (2 * b ^ 2) / (8 * d) := by field_simp; ring
    _ ≤ _ := h

end CriticalCounting.Walks.Prop31.Predict
