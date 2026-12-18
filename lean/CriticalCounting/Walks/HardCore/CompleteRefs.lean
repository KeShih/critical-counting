import CriticalCounting.Walks.HardCore.CompleteQuery
import CriticalCounting.Walks.HardCore.CompleteAnalytic

/-!
# Walks/HardCore/CompleteRefs: the references of §3.3 from Proposition 3.1

Paper: *Critical Ising and hard-core counting by compressing walks* (December 2026), §3.3,
"Why a small trial succeeds":

> Use Proposition 3.1 to choose `h` polynomially large in `1 + log((n+2)/ε)` so that at each level
> `F(y)` has an order-`h` reference `p⁰_t` of true error at most `τ` and coefficient sum at most
> `2^h τ`. ... Take `p⁰_H = 0`.
> ... Thus with `l ≥ h` polynomially large in the same logarithm, each of these functions has a
> reference of order `l`, true error at most `τ/(1+A_h)` and coefficient sum at most `2^l τ`.

## Results

* `RefOK C K n M s k τ`: the arithmetic condition under which the approximants given by
  `Prop31At.real_approx` (constants `C, K`) at accuracy `s` for readouts bounded by `M` have order
  `≤ k` and coefficient sum `≤ 2^k τ`:
  `C (1 + log((n+2) M/s))^K ≤ k` and `log M + C (1 + log((n+2) M/s))^K ≤ k log 2 + log τ`.
* `refs_of_prop31` (**the references exist**): if `Prop31At d (U0 d)` holds with constants `C, K`
  (via `real_approx`), then for every directed query of a graph on `n` vertices (injective ports,
  good state with a predecessor) and every trial with `RefOK C K n 12 τ h τ` and
  `RefOK C K n (MuC d) (τ/(1+A)) l τ`, there are references `α_t` (all `t`) and auxiliary
  references `c⁰_t` with `RefAt` at every level.  The readouts are `F = angFc` (bound `12`) and
  the true intermediates `u_{i,j} = uC` (bound `MuC d`), all analytic on the fixed neighbourhood
  `U0 d` (`CompleteAnalytic.lean`).

## Deviations

* Instead of `p⁰_H = 0` the reference at depth `H` is also taken from Proposition 3.1; since no
  history is live at depth `H` this is immaterial.
* The auxiliary references are taken for the readouts `u_{i, min(j, J)}`, which agree with
  `u_{i,j}` for `j ≤ J` and are bounded for every `j`.
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace CriticalCounting.Walks.HardCore

open Finset Real CriticalCounting CriticalCounting.Nonlinear

/-- The arithmetic condition making the Proposition 3.1 approximants admissible references of
order `≤ k` with coefficient sum `≤ 2^k τ`. -/
def RefOK (C : ℝ) (K n : ℕ) (M s : ℝ) (k : ℕ) (τ : ℝ) : Prop :=
  C * (1 + Real.log ((n + 2) * M / s)) ^ K ≤ k ∧
    Real.log M + C * (1 + Real.log ((n + 2) * M / s)) ^ K ≤ k * Real.log 2 + Real.log τ

lemma two_le_MuC (d : ℕ) : 2 ≤ MuC d := by
  unfold MuC
  have h1 : (1 : ℝ) ≤ (5 / 4 : ℝ) ^ d := one_le_pow₀ (by norm_num)
  have h2 : (1 : ℝ) ≤ exp 12 := one_le_exp (by norm_num)
  nlinarith

/-- From `RefOK`: the bound `M B ≤ 2^k τ` for `log B ≤ C(1 + log((n+2)M/s))^K`. -/
lemma RefOK.coef_le {C : ℝ} {K n : ℕ} {M s : ℝ} {k : ℕ} {τ : ℝ} (h : RefOK C K n M s k τ)
    (hM : 0 < M) (hτ : 0 < τ) {B : ℝ} (hB0 : 0 < B)
    (hB : Real.log B ≤ C * (1 + Real.log ((n + 2) * M / s)) ^ K) : M * B ≤ 2 ^ k * τ := by
  have h1 : Real.log (M * B) ≤ Real.log (2 ^ k * τ) := by
    rw [Real.log_mul hM.ne' hB0.ne', Real.log_mul (by positivity) hτ.ne', Real.log_pow]
    linarith [h.2]
  exact (Real.log_le_log_iff (by positivity) (by positivity)).mp h1

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {d : ℕ}

/-- **The references of §3.3 exist** under Proposition 3.1 (for the neighbourhood `U0 d`). -/
theorem refs_of_prop31 (hd : 2 ≤ d) {C : ℝ} {K : ℕ}
    (hCK : ∀ (n : ℕ) (M s : ℝ), 0 < s → 1 ≤ M → s < M / 2 →
      ∃ (h : ℕ) (B : ℝ), (h : ℝ) ≤ C * (1 + Real.log ((n + 2) * M / s)) ^ K ∧ 0 < B ∧
        Real.log B ≤ C * (1 + Real.log ((n + 2) * M / s)) ^ K ∧
        ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
          Fintype.card V = n →
          ∀ (P : PortNumbering G d) (st : HState V d), PortInj P → P.Good st →
            (∃ u, P.nbr st.x st.inc = some u) →
          ∀ (t : ℕ) (f : (Fin d → ℂ) → ℂ) (g : (Fin d → ℝ) → ℝ), DifferentiableOn ℂ f (U0 d) →
            (∀ z ∈ U0 d, ‖f z‖ ≤ M) → (∀ y ∈ realBox d, f (ofRealVec y) = (g y : ℂ)) →
            ∃ α : Pat V d t → ℝ, OrderLE h α ∧ l1 α ≤ M * B ∧
              l2 (Hist.mu P st t) (fun w => linCyl P st α w - g (childAngles P st t w)) ≤ s)
    (P : PortNumbering G d) (s : HState V d) (hinj : PortInj P) (hs : P.Good s)
    (hpred : ∃ u, P.nbr s.x s.inc = some u)
    {m h l : ℕ} {τ b₀ A : ℝ} (hτ : 0 < τ) (hτ1 : τ ≤ 1 / 2) (hb0 : 0 ≤ b₀) (hb2 : b₀ ≤ 2)
    (hA : 0 ≤ A)
    (hF : RefOK C K (Fintype.card V) 12 τ h τ)
    (hU : RefOK C K (Fintype.card V) (MuC d) (τ / (1 + A)) l τ) :
    ∃ (α : (t : ℕ) → Pat V d t → ℝ) (c0 : (t : ℕ) → AuxCoef V d t),
      ∀ t, RefAt P s m h l τ b₀ A t (α t) (α (t + 1)) (c0 t) := by
  classical
  set n := Fintype.card V
  -- references of `F`
  obtain ⟨h1, B1, hh1, hB10, hB1, hall1⟩ := hCK n 12 τ hτ (by norm_num) (by linarith)
  have hFα : ∀ t, ∃ α : Pat V d t → ℝ, OrderLE h α ∧ l1 α ≤ 2 ^ h * τ ∧
      l2 (Hist.mu P s t) (fun w => linCyl P s α w - Hist.Y P s t w) ≤ τ := by
    intro t
    obtain ⟨α, hαo, hαl, hαe⟩ := hall1 V G rfl P s hinj hs hpred t (angFc (lamC d))
      (angF (lamC d)) (differentiableOn_angFc_U0 hd) (fun z hz => norm_angFc_U0_le hd hz)
      (fun y _ => angFc_ofRealVec y)
    refine ⟨α, fun c hc => hαo c (lt_of_le_of_lt ?_ hc), hαl.trans (hF.coef_le (by norm_num) hτ
      hB10 hB1), le_trans (le_of_eq (l2_congr fun w hw => ?_)) hαe⟩
    · exact_mod_cast hh1.trans hF.1
    · have hlive : (P.runF s t w).isSome := by
        by_contra hc
        exact hw ((Hist.mu_eq_zero_iff P s (by omega)).mpr (by simpa using hc))
      rw [Hist.Y_eq_angF P s hd hs hlive]
      rfl
  choose α hα using hFα
  -- auxiliary references
  have hMu := two_le_MuC d
  have hs2 : τ / (1 + A) < MuC d / 2 := by
    have : τ / (1 + A) ≤ τ := div_le_self hτ.le (by linarith)
    linarith
  obtain ⟨h2, B2, hh2, hB20, hB2, hall2⟩ := hCK n (MuC d) (τ / (1 + A))
    (div_pos hτ (by linarith)) (by linarith) hs2
  have hUγ : ∀ (t : ℕ) (i : Fin (d + 1)) (j : ℕ), ∃ γ : Pat V d t → ℝ, OrderLE l γ ∧
      l1 γ ≤ 2 ^ l * τ ∧
      l2 (Hist.mu P s t) (fun w => linCyl P s γ w
        - uT m b₀ (childAngles P s t w) i (min j (2 * m + 1))) ≤ τ / (1 + A) := by
    intro t i j
    obtain ⟨γ, hγo, hγl, hγe⟩ := hall2 V G rfl P s hinj hs hpred t
      (fun z => uC m b₀ z i (min j (2 * m + 1))) (fun y => uT m b₀ y i (min j (2 * m + 1)))
      (differentiableOn_uC hd m b₀ i _)
      (fun z hz => norm_uC_le hd hb0 hb2 m hz i (min_le_right _ _))
      (fun y _ => uC_ofReal m b₀ y i _)
    refine ⟨γ, fun c hc => hγo c (lt_of_le_of_lt ?_ hc),
      hγl.trans (hU.coef_le (by linarith) hτ hB20 hB2), hγe⟩
    exact_mod_cast hh2.trans hU.1
  choose γ hγ using hUγ
  refine ⟨α, fun t i j => if IsBlock (2 * m + 1) i j then γ t i j else 0, fun t => ?_⟩
  have hJ0 : 0 < 2 * m + 1 := by omega
  refine ⟨(hα t).1, (hα t).2.1, (hα t).2.2, (hα (t + 1)).1, (hα (t + 1)).2.1, (hα (t + 1)).2.2,
    fun i j => ?_, fun i j hb => ?_, fun i j hj => ?_⟩
  · by_cases hb : IsBlock (2 * m + 1) i j
    · simp only [hb, if_true]; exact (hγ t i j).1
    · simp only [hb, if_false]; exact fun _ _ => rfl
  · simp only [hb, if_true]; exact (hγ t i j).2.1
  · have hτA : 0 ≤ τ / (1 + A) := div_nonneg hτ.le (by linarith)
    by_cases hb : IsBlock (2 * m + 1) i j
    · have hmin : min j (2 * m + 1) = j := min_eq_left hj
      refine le_trans (le_of_eq (l2_congr fun w _ => ?_)) (hγ t i j).2.2
      rw [hmin]
      unfold auxErr Ut auxU
      by_cases hj0 : j = 0
      · have hi : (i : ℕ) ≠ 0 := hb.2 hj0
        subst hj0
        simp [hi, hb]
      · have hjJ : j ≠ 2 * m + 1 := (ne_of_lt hb.1)
        simp [hj0, hjJ, hb]
    · -- outside the blocks the auxiliary error vanishes
      have hzero : auxErr P s (2 * m + 1) m b₀
          (fun i j => if IsBlock (2 * m + 1) i j then γ t i j else 0) i j = fun _ => 0 := by
        funext w
        unfold auxErr Ut auxU
        have hcase : (j = 0 ∧ (i : ℕ) = 0) ∨ j = 2 * m + 1 := by
          unfold IsBlock at hb
          push Not at hb
          by_cases hjJ : j < 2 * m + 1
          · exact Or.inl (hb hjJ)
          · exact Or.inr (by omega)
        rcases hcase with ⟨rfl, hi⟩ | rfl
        · simp [hi, uT_zero, bT]
        · simp [uT_top, topT]
      rw [hzero, l2_zero]
      exact hτA

end CriticalCounting.Walks.HardCore
