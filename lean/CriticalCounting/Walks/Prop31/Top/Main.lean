import CriticalCounting.Walks.Prop31.Top.Assemble

/-!
# Walks/Prop31/Top/Main: Proposition 3.1 from the one-scale tail bound

Paper: *Critical Ising and hard-core counting by compressing walks* (December 2026), §4,
paragraphs before "One scale" (`paper/critical-counting-walks.tex`, l. 357, 377–379):

> Throughout the proof let `L = ⌈C_Δ + log((n+2)/s)⌉`, with the constant sufficiently large.
> Write `P` for a positive polynomial bound in `L` …
> Hence it suffices to bound by `e^{−5L}` the squared mass with more than `P` active intervals at
> any one scale. The intersection then loses at most `O(L)e^{−5L}` in squared norm and keeps
> `O(LP)` positions. Tabulating each projection on these positions and summing over at most
> `(2n+4)^{O(1+LP)}` possible active sets gives the coefficient bound.

## Main results

* `prop31At_of_scaleTail (hd : 2 ≤ d) (hU : box ⊆ U) : ScaleTail d U → Prop31At d U`.
* `prop31_of_scaleTail (hd : 2 ≤ d) : (∀ U open ⊇ box, ScaleTail d U) → Prop31 d`.

## Constants

Given `C, K` from `ScaleTail`, put `C₁ = max C 1`, `Λ = 1 + log((n+2)/s)`, `L = ⌈C₁ Λ⌉`,
`Pa = ⌊C L^K⌋`, `h = 2 + ⌈log₂ n⌉ · Pa` and `B = ((d+2)(n+2))^{5h}`.  Then
`h, log B ≤ C' Λ^{K+2}` with `C' = 5 (log(d+2) + 1)(2 + (1 + 1/log 2) C₁ (C₁+1)^K)`.  For `t ≥ n`
there is no live history and `α = 0` works; for `t < n`, `approx_instance` gives order
`≤ 2 + ⌈log₂ t⌉ Pa ≤ h`, coefficient sum `≤ B` and squared error `≤ ⌈log₂ t⌉ e^{−5L} ≤ s²`.

## Deviations

* The neighbourhood `U` must contain the box `[0, A₀]^d` (as in `Prop31`) so that the readout is
  bounded by one; `d ≥ 2` (as everywhere in the hard-core part).
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace CriticalCounting.Walks.Prop31.Top

open Finset CriticalCounting CriticalCounting.Walks.HardCore

/-- `⌈log₂ n⌉ ≤ (1 + 1/log 2) (1 + log(n+2))`. -/
lemma nsc_le_log (n : ℕ) {Λ : ℝ} (hΛ : 1 + Real.log ((n : ℝ) + 2) ≤ Λ) :
    (nsc n : ℝ) ≤ (1 + (Real.log 2)⁻¹) * Λ := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogn0 : 0 ≤ Real.log ((n : ℝ) + 2) :=
    Real.log_nonneg (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
  have hΛ1 : 1 ≤ Λ := by linarith
  have hinv : 0 < (Real.log 2)⁻¹ := inv_pos.2 hlog2
  rcases Nat.lt_or_ge n 2 with hn | hn
  · have : nsc n = 0 := Nat.clog_of_right_le_one (by omega) 2
    rw [this, Nat.cast_zero]
    positivity
  · set k := nsc n with hk
    have hk1 : 1 ≤ k := Nat.clog_pos (by norm_num) (by omega)
    have hpow : 2 ^ (k - 1) < n := by
      have := Nat.pow_pred_clog_lt_self (b := 2) (by norm_num) (x := n) (by omega)
      rwa [Nat.pred_eq_sub_one] at this
    have hkR : (2 : ℝ) ^ (k - 1) < (n : ℝ) + 2 := by
      have : (2 : ℝ) ^ (k - 1) < n := by exact_mod_cast hpow
      linarith
    have hl := Real.log_lt_log (by positivity) hkR
    rw [Real.log_pow, Nat.cast_sub hk1, Nat.cast_one] at hl
    have h1 : (k : ℝ) - 1 < Real.log ((n : ℝ) + 2) / Real.log 2 := by
      rw [lt_div_iff₀ hlog2]; linarith
    have h2 : Real.log ((n : ℝ) + 2) / Real.log 2 ≤ (Real.log 2)⁻¹ * Λ := by
      rw [div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_left (by linarith) hinv.le
    nlinarith

/-- **Proposition 3.1 for one neighbourhood, from the one-scale tail bound.** -/
theorem prop31At_of_scaleTail {d : ℕ} (hd : 2 ≤ d) {U : Set (Fin d → ℂ)}
    (hU : ∀ y ∈ realBox d, ofRealVec y ∈ U) (h : ScaleTail d U) : Prop31At d U := by
  obtain ⟨C, K, hCK⟩ := h
  set C₁ := max C 1 with hC₁
  have hC₁1 : 1 ≤ C₁ := le_max_right _ _
  have hCC₁ : C ≤ C₁ := le_max_left _ _
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set c₂ : ℝ := 1 + (Real.log 2)⁻¹ with hc₂
  have hc₂0 : 0 ≤ c₂ := by positivity
  set A₁ : ℝ := 2 + c₂ * (C₁ * (C₁ + 1) ^ K) with hA₁
  have hA₁0 : 0 ≤ A₁ := by positivity
  have hlogd : 0 ≤ Real.log ((d : ℝ) + 2) :=
    Real.log_nonneg (by linarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)])
  set Cf : ℝ := 5 * (Real.log ((d : ℝ) + 2) + 1) * A₁ with hCf
  refine ⟨Cf, K + 2, ?_⟩
  intro n s hs hs2
  set Λ := 1 + Real.log ((n + 2) / s) with hΛ
  have hn2 : (0 : ℝ) < n + 2 := by positivity
  have hlogn0 : 0 ≤ Real.log ((n : ℝ) + 2) := Real.log_nonneg (by linarith)
  have hlogn : Real.log ((n : ℝ) + 2) ≤ Real.log ((n + 2) / s) :=
    Real.log_le_log hn2 (le_div_self hn2.le hs (by linarith))
  have hΛ1 : 1 ≤ Λ := by linarith
  have hΛ0 : 0 ≤ Λ := by linarith
  set L : ℕ := ⌈C₁ * Λ⌉₊ with hL
  have hL1 : C₁ * Λ ≤ L := Nat.le_ceil _
  have hL2 : (L : ℝ) ≤ (C₁ + 1) * Λ := by
    have := Nat.ceil_lt_add_one (show 0 ≤ C₁ * Λ by positivity)
    nlinarith
  set Pa : ℕ := ⌊C * (L : ℝ) ^ K⌋₊ with hPa
  have hPa1 : (Pa : ℝ) ≤ C₁ * (C₁ + 1) ^ K * Λ ^ K := by
    have hLK : (L : ℝ) ^ K ≤ ((C₁ + 1) * Λ) ^ K := pow_le_pow_left₀ (by positivity) hL2 K
    have h1 : (Pa : ℝ) ≤ C₁ * (L : ℝ) ^ K := by
      rcases le_or_gt 0 (C * (L : ℝ) ^ K) with h0 | h0
      · exact (Nat.floor_le h0).trans
          (mul_le_mul_of_nonneg_right hCC₁ (by positivity))
      · rw [hPa, Nat.floor_of_nonpos h0.le, Nat.cast_zero]; positivity
    calc (Pa : ℝ) ≤ C₁ * (L : ℝ) ^ K := h1
      _ ≤ C₁ * ((C₁ + 1) * Λ) ^ K := mul_le_mul_of_nonneg_left hLK (by positivity)
      _ = C₁ * (C₁ + 1) ^ K * Λ ^ K := by rw [mul_pow]; ring
  set Kn := nsc n with hKn
  have hKn1 : (Kn : ℝ) ≤ c₂ * Λ := nsc_le_log n (by linarith)
  set hh := 2 + Kn * Pa with hhh
  have hhR : (hh : ℝ) ≤ A₁ * Λ ^ (K + 1) := by
    have hΛK : 1 ≤ Λ ^ (K + 1) := one_le_pow₀ hΛ1
    have hprod : (Kn : ℝ) * Pa ≤ c₂ * (C₁ * (C₁ + 1) ^ K) * Λ ^ (K + 1) := by
      calc (Kn : ℝ) * Pa ≤ (c₂ * Λ) * (C₁ * (C₁ + 1) ^ K * Λ ^ K) :=
            mul_le_mul hKn1 hPa1 (by positivity) (by positivity)
        _ = c₂ * (C₁ * (C₁ + 1) ^ K) * Λ ^ (K + 1) := by rw [pow_succ]; ring
    rw [hhh]
    push_cast
    rw [hA₁]
    nlinarith
  set X : ℝ := ((d : ℝ) + 2) * (n + 2) with hX
  have hX2 : 2 ≤ X := by
    rw [hX]; nlinarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d), (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hX1 : 1 ≤ X := by linarith
  have hΛK2 : Λ ^ (K + 1) ≤ Λ ^ (K + 2) := pow_le_pow_right₀ hΛ1 (by omega)
  refine ⟨hh, X ^ (5 * hh), ?_, by positivity, ?_, ?_⟩
  · -- the order bound
    calc (hh : ℝ) ≤ A₁ * Λ ^ (K + 1) := hhR
      _ ≤ A₁ * Λ ^ (K + 2) := mul_le_mul_of_nonneg_left hΛK2 hA₁0
      _ ≤ Cf * Λ ^ (K + 2) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          rw [hCf]; nlinarith
  · -- the coefficient bound
    rw [Real.log_pow, hX, Real.log_mul (by positivity) hn2.ne']
    have hlX : Real.log ((d : ℝ) + 2) + Real.log ((n : ℝ) + 2) ≤
        (Real.log ((d : ℝ) + 2) + 1) * Λ := by nlinarith
    calc ((5 * hh : ℕ) : ℝ) * (Real.log ((d : ℝ) + 2) + Real.log ((n : ℝ) + 2))
        ≤ (5 * (A₁ * Λ ^ (K + 1))) * ((Real.log ((d : ℝ) + 2) + 1) * Λ) := by
          push_cast
          apply mul_le_mul (by linarith) hlX (by positivity) (by positivity)
      _ = Cf * Λ ^ (K + 2) := by rw [hCf, pow_succ Λ (K + 1)]; ring
  · -- every instance
    intro V _ _ G _ hcard P st hP hgood hpred t f hf hf1
    by_cases htn : n ≤ t
    · -- no live history at depth `t ≥ n`
      refine ⟨0, fun _ _ => rfl, by simp; positivity, ?_⟩
      have hmu : ∀ w, Hist.mu P st t w = 0 := Hist.mu_eq_zero_of_card_le P st hgood
        (le_trans (card_le_univ st.S) (hcard ▸ htn))
      unfold l2
      simp only [hmu, zero_mul, sum_const_zero, Real.sqrt_zero]
      exact hs.le
    push Not at htn
    have hLb : C * (1 + Real.log (Fintype.card V + 2)) ≤ L := by
      rw [hcard]
      calc C * (1 + Real.log ((n : ℝ) + 2)) ≤ C₁ * (1 + Real.log ((n : ℝ) + 2)) :=
            mul_le_mul_of_nonneg_right hCC₁ (by linarith)
        _ ≤ C₁ * Λ := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
        _ ≤ L := hL1
    have htail := hCK V G P st hP hgood hpred t f hf hf1 L hLb
    obtain ⟨α, hord, hcoef, herr⟩ := approx_instance P st hd hP hgood hU hf1 t Pa htail
    have hnsc : nsc t ≤ Kn := Nat.clog_mono_right 2 htn.le
    have hnsct : nsc t ≤ t := nsc_le t
    refine ⟨α, ?_, ?_, ?_⟩
    · intro c hc
      apply hord
      have : nsc t * Pa ≤ Kn * Pa := Nat.mul_le_mul_right _ hnsc
      omega
    · refine hcoef.trans ?_
      rw [hcard]
      have he1 : nsc t * Pa ≤ hh := by
        have : nsc t * Pa ≤ Kn * Pa := Nat.mul_le_mul_right _ hnsc
        omega
      have he2 : 2 + nsc t * Pa ≤ hh := by
        have : nsc t * Pa ≤ Kn * Pa := Nat.mul_le_mul_right _ hnsc
        omega
      have hnR : (t : ℝ) + 1 ≤ n := by exact_mod_cast htn
      have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
      have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      have ht0 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
      have hXn : (n : ℝ) + 2 ≤ X := by
        rw [hX]
        calc (n : ℝ) + 2 = 1 * (n + 2) := (one_mul _).symm
          _ ≤ ((d : ℝ) + 2) * (n + 2) := mul_le_mul_of_nonneg_right (by linarith) hn2.le
      have hX2n : ((n : ℝ) + 2) ^ 2 ≤ X ^ 2 := pow_le_pow_left₀ hn2.le hXn 2
      have hivs : (#(ivs t) : ℝ) + 1 ≤ X ^ 2 := by
        have h1 : #(ivs t) ≤ t * t := (card_ivs_le t).trans (Nat.mul_le_mul_right _ hnsct)
        have h2 : (#(ivs t) : ℝ) ≤ (t : ℝ) * t := by exact_mod_cast h1
        have h3 : (t : ℝ) * t ≤ (n : ℝ) * n := mul_le_mul (by linarith) (by linarith) ht0 hn0
        have h4 : (n : ℝ) * n + 1 ≤ ((n : ℝ) + 2) ^ 2 := by
          have : ((n : ℝ) + 2) ^ 2 = n * n + 4 * n + 4 := by ring
          linarith
        linarith
      have hpat : (1 + (t + 1) * (n * (d + 1)) : ℝ) ≤ X ^ 2 := by
        have h1 : (t + 1 : ℝ) * (n * (d + 1)) ≤ n * (n * (d + 1)) :=
          mul_le_mul_of_nonneg_right hnR (by positivity)
        have h2 : X ^ 2 = ((d : ℝ) + 2) ^ 2 * ((n : ℝ) + 2) ^ 2 := by rw [hX, mul_pow]
        have h3 : ((d : ℝ) + 1) * ((n : ℝ) + 2) ^ 2 ≤ ((d : ℝ) + 2) ^ 2 * ((n : ℝ) + 2) ^ 2 :=
          mul_le_mul_of_nonneg_right (by
            have : ((d : ℝ) + 2) ^ 2 = d * d + 4 * d + 4 := by ring
            nlinarith only [this, hd0]) (by positivity)
        have h4 : 1 + (n : ℝ) * (n * (d + 1)) ≤ ((d : ℝ) + 1) * ((n : ℝ) + 2) ^ 2 := by
          have : (n : ℝ) * (n * (d + 1)) = ((d : ℝ) + 1) * (n * n) := by ring
          rw [this]
          have h5 : (n : ℝ) * n + 1 ≤ ((n : ℝ) + 2) ^ 2 := by
            have : ((n : ℝ) + 2) ^ 2 = n * n + 4 * n + 4 := by ring
            linarith
          have h6 : ((d : ℝ) + 1) * ((n : ℝ) * n + 1) ≤ ((d : ℝ) + 1) * ((n : ℝ) + 2) ^ 2 :=
            mul_le_mul_of_nonneg_left h5 (by positivity)
          have h7 : ((d : ℝ) + 1) * ((n : ℝ) * n + 1) = ((d : ℝ) + 1) * (n * n) + (d + 1) := by
            ring
          linarith
        linarith
      have hb1 : (1 : ℝ) ≤ (#(ivs t) : ℝ) + 1 := by linarith [(Nat.cast_nonneg _ : (0 : ℝ) ≤ #(ivs t))]
      have hb2 : (1 : ℝ) ≤ (1 + (t + 1) * (n * (d + 1)) : ℝ) := by
        have : (0 : ℝ) ≤ (t + 1) * (n * (d + 1)) := by positivity
        linarith
      calc ((#(ivs t) : ℝ) + 1) ^ (nsc t * Pa) * (1 + (t + 1) * (n * (d + 1)) : ℝ) ^
            (2 + nsc t * Pa) * 2 ^ (nsc t * Pa)
          ≤ (X ^ 2) ^ hh * (X ^ 2) ^ hh * X ^ hh := by
            apply mul_le_mul (mul_le_mul _ _ (by positivity) (by positivity)) _
              (by positivity) (by positivity)
            · exact (pow_le_pow_right₀ hb1 he1).trans (pow_le_pow_left₀ (by positivity) hivs _)
            · exact (pow_le_pow_right₀ hb2 he2).trans (pow_le_pow_left₀ (by positivity) hpat _)
            · exact (pow_le_pow_right₀ (by norm_num) he1).trans
                (pow_le_pow_left₀ (by norm_num) hX2 _)
        _ = X ^ (5 * hh) := by rw [← pow_mul, ← pow_add, ← pow_add]; ring_nf
    · -- the error
      have hΛL : Real.log ((n + 2) / s) ≤ L := by
        have : Λ ≤ C₁ * Λ := le_mul_of_one_le_left hΛ0 hC₁1
        linarith
      have hexp : Real.exp (-(5 * (L : ℝ))) ≤ s ^ 2 / (n + 2) :=
        exp_neg_five_le hs (by linarith) hΛL
      have hnscR : (nsc t : ℝ) ≤ n + 2 := by
        have : nsc t ≤ n + 2 := by omega
        exact_mod_cast this
      have herr2 : l2 (Hist.mu P st t)
          (fun w => ‖linCylC P st α w - f (ofRealVec (childAngles P st t w))‖) ^ 2 ≤ s ^ 2 := by
        calc _ ≤ nsc t * Real.exp (-(5 * (L : ℝ))) := herr
          _ ≤ (n + 2) * (s ^ 2 / (n + 2)) :=
            mul_le_mul hnscR hexp (Real.exp_pos _).le hn2.le
          _ = s ^ 2 := by field_simp
      have h0 := l2_nonneg (Hist.mu P st t)
        (fun w => ‖linCylC P st α w - f (ofRealVec (childAngles P st t w))‖)
      have := Real.sqrt_le_sqrt herr2
      rwa [Real.sqrt_sq h0, Real.sqrt_sq hs.le] at this

/-- **Proposition 3.1 from the one-scale tail bound.** -/
theorem prop31_of_scaleTail {d : ℕ} (hd : 2 ≤ d)
    (h : ∀ U : Set (Fin d → ℂ), IsOpen U → (∀ y ∈ realBox d, ofRealVec y ∈ U) → ScaleTail d U) :
    Prop31 d := fun U hUo hU => prop31At_of_scaleTail hd hU (h U hUo hU)

end CriticalCounting.Walks.Prop31.Top
