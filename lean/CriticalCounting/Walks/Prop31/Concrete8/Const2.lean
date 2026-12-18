import CriticalCounting.Walks.Prop31.Concrete8.Const

/-!
# Concrete8/Const2: the smallness parameters of Lemma 8.1 as functions of `L` (part 2)

Lane L15. Blueprint B3 **S8.27** (choice of constants, see `Const.lean`):

> (3) `a` inverse polynomial so that the `a`-parts of `γ²_{(2)}` and `γ_in` are below threshold.
> (4) `ε₀ := a min(1/4, (4C_E)^{-1/(2θ)})` … (5) `β₈, α₈`: inverse polynomials making
> `γ_ch, γ_{(1)}, γ_{(2)}, γ_in` below their thresholds.

## Statements
* `beta_facts`, `cw_bound`, `sm2_bound`, `γ2c_bound`, `cut_bound`: the individual conditions.
* `small81_main`: all conditions of `Small81` (the smallness hypotheses of L8's `lemma81_simC`, as
  used by `sharing_C`/`lemma81_concrete`) for `γ = gC β`, `γ₁ = g1C β`, `γ₂ = κ₂ L^{-4}`,
  `σ₁ = 1/2 − 2/(L²+8)`, `a = κ_a L^{-8}`, `ε₀ = Θ₀ a`, `δ = e^{-L²}`, `ε_w = (n+1)e^{-L⁴}`, under
  `β ≤ L^{-5}`, `γ_J ≤ β`, `n + 2 ≤ e^L` and eleven explicit lower bounds on `L` (fixed constants).

The polynomial bound on L8's `P₈` and the final existence statement are in `Const3.lean`.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset Real

namespace CriticalCounting.Walks.Prop31.Concrete8

open CriticalCounting Sec8 Transport

variable {d : ℕ}

/-- Consequences of `0 < β ≤ L^{-5}`, `L ≥ 1`. -/
lemma beta_facts {L β : ℝ} (hL1 : 1 ≤ L) (hβ : 0 < β) (hβL5 : β ≤ (L ^ 5)⁻¹) :
    β * L ≤ 1 / L ∧ β * L ≤ 1 ∧ β ≤ 1 / L ∧ β ≤ 1 ∧ β ^ 2 ≤ 1 / L ^ 10 := by
  have hL0 : 0 < L := by linarith
  have hL25 : L ^ 2 ≤ L ^ 5 := pow_le_pow_right₀ hL1 (by norm_num)
  have hβ2 : β ≤ (L ^ 2)⁻¹ := hβL5.trans (inv_anti₀ (by positivity) hL25)
  have hβL : β * L ≤ 1 / L := by
    calc β * L ≤ (L ^ 2)⁻¹ * L := mul_le_mul_of_nonneg_right hβ2 hL0.le
      _ = 1 / L := by field_simp
  have hinvL : 1 / L ≤ 1 := by rw [div_le_one hL0]; exact hL1
  have hβ1L : β ≤ 1 / L := by
    have : β ≤ β * L := le_mul_of_one_le_right hβ.le hL1
    linarith
  refine ⟨hβL, hβL.trans hinvL, hβ1L, hβ1L.trans hinvL, ?_⟩
  have := pow_le_pow_left₀ hβ.le hβL5 2
  rw [inv_pow, ← pow_mul] at this
  simpa [one_div] using this

lemma le_pow_self {L : ℝ} (hL1 : 1 ≤ L) {k : ℕ} (hk : 1 ≤ k) : L ≤ L ^ k := by
  calc L = L ^ 1 := (pow_one L).symm
    _ ≤ L ^ k := pow_le_pow_right₀ hL1 hk

/-- The offset condition `C_w(2√(d(a+ε_w)), β) ≤ γ₂`. -/
lemma cw_bound (hd : 2 ≤ d) {L β εw : ℝ} (hL1 : 1 ≤ L) (hβ0 : 0 ≤ β) (hβL5 : β ≤ (L ^ 5)⁻¹)
    (hT7 : 2 * A2C d / κ2C d hd ≤ L) (hεw0 : 0 ≤ εw) (hεwa : εw ≤ aC d hd L) :
    CwOff d (rB d) (MB d) (2 * √(d * (aC d hd L + εw))) β ≤ γ2C d hd L := by
  have hL0 : 0 < L := by linarith
  have hd0 := d_pos' hd
  have hA1 := A1C_nonneg hd
  have hA2 := A2C_nonneg hd
  have hk2 := κ2C_pos hd
  have hκa := κaC_pos hd
  have hL4 : 0 < L ^ 4 := by positivity
  have ha : 0 < aC d hd L := by unfold aC; positivity
  have hη0 : 0 ≤ 2 * √(d * (aC d hd L + εw)) := by positivity
  refine (cwOff_le (rB d) (MB d) hη0 hβ0).trans ?_
  have hsq : √(d * (aC d hd L + εw)) ≤ √(2 * d * κaC d hd) / L ^ 4 := by
    have hx : d * (aC d hd L + εw) ≤ (√(2 * d * κaC d hd) / L ^ 4) ^ 2 := by
      rw [div_pow, Real.sq_sqrt (by positivity)]
      have : d * (aC d hd L + εw) ≤ d * (2 * aC d hd L) :=
        mul_le_mul_of_nonneg_left (by linarith) hd0.le
      refine this.trans (le_of_eq ?_)
      unfold aC; field_simp
    calc √(d * (aC d hd L + εw)) ≤ √((√(2 * d * κaC d hd) / L ^ 4) ^ 2) := Real.sqrt_le_sqrt hx
      _ = √(2 * d * κaC d hd) / L ^ 4 := Real.sqrt_sq (by positivity)
  have h1 : A1C d * (2 * √(d * (aC d hd L + εw))) ≤ (κ2C d hd / 2) / L ^ 4 := by
    calc A1C d * (2 * √(d * (aC d hd L + εw)))
        ≤ A1C d * (2 * (√(2 * d * κaC d hd) / L ^ 4)) := by gcongr
      _ = (2 * A1C d * √(2 * d * κaC d hd)) / L ^ 4 := by ring
      _ ≤ (κ2C d hd / 2) / L ^ 4 := div_le_div_of_nonneg_right (cw_const hd) hL4.le
  have h2 : A2C d * β ≤ (κ2C d hd / 2) / L ^ 4 := by
    rw [div_le_iff₀ hk2] at hT7
    have e : A2C d * (L ^ 5)⁻¹ = (A2C d / L) / L ^ 4 := by field_simp
    calc A2C d * β ≤ A2C d * (L ^ 5)⁻¹ := mul_le_mul_of_nonneg_left hβL5 hA2
      _ = (A2C d / L) / L ^ 4 := e
      _ ≤ (κ2C d hd / 2) / L ^ 4 := by
          refine div_le_div_of_nonneg_right ?_ hL4.le
          rw [div_le_iff₀ hL0]; linarith
  have e2 : γ2C d hd L = (κ2C d hd / 2) / L ^ 4 + (κ2C d hd / 2) / L ^ 4 := by
    unfold γ2C; ring
  rw [e2]
  exact add_le_add h1 h2

/-- The Lemma 7.1 smallness of the second-factor rows. -/
lemma sm2_bound (hd : 2 ≤ d) {L : ℝ} (hL1 : 1 ≤ L) {n : ℕ} (hn : (n : ℝ) + 2 ≤ exp L) :
    T71Small n (max (C2S d) (Holo.CSec d hd)) (c2S d (σ1C L)) (γ2C d hd L) := by
  have hC := one_le_C2x hd
  unfold C2x at hC
  refine t71_of hL1 hn (by linarith) ?_
  have hL0 : 0 < L := by linarith
  have hc := c2S_ge hd hL1
  have hm := m0C_pos hd
  have hk := k2_small hd
  unfold C2x at hk
  calc 16 * L ^ 2 * γ2C d hd L ^ 2 * (3 * 10 ^ 7 * max (C2S d) (Holo.CSec d hd) ^ 7)
      = (48 * 10 ^ 7 * max (C2S d) (Holo.CSec d hd) ^ 7 * κ2C d hd ^ 2) / L ^ 6 := by
        unfold γ2C; field_simp; ring
    _ ≤ (m0C d ^ 3 / 729) / L ^ 6 := div_le_div_of_nonneg_right hk (by positivity)
    _ = (m0C d / (9 * L ^ 2)) ^ 3 := by field_simp; ring
    _ ≤ c2S d (σ1C L) ^ 3 := pow_le_pow_left₀ (by positivity) hc 3

/-- The second-factor (eq:car) constant condition `γ2c`. -/
lemma γ2c_bound (hd : 2 ≤ d) {L β γJ εw : ℝ} (hL1 : 1 ≤ L) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (hβ10 : β ^ 2 ≤ 1 / L ^ 10) (hγJ0 : 0 ≤ γJ) (hγJ : γJ ≤ β)
    (hT8 : 4 * (3 * d + 1) * (2 + 4 * (d : ℝ) ^ 2) / κ2C d hd ^ 2 ≤ L)
    (hεw0 : 0 ≤ εw) (hεwa : εw ≤ aC d hd L) :
    2 * (3 * (d : ℝ) + 1) * (2 * γJ ^ 2 + 4 * (d : ℝ) ^ 2 * β ^ 2 +
      CWin d (rB d) (MB d) (Holo.Cch d hd) β * (2 * (aC d hd L + εw)) *
        (1 + aC d hd L / (aC d hd L - ε0C d hd L))) ≤ γ2C d hd L ^ 2 := by
  have hL0 : 0 < L := by linarith
  have hd0 := d_pos' hd
  have hW := W0C_nonneg hd
  have hk2 := κ2C_pos hd
  have hκa := κaC_pos hd
  have hθ4 := θ0C_le hd
  have ha : 0 < aC d hd L := by unfold aC; positivity
  have hcw := cwin_le hd (rB d) (MB d) (Holo.Cch d hd) hβ0 hβ1
  have hε0 : ε0C d hd L = aC d hd L * θ0C d hd := rfl
  have hsub : 0 < aC d hd L - aC d hd L * θ0C d hd := by
    rw [show aC d hd L - aC d hd L * θ0C d hd = aC d hd L * (1 - θ0C d hd) by ring]
    exact mul_pos ha (by linarith)
  have hfrac : 1 + aC d hd L / (aC d hd L - ε0C d hd L) ≤ 3 := by
    rw [hε0]
    have : aC d hd L / (aC d hd L - aC d hd L * θ0C d hd) ≤ 2 := by
      rw [div_le_iff₀ hsub]
      have := mul_le_mul_of_nonneg_left hθ4 ha.le
      linarith
    linarith
  have hfrac0 : 0 ≤ 1 + aC d hd L / (aC d hd L - ε0C d hd L) := by
    rw [hε0]
    have := div_nonneg ha.le hsub.le
    linarith
  have hc0 := CWin_nonneg hd (rB d) (MB d) (Holo.Cch d hd) β
  have h2 : 2 * (aC d hd L + εw) ≤ 4 * aC d hd L := by linarith
  have hwin : CWin d (rB d) (MB d) (Holo.Cch d hd) β * (2 * (aC d hd L + εw)) *
      (1 + aC d hd L / (aC d hd L - ε0C d hd L)) ≤ W0C d hd * (4 * aC d hd L) * 3 :=
    mul_le_mul (mul_le_mul hcw h2 (by positivity) hW) hfrac hfrac0 (by positivity)
  have hquad : 2 * γJ ^ 2 + 4 * (d : ℝ) ^ 2 * β ^ 2 ≤ (2 + 4 * (d : ℝ) ^ 2) * β ^ 2 := by
    have := pow_le_pow_left₀ hγJ0 hγJ 2
    have e : (2 + 4 * (d : ℝ) ^ 2) * β ^ 2 = 2 * β ^ 2 + 4 * (d : ℝ) ^ 2 * β ^ 2 := by ring
    rw [e]; linarith
  have hpartβ : 2 * (3 * (d : ℝ) + 1) * ((2 + 4 * (d : ℝ) ^ 2) * β ^ 2) ≤
      (κ2C d hd ^ 2 / 2) / L ^ 8 := by
    rw [div_le_iff₀ (by positivity)] at hT8
    have hL2 : L ≤ L ^ 2 := le_pow_self hL1 (by norm_num)
    have hstep : 2 * (3 * (d : ℝ) + 1) * ((2 + 4 * (d : ℝ) ^ 2) * β ^ 2) ≤
        2 * (3 * (d : ℝ) + 1) * ((2 + 4 * (d : ℝ) ^ 2) * (1 / L ^ 10)) := by gcongr
    have e : 2 * (3 * (d : ℝ) + 1) * ((2 + 4 * (d : ℝ) ^ 2) * (1 / L ^ 10)) =
        (2 * (3 * (d : ℝ) + 1) * (2 + 4 * (d : ℝ) ^ 2) / L ^ 2) / L ^ 8 := by
      field_simp
    rw [e] at hstep
    refine hstep.trans (div_le_div_of_nonneg_right ?_ (by positivity))
    rw [div_le_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_left hL2 (sq_nonneg (κ2C d hd))
    linarith
  have hparta : 2 * (3 * (d : ℝ) + 1) * (W0C d hd * (4 * aC d hd L) * 3) ≤
      (κ2C d hd ^ 2 / 2) / L ^ 8 := by
    have e : 2 * (3 * (d : ℝ) + 1) * (W0C d hd * (4 * aC d hd L) * 3) =
        (24 * (3 * d + 1) * W0C d hd * κaC d hd) / L ^ 8 := by
      unfold aC; field_simp; ring
    rw [e]
    exact div_le_div_of_nonneg_right (win_const hd) (by positivity)
  have e2 : γ2C d hd L ^ 2 = (κ2C d hd ^ 2 / 2) / L ^ 8 + (κ2C d hd ^ 2 / 2) / L ^ 8 := by
    unfold γ2C; field_simp; ring
  rw [e2]
  have h3d : 0 ≤ 2 * (3 * (d : ℝ) + 1) := by positivity
  have hsum := mul_le_mul_of_nonneg_left (add_le_add hquad hwin) h3d
  have e3 : 2 * (3 * (d : ℝ) + 1) * ((2 + 4 * (d : ℝ) ^ 2) * β ^ 2 +
      W0C d hd * (4 * aC d hd L) * 3) = 2 * (3 * (d : ℝ) + 1) * ((2 + 4 * (d : ℝ) ^ 2) * β ^ 2) +
      2 * (3 * (d : ℝ) + 1) * (W0C d hd * (4 * aC d hd L) * 3) := by ring
  rw [e3] at hsum
  linarith

/-- The cutoff condition `n · 2(2+2β)² C'_ch ε_w ≤ δ`. -/
lemma cut_bound (hd : 2 ≤ d) {L β : ℝ} (hL3 : 3 ≤ L) {n : ℕ} (hn : (n : ℝ) + 2 ≤ exp L)
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hT11 : 32 * CprCh d (Holo.Cch d hd) ≤ L) :
    (n : ℝ) * (2 * (2 + 2 * β) ^ 2 * CprCh d (Holo.Cch d hd) *
      (((n : ℝ) + 1) * exp (-(1 * L ^ 4)))) ≤ exp (-(L ^ 2)) := by
  have hCpr := CprCh_nonneg' hd
  have hnL : (n : ℝ) ≤ exp (2 * L ^ 2) := by
    have : L ≤ 2 * L ^ 2 := by nlinarith
    have := Real.exp_le_exp.mpr this
    linarith
  have h16 : (2 + 2 * β) ^ 2 ≤ 16 := by nlinarith
  have hcut := exp_cut_le (C := 32 * CprCh d (Holo.Cch d hd)) (by positivity) hL3 hT11 hn
  rw [one_mul]
  have hX : 0 ≤ ((n : ℝ) + 1) * exp (-(L ^ 4)) := by positivity
  calc (n : ℝ) * (2 * (2 + 2 * β) ^ 2 * CprCh d (Holo.Cch d hd) *
        (((n : ℝ) + 1) * exp (-(L ^ 4))))
      ≤ exp (2 * L ^ 2) * (2 * 16 * CprCh d (Holo.Cch d hd) *
        (((n : ℝ) + 1) * exp (-(L ^ 4)))) := by
        gcongr
    _ = 32 * CprCh d (Holo.Cch d hd) * exp (2 * L ^ 2) *
        (((n : ℝ) + 1) * exp (-(L ^ 4))) := by ring
    _ ≤ exp (-(L ^ 2)) := hcut

/-- **All smallness conditions of Lemma 8.1** for the explicit choices. -/
theorem small81_main (hd : 2 ≤ d) {L : ℝ} (hL3 : 3 ≤ L) {n : ℕ} (hn : (n : ℝ) + 2 ≤ exp L)
    {β γJ : ℝ} (hβ : 0 < β) (hβL5 : β ≤ (L ^ 5)⁻¹) (hγJ0 : 0 ≤ γJ) (hγJ : γJ ≤ β)
    (hT1 : 48 * 10 ^ 7 * gC d ^ 2 * CCx d hd ^ 7 / cCh d ^ 3 ≤ L)
    (hT2 : 4 * gC d / Holo.rCh d ≤ L)
    (hT3 : 48 * 10 ^ 7 * g1C d ^ 2 * C1x d hd ^ 7 / c1F d ^ 3 ≤ L)
    (hT4 : 4 * g1C d / Holo.rF d hd ≤ L)
    (hT5 : 8 / rB d ≤ L)
    (hT6 : 4 * κ2C d hd / Holo.rS2 d hd ≤ L)
    (hT7 : 2 * A2C d / κ2C d hd ≤ L)
    (hT8 : 4 * (3 * d + 1) * (2 + 4 * (d : ℝ) ^ 2) / κ2C d hd ^ 2 ≤ L)
    (hT9 : 120 / κaC d hd ≤ L)
    (hT10 : κaC d hd ≤ L)
    (hT11 : 32 * CprCh d (Holo.Cch d hd) ≤ L) :
    Small81 d hd n n β γJ (aC d hd L) (ε0C d hd L) (((n : ℝ) + 1) * exp (-(1 * L ^ 4)))
      (exp (-(L ^ 2))) (gC d * β) (g1C d * β) (γ2C d hd L) (σ1C L) := by
  have hL1 : 1 ≤ L := by linarith
  have hL0 : 0 < L := by linarith
  obtain ⟨hβL, hβL1, hβ1L, hβ1, hβ10⟩ := beta_facts hL1 hβ hβL5
  have hεw : ((n : ℝ) + 1) * exp (-(1 * L ^ 4)) ≤ exp (-(L ^ 2)) := by
    rw [one_mul]; exact epsw_le_delta (by linarith) hn
  have hκa := κaC_pos hd
  have ha : 0 < aC d hd L := by unfold aC; positivity
  have hδa : exp (-(L ^ 2)) ≤ aC d hd L := delta_le_a hκa hL1 hT9
  have hεw0 : 0 ≤ ((n : ℝ) + 1) * exp (-(1 * L ^ 4)) := by positivity
  have hεwa : ((n : ℝ) + 1) * exp (-(1 * L ^ 4)) ≤ aC d hd L := hεw.trans hδa
  have hθ := θ0C_pos hd
  have hθ4 := θ0C_le hd
  have hk2 := κ2C_pos hd
  have hle_rate : ∀ {g r : ℝ}, 0 ≤ g → 0 < r → 4 * g / r ≤ L → g * β ≤ r / 4 := by
    intro g r hg hr hT
    rw [div_le_iff₀ hr] at hT
    calc g * β ≤ g * (1 / L) := mul_le_mul_of_nonneg_left hβ1L hg
      _ ≤ r / 4 := by rw [mul_one_div, div_le_iff₀ hL0]; linarith
  have hCC : 0 ≤ CCx d hd := by have := one_le_CCx hd; linarith
  have hC1 : 0 ≤ C1x d hd := by have := one_le_C1x hd; linarith
  refine
    { β0 := hβ.le
      γJ0 := hγJ0
      γ0 := mul_nonneg (gC_nonneg hd) hβ.le
      γge := ?_
      γr := hle_rate (gC_nonneg hd) (Holo.rCh_pos d) hT2
      small := small_of hL1 hn (cCh_pos hd) hCC hβ.le hβL hβL1 hT1
      γ10 := mul_nonneg (g1C_nonneg hd) hβ.le
      γ1s := ?_
      γ1r := hle_rate (g1C_nonneg hd) (Holo.rF_pos hd) hT4
      sm1 := small_of hL1 hn (c1F_pos hd) hC1 hβ.le hβL hβL1 hT3
      Θ := ?_
      βr := ?_
      εw0 := hεw0
      ε00 := by unfold ε0C; positivity
      σ0 := σ1C_pos hL1
      σ1h := σ1C_lt L
      γ20 := by unfold γ2C; positivity
      γ2r := ?_
      Cw := cw_bound hd hL1 hβ.le hβL5 hT7 hεw0 hεwa
      sm2 := sm2_bound hd hL1 hn
      γ2c := γ2c_bound hd hL1 hβ.le hβ1 hβ10 hγJ0 hγJ hT8 hεw0 hεwa
      a0 := ha
      a1 := ?_
      εa := ?_
      δ0 := exp_pos _
      cut := cut_bound hd hL3 hn hβ.le hβ1 hT11 }
  · -- γge
    have hs : (√((d : ℝ) + 1)) ^ 2 = (d : ℝ) + 1 := Real.sq_sqrt (by positivity)
    have e : (gC d * β) ^ 2 = (2 * (2 * (d : ℝ) + 1)) ^ 2 * (((d : ℝ) + 1) * β ^ 2) := by
      unfold gC
      rw [mul_pow, mul_pow, hs]; ring
    rw [e]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    have := pow_le_pow_left₀ hγJ0 hγJ 2
    have e2 : ((d : ℝ) + 1) * β ^ 2 = d * β ^ 2 + β ^ 2 := by ring
    rw [e2]; linarith
  · -- γ1s
    have hs : (√(d : ℝ)) ^ 2 = (d : ℝ) := Real.sq_sqrt (by positivity)
    have e : (g1C d * β) ^ 2 = (2 * (d : ℝ)) ^ 2 * (d * β ^ 2) := by
      unfold g1C
      rw [mul_pow, mul_pow, hs]; ring
    rw [e]
  · -- Θ
    have e : ε0C d hd L / aC d hd L = θ0C d hd := by
      unfold ε0C; rw [mul_div_cancel_left₀ _ ha.ne']
    rw [e]; exact theta_cond hd
  · -- βr
    have hr := rB_pos d
    rw [div_le_iff₀ hr] at hT5
    calc β ≤ 1 / L := hβ1L
      _ ≤ rB d / 8 := by rw [div_le_div_iff₀ hL0 (by norm_num)]; linarith
  · -- γ2r
    have hr := Holo.rS2_pos hd
    rw [div_le_iff₀ hr] at hT6
    unfold γ2C
    calc κ2C d hd / L ^ 4 ≤ κ2C d hd / L :=
          div_le_div_of_nonneg_left hk2.le hL0 (le_pow_self hL1 (by norm_num))
      _ ≤ Holo.rS2 d hd / 4 := by rw [div_le_div_iff₀ hL0 (by norm_num)]; linarith
  · -- a1
    unfold aC
    calc κaC d hd / L ^ 8 ≤ κaC d hd / L :=
          div_le_div_of_nonneg_left hκa.le hL0 (le_pow_self hL1 (by norm_num))
      _ ≤ 1 := by rw [div_le_one hL0]; exact hT10
  · -- εa
    unfold ε0C
    have := mul_le_mul_of_nonneg_left hθ4 ha.le
    linarith

end CriticalCounting.Walks.Prop31.Concrete8
