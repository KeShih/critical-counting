import CriticalCounting.Walks.Prop31.Concrete8.Sharing

/-!
# Concrete8/Const: the smallness parameters of Lemma 8.1 as functions of `L` (part 1)

Lane L15. Blueprint B3 **S8.27** (choice of constants):

> Order of choices: (1) fixed: `η, θ, κ₀, C'_ch, C_E`. (2) `P₁ = L² + 8`; `C'_{(2)} = P`; threshold
> `γ^{max}_{(2)} := γ_{71}(c_{(2)}, C_{(2)}, C_p)/(1+L)` (inverse polynomial). (3) `a := min(1/4,
> (γ^{max}_{(2)})²/C)` (inverse polynomial) so that the `a`-parts of `γ²_{(2)}` and `γ_in` are below
> threshold. (4) `ε₀ := a min(1/4, (4C_E)^{-1/(2θ)})` (inverse polynomial since `θ` is fixed); then
> `Θ₀ ≤ 1/4` and `2 C_E Θ₀^{2θ} ≤ 1/2`. … (5) `β₈, α₈`: inverse polynomials making
> `γ_ch, γ_{(1)}, γ_{(2)}, γ_in` below their thresholds.

This file fixes the `d`-dependent constants (`gC`, `g1C`, `m0C`, `κ2C`, `κaC`, `θ0C`, …) and the
`L`-dependent parameters (`σ1C L = 1/2 − 2/(L²+8)`, `γ2C L = κ₂ L^{-4}`, `aC L = κ_a L^{-8}`,
`ε0C L = aC L · θ₀`), and proves the scalar facts used in `Const2.lean`:
`t71_of` (L8's `T71Small` from `16 L² γ² · 3·10⁷ C⁷ ≤ c³`, `K = ⌈2L⌉₊`, `n + 2 ≤ e^L`), `small_of`,
`c2S_ge` (`c₂(σ₁) ≥ m₀/(9L²)`), `delta_pow_le` (`δ^{2σ₁−1} ≤ e⁴` for `δ = e^{-L²}`), `theta_cond`
(the `Θ₀` condition), `cwOff_le`, `cwin_le`, `k2_small`, `cw_const`, `win_const`, **`exp_cut_le`**,
**`epsw_le_delta`**, `delta_le_a`.

## Deviations
`γ₂ = κ₂ L^{-4}`, `a = κ_a L^{-8}` (the blueprint's `(1+L)^{-1}` thresholds with the `T71Small`
form `n ≤ 2^K`, `K = ⌈2L⌉₊`); `β ≤ L^{-5}` (`C_β = 5`); `c₀ = 1` in the cutoff mass.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset Real

namespace CriticalCounting.Walks.Prop31.Concrete8

open CriticalCounting Sec8 Transport

variable {d : ℕ}

/-! ### Fixed constants -/

/-- `2(2d+1)√(d+1)` (chord closeness factor). -/
def gC (d : ℕ) : ℝ := 2 * (2 * d + 1) * √((d : ℝ) + 1)

/-- `2d√d` (first-factor closeness factor). -/
def g1C (d : ℕ) : ℝ := 2 * d * √(d : ℝ)

/-- The Lemma 7.1 constants of the three row classes. -/
def CCx (d : ℕ) (hd : 2 ≤ d) : ℝ := max (CCh d) (Holo.Cch d hd)
def C1x (d : ℕ) (hd : 2 ≤ d) : ℝ := max (C1F d) (Holo.CFst d hd)
def C2x (d : ℕ) (hd : 2 ≤ d) : ℝ := max (C2S d) (Holo.CSec d hd)

/-- `m₀ = min(c_Q/2, 1/(2d²), 1/(9+d²))`, so `c₂(σ₁) ≥ m₀/(9L²)`. -/
def m0C (d : ℕ) : ℝ := min (cQ d / 2) (min (1 / (2 * (d : ℝ) ^ 2)) (1 / (9 + (d : ℝ) ^ 2)))

/-- `γ₂ = κ₂ L^{-4}`. -/
def κ2C (d : ℕ) (hd : 2 ≤ d) : ℝ := m0C d ^ 2 / (C2x d hd ^ 4 * 10 ^ 6)

/-- Coefficients of L8's offset bound `C_w(η, β) ≤ A₁η + A₂β`. -/
def A1C (d : ℕ) : ℝ := |CwOff d (rB d) (MB d) 1 0|
def A2C (d : ℕ) : ℝ := |CwOff d (rB d) (MB d) 0 1|

/-- `C_win` at `β = 1` (an upper bound for `β ≤ 1`). -/
def W0C (d : ℕ) (hd : 2 ≤ d) : ℝ := CWin d (rB d) (MB d) (Holo.Cch d hd) 1

/-- `a = κ_a L^{-8}`. -/
def κaC (d : ℕ) (hd : 2 ≤ d) : ℝ :=
  κ2C d hd ^ 2 / (64 * d * (A1C d + 1) ^ 2 * (3 * d + 1) * (W0C d hd + 1))

/-- `Θ₀ = min(1/4, (4C_E)^{-1/(2θ)})`, so `ε₀ = Θ₀ a`. -/
def θ0C (d : ℕ) (hd : 2 ≤ d) : ℝ :=
  min (1 / 4) ((4 * CE d (Holo.CFst d hd)) ^ (-(1 / (2 * thetaF d))))

/-! ### Parameters depending on `L` -/

def σ1C (L : ℝ) : ℝ := 1 / 2 - 2 / (L ^ 2 + 8)
def γ2C (d : ℕ) (hd : 2 ≤ d) (L : ℝ) : ℝ := κ2C d hd / L ^ 4
def aC (d : ℕ) (hd : 2 ≤ d) (L : ℝ) : ℝ := κaC d hd / L ^ 8
def ε0C (d : ℕ) (hd : 2 ≤ d) (L : ℝ) : ℝ := aC d hd L * θ0C d hd

/-! ### Positivity -/

section Pos

variable (hd : 2 ≤ d)
include hd

lemma d_pos' : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)

lemma gC_nonneg : 0 ≤ gC d := by unfold gC; positivity
lemma g1C_nonneg : 0 ≤ g1C d := by unfold g1C; positivity

lemma one_le_CCx : 1 ≤ CCx d hd := (one_le_CCh hd).trans (le_max_left _ _)
lemma one_le_C1x : 1 ≤ C1x d hd := (one_le_C1F hd).trans (le_max_left _ _)
lemma one_le_C2x : 1 ≤ C2x d hd := (one_le_C2S hd).trans (le_max_left _ _)

lemma m0C_pos : 0 < m0C d := by
  unfold m0C
  have := cQ_pos hd; have := d_pos' hd
  exact lt_min (by positivity) (lt_min (by positivity) (by positivity))

lemma m0C_le_one : m0C d ≤ 1 := by
  have hd0 := d_pos' hd
  have h1 : (1 : ℝ) / (2 * (d : ℝ) ^ 2) ≤ 1 := by
    rw [div_le_one (by positivity)]
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    nlinarith
  exact (min_le_right _ _).trans ((min_le_left _ _).trans h1)

lemma κ2C_pos : 0 < κ2C d hd := by
  unfold κ2C
  have h1 := m0C_pos hd
  have h2 : 0 < C2x d hd := by have := one_le_C2x hd; linarith
  positivity

lemma A1C_nonneg : 0 ≤ A1C d := abs_nonneg _
lemma A2C_nonneg : 0 ≤ A2C d := abs_nonneg _

lemma W0C_nonneg : 0 ≤ W0C d hd := CWin_nonneg hd _ _ _ _

lemma κaC_pos : 0 < κaC d hd := by
  unfold κaC
  have h1 := κ2C_pos hd; have h2 := d_pos' hd; have h3 := A1C_nonneg hd
  have h4 := W0C_nonneg hd
  have h5 : 0 < A1C d + 1 := by linarith
  have h6 : 0 < W0C d hd + 1 := by linarith
  positivity

lemma θ0C_pos : 0 < θ0C d hd := by
  unfold θ0C
  have := one_le_CE hd (Holo.CFst d hd)
  exact lt_min (by norm_num) (Real.rpow_pos_of_pos (by linarith) _)

lemma θ0C_le : θ0C d hd ≤ 1 / 4 := min_le_left _ _

lemma CprCh_nonneg' : 0 ≤ CprCh d (Holo.Cch d hd) := by
  unfold CprCh
  have := cCh_pos hd; have := (one_le_CCh hd).trans (le_max_left (CCh d) (Holo.Cch d hd))
  positivity

end Pos

/-! ### Lemma 7.1 smallness from `L` -/

lemma exp_le_two_pow_ceil (L : ℝ) : exp L ≤ (2 : ℝ) ^ (⌈2 * L⌉₊) := by
  have hlog : (1 / 2 : ℝ) < log 2 := by have := Real.log_two_gt_d9; linarith
  have hK : 2 * L ≤ (⌈2 * L⌉₊ : ℝ) := Nat.le_ceil _
  rw [← Real.exp_log (by positivity : (0 : ℝ) < 2 ^ ⌈2 * L⌉₊), Real.log_pow]
  apply Real.exp_le_exp.mpr
  have h1 : 2 * L * log 2 ≤ (⌈2 * L⌉₊ : ℝ) * log 2 :=
    mul_le_mul_of_nonneg_right hK (by linarith)
  nlinarith

/-- L8's `T71Small` from `16 L² γ² (3·10⁷ C⁷) ≤ c³` when `n + 2 ≤ e^L`, `L ≥ 1`. -/
theorem t71_of {L : ℝ} (hL : 1 ≤ L) {n : ℕ} (hn : (n : ℝ) + 2 ≤ exp L) {C c γ : ℝ}
    (hC : 0 ≤ C) (h : 16 * L ^ 2 * γ ^ 2 * (3 * 10 ^ 7 * C ^ 7) ≤ c ^ 3) : T71Small n C c γ := by
  refine ⟨⌈2 * L⌉₊, ?_, ?_⟩
  · have h1 := exp_le_two_pow_ceil L
    have : (n : ℝ) ≤ (2 : ℝ) ^ ⌈2 * L⌉₊ := by linarith
    exact_mod_cast this
  · have hK : (⌈2 * L⌉₊ : ℝ) < 2 * L + 1 := Nat.ceil_lt_add_one (by linarith)
    have h4 : (⌈2 * L⌉₊ : ℝ) + 1 ≤ 4 * L := by linarith
    have hK2 : ((⌈2 * L⌉₊ : ℝ) + 1) ^ 2 ≤ 16 * L ^ 2 := by
      have := pow_le_pow_left₀ (by positivity) h4 2
      nlinarith
    have hX : 0 ≤ γ ^ 2 * (3 * 10 ^ 7 * C ^ 7) := by positivity
    calc ((⌈2 * L⌉₊ : ℝ) + 1) ^ 2 * γ ^ 2 * (3 * 10 ^ 7 * C ^ 7)
        = ((⌈2 * L⌉₊ : ℝ) + 1) ^ 2 * (γ ^ 2 * (3 * 10 ^ 7 * C ^ 7)) := by ring
      _ ≤ 16 * L ^ 2 * (γ ^ 2 * (3 * 10 ^ 7 * C ^ 7)) := mul_le_mul_of_nonneg_right hK2 hX
      _ = 16 * L ^ 2 * γ ^ 2 * (3 * 10 ^ 7 * C ^ 7) := by ring
      _ ≤ c ^ 3 := h

/-- `T71Small` for a row class with closeness `γ = g β`, `β L ≤ 1/L`. -/
theorem small_of {L : ℝ} (hL : 1 ≤ L) {n : ℕ} (hn : (n : ℝ) + 2 ≤ exp L) {C c g β : ℝ}
    (hc : 0 < c) (hC : 0 ≤ C) (hβ : 0 ≤ β) (hβL : β * L ≤ 1 / L) (hβL1 : β * L ≤ 1)
    (hT : 48 * 10 ^ 7 * g ^ 2 * C ^ 7 / c ^ 3 ≤ L) : T71Small n C c (g * β) := by
  refine t71_of hL hn hC ?_
  have hL0 : 0 < L := by linarith
  have h0 : 0 ≤ β * L := by positivity
  have h1 : (β * L) ^ 2 ≤ 1 / L := by
    calc (β * L) ^ 2 = (β * L) * (β * L) := sq _
      _ ≤ 1 * (β * L) := mul_le_mul_of_nonneg_right hβL1 h0
      _ ≤ 1 / L := by linarith
  have hA : 0 ≤ 48 * 10 ^ 7 * g ^ 2 * C ^ 7 := by positivity
  have h2 : 48 * 10 ^ 7 * g ^ 2 * C ^ 7 ≤ L * c ^ 3 := by
    rwa [div_le_iff₀ (by positivity)] at hT
  calc 16 * L ^ 2 * (g * β) ^ 2 * (3 * 10 ^ 7 * C ^ 7)
      = (48 * 10 ^ 7 * g ^ 2 * C ^ 7) * (β * L) ^ 2 := by ring
    _ ≤ (48 * 10 ^ 7 * g ^ 2 * C ^ 7) * (1 / L) := mul_le_mul_of_nonneg_left h1 hA
    _ ≤ c ^ 3 := by
        rw [mul_one_div, div_le_iff₀ hL0]
        linarith

/-! ### The second factor -/

lemma σ1C_pos {L : ℝ} (hL : 1 ≤ L) : 0 < σ1C L := by
  unfold σ1C
  have h9 : (9 : ℝ) ≤ L ^ 2 + 8 := by nlinarith
  have : 2 / (L ^ 2 + 8) ≤ 2 / 9 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) h9
  linarith

lemma σ1C_lt (L : ℝ) : σ1C L < 1 / 2 := by
  unfold σ1C
  have : 0 < 2 / (L ^ 2 + 8) := by positivity
  linarith

/-- `c₂(σ₁) ≥ m₀/(9L²)`. -/
lemma c2S_ge (hd : 2 ≤ d) {L : ℝ} (hL : 1 ≤ L) : m0C d / (9 * L ^ 2) ≤ c2S d (σ1C L) := by
  have hd0 := d_pos' hd
  have hL2 : 1 ≤ L ^ 2 := one_le_pow₀ hL
  have h9 : 0 < 9 * L ^ 2 := by positivity
  have hm0 := m0C_pos hd
  have hle : ∀ x : ℝ, m0C d ≤ x → m0C d / (9 * L ^ 2) ≤ x := fun x hx =>
    (div_le_self hm0.le (by linarith)).trans hx
  unfold c2S
  refine le_min (hle _ (min_le_left _ _)) (le_min ?_ (hle _ ((min_le_right _ _).trans
    (min_le_right _ _))))
  set P := L ^ 2 + 8 with hP
  have hP9 : 9 ≤ P := by rw [hP]; linarith
  have hP0 : 0 < P := by linarith
  have hσ : 2 * σ1C L = 1 - 4 / P := by unfold σ1C; rw [← hP]; ring
  rw [hσ]
  have h4P : 4 / P ≤ 1 / 2 := by rw [div_le_iff₀ hP0]; linarith
  have hPL : P ≤ 9 * L ^ 2 := by rw [hP]; linarith
  calc m0C d / (9 * L ^ 2) ≤ (1 / (2 * (d : ℝ) ^ 2)) / (9 * L ^ 2) :=
        div_le_div_of_nonneg_right ((min_le_right _ _).trans (min_le_left _ _)) h9.le
    _ = (1 / 2) * (4 / (9 * L ^ 2)) / (4 * (d : ℝ) ^ 2) := by field_simp
    _ ≤ (1 / 2) * (4 / P) / (4 * (d : ℝ) ^ 2) := by
        gcongr
    _ ≤ (1 - 4 / P) * (1 - (1 - 4 / P)) / (4 * (d : ℝ) ^ 2) := by
        rw [show 1 - (1 - 4 / P) = 4 / P by ring]
        gcongr
        linarith

/-- `δ^{2σ₁−1} ≤ e⁴` for `δ = e^{-L²}`. -/
lemma delta_pow_le (L : ℝ) : exp (-(L ^ 2)) ^ (2 * σ1C L - 1) ≤ exp 4 := by
  rw [← Real.exp_mul]
  apply Real.exp_le_exp.mpr
  have hP : 0 < L ^ 2 + 8 := by positivity
  have e : -(L ^ 2) * (2 * σ1C L - 1) = 4 * L ^ 2 / (L ^ 2 + 8) := by
    unfold σ1C; field_simp; ring
  rw [e, div_le_iff₀ hP]
  nlinarith

/-- The `Θ₀` condition: `C_E Θ₀^{2θ} ≤ 1/4`. -/
lemma theta_cond (hd : 2 ≤ d) : CE d (Holo.CFst d hd) * θ0C d hd ^ (2 * thetaF d) ≤ 1 / 4 := by
  set E := CE d (Holo.CFst d hd) with hE
  have hE1 : 1 ≤ E := one_le_CE hd _
  have hθ := thetaF_pos hd
  have h4E : 0 < 4 * E := by linarith
  have hle : θ0C d hd ≤ (4 * E) ^ (-(1 / (2 * thetaF d))) := min_le_right _ _
  have h1 : θ0C d hd ^ (2 * thetaF d) ≤ ((4 * E) ^ (-(1 / (2 * thetaF d)))) ^ (2 * thetaF d) :=
    Real.rpow_le_rpow (θ0C_pos hd).le hle (by positivity)
  rw [← Real.rpow_mul h4E.le] at h1
  have e : -(1 / (2 * thetaF d)) * (2 * thetaF d) = -1 := by field_simp
  rw [e, Real.rpow_neg_one] at h1
  calc E * θ0C d hd ^ (2 * thetaF d) ≤ E * (4 * E)⁻¹ := mul_le_mul_of_nonneg_left h1 (by linarith)
    _ = 1 / 4 := by field_simp

/-! ### Offsets and windows -/

lemma cwOff_le (r M : ℝ) {η β : ℝ} (hη : 0 ≤ η) (hβ : 0 ≤ β) :
    CwOff d r M η β ≤ |CwOff d r M 1 0| * η + |CwOff d r M 0 1| * β := by
  have e : CwOff d r M η β = η * CwOff d r M 1 0 + β * CwOff d r M 0 1 := by
    unfold CwOff; ring
  rw [e]
  have h1 := mul_le_mul_of_nonneg_left (le_abs_self (CwOff d r M 1 0)) hη
  have h2 := mul_le_mul_of_nonneg_left (le_abs_self (CwOff d r M 0 1)) hβ
  linarith

lemma cwin_le (hd : 2 ≤ d) (r M Cp : ℝ) {β : ℝ} (h0 : 0 ≤ β) (h1 : β ≤ 1) :
    CWin d r M Cp β ≤ CWin d r M Cp 1 := by
  have e : ∀ b : ℝ, CWin d r M Cp b = CWin d r M Cp 0 * ((2 + 2 * b) ^ 2 / 4) := by
    intro b; unfold CWin; ring
  rw [e β, e 1]
  refine mul_le_mul_of_nonneg_left ?_ (CWin_nonneg hd r M Cp 0)
  have : (2 + 2 * β) ^ 2 ≤ (2 + 2 * 1) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
  linarith

/-- The constant inequality behind the `sm2` condition: `48·10⁷ C₂⁷ κ₂² ≤ m₀³/729`. -/
lemma k2_small (hd : 2 ≤ d) : 48 * 10 ^ 7 * C2x d hd ^ 7 * κ2C d hd ^ 2 ≤ m0C d ^ 3 / 729 := by
  have hC := one_le_C2x hd
  have hC0 : 0 < C2x d hd := by linarith
  have hm := m0C_pos hd
  have hm1 := m0C_le_one hd
  have e : 48 * 10 ^ 7 * C2x d hd ^ 7 * κ2C d hd ^ 2 =
      (48 * 10 ^ 7 / 10 ^ 12) * (m0C d / C2x d hd) * m0C d ^ 3 := by
    unfold κ2C; field_simp
  rw [e]
  have h1 : m0C d / C2x d hd ≤ 1 := (div_le_one hC0).mpr (hm1.trans hC)
  have h2 : 0 ≤ m0C d / C2x d hd := by positivity
  have h3 : 0 ≤ m0C d ^ 3 := by positivity
  calc (48 * 10 ^ 7 / 10 ^ 12) * (m0C d / C2x d hd) * m0C d ^ 3
      ≤ (48 * 10 ^ 7 / 10 ^ 12) * 1 * m0C d ^ 3 := by gcongr
    _ ≤ m0C d ^ 3 / 729 := by
        have : (48 * 10 ^ 7 / 10 ^ 12 : ℝ) * 1 ≤ 1 / 729 := by norm_num
        rw [div_eq_mul_one_div (m0C d ^ 3)]
        nlinarith

/-- The constant inequality behind the offset bound: `2 A₁ √(2 d κ_a) ≤ κ₂/2`. -/
lemma cw_const (hd : 2 ≤ d) : 2 * A1C d * √(2 * d * κaC d hd) ≤ κ2C d hd / 2 := by
  have hd0 := d_pos' hd
  have hA := A1C_nonneg hd
  have hk := κ2C_pos hd
  have hW := W0C_nonneg hd
  have hsq : √(2 * d * κaC d hd) ≤ κ2C d hd / (4 * (A1C d + 1)) := by
    have hx : 2 * d * κaC d hd ≤ (κ2C d hd / (4 * (A1C d + 1))) ^ 2 := by
      unfold κaC
      rw [div_pow, mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
      have h1 : (1 : ℝ) ≤ 3 * d + 1 := by linarith
      have h2 : (1 : ℝ) ≤ W0C d hd + 1 := by linarith
      have h3 : 0 ≤ κ2C d hd ^ 2 * (A1C d + 1) ^ 2 * d := by positivity
      have h4 : (1 : ℝ) ≤ (3 * d + 1) * (W0C d hd + 1) := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left h4 h3]
    calc √(2 * d * κaC d hd) ≤ √((κ2C d hd / (4 * (A1C d + 1))) ^ 2) := Real.sqrt_le_sqrt hx
      _ = κ2C d hd / (4 * (A1C d + 1)) := Real.sqrt_sq (by positivity)
  calc 2 * A1C d * √(2 * d * κaC d hd) ≤ 2 * A1C d * (κ2C d hd / (4 * (A1C d + 1))) :=
        mul_le_mul_of_nonneg_left hsq (by positivity)
    _ ≤ κ2C d hd / 2 := by
        rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith

/-- The constant inequality behind the window part of `γ₂²`: `24(3d+1) W₀ κ_a ≤ κ₂²/2`. -/
lemma win_const (hd : 2 ≤ d) : 24 * (3 * d + 1) * W0C d hd * κaC d hd ≤ κ2C d hd ^ 2 / 2 := by
  have hd0 := d_pos' hd
  have hA := A1C_nonneg hd
  have hk := κ2C_pos hd
  have hW := W0C_nonneg hd
  unfold κaC
  rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
  have hd1 : (1 : ℝ) ≤ d * (A1C d + 1) ^ 2 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    nlinarith
  have h3 : 0 ≤ κ2C d hd ^ 2 * (3 * d + 1) := by positivity
  have key : 24 * W0C d hd * 2 ≤ 64 * (d * (A1C d + 1) ^ 2) * (W0C d hd + 1) := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left key h3]

/-! ### Exponential bounds -/

/-- **The cutoff inequality**: `C e^{2L²} (n+1) e^{-L⁴} ≤ e^{-L²}` for `L ≥ max 3 C`. -/
theorem exp_cut_le {C L : ℝ} (hC : 0 ≤ C) (hL3 : 3 ≤ L) (hLC : C ≤ L) {n : ℕ}
    (hn : (n : ℝ) + 2 ≤ exp L) :
    C * exp (2 * L ^ 2) * (((n : ℝ) + 1) * exp (-(L ^ 4))) ≤ exp (-(L ^ 2)) := by
  have hn1 : (n : ℝ) + 1 ≤ exp L := by linarith
  have hB : C ≤ exp (L ^ 4 - 3 * L ^ 2 - L) := by
    have h1 : L ≤ L ^ 4 - 3 * L ^ 2 - L := by
      have hL2 : 9 ≤ L ^ 2 := by nlinarith
      have h4 : L ^ 4 = L ^ 2 * L ^ 2 := by ring
      nlinarith [mul_le_mul_of_nonneg_left hL2 (sq_nonneg L)]
    have h2 := Real.add_one_le_exp L
    have h3 := Real.exp_le_exp.mpr h1
    linarith
  calc C * exp (2 * L ^ 2) * (((n : ℝ) + 1) * exp (-(L ^ 4)))
      ≤ C * exp (2 * L ^ 2) * (exp L * exp (-(L ^ 4))) := by
        gcongr
    _ = C * exp (2 * L ^ 2 + L - L ^ 4) := by
        rw [mul_assoc, ← Real.exp_add, ← Real.exp_add]; ring_nf
    _ ≤ exp (L ^ 4 - 3 * L ^ 2 - L) * exp (2 * L ^ 2 + L - L ^ 4) := by gcongr
    _ = exp (-(L ^ 2)) := by rw [← Real.exp_add]; ring_nf

/-- The existential form of `exp_cut_le`. -/
theorem exp_cut_le' {C : ℝ} (hC : 0 ≤ C) : ∃ L₁ : ℝ, ∀ L, L₁ ≤ L → ∀ n : ℕ,
    (n : ℝ) + 2 ≤ exp L → C * exp (2 * L ^ 2) * (((n : ℝ) + 1) * exp (-(L ^ 4))) ≤ exp (-(L ^ 2)) :=
  ⟨max 3 C, fun _ hL _ hn => exp_cut_le hC ((le_max_left _ _).trans hL) ((le_max_right _ _).trans hL)
    hn⟩

/-- `ε_w ≤ δ`: `(n+1) e^{-L⁴} ≤ e^{-L²}` for `L ≥ 2`. -/
theorem epsw_le_delta {L : ℝ} (hL : 2 ≤ L) {n : ℕ} (hn : (n : ℝ) + 2 ≤ exp L) :
    ((n : ℝ) + 1) * exp (-(L ^ 4)) ≤ exp (-(L ^ 2)) := by
  have hn1 : (n : ℝ) + 1 ≤ exp L := by linarith
  calc ((n : ℝ) + 1) * exp (-(L ^ 4)) ≤ exp L * exp (-(L ^ 4)) := by gcongr
    _ = exp (L - L ^ 4) := by rw [← Real.exp_add]; ring_nf
    _ ≤ exp (-(L ^ 2)) := by
        apply Real.exp_le_exp.mpr
        have hL2 : 4 ≤ L ^ 2 := by nlinarith
        have h4 : L ^ 4 = L ^ 2 * L ^ 2 := by ring
        nlinarith [mul_le_mul_of_nonneg_left hL2 (sq_nonneg L)]

/-- `e^{-L²} ≤ κ L^{-8}` once `L ≥ 120/κ`, `L ≥ 1`. -/
lemma delta_le_a {κ L : ℝ} (hκ : 0 < κ) (hL : 1 ≤ L) (hLκ : 120 / κ ≤ L) :
    exp (-(L ^ 2)) ≤ κ / L ^ 8 := by
  have hL0 : 0 < L := by linarith
  have h1 := Real.pow_div_factorial_le_exp (x := L ^ 2) (by positivity) 5
  have hf : ((Nat.factorial 5 : ℕ) : ℝ) = 120 := by norm_num [Nat.factorial]
  rw [hf] at h1
  have h2 : 120 ≤ κ * L ^ 2 := by
    rw [div_le_iff₀ hκ] at hLκ
    nlinarith
  rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by positivity), inv_div]
  calc L ^ 8 / κ ≤ (L ^ 2) ^ 5 / 120 := by
        rw [div_le_div_iff₀ hκ (by norm_num)]
        have : (L ^ 2) ^ 5 = L ^ 8 * L ^ 2 := by ring
        rw [this]
        nlinarith [pow_pos hL0 8]
    _ ≤ exp (L ^ 2) := h1

end CriticalCounting.Walks.Prop31.Concrete8
