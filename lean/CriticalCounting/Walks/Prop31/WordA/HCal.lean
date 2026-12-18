import CriticalCounting.Walks.Prop31.Word.Defs
import CriticalCounting.Walks.Prop31.FC.Lifted
import CriticalCounting.Walks.Prop31.Sec8.HoloChord
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Walks Prop 3.1, lane L16: the complex calibration and bounded lifted calibrated quantities

Paper (*Critical Ising and hard-core counting by compressing walks*, §9.1, (eq:calibration)):

> `h(X) = (κ_0/b)(√(1 + b²|X|²) − 1)`, `W = e^{h(X)}(Y¹ − Y⁰)`.

Blueprint B4.0.2 with the review fixes R-B4a MINOR 1–2 / R-B4b MINOR 3: on the thin tube of width
`≍ 1/b` the lifted analytic functions are bounded by a **polynomial** in `b` (FC.8(iii)), which is
all §9 needs. Here: two inputs `Y⁰, Y¹` (the compared angles of one node), real box `[0,2]²`,
polyrectangle of width `ρ_b = 1/(4b)`.

## Main statements
* `radC`, `hC` (principal branch), `hC_ofReal`: at real points `hC = calH` (L13's `Word.calH`).
* `hN`, `kW`, `kE`: `h`, `W = e^h (ζ₁ − ζ₀)` and `e^{c h}` as functions of the two inputs.
* `polyRect_sub_UC`, `differentiableOn_hN`: holomorphy on an open set containing the tube.
* `norm_hN_le` (`‖h‖ ≤ 5κ₀`), `norm_kW_le`, `norm_kE_le` on the tube; `K0_two_le` (`K₀ ≤ 64 b²`).
* **`lift_calW_le`**: `‖(W(Y⁰,Y¹))~‖ ≤ 320 e⁵ b²` and **`lift_expH_le`**: `‖(e^{c h(Y⁰,Y¹)})~‖ ≤ 64 e^{5|c|} b²`,
  for `0 ≤ κ₀ ≤ 1 ≤ b` and inputs in `[0,2]` whose lifts are within `γ ≤ 1/(8b)` in operator norm.

## Deviations
Polynomial (not fixed) bounds, as allowed by R-B4a MINOR 2.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Complex Set

namespace CriticalCounting.Walks.Prop31.WordA

open CriticalCounting CriticalCounting.Walks.Prop31.FC CriticalCounting.Walks.Prop31.Word
  CriticalCounting.Walks.Prop31.Sec8.Holo

/-! ### The complex calibration -/

/-- The complex radicand `1 + b²(X₁² + X₂²)`. -/
def radC (b : ℝ) (X₁ X₂ : ℂ) : ℂ := 1 + (b : ℂ) ^ 2 * (X₁ ^ 2 + X₂ ^ 2)

/-- The complex calibration `h(X) = (κ₀/b)((1 + b²(X₁²+X₂²))^{1/2} − 1)` (principal branch). -/
def hC (κ₀ b : ℝ) (X₁ X₂ : ℂ) : ℂ :=
  ((κ₀ / b : ℝ) : ℂ) * (radC b X₁ X₂ ^ ((1 / 2 : ℝ) : ℂ) - 1)

lemma hC_ofReal (κ₀ b x₁ x₂ : ℝ) : hC κ₀ b x₁ x₂ = (calH κ₀ b x₁ x₂ : ℂ) := by
  have h0 : 0 ≤ 1 + b ^ 2 * (x₁ ^ 2 + x₂ ^ 2) := by positivity
  have hr : radC b x₁ x₂ = ((1 + b ^ 2 * (x₁ ^ 2 + x₂ ^ 2) : ℝ) : ℂ) := by
    simp only [radC]; push_cast; ring
  rw [hC, hr, ← ofReal_cpow h0, ← Real.sqrt_eq_rpow, calH]
  push_cast; ring

lemma radC_re (b : ℝ) (X₁ X₂ : ℂ) :
    (radC b X₁ X₂).re = 1 + b ^ 2 * ((X₁.re ^ 2 - X₁.im ^ 2) + (X₂.re ^ 2 - X₂.im ^ 2)) := by
  simp only [radC, add_re, one_re, mul_re, pow_two, ofReal_re, ofReal_im, mul_im]
  ring

lemma norm_radC_le (b : ℝ) (X₁ X₂ : ℂ) :
    ‖radC b X₁ X₂‖ ≤ 1 + b ^ 2 * (‖X₁‖ ^ 2 + ‖X₂‖ ^ 2) := by
  unfold radC
  refine (norm_add_le _ _).trans ?_
  rw [norm_one, norm_mul, norm_pow, norm_real, Real.norm_eq_abs, sq_abs]
  gcongr
  refine (norm_add_le _ _).trans ?_
  rw [norm_pow, norm_pow]

/-! ### Functions of the two compared angles -/

variable (d : ℕ)

/-- `h` at the offsets `(ζ₀ − y_*, ζ₁ − y_*)`. -/
def hN (κ₀ b : ℝ) (ζ : Fin 2 → ℂ) : ℂ := hC κ₀ b (ζ 0 - yStar d) (ζ 1 - yStar d)

/-- `W = e^{h} (ζ₁ − ζ₀)`. -/
def kW (κ₀ b : ℝ) (ζ : Fin 2 → ℂ) : ℂ := exp (hN d κ₀ b ζ) * (ζ 1 - ζ 0)

/-- `e^{c h}`. -/
def kE (κ₀ b c : ℝ) (ζ : Fin 2 → ℂ) : ℂ := exp ((c : ℂ) * hN d κ₀ b ζ)

/-- The open domain `Re(1 + b²|X|²) > 0`. -/
def UC (b : ℝ) : Set (Fin 2 → ℂ) := {ζ | 0 < (radC b (ζ 0 - yStar d) (ζ 1 - yStar d)).re}

lemma continuous_radN (b : ℝ) :
    Continuous fun ζ : Fin 2 → ℂ => radC b (ζ 0 - yStar d) (ζ 1 - yStar d) := by
  unfold radC; fun_prop

lemma isOpen_UC (b : ℝ) : IsOpen (UC d b) :=
  isOpen_lt continuous_const (Complex.continuous_re.comp (continuous_radN d b))

lemma differentiable_radN (b : ℝ) :
    Differentiable ℂ fun ζ : Fin 2 → ℂ => radC b (ζ 0 - yStar d) (ζ 1 - yStar d) := by
  unfold radC; fun_prop

lemma differentiableOn_hN (κ₀ b : ℝ) : DifferentiableOn ℂ (hN d κ₀ b) (UC d b) := by
  have h1 : DifferentiableOn ℂ (fun ζ : Fin 2 → ℂ =>
      radC b (ζ 0 - yStar d) (ζ 1 - yStar d) ^ ((1 / 2 : ℝ) : ℂ)) (UC d b) :=
    (differentiable_radN d b).differentiableOn.cpow_const fun ζ hζ => Or.inl hζ
  unfold hN hC
  exact (differentiableOn_const _).mul (h1.sub (differentiableOn_const _))

lemma differentiableOn_kW (κ₀ b : ℝ) : DifferentiableOn ℂ (kW d κ₀ b) (UC d b) := by
  unfold kW
  refine ((differentiableOn_hN d κ₀ b).cexp).mul ?_
  exact (differentiable_apply 1).differentiableOn.sub (differentiable_apply 0).differentiableOn

lemma differentiableOn_kE (κ₀ b c : ℝ) : DifferentiableOn ℂ (kE d κ₀ b c) (UC d b) := by
  unfold kE
  exact ((differentiableOn_const _).mul (differentiableOn_hN d κ₀ b)).cexp

/-! ### The tube of width `1/(4b)` -/

/-- The tube width. -/
def rb (b : ℝ) : ℝ := 1 / (4 * b)

lemma rb_pos {b : ℝ} (hb : 1 ≤ b) : 0 < rb b := by unfold rb; positivity

lemma rb_le {b : ℝ} (hb : 1 ≤ b) : rb b ≤ 1 / 4 := by
  unfold rb
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith

lemma b_rb {b : ℝ} (hb : 1 ≤ b) : b * rb b = 1 / 4 := by
  unfold rb; field_simp

variable {d}

lemma tube_facts {b : ℝ} (_hb : 1 ≤ b) (hd : 2 ≤ d) {ζ : Fin 2 → ℂ}
    (hζ : ζ ∈ polyRect (lo0 2) (hi2 2) (rb b)) (l : Fin 2) :
    |(ζ l - yStar d).re| ≤ 2 + rb b ∧ |(ζ l - yStar d).im| ≤ rb b := by
  have hy0 := yStar_pos hd
  have hy2 := yStar_lt_two hd
  obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ := hζ l
  simp only [lo0, hi2] at h1 h2
  simp only [sub_re, ofReal_re, sub_im, ofReal_im, sub_zero]
  refine ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩

lemma norm_off_le {b : ℝ} (hb : 1 ≤ b) (hd : 2 ≤ d) {ζ : Fin 2 → ℂ}
    (hζ : ζ ∈ polyRect (lo0 2) (hi2 2) (rb b)) (l : Fin 2) : ‖ζ l - yStar d‖ ≤ 5 / 2 := by
  obtain ⟨h1, h2⟩ := tube_facts hb hd hζ l
  have := rb_le hb
  exact (norm_le_abs_re_add_abs_im _).trans (by linarith)

lemma polyRect_sub_UC {b : ℝ} (hb : 1 ≤ b) (hd : 2 ≤ d) :
    polyRect (lo0 2) (hi2 2) (rb b) ⊆ UC d b := by
  intro ζ hζ
  show 0 < (radC b (ζ 0 - yStar d) (ζ 1 - yStar d)).re
  rw [radC_re]
  obtain ⟨-, h0⟩ := tube_facts hb hd hζ 0
  obtain ⟨-, h1⟩ := tube_facts hb hd hζ 1
  have hr := rb_pos hb
  have hbr := b_rb hb
  have e0 : (ζ 0 - yStar d).im ^ 2 ≤ rb b ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h0 2
  have e1 : (ζ 1 - yStar d).im ^ 2 ≤ rb b ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  have hb2 : b ^ 2 * rb b ^ 2 = 1 / 16 := by rw [← mul_pow, hbr]; norm_num
  have : b ^ 2 * ((ζ 0 - yStar d).im ^ 2 + (ζ 1 - yStar d).im ^ 2) ≤ 1 / 8 := by
    have := mul_le_mul_of_nonneg_left (add_le_add e0 e1) (sq_nonneg b)
    nlinarith
  nlinarith [sq_nonneg (ζ 0 - yStar d).re, sq_nonneg (ζ 1 - yStar d).re, sq_nonneg b]

lemma norm_hN_le {κ₀ b : ℝ} (hκ : 0 ≤ κ₀) (hb : 1 ≤ b) (hd : 2 ≤ d) {ζ : Fin 2 → ℂ}
    (hζ : ζ ∈ polyRect (lo0 2) (hi2 2) (rb b)) : ‖hN d κ₀ b ζ‖ ≤ 5 * κ₀ := by
  have h0 := norm_off_le hb hd hζ 0
  have h1 := norm_off_le hb hd hζ 1
  have hb0 : 0 < b := by linarith
  have hrad : ‖radC b (ζ 0 - yStar d) (ζ 1 - yStar d)‖ ≤ (4 * b) ^ 2 := by
    refine (norm_radC_le _ _ _).trans ?_
    have a0 : ‖ζ 0 - yStar d‖ ^ 2 ≤ (5 / 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h0 2
    have a1 : ‖ζ 1 - yStar d‖ ^ 2 ≤ (5 / 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    nlinarith [sq_nonneg b]
  have hsq : ‖radC b (ζ 0 - yStar d) (ζ 1 - yStar d) ^ ((1 / 2 : ℝ) : ℂ)‖ ≤ 4 * b := by
    rw [norm_cpow_real, ← Real.sqrt_eq_rpow]
    calc √‖radC b (ζ 0 - yStar d) (ζ 1 - yStar d)‖ ≤ √((4 * b) ^ 2) := Real.sqrt_le_sqrt hrad
      _ = 4 * b := Real.sqrt_sq (by linarith)
  unfold hN hC
  rw [norm_mul, norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have h2 : ‖radC b (ζ 0 - yStar d) (ζ 1 - yStar d) ^ ((1 / 2 : ℝ) : ℂ) - 1‖ ≤ 4 * b + 1 :=
    (norm_sub_le _ _).trans (by rw [norm_one]; linarith)
  calc κ₀ / b * ‖radC b (ζ 0 - yStar d) (ζ 1 - yStar d) ^ ((1 / 2 : ℝ) : ℂ) - 1‖
      ≤ κ₀ / b * (4 * b + 1) := mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = 4 * κ₀ + κ₀ / b := by field_simp
    _ ≤ 5 * κ₀ := by
        have : κ₀ / b ≤ κ₀ := div_le_self hκ hb
        linarith

lemma norm_exp_le_of_norm_le {z : ℂ} {M : ℝ} (h : ‖z‖ ≤ M) : ‖exp z‖ ≤ Real.exp M := by
  rw [Complex.norm_exp]
  exact Real.exp_le_exp.2 ((re_le_norm z).trans h)

lemma norm_kE_le {κ₀ b c : ℝ} (hκ : 0 ≤ κ₀) (hκ1 : κ₀ ≤ 1) (hb : 1 ≤ b) (hd : 2 ≤ d)
    {ζ : Fin 2 → ℂ} (hζ : ζ ∈ polyRect (lo0 2) (hi2 2) (rb b)) :
    ‖kE d κ₀ b c ζ‖ ≤ Real.exp (5 * |c|) := by
  unfold kE
  refine norm_exp_le_of_norm_le ?_
  rw [norm_mul, norm_real, Real.norm_eq_abs]
  have := norm_hN_le hκ hb hd hζ
  calc |c| * ‖hN d κ₀ b ζ‖ ≤ |c| * (5 * κ₀) := mul_le_mul_of_nonneg_left this (abs_nonneg c)
    _ ≤ 5 * |c| := by nlinarith [abs_nonneg c]

lemma norm_kW_le {κ₀ b : ℝ} (hκ : 0 ≤ κ₀) (hκ1 : κ₀ ≤ 1) (hb : 1 ≤ b) (hd : 2 ≤ d)
    {ζ : Fin 2 → ℂ} (hζ : ζ ∈ polyRect (lo0 2) (hi2 2) (rb b)) :
    ‖kW d κ₀ b ζ‖ ≤ 5 * Real.exp 5 := by
  unfold kW
  rw [norm_mul]
  have he : ‖exp (hN d κ₀ b ζ)‖ ≤ Real.exp 5 :=
    norm_exp_le_of_norm_le ((norm_hN_le hκ hb hd hζ).trans (by linarith))
  have hd' : ‖ζ 1 - ζ 0‖ ≤ 5 := by
    have e : ζ 1 - ζ 0 = (ζ 1 - yStar d) - (ζ 0 - yStar d) := by ring
    rw [e]
    exact (norm_sub_le _ _).trans (by linarith [norm_off_le hb hd hζ 0, norm_off_le hb hd hζ 1])
  calc ‖exp (hN d κ₀ b ζ)‖ * ‖ζ 1 - ζ 0‖ ≤ Real.exp 5 * 5 :=
        mul_le_mul he hd' (norm_nonneg _) (Real.exp_pos _).le
    _ = 5 * Real.exp 5 := by ring

lemma K0_two_le {b : ℝ} (hb : 1 ≤ b) : K0 (lo0 2) (hi2 2) (rb b) ≤ 64 * b ^ 2 := by
  unfold K0
  rw [Fin.prod_univ_two]
  simp only [lo0, hi2, sub_zero]
  have hr := rb_pos hb
  have hbr := b_rb hb
  have hf : (2 * 2 + 8 * rb b) / (Real.pi * rb b) ≤ 8 * b := by
    rw [div_le_iff₀ (by positivity)]
    have : 8 * b * (Real.pi * rb b) = 8 * Real.pi * (b * rb b) := by ring
    rw [this, hbr]
    nlinarith [Real.pi_gt_three, rb_le hb]
  have hf0 : 0 ≤ (2 * 2 + 8 * rb b) / (Real.pi * rb b) := by positivity
  calc (2 * 2 + 8 * rb b) / (Real.pi * rb b) * ((2 * 2 + 8 * rb b) / (Real.pi * rb b))
      ≤ (8 * b) * (8 * b) := mul_le_mul hf hf hf0 (by linarith)
    _ = 64 * b ^ 2 := by ring

/-! ### Lifted bounds (FC.8(iii)) -/

section Lifted

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

local notation "E" => EuclideanSpace ℂ ι

/-- An input of a node: values in `[0,2]` and lift within `γ` of the diagonal. -/
structure InpOK (Ψ : E ≃L[ℂ] E) (γ : ℝ) (Y : ι → ℝ) : Prop where
  mem : ∀ a, Y a ∈ Icc (0 : ℝ) 2
  close : ‖liftCLM Ψ (fun a => (Y a : ℂ)) - diagCLM (fun a => (Y a : ℂ))‖ ≤ γ

/-- The two inputs as a `Fin 2`-family. -/
def two (Y0 Y1 : ι → ℝ) : Fin 2 → ι → ℝ := ![Y0, Y1]

lemma two_mem {Ψ : E ≃L[ℂ] E} {γ : ℝ} {Y0 Y1 : ι → ℝ} (h0 : InpOK Ψ γ Y0) (h1 : InpOK Ψ γ Y1) :
    ∀ l a, two Y0 Y1 l a ∈ Icc (lo0 2 l) (hi2 2 l) := by
  intro l a
  fin_cases l
  · simpa [two, lo0, hi2] using h0.mem a
  · simpa [two, lo0, hi2] using h1.mem a

lemma two_close {Ψ : E ≃L[ℂ] E} {γ : ℝ} {Y0 Y1 : ι → ℝ} (h0 : InpOK Ψ γ Y0)
    (h1 : InpOK Ψ γ Y1) : ∀ l, ‖liftCLM Ψ (fun a => ((two Y0 Y1 l a : ℝ) : ℂ)) -
      diagCLM (fun a => ((two Y0 Y1 l a : ℝ) : ℂ))‖ ≤ γ := by
  intro l
  fin_cases l
  · simpa [two] using h0.close
  · simpa [two] using h1.close

lemma kW_two (κ₀ b : ℝ) (Y0 Y1 : ι → ℝ) (a : ι) :
    kW d κ₀ b (fun l => ((two Y0 Y1 l a : ℝ) : ℂ)) = (calW d κ₀ b (Y0 a) (Y1 a) : ℂ) := by
  simp only [kW, hN, two, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [show ((Y0 a : ℂ) - (yStar d : ℂ)) = ((Y0 a - yStar d : ℝ) : ℂ) by push_cast; ring,
    show ((Y1 a : ℂ) - (yStar d : ℂ)) = ((Y1 a - yStar d : ℝ) : ℂ) by push_cast; ring,
    hC_ofReal, calW]
  push_cast; ring

lemma kE_two (κ₀ b c : ℝ) (Y0 Y1 : ι → ℝ) (a : ι) :
    kE d κ₀ b c (fun l => ((two Y0 Y1 l a : ℝ) : ℂ)) =
      (Real.exp (c * calH κ₀ b (Y0 a - yStar d) (Y1 a - yStar d)) : ℂ) := by
  simp only [kE, hN, two, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [show ((Y0 a : ℂ) - (yStar d : ℂ)) = ((Y0 a - yStar d : ℝ) : ℂ) by push_cast; ring,
    show ((Y1 a : ℂ) - (yStar d : ℂ)) = ((Y1 a - yStar d : ℝ) : ℂ) by push_cast; ring,
    hC_ofReal]
  push_cast; ring_nf

/-- **The lifted calibrated difference is bounded**: `‖W̃‖ ≤ 320 e⁵ b²`. -/
theorem lift_calW_le (Ψ : E ≃L[ℂ] E) (hd : 2 ≤ d) {κ₀ b γ : ℝ} (hκ : 0 ≤ κ₀) (hκ1 : κ₀ ≤ 1)
    (hb : 1 ≤ b) (hγ : γ ≤ 1 / (8 * b)) {Y0 Y1 : ι → ℝ} (h0 : InpOK Ψ γ Y0) (h1 : InpOK Ψ γ Y1) :
    ‖liftCLM Ψ (fun a => (calW d κ₀ b (Y0 a) (Y1 a) : ℂ))‖ ≤ 320 * Real.exp 5 * b ^ 2 := by
  have hγ' : γ ≤ rb b / 2 := by
    unfold rb; rw [show 1 / (4 * b) / 2 = 1 / (8 * b) by ring]; exact hγ
  have h := (lifted_fun_bounds Ψ (rb_pos hb) hγ' (lo_le_hi2 2) (two Y0 Y1)
    (fun l a => ((two Y0 Y1 l a : ℝ) : ℂ)) (two_mem h0 h1) (two_close h0 h1)
    (isOpen_UC d b) (polyRect_sub_UC hb hd) (differentiableOn_kW d κ₀ b)
    (M := 5 * Real.exp 5) fun ζ hζ => norm_kW_le hκ hκ1 hb hd
      (polyBdry_subset_polyRect (rb_pos hb).le (lo_le_hi2 2) hζ)).1
  simp only [kW_two] at h
  refine h.trans ?_
  have := K0_two_le hb
  have he : 0 ≤ 5 * Real.exp 5 := by positivity
  calc K0 (lo0 2) (hi2 2) (rb b) * (5 * Real.exp 5) ≤ 64 * b ^ 2 * (5 * Real.exp 5) :=
        mul_le_mul_of_nonneg_right this he
    _ = 320 * Real.exp 5 * b ^ 2 := by ring

/-- **The lifted calibration factor is bounded**: `‖(e^{c h})~‖ ≤ 64 e^{5|c|} b²`. -/
theorem lift_expH_le (Ψ : E ≃L[ℂ] E) (hd : 2 ≤ d) {κ₀ b γ : ℝ} (c : ℝ) (hκ : 0 ≤ κ₀)
    (hκ1 : κ₀ ≤ 1) (hb : 1 ≤ b) (hγ : γ ≤ 1 / (8 * b)) {Y0 Y1 : ι → ℝ} (h0 : InpOK Ψ γ Y0)
    (h1 : InpOK Ψ γ Y1) :
    ‖liftCLM Ψ (fun a => (Real.exp (c * calH κ₀ b (Y0 a - yStar d) (Y1 a - yStar d)) : ℂ))‖
      ≤ 64 * Real.exp (5 * |c|) * b ^ 2 := by
  have hγ' : γ ≤ rb b / 2 := by
    unfold rb; rw [show 1 / (4 * b) / 2 = 1 / (8 * b) by ring]; exact hγ
  have h := (lifted_fun_bounds Ψ (rb_pos hb) hγ' (lo_le_hi2 2) (two Y0 Y1)
    (fun l a => ((two Y0 Y1 l a : ℝ) : ℂ)) (two_mem h0 h1) (two_close h0 h1)
    (isOpen_UC d b) (polyRect_sub_UC hb hd) (differentiableOn_kE d κ₀ b c)
    (M := Real.exp (5 * |c|)) fun ζ hζ => norm_kE_le hκ hκ1 hb hd
      (polyBdry_subset_polyRect (rb_pos hb).le (lo_le_hi2 2) hζ)).1
  simp only [kE_two] at h
  refine h.trans ?_
  have := K0_two_le hb
  calc K0 (lo0 2) (hi2 2) (rb b) * Real.exp (5 * |c|) ≤ 64 * b ^ 2 * Real.exp (5 * |c|) :=
        mul_le_mul_of_nonneg_right this (Real.exp_pos _).le
    _ = 64 * Real.exp (5 * |c|) * b ^ 2 := by ring

end Lifted

end CriticalCounting.Walks.Prop31.WordA
