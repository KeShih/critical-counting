import CritFPTAS.CA1V2_D0

/-! The retained contact or the forecast root gives the same exponentially
decreasing square price at the first pivot. -/
noncomputable section
namespace CritFPTAS.CA1V2J.D0.Time
open ConcreteCA1.L SCGeom
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096
variable {d : ℕ} (hd : 2 ≤ d) (ε : ℝ) (h : 0 < ε)

local notation "β₀" => (D0.beta hd ε)
local notation "γ₀" => (gammaT)
local notation "δ₀" => (c1G7 gammaT)
local notation "L₀" => (Real.log d)
set_option quotPrecheck false in
local notation "D₀" => ((D0.layout hd ε).Dc + 1)
local notation "K₀" => (extPrice d)
local notation "C₀" => (g4 d D₀ K₀)
local notation "P₀" => (g3first d D₀ K₀)
local notation "Q₀" => (g3second hd D₀ K₀)
local notation "F₀" => (foreSq hd ε h)
local notation "W₀" => (max 1 (max (Real.sqrt F₀) (Real.sqrt (2 * (P₀ + Q₀)) * poly hd ε)))
local notation "A₀" => (geomPrice hd ε h)

include h in
theorem beta_gain : 96 * β₀ ≤ γ₀ * δ₀ * L₀ / 4 := by
  have hs : 0 < D0.slope hd ε :=
    Nat.ceil_pos.mpr (one_div_pos.mpr (paramOK_T hd (early_pos hd h)).1)
  have hs' : (1:ℝ) ≤ D0.slope hd ε := by exact_mod_cast hs
  have hγ := gammaT_pos
  have hδ : 0 < δ₀ := by unfold c1G7; positivity
  have hh : γ₀ * δ₀ / (6 * (D0.slope hd ε : ℝ)) ≤ γ₀ * δ₀ / 6 :=
    div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith only [hs'])
  have hb : β₀ ≤ D0.gain hd ε / 64 := min_le_right _ _
  unfold D0.gain kappaGeo at hb
  linarith only [hb,mul_le_mul_of_nonneg_right hh (log_pos_of_two_le hd).le]

include h in
theorem poly_bound {U : ℝ} (hU : 0 ≤ U) :
    (1 + 2 * U)^2 ≤ poly hd ε * Real.exp (β₀ * U) := by
  have hb := D0.beta_pos hd h
  have hs := mul_nonneg hb.le hU
  have h₁ : β₀ * U ≤ Real.exp (β₀ * U) := by linarith only [Real.add_one_le_exp (β₀ * U)]
  have h₂ := Real.pow_div_factorial_le_exp (β₀ * U) hs 2
  norm_num at h₂
  unfold poly
  calc
    _ = 1 + (4 / β₀) * (β₀ * U) + (8 / β₀^2) * ((β₀ * U)^2 / 2) := by field_simp; ring
    _ ≤ Real.exp (β₀ * U) + (4 / β₀) * Real.exp (β₀ * U) +
        (8 / β₀^2) * Real.exp (β₀ * U) :=
      add_le_add (add_le_add (Real.one_le_exp hs)
        (mul_le_mul_of_nonneg_left h₁ (by positivity))) (mul_le_mul_of_nonneg_left h₂ (by positivity))
    _ = _ := by ring

theorem foreSq_nn : 0 ≤ F₀ := by
  have hχ := (D0.tolerance_pos hd ε h).1
  have he := D0.envelope_pos hd ε h
  unfold foreSq
  positivity

theorem geomPrice_pos : 0 < A₀ := by
  have hC : 0 < C₀ := by linarith only [g4_ge d D₀ K₀]
  exact mul_pos (pow_pos hC _) (zero_lt_one.trans_le (le_max_left _ _))

theorem geomPrice_lower (k : ℕ) :
    ((C₀^5)^(k+1))^2 * W₀^2 ≤ (A₀^(k+1))^2 := by
  have hW : 1 ≤ W₀ := le_max_left _ _
  have hW' : 0 ≤ W₀ := zero_le_one.trans hW
  have hw : W₀ ≤ W₀^(k+1) := by
    simpa only [pow_one] using pow_le_pow_right₀ hW (show 1 ≤ k+1 by omega)
  change _ ≤ ((C₀^5 * W₀)^(k+1))^2
  rw [mul_pow, mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hW' hw _) (sq_nonneg _)

theorem pair_bound (k : ℕ) {U Z E : ℝ} (hU : 0 ≤ U) (hZ : 0 ≤ Z) (hZE : Z ≤ 2 * E) :
    ((C₀^5)^(k+1))^2 * (P₀ * (1 + 2*U)^4 + Q₀) * dneg L₀ (γ₀ * δ₀ / 2 * U) * Z ≤
      (A₀^(k+1))^2 * Real.exp (-(95 * β₀) * U)^2 * E := by
  have hP := g3first_nn d D₀ K₀
  have hQ := g3second_nn hd D₀ K₀
  have hE : 0 ≤ E := by linarith only [hZ,hZE]
  have hb := D0.beta_pos hd h
  have hp : 0 ≤ poly hd ε := by unfold poly; positivity
  have hp' : P₀ * (1 + 2*U)^4 + Q₀ ≤
      (P₀ + Q₀) * (poly hd ε * Real.exp (β₀ * U))^2 := by
    refine le_trans (b := (P₀ + Q₀) * (1 + 2*U)^4) ?_ ?_
    · rw [add_mul]
      exact add_le_add le_rfl (le_mul_of_one_le_right hQ (one_le_pow₀ (by linarith)))
    · refine mul_le_mul_of_nonneg_left ?_ (add_nonneg hP hQ)
      rw [show (4:ℕ) = 2*2 by decide, pow_mul]
      exact pow_le_pow_left₀ (sq_nonneg _) (poly_bound hd ε h hU) 2
  have hx : Real.exp (β₀ * U)^2 * dneg L₀ (γ₀ * δ₀ / 2 * U) ≤
      Real.exp (-(95 * β₀) * U)^2 := by
    unfold dneg
    rw [sq, sq, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_right (beta_gain hd ε h) hU]
  have hw : (2 * (P₀ + Q₀)) * (poly hd ε)^2 ≤ W₀^2 := by
    have hle : Real.sqrt (2 * (P₀ + Q₀)) * poly hd ε ≤ W₀ :=
      (le_max_right _ _).trans (le_max_right _ _)
    simpa only [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ 2 * (P₀ + Q₀))]
      using pow_le_pow_left₀ (by positivity) hle 2
  calc
    _ ≤ ((C₀^5)^(k+1))^2 * ((P₀ + Q₀) * (poly hd ε * Real.exp (β₀ * U))^2) *
          dneg L₀ (γ₀ * δ₀ / 2 * U) * (2 * E) :=
      mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp' (sq_nonneg _))
        (Real.exp_pos _).le) hZE hZ (by unfold dneg; positivity)
    _ = (((C₀^5)^(k+1))^2 * ((2 * (P₀ + Q₀)) * (poly hd ε)^2)) *
          (Real.exp (β₀ * U)^2 * dneg L₀ (γ₀ * δ₀ / 2 * U)) * E := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul ((mul_le_mul_of_nonneg_left hw (sq_nonneg _)).trans (geomPrice_lower hd ε h k))
        hx (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le) (sq_nonneg _)) hE

theorem fore_bound (k : ℕ) {U E : ℝ} (hU : 0 ≤ U) (hE : 0 ≤ E) :
    C₀ * ((C₀ * C₀)^k * dneg L₀ (γ₀ * U) * (F₀ * E)) ≤
      (A₀^(k+1))^2 * Real.exp (-(95 * β₀) * U)^2 * E := by
  have hC : 1 ≤ C₀ := by linarith only [g4_ge d D₀ K₀]
  have hf := foreSq_nn hd ε h
  have hw : F₀ ≤ W₀^2 := by
    have hle : Real.sqrt F₀ ≤ W₀ := (le_max_left _ _).trans (le_max_right _ _)
    simpa only [Real.sq_sqrt hf] using pow_le_pow_left₀ (Real.sqrt_nonneg _) hle 2
  have ha : C₀ * (C₀ * C₀)^k ≤ ((C₀^5)^(k+1))^2 := by
    rw [← sq, ← pow_mul, ← pow_succ', ← pow_mul, ← pow_mul]
    exact pow_le_pow_right₀ hC (by omega)
  have hx : dneg L₀ (γ₀ * U) ≤ Real.exp (-(95 * β₀) * U)^2 := by
    have hl : γ₀ * δ₀ * L₀ ≤ γ₀ * L₀ :=
      mul_le_mul_of_nonneg_right (mul_le_of_le_one_right gammaT_pos.le
        (by norm_num [c1G7,gammaT,CmT])) (log_pos_of_two_le hd).le
    have he : 190 * β₀ ≤ γ₀ * L₀ := by
      linarith only [hl,beta_gain hd ε h,D0.beta_pos hd h]
    unfold dneg
    rw [sq, ← Real.exp_add, Real.exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_right he hU]
  calc
    _ = (C₀ * (C₀ * C₀)^k * F₀) * dneg L₀ (γ₀ * U) * E := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul
      ((mul_le_mul ha hw hf (sq_nonneg _)).trans (geomPrice_lower hd ε h k))
      hx (Real.exp_pos _).le (sq_nonneg _)) hE

end CritFPTAS.CA1V2J.D0.Time
end
