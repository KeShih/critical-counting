import CritFPTAS.CA1V2_P16K3_TimeGeom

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
set_option quotPrecheck false in
local notation "R₀" => ((D0.layout hd ε).K9 : ℝ)
local notation "S₀" => (D0.slope hd ε : ℝ)
local notation "M₀" => (Real.exp (γ₀ * R₀ * L₀))

/-- G10 pays the additive layout offset once. The fourth-degree factor
is kept outside the constant so the full decay is retained. -/
def g10Price : ℝ := A₀^2 * M₀

local notation "B₀" => (g10Price hd ε h)

theorem layout_slope : (D0.layout hd ε).S9 = D0.slope hd ε := by rfl

theorem g10_offset_ge : 1 ≤ M₀ :=
  Real.one_le_exp (mul_nonneg (mul_nonneg gammaT_pos.le (Nat.cast_nonneg _))
    (log_pos_of_two_le hd).le)

theorem g10Price_ge : 1 ≤ B₀ := by
  have hC : 1 ≤ C₀ := by linarith only [g4_ge d D₀ K₀]
  have hA : 1 ≤ A₀ := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hC) (le_max_left _ _)
  exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hA) (g10_offset_ge hd ε)

theorem g10Price_pos : 0 < B₀ := zero_lt_one.trans_le (g10Price_ge hd ε h)

theorem g10_major (k : ℕ) :
    ((C₀^5)^(k+1))^2 * W₀^2 * M₀ ≤ B₀^(k+1) := by
  unfold g10Price
  rw [mul_pow, ← pow_mul A₀ 2 (k+1), mul_comm 2 (k+1), pow_mul A₀]
  refine mul_le_mul (geomPrice_lower hd ε h k) ?_ (Real.exp_pos _).le (sq_nonneg _)
  simpa only [pow_one] using
    pow_le_pow_right₀ (g10_offset_ge hd ε) (show 1 ≤ k+1 by omega)

theorem g10_pair_le : 2 * (P₀ + Q₀) ≤ W₀^2 := by
  have hP := g3first_nn d D₀ K₀
  have hQ := g3second_nn hd D₀ K₀
  have hb := D0.beta_pos hd h
  have hp : 1 ≤ poly hd ε := by
    unfold poly
    rw [add_assoc]
    exact le_add_of_nonneg_right (by positivity)
  have hle : Real.sqrt (2 * (P₀ + Q₀)) ≤ W₀ :=
    (le_mul_of_one_le_right (Real.sqrt_nonneg _) hp).trans
      ((le_max_right _ _).trans (le_max_right _ _))
  simpa only [Real.sq_sqrt (by positivity : 0 ≤ 2 * (P₀ + Q₀))]
    using pow_le_pow_left₀ (Real.sqrt_nonneg _) hle 2

theorem g10_ring_bound (k : ℕ) {X U Z E : ℝ}
    (hU : 0 ≤ U) (hZ : 0 ≤ Z) (hZE : Z ≤ 2 * E)
    (hx : X ≤ ((C₀^5)^(k+1))^2 * (P₀ * (1 + 2*U)^4 + Q₀) *
      M₀ * Z * dneg L₀ (γ₀ * δ₀ / (6 * S₀) * U)) :
    X ≤ B₀^(k+1) * (1 + 2*U)^4 * Real.exp (-(64 * β₀) * U) * E := by
  have hP := g3first_nn d D₀ K₀
  have hQ := g3second_nn hd D₀ K₀
  have hE : 0 ≤ E := by linarith only [hZ,hZE]
  have hp : P₀ * (1 + 2*U)^4 + Q₀ ≤ (P₀ + Q₀) * (1 + 2*U)^4 := by
    rw [add_mul]
    exact add_le_add le_rfl (le_mul_of_one_le_right hQ (one_le_pow₀ (by linarith)))
  have hh : dneg L₀ (γ₀ * δ₀ / (6 * S₀) * U) ≤ Real.exp (-(64 * β₀) * U) := by
    have hb : β₀ ≤ D0.gain hd ε / 64 := min_le_right _ _
    unfold D0.gain kappaGeo at hb
    unfold dneg
    rw [Real.exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_right hb hU]
  have ha := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (g10_pair_le hd ε h) (sq_nonneg ((C₀^5)^(k+1)))) (Real.exp_pos (γ₀ * R₀ * L₀)).le).trans
      (g10_major hd ε h k)
  apply hx.trans
  calc
    _ ≤ ((C₀^5)^(k+1))^2 * ((P₀ + Q₀) * (1 + 2*U)^4) * M₀ * (2 * E) *
          Real.exp (-(64 * β₀) * U) := by
      refine mul_le_mul ?_ hh (Real.exp_pos _).le (by positivity)
      refine mul_le_mul ?_ hZE hZ (by positivity)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp (sq_nonneg _))
        (Real.exp_pos _).le
    _ = (((C₀^5)^(k+1))^2 * (2 * (P₀ + Q₀)) * M₀) * (1 + 2*U)^4 *
          Real.exp (-(64 * β₀) * U) * E := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right ha (by positivity)) (Real.exp_pos _).le) hE

theorem g10_fore_scale (k : ℕ) :
    C₀^(2*(k+1)) * (2 * P₀) * F₀ ≤ (B₀^(k+1))^2 := by
  have hC : 1 ≤ C₀ := by linarith only [g4_ge d D₀ K₀]
  have hF := foreSq_nn hd ε h
  have hP := g3first_nn d D₀ K₀
  have hQ := g3second_nn hd D₀ K₀
  have hw : F₀ ≤ W₀^2 := by
    have hle : Real.sqrt F₀ ≤ W₀ := (le_max_left _ _).trans (le_max_right _ _)
    simpa only [Real.sq_sqrt hF] using pow_le_pow_left₀ (Real.sqrt_nonneg _) hle 2
  have hm : ((C₀^5)^(k+1))^2 * W₀^2 ≤ B₀^(k+1) :=
    (le_mul_of_one_le_right (mul_nonneg (sq_nonneg _) (sq_nonneg _))
      (g10_offset_ge hd ε)).trans (g10_major hd ε h k)
  have ha : C₀^(2*(k+1)) ≤ ((C₀^5)^(k+1))^2 := by
    rw [← pow_mul, ← pow_mul]
    exact pow_le_pow_right₀ hC (by omega)
  have hb : 2 * P₀ ≤ W₀^2 := by
    exact le_trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hQ) (by norm_num))
      (g10_pair_le hd ε h)
  have hc : W₀^2 ≤ B₀^(k+1) :=
    (le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ (one_le_pow₀ (one_le_pow₀ hC)))).trans hm
  rw [sq]
  exact mul_le_mul ((mul_le_mul ha hb (by positivity) (sq_nonneg _)).trans hm)
    (hw.trans hc) hF (pow_nonneg (g10Price_pos hd ε h).le _)

theorem g10_fore_bound (k : ℕ) {X U Z E : ℝ}
    (hU : 0 ≤ U) (hZ : 0 ≤ Z) (hZE : Z ≤ 2 * E)
    (hx : X^2 ≤ C₀^(2*(k+1)) * (P₀ * (1 + 2*U)^4) * Z *
      (F₀ * E) * dneg L₀ (γ₀ * U)) :
    X ≤ B₀^(k+1) * (1 + 2*U)^4 * Real.exp (-(64 * β₀) * U) * E := by
  have hE : 0 ≤ E := by linarith only [hZ,hZE]
  have hP := g3first_nn d D₀ K₀
  have hF := foreSq_nn hd ε h
  have hC : 0 ≤ C₀ := by linarith only [g4_ge d D₀ K₀]
  have hB := g10Price_pos hd ε h
  have hpoly : (1 + 2*U)^4 ≤ ((1 + 2*U)^4)^2 := by
    have hle : 1 ≤ (1 + 2*U)^4 := one_le_pow₀ (by linarith)
    rw [sq]
    exact le_mul_of_one_le_right (by positivity) hle
  have hh : dneg L₀ (γ₀ * U) ≤ Real.exp (-(64 * β₀) * U)^2 := by
    have hl : γ₀ * δ₀ * L₀ ≤ γ₀ * L₀ :=
      mul_le_mul_of_nonneg_right (mul_le_of_le_one_right gammaT_pos.le
        (by norm_num [c1G7,gammaT,CmT])) (log_pos_of_two_le hd).le
    have he : 128 * β₀ ≤ γ₀ * L₀ := by
      linarith only [hl,beta_gain hd ε h,D0.beta_pos hd h]
    unfold dneg
    rw [sq, ← Real.exp_add, Real.exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_right he hU]
  apply le_of_sq_le_sq _ (by positivity)
  apply hx.trans
  calc
    _ ≤ C₀^(2*(k+1)) * (P₀ * (1 + 2*U)^4) * (2 * E) * (F₀ * E) *
          Real.exp (-(64 * β₀) * U)^2 := by
      refine mul_le_mul ?_ hh (Real.exp_pos _).le (by positivity)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hZE (by positivity))
        (mul_nonneg hF hE)
    _ = (C₀^(2*(k+1)) * (2 * P₀) * F₀) * (1 + 2*U)^4 *
          Real.exp (-(64 * β₀) * U)^2 * E^2 := by ring
    _ ≤ _ := by
      rw [mul_pow _ E 2, mul_pow _ (Real.exp _) 2, mul_pow _ ((1 + 2*U)^4) 2]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul (g10_fore_scale hd ε h k) hpoly (by positivity) (sq_nonneg _))
          (sq_nonneg _)) (sq_nonneg _)

end CritFPTAS.CA1V2J.D0.Time
end
