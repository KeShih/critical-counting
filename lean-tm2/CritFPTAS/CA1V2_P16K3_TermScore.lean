import CritFPTAS.CA1V2_P16_alt_agy_EuFull

/-! A common normalizer for all terminal (U2) corrections issued
from a given booked row. It charges a slot once, for all possible
trajectory sizes and all truncation depths. -/

noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.Terminal
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words ConcreteD
open P16 altAgy altAgy.ShiftedN15 SCStops
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 4096

section Rates
variable {d : ℕ} (hd : 2 ≤ d) (ε : ℝ) (h : 0 < ε)

theorem early_small (hδ : D0.markLoss hd ≤ δcapSh hd) (hM : M_sh hd = D0.stopSlope hd) :
    D0.early hd ε ≤ κ₁_sh hd / 64 := by
  have h1 : D0.early hd ε ≤ Real.log d / (64 * ConcreteCA1.L.CmT * (D0.stopSlope hd : ℝ)) :=
    (min_le_right _ _).trans (min_le_left _ _)
  have hd1 : (1:ℝ) ≤ (d:ℝ) := by exact_mod_cast (by omega : 1 ≤ d)
  have h2 : 8 * Real.log d ≤ 4 * Cg_sh hd := by
    have ha := Real.log_nonneg (by linarith : (1:ℝ) ≤ (d:ℝ)+1)
    have hb := Real.log_nonneg (by linarith : (1:ℝ) ≤ (d:ℝ)+2)
    unfold Cg_sh
    linarith
  have h3 := h2.trans (four_Cg_le_M_sh_κ hd hδ)
  rw [hM] at h3
  have h4 := D0.stopSlope_pos hd
  have h5 := κ_sh_pos hd hδ
  apply h1.trans
  unfold κ₁_sh
  norm_num [ConcreteCA1.L.CmT]
  apply (div_le_iff₀ (by positivity)).mpr
  nlinarith only [h3, mul_pos h4 h5]

theorem dlo_price_nonneg : 0 ≤ C_dloLow hd ε h :=
  mul_nonneg (mul_nonneg
    (SCStops.Sys.u3_low 3 (D0.stopSlope hd) (Nst_sh hd ε) (D0.beta hd ε)
      (D0.upperB hd ε) (D0.count5 hd ε).choose
      (D0.beta_pos hd h).le (D0.upperB_lt hd h) (D0.count5 hd ε).choose_spec.1).choose_spec.1
    (WtB_nonneg (D0.small_pos hd h) _)) (D0.envelope_pos hd ε h).le

def screenPrice (hδ : D0.markLoss hd ≤ δcapSh hd) : ℝ :=
  4 * C_dloLow hd ε h + C_termHi hd ε h hδ

theorem screenPrice_pos (hδ : D0.markLoss hd ≤ δcapSh hd) : 0 < screenPrice hd ε h hδ :=
  add_pos_of_nonneg_of_pos (mul_nonneg (by norm_num) (dlo_price_nonneg hd ε h)) (C_termHi_pos hd ε h hδ)

end Rates

variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d) (w : Word d x.t) (η : D6.Sample (plan hd Q ε h) p x)
local notation "L₀" => (plan hd Q ε h)
local notation "s₀" => (D6.Draw.status (D6.observed x L₀ p η))
local notation "α₀" => (auxSrc hd Q ε h x w s₀)
set_option quotPrecheck false in
local notation "X₀" => (shSys hd Q ε h x (D0.layout hd ε).Dc (x.t + 2 * Fintype.card x.V + 4) w s₀)
set_option quotPrecheck false in
local notation "lo₀" => ((X₀).dlo 3 (D0.stopSlope hd) (Nst_sh hd ε) (D0.beta hd ε))
set_option quotPrecheck false in
local notation "hi₀" => ((X₀).hiSq 3 (M_sh hd) (Nst_sh hd ε) (κ₁_sh hd))
local notation "σ₀" => (Prod.fst η, Prod.fst (Prod.snd η))

def screen (i : (α₀).ι) : ℝ := Real.sqrt (lo₀ i ^ 2 + hi₀ i σ₀)
local notation "E₀" => (screen hd Q ε h p x w η)
theorem screen_nonneg (i : (α₀).ι) : 0 ≤ E₀ i := Real.sqrt_nonneg _
theorem screen_sq (i : (α₀).ι) : E₀ i ^ 2 = lo₀ i ^ 2 + hi₀ i σ₀ :=
  Real.sq_sqrt (add_nonneg (sq_nonneg _) ((X₀).hiSq_nonneg _ _ _ _ _ _))
theorem screen_lo (i : (α₀).ι) : lo₀ i ≤ E₀ i :=
  (le_abs_self _).trans ((le_of_eq (Real.sqrt_sq_eq_abs _).symm).trans
    (Real.sqrt_le_sqrt (le_add_of_nonneg_right ((X₀).hiSq_nonneg _ _ _ _ _ _))))
theorem screen_hi (i : (α₀).ι) : Real.sqrt (hi₀ i σ₀) ≤ E₀ i :=
  Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))

theorem screen_budget (hδ : D0.markLoss hd ≤ δcapSh hd) (ht : 1 ≤ x.t)
    (hw : (x.P.bareRun w).isSome) (a : D7.Cover L₀ p x) :
    ∑ i : (α₀).ι, Real.exp (-(D0.small hd ε * (i.1.len : ℝ))) * E₀ i ^ 2 ≤
      screenPrice hd ε h hδ * scoreEFull hd Q ε h p x hδ w η a := by
  simp_rw [screen_sq, mul_add]
  rw [sum_add_distrib]
  have hl := aux_dlo_sq_sum_le_scoreE hd Q ε h p x ht w hw η a (x.t + 2 * Fintype.card x.V + 4)
  have hh := term_hiSq_sum_le_scoreEFull hd Q ε h p x hδ w η a
  have hs := mul_le_mul_of_nonneg_left (scoreE_le_four_scoreEFull hd Q ε h p x hδ w η a)
    (dlo_price_nonneg hd ε h)
  refine (add_le_add (hl.trans hs) hh).trans (le_of_eq ?_)
  unfold screenPrice
  ring

/-- Division by this number leaves at most the inverse scale and the opposite span tilt. -/
def normalizer (b : ℝ) (i : (α₀).ι) : ℝ :=
  max 1 (b * Real.exp (-(D0.small hd ε * (i.1.len : ℝ)) / 2) * E₀ i)

local notation "b₀" => (normalizer hd Q ε h p x w η)

theorem normalizer_pos (b : ℝ) (i : (α₀).ι) : 0 < b₀ b i :=
  zero_lt_one.trans_le (le_max_left _ _)

theorem normalizer_dom {b : ℝ} (hb : 0 < b) (i : (α₀).ι) :
    E₀ i / b₀ b i ≤ Real.exp (D0.small hd ε * (i.1.len : ℝ) / 2) / b := by
  have hx := normalizer_pos hd Q ε h p x w η b i
  rw [div_le_div_iff₀ hx hb]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
    (le_max_right 1 (b * Real.exp (-(D0.small hd ε * (i.1.len : ℝ)) / 2) * E₀ i))
    (Real.exp_pos _).le)
  rw [neg_div, Real.exp_neg]
  field_simp

theorem log_normalizer_le (b : ℝ) (i : (α₀).ι) :
    Real.log (b₀ b i) ≤ b ^ 2 * (Real.exp (-(D0.small hd ε * (i.1.len : ℝ))) * E₀ i ^ 2) := by
  let x₀ := -(D0.small hd ε * (i.1.len : ℝ))
  let y := b * Real.exp (x₀ / 2) * E₀ i
  have hy : y ^ 2 = b ^ 2 * (Real.exp x₀ * E₀ i ^ 2) := by
    unfold y
    rw [mul_pow, mul_pow, sq (Real.exp _), ← Real.exp_add, add_halves]
    ring
  change Real.log (max 1 y) ≤ b^2 * (Real.exp x₀ * E₀ i ^ 2)
  rw [← hy]
  rcases le_total y 1 with hy1 | hy1
  · rw [max_eq_left hy1, Real.log_one]
    exact sq_nonneg _
  · rw [max_eq_right hy1]
    exact (Real.log_le_sub_one_of_pos (zero_lt_one.trans_le hy1)).trans (by nlinarith [sq_nonneg (y-1)])

theorem log_budget (hδ : D0.markLoss hd ≤ δcapSh hd) (ht : 1 ≤ x.t)
    (hw : (x.P.bareRun w).isSome) (a : D7.Cover L₀ p x) (b : ℝ) :
    ∑ i : (α₀).ι, Real.log (b₀ b i) ≤
      b ^ 2 * screenPrice hd ε h hδ * scoreEFull hd Q ε h p x hδ w η a := by
  rw [mul_assoc]
  refine (sum_le_sum (fun i _ => log_normalizer_le hd Q ε h p x w η b i)).trans ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (screen_budget hd Q ε h p x w η hδ ht hw a) (sq_nonneg _)

end CritFPTAS.CA1V2J.P16.P16K3.Terminal
end
