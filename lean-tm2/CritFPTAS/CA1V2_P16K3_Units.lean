import CritFPTAS.CA1V2_P16_alt_agy_EuFull
import CritFPTAS.CA1V2_P16K2_T3

/-! One score covers the permanent-site estimate and both shifted high-level sums.
Averaging preserves the exponential moment at the original D0 constants. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3
open Finset AH SCB25 CA2 ReadoutAsm SC.Phi Predict altAgy altAgy.W2 P16K
set_option autoImplicit false
set_option maxHeartbeats 450000

variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d)

theorem t3 : P16K2.T3 hd ε h := by
  rw [P16K2.T3, ← P16K2.D0Text8.sigCapD0_eq, ← P16K2.D0Text8.loadCapD0_eq]
  exact le_min_iff.mp (D0.tube_le_sig_load hd ε h)

theorem shifted_mark : D0.markLoss hd ≤ ShiftedN15.δcapSh hd :=
  D0.markLoss_le_shiftedMarkCap hd

theorem shifted_slope : M_sh hd = D0.stopSlope hd :=
  max_eq_left (D0.shiftedSlope_le hd)

local notation "L₀" => (plan hd Q ε h)
local notation "A₁" => (euStatic hd Q ε h p x)
local notation "B₁" => (euFull hd Q ε h p x (shifted_mark hd))

def units : Predict.Units hd Q ε h p x :=
  fun w a q => (A₁ w a q + B₁ w a q) / 2

local notation "U₁" => (units hd Q ε h p x)

theorem units_nonneg : Predict.Nonneg hd Q ε h p x U₁ :=
  fun b a q => div_nonneg (add_nonneg (euStatic_nonneg hd Q ε h p x b a q)
    (euFull_nonneg hd Q ε h p x (shifted_mark hd) b a q)) (by norm_num)

theorem units_paid (ht : 1 ≤ x.t) : Predict.Paid hd Q ε h p x U₁ := by
  intro b hb τ a
  let μ := SCB26.jointLaw2 (D6.Grid L₀ p x) (D7.PS x) (D6.hidden x L₀ p).toV2 τ
  have hμ : ∀ s, 0 ≤ μ s :=
    (SCB26.N.jointLaw2_facts hd x.V (D6.Grid L₀ p x) (D7.PS x) (D6.hidden x L₀ p).toV2 τ).1.1
  let W (f : Predict.Units hd Q ε h p x) (s : Finset x.V × Finset x.V) :=
    μ s * Real.exp ((D0.u7 hd ε h).choose * Predict.pay hd Q ε h p x f b s τ a)
  have hw (s : Finset x.V × Finset x.V) : W U₁ s ≤ (W A₁ s + W B₁ s) / 2 := by
    dsimp only [W]
    rw [← mul_add, mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (hμ s)
    have he := convexOn_exp.2
      (Set.mem_univ ((D0.u7 hd ε h).choose * Predict.pay hd Q ε h p x A₁ b s τ a))
      (Set.mem_univ ((D0.u7 hd ε h).choose * Predict.pay hd Q ε h p x B₁ b s τ a))
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
    simp only [smul_eq_mul, Predict.pay, units] at he ⊢
    convert he using 1
    · congr 1
      ring
    · ring
  change ∑ s, W U₁ s ≤ _
  refine (sum_le_sum (s := univ) (fun s _ => hw s)).trans ?_
  rw [← sum_div, sum_add_distrib]
  dsimp only [W, μ]
  linarith only [euStatic_paid hd Q ε h p x ht b hb τ a,
    euFull_paid hd Q ε h p x (shifted_mark hd) ht b hb τ a]

variable (w : Word d x.t) (η : D6.Sample (plan hd Q ε h) p x) (a : D7.Cover (plan hd Q ε h) p x)

theorem static_le_units :
    scoreE hd Q ε h p x w η a ≤ 2 * scoreEOf hd Q ε h p x U₁ w η a := by
  refine scoreEOf_mono hd ε h Q p x (f₁ := A₁) (by norm_num : (1:ℝ) ≤ 2) ?_ w η a
  intro b B q
  unfold units
  linarith only [euFull_nonneg hd Q ε h p x (shifted_mark hd) b B q]

theorem full_le_units :
    scoreEFull hd Q ε h p x (shifted_mark hd) w η a ≤ 2 * scoreEOf hd Q ε h p x U₁ w η a := by
  refine scoreEOf_mono hd ε h Q p x (f₁ := B₁) (by norm_num : (1:ℝ) ≤ 2) ?_ w η a
  intro b B q
  unfold units
  linarith only [euStatic_nonneg hd Q ε h p x b B q]

end CritFPTAS.CA1V2J.P16.P16K3
