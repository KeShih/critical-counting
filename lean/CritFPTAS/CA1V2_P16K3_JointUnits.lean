import CritFPTAS.CA1V2_P16K3_StopPaid
import CritFPTAS.CA1V2_P16K3_Units

/-! A common score for optional links, the permanent sites and the shifted bounds. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.Stop
open Finset AH SCB25 CA2 ReadoutAsm SC.Phi Predict altAgy altAgy.W2 P16K altAgy.ShiftedN15
set_option autoImplicit false
set_option maxHeartbeats 450000

variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d)

variable (hδ : D0.markLoss hd ≤ δcapSh hd) (hM : M_sh hd = D0.stopSlope hd)

local notation "L₀" => (plan hd Q ε h)
local notation "A₁" => (euStatic hd Q ε h p x)
local notation "B₁" => (stopUnit hd Q ε h p x hδ hM)

def jointUnits : Predict.Units hd Q ε h p x :=
  fun w a q => (A₁ w a q + B₁ w a q) / 2

local notation "U₁" => (jointUnits hd Q ε h p x hδ hM)

theorem jointUnits_nonneg : Predict.Nonneg hd Q ε h p x U₁ :=
  fun b a q => div_nonneg (add_nonneg (euStatic_nonneg hd Q ε h p x b a q)
    (stopUnit_nn hd Q ε h p x hδ hM b a q)) (by norm_num)

theorem jointUnits_paid (ht : 1 ≤ x.t) : Predict.Paid hd Q ε h p x U₁ := by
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
    simp only [smul_eq_mul, Predict.pay, jointUnits] at he ⊢
    convert he using 1
    · congr 1
      ring
    · ring
  change ∑ s, W U₁ s ≤ _
  refine (sum_le_sum (s := univ) (fun s _ => hw s)).trans ?_
  rw [← sum_div, sum_add_distrib]
  dsimp only [W, μ]
  linarith only [euStatic_paid hd Q ε h p x ht b hb τ a,
    stopUnit_paid hd Q ε h p x hδ hM ht b hb τ a]

variable (w : Word d x.t) (η : D6.Sample (plan hd Q ε h) p x) (a : D7.Cover (plan hd Q ε h) p x)

theorem static_le_jointUnits :
    scoreE hd Q ε h p x w η a ≤ 2 * scoreEOf hd Q ε h p x U₁ w η a := by
  refine scoreEOf_mono hd ε h Q p x (f₁ := A₁) (by norm_num : (1:ℝ) ≤ 2) ?_ w η a
  intro b B q
  unfold jointUnits
  linarith only [stopUnit_nn hd Q ε h p x hδ hM b B q]

theorem stop_le_jointUnits :
    scoreEOf hd Q ε h p x B₁ w η a ≤ 2 * scoreEOf hd Q ε h p x U₁ w η a := by
  refine scoreEOf_mono hd ε h Q p x (f₁ := B₁) (by norm_num : (1:ℝ) ≤ 2) ?_ w η a
  intro b B q
  unfold jointUnits
  linarith only [euStatic_nonneg hd Q ε h p x b B q]

theorem units_le_jointUnits :
    scoreEOf hd Q ε h p x (units hd Q ε h p x) w η a ≤
      2 * scoreEOf hd Q ε h p x U₁ w η a := by
  refine scoreEOf_mono hd ε h Q p x (f₁ := units hd Q ε h p x)
    (by norm_num : (1:ℝ) ≤ 2) ?_ w η a
  intro b B q
  have hfull : euFull hd Q ε h p x hδ b B q ≤ 2 * B₁ b B q :=
    mixUnits_ge_left hd ε h Q p x (cLow_pos hd ε h hδ hM) (CLow_nn hd ε h hδ hM)
      (lowUnit_nn hd Q ε h p x hδ hM) b B q
  change (A₁ b B q + euFull hd Q ε h p x hδ b B q) / 2 ≤ 2 * ((A₁ b B q + B₁ b B q) / 2)
  linarith only [hfull, euStatic_nonneg hd Q ε h p x b B q]

end CritFPTAS.CA1V2J.P16.P16K3.Stop
