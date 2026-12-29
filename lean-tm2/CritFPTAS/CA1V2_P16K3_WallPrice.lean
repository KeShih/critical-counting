import CritFPTAS.CA1V2_P16K3_WallPrefix
import CritFPTAS.CA1V2_P16K3_ReqDarkPick

/-! Wall prices include the allowance for incoming children.
The constants are fixed before choosing a quadrature or an input. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.ReqWall
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SCProb Predict P16 P16K SC.Words
open altAgy altAgy.W2 altAgyR2 ConcreteD ReqRead
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 4096

variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d) (w : Word d x.t)
  (η : D6.Sample (plan hd Q ε h) p x) (a : D7.Cover (plan hd Q ε h) p x)
  (v : ℂ)
local notation "L₀" => (plan hd Q ε h)
local notation "s₀" => (D0.small hd ε)
local notation "r₀" => (D0.tube hd ε h)
local notation "α₀" => (D0.Link.alpha hd ε h)
local notation "σ₀" => (s₀ / 65536)
local notation "H₀" => (ReqStop.charge hd Q ε h p x w η α₀)
local notation "W₀" => (partW hd Q ε h p x w η a v H₀)
local notation "K₀" => (edgeCap hd Q ε h p x w)
local notation "F₀" => (canonPart L₀ p)
local notation "P₀" => (ReqStop.prefixPrice hd Q ε h p x w η α₀)
local notation "S₀" => (ReqSelf.stamp hd Q ε h p x w η)


def markRate := max 4 (altCore.cperm hd ε h)
def portSize {t : ℕ} (u : CanonPart d t) : ℕ :=
  u.core.recd.base.term.span + u.core.recd.base.Gst + 1

def price (u : CanonPart d x.t) : ℝ :=
  Real.exp 1 * markRate hd ε h ^ degTotal u.core.intrinsic *
    ReqDark.tilt hd Q ε h x u *
    nodeWeight W₀ (fun e _ => K₀ e) (S₀ u) *
    Real.exp (2 * σ₀ * (ReqRole.g L₀ (ReqRole.primary u)).card + σ₀ * portSize u)

theorem markRate_pos : 0 < markRate hd ε h :=
  lt_of_lt_of_le (by norm_num) (le_max_left _ _)

theorem price_nn (u : CanonPart d x.t) : 0 ≤ price hd Q ε h p x w η a v u := by
  have hn : 0 ≤ nodeWeight W₀ (fun e _ => K₀ e) (S₀ u) :=
    nodeWeight_nonneg (partW_nn hd Q ε h p x w η a v H₀)
      (fun e _ => edgeCap_nn hd Q ε h p x w e) _
  have hB := markRate_pos hd ε h
  unfold price ReqDark.tilt
  positivity

def unitPrice : ℝ :=
  markRate hd ε h * (3 * replayUnit d) *
    Real.exp (1 + s₀ * (100*(((D0.layout hd ε).g:ℝ)+1) + (((D0.layout hd ε).g:ℝ)+4) + 1))

def stopBound : ℝ :=
  max 1 (D0.Link.mass hd ε h + ReqRead.Kernel.stopChange hd ε h)

def growth : ℝ :=
  unitPrice hd ε h * base d (D0.layout hd ε).g s₀ * stopBound hd ε h ^ 2

def Cwall : ℝ :=
  2 * cPiB25 d * growth hd ε h * ((1 - Real.exp (-(s₀ / 16)))⁻¹)^2

def wallCap : ℝ := (2 * growth hd ε h)⁻¹

theorem unitPrice_pos : 0 < unitPrice hd ε h := by
  have h₁ := markRate_pos hd ε h
  have h₂ := replayUnit_pos d
  unfold unitPrice
  positivity

theorem stopBound_one : 1 ≤ stopBound hd ε h := le_max_left _ _

theorem growth_pos : 0 < growth hd ε h := by
  have h₁ := unitPrice_pos hd ε h
  have h₂ := lt_of_lt_of_le zero_lt_one (base_one d (D0.layout hd ε).g s₀)
  have h₃ := lt_of_lt_of_le zero_lt_one (stopBound_one hd ε h)
  unfold growth
  positivity

theorem Cwall_nn : 0 ≤ Cwall hd ε h := by
  have h₁ := cPiB25_nonneg d
  have h₂ := growth_pos hd ε h
  unfold Cwall
  positivity

theorem wallCap_pos : 0 < wallCap hd ε h :=
  inv_pos.mpr (mul_pos zero_lt_two (growth_pos hd ε h))

theorem growth_small (ht : r₀ ≤ wallCap hd ε h) :
    growth hd ε h * r₀ ≤ 1 / 2 := by
  have hp := mul_pos zero_lt_two (growth_pos hd ε h)
  have hb := mul_le_mul_of_nonneg_right ht hp.le
  rw [wallCap,inv_mul_cancel₀ hp.ne'] at hb
  linarith only [hb]

end CritFPTAS.CA1V2J.P16.P16K3.ReqWall
end
