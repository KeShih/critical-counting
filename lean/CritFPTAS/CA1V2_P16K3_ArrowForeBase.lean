import CritFPTAS.CA1V2_P16K3_MultiSignal
import CritFPTAS.CA1V2_P16K3_LinkTransfer
import CritFPTAS.CA1V2_P16K3_ETiltCap

/-! At each pivot the predictable terms are paid in the second moment.
Dividing error terms by the common signal reduces them to a first moment. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.Arrow.ForeBound
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words P16 altAgy altAgy.W2
open P16K P16K.P3acx NormCX Multi.Signal
open private LinkForm.terminal_predictable LinkForm.menu_sum LinkForm.terminal_error
    LinkForm.errorSlot from CritFPTAS.CA1V2_P16K3_LinkTransfer
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 225000
set_option maxRecDepth 4096

variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
    (p : Par) (x : Instc d) (w : Word d x.t)
    (η : D6.Sample (plan hd Q ε h) p x) (a : D7.Cover (plan hd Q ε h) p x)
local notation "L₀" => (plan hd Q ε h)
local notation "χ₀" => (SCB25.KBDTol.χ (D0.tolerance hd ε h))
local notation "ν₀" => (D0.tube hd ε h)
local notation "E₀" => (scoreEOf hd Q ε h p x
  (Stop.jointUnits hd Q ε h p x (shifted_mark hd) (shifted_slope hd)) w η a)
local notation "D₀" => (Multi.Signal.divisor hd Q ε h p x w η)
local notation "T₀" => (Multi.Signal.forecast hd Q ε h p x w η)
local notation "P₀" => (PredSq.profile hd Q ε h p x w η)
local notation "N₀" => ((d : ℝ) * D0.forecastN16 hd ε h)
local notation "F₀" => (LinkForm.terminalF hd Q ε h p x w η)

def corrected (j : Fin x.t) (s : Fin d) (t : CTerm) : ℝ :=
  F₀ j s t * (if ∃ r, t = .n16E r then (D₀ j.castSucc)⁻¹ else 1)
local notation "Z₀" => (corrected hd Q ε h p x w η)

def V (j : Fin x.t) : ℝ := ∑ s, ∑ t ∈ LinkForm.menu x w j s, Z₀ j s t
local notation "V₀" => (V hd Q ε h p x w η)

theorem corrected_nn (j : Fin x.t) (s : Fin d) (t : CTerm) : 0 ≤ Z₀ j s t := by
  unfold corrected
  refine mul_nonneg (LinkForm.terminalF_nonneg hd Q ε h p x w η j s t) ?_
  split
  · exact inv_nonneg.mpr (divisor_pos hd Q ε h p x w η _).le
  · exact zero_le_one

theorem V_nn (j : Fin x.t) : 0 ≤ V₀ j :=
  sum_nonneg fun s _ => sum_nonneg fun t _ => corrected_nn hd Q ε h p x w η j s t

private theorem slot_le (ht : 1 ≤ x.t) (hw : (x.P.bareRun w).isSome) (j : Fin x.t)
    (s : Fin d) :
    ∑ t ∈ LinkForm.menu x w j s, Z₀ j s t ≤
      D0.forecastN16 hd ε h * P₀ j +
      Real.exp ν₀ * levels hd Q ε h p x w η j s * (D₀ j.castSucc)⁻¹ := by
  have hstat : Z₀ j s .static = F₀ j s .static := by simp [corrected]
  have hA (r) : Z₀ j s (.n16A r) = F₀ j s (.n16A r) := by simp [corrected]
  have hE (r) : Z₀ j s (.n16E r) = F₀ j s (.n16E r) * (D₀ j.castSucc)⁻¹ := by
    rw [corrected, if_pos ⟨r,rfl⟩]
  rw [LinkForm.menu_sum, hstat]
  simp_rw [hA,hE]
  rw [← Finset.sum_mul]
  refine add_le_add ((LinkForm.terminal_predictable hd Q ε h p x w η ht hw j s).trans ?_) ?_
  · exact mul_le_mul_of_nonneg_right (ETilt.n16_le hd ε h).2
      (PredSq.profile_nn hd Q ε h p x w η j)
  · exact mul_le_mul_of_nonneg_right (LinkForm.terminal_error hd Q ε h p x w η j s)
      (inv_nonneg.mpr (divisor_pos hd Q ε h p x w η _).le)

theorem V_le (ht : 1 ≤ x.t) (hw : (x.P.bareRun w).isSome) (j : Fin x.t) :
    V₀ j ≤ N₀ * P₀ j + Real.exp ν₀ * (T₀ j.castSucc / D₀ j.castSucc) := by
  refine (sum_le_sum fun s _ => slot_le hd Q ε h p x w η ht hw j s).trans_eq ?_
  rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← Finset.sum_mul, ← Finset.mul_sum, forecast_at]
  rw [div_eq_mul_inv, mul_assoc, mul_assoc]

end CritFPTAS.CA1V2J.P16.P16K3.Arrow.ForeBound
