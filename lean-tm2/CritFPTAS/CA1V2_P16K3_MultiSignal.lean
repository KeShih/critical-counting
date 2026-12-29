import CritFPTAS.CA1V2_P16K3_MultiCharge
import CritFPTAS.CA1V2_P16_alt_agy_OptGas

/-! A common correction weight for the three numerical channels.
Use the first moment of a forecast error, without requiring any
second moment of the undivided forecast. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.Multi.Signal
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SCProb Predict P16 P16K
open altAgy altAgy.W2 P16K.P3acx NormCX
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d) (w : Word d x.t)
  (η : D6.Sample (plan hd Q ε h) p x) (a : D7.Cover (plan hd Q ε h) p x)
local notation "L₀" => (plan hd Q ε h)
local notation "χ₀" => (SCB25.KBDTol.χ (D0.tolerance hd ε h))
local notation "s₀" => (D0.small hd ε)
local notation "t₀" => (D0.tube hd ε h)

local notation "R₀" => (D0.Link.gapRate hd ε)
local notation "δ₀" => (δK hd ε h)
local notation "F₀" => (V2CX.sites hd Q ε h p x w)

local notation "f₀" => (Stop.jointUnits hd Q ε h p x (shifted_mark hd) (shifted_slope hd))
local notation "E₀" => (scoreEOf hd Q ε h p x f₀ w η a)
local notation "T₀" => (Fin (x.t+1))

local notation "V₀" => (issued hd Q ε h p x w η)
local notation "D₀" => (D6.observed x L₀ p η)

def levels (j : Fin x.t) (s : Fin d) : ℝ :=
  ∑ r ∈ range (D4.depth x w j.val s), Real.exp ((D0.stops hd ε h).κ'' * (r : ℝ)) *
    |D6.incrementE x w L₀ D₀ (.inr (j.castSucc, s)) r|

local notation "Z₀" => (levels hd Q ε h p x w η)

def forecast (i : T₀) : ℝ :=
  if hi : i.val < x.t then ∑ s, Z₀ ⟨i.val,hi⟩ s else 0

local notation "T₁" => (forecast hd Q ε h p x w η)

theorem levels_nn (j : Fin x.t) (s : Fin d) : 0 ≤ Z₀ j s :=
  sum_nonneg fun _ _ => mul_nonneg (Real.exp_pos _).le (abs_nonneg _)

theorem forecast_nn (i : T₀) : 0 ≤ T₁ i := by
  unfold forecast
  split
  · exact sum_nonneg fun s _ => levels_nn hd Q ε h p x w η _ s
  · exact le_rfl

theorem forecast_at (j : Fin x.t) : T₁ j.castSucc = ∑ s, Z₀ j s := by
  unfold forecast
  rw [dif_pos (show j.castSucc.val < x.t from j.isLt)]
  rfl

theorem forecast_sum (hw : (x.P.bareRun w).isSome) : ∑ i, T₁ i ≤ 2 * E₀ := by
  rw [Fin.sum_univ_castSucc,show T₁ (Fin.last x.t) = 0 by simp [forecast], add_zero]
  simp_rw [forecast_at]
  exact (altAgy.sum_dir_incrementE_le_scoreE hd Q ε h p x w hw η a).trans
    (Stop.static_le_jointUnits hd Q ε h p x (shifted_mark hd) (shifted_slope hd) w η a)

def signal (i : T₀) : ℝ :=
  V₀ i / 4 + Real.sqrt (χ₀ / 4096 * T₁ i)

local notation "M₁" => (signal hd Q ε h p x w η)

theorem signal_pos (i : T₀) : 0 < M₁ i :=
  add_pos_of_pos_of_nonneg (div_pos (issued_pos hd Q ε h p x w η i) (by norm_num))
    (Real.sqrt_nonneg _)

theorem signal_sq (ht : 1 ≤ x.t) (hw : (x.P.bareRun w).isSome) :
    ∑ i, M₁ i ^ 2 ≤ χ₀ * E₀ / 512 := by
  have hχ := (D0.tolerance_pos hd ε h).1
  have hp : ∑ i, M₁ i ^ 2 ≤ ∑ i, (V₀ i ^ 2 / 8 + (χ₀ / 2048) * T₁ i) := by
    refine sum_le_sum fun i _ => ?_
    have hf := forecast_nn hd Q ε h p x w η i
    have he := Real.sq_sqrt (by positivity : 0 ≤ χ₀ / 4096 * T₁ i)
    unfold signal
    nlinarith only [he, sq_nonneg (V₀ i / 4 - Real.sqrt (χ₀ / 4096 * T₁ i))]
  rw [sum_add_distrib, ← sum_div, ← mul_sum] at hp
  have h1 := mul_le_mul_of_nonneg_left (forecast_sum hd Q ε h p x w η a hw) hχ.le
  linarith only [hp,h1,issued_sq hd Q ε h p x w η a ht hw]

def charge (i : T₀) : ℝ := Real.log (1 + M₁ i ^ 2)
def divisor (i : T₀) : ℝ := M₁ i * Real.sqrt (1 + M₁ i ^ 2)
local notation "H₁" => (charge hd Q ε h p x w η)
local notation "D₁" => (divisor hd Q ε h p x w η)

theorem charge_nn (i : T₀) : 0 ≤ H₁ i :=
  Real.log_nonneg (le_add_of_nonneg_right (sq_nonneg _))

theorem divisor_pos (i : T₀) : 0 < D₁ i :=
  mul_pos (signal_pos hd Q ε h p x w η i) (Real.sqrt_pos.mpr (by positivity))

theorem issued_le (i : T₀) : V₀ i ≤ 4 * D₁ i := by
  have hu : 1 ≤ Real.sqrt (1 + M₁ i ^ 2) := by
    rw [Real.one_le_sqrt]
    exact le_add_of_nonneg_right (sq_nonneg _)
  have hv : M₁ i ≤ D₁ i :=
    le_mul_of_one_le_right (signal_pos hd Q ε h p x w η i).le hu
  unfold signal at hv
  linarith only [hv, Real.sqrt_nonneg (χ₀ / 4096 * T₁ i)]

theorem forecast_le (i : T₀) : χ₀ / 4096 * T₁ i ≤ D₁ i := by
  have hp := signal_pos hd Q ε h p x w η i
  have hl : Real.sqrt (χ₀ / 4096 * T₁ i) ≤ M₁ i :=
    le_add_of_nonneg_left (div_nonneg (issued_pos hd Q ε h p x w η i).le (by norm_num))
  have hu : M₁ i ≤ Real.sqrt (1 + M₁ i ^ 2) := by
    rw [Real.le_sqrt hp.le (by positivity)]
    exact le_add_of_nonneg_left zero_le_one
  have hχ := (D0.tolerance_pos hd ε h).1
  have hf := forecast_nn hd Q ε h p x w η i
  rw [← Real.sq_sqrt (by positivity : 0 ≤ χ₀ / 4096 * T₁ i),sq]
  exact mul_le_mul hl (hl.trans hu) (Real.sqrt_nonneg _) hp.le

theorem divisor_bounds (i : T₀) :
    D₁ i ≤ Real.exp (H₁ i) ∧ D₁ i ≤ Real.exp (H₁ i) * M₁ i := by
  have hp := signal_pos hd Q ε h p x w η i
  have h1 : 1 ≤ 1 + M₁ i ^ 2 := le_add_of_nonneg_right (sq_nonneg _)
  have h2 := Real.sqrt_pos.mpr (lt_of_lt_of_le zero_lt_one h1)
  have hu := (Real.le_sqrt hp.le (by positivity : 0 ≤ 1 + M₁ i ^ 2)).mpr
    (le_add_of_nonneg_left zero_le_one)
  unfold divisor charge
  rw [Real.exp_log (by positivity)]
  constructor
  · exact (mul_le_mul_of_nonneg_right hu h2.le).trans_eq (Real.mul_self_sqrt (by positivity))
  · rw [mul_comm _ (M₁ i)]
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_iff.mpr ⟨by positivity, by rw [sq (1 + M₁ i ^ 2)]; exact le_mul_of_one_le_right (zero_le_one.trans h1) h1⟩) hp.le

def site : Site' x → ℝ := Sum.elim H₁ (fun _ => 0)
local notation "K₀" => (site hd Q ε h p x w η)

theorem site_nn (i : Site' x) : 0 ≤ K₀ i := by
  cases i
  · exact charge_nn hd Q ε h p x w η _
  · exact le_rfl

theorem site_sum (ht : 1 ≤ x.t) (hw : (x.P.bareRun w).isSome) :
    ∑ i, K₀ i ≤ χ₀ * E₀ / 256 := by
  simp only [Fintype.sum_sum_type, site, Sum.elim_inl, Sum.elim_inr, sum_const_zero, add_zero]
  have h1 : ∑ i, H₁ i ≤ ∑ i, M₁ i ^ 2 := by
    refine sum_le_sum fun i _ => ?_
    exact (Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + M₁ i ^ 2)).trans_eq (by ring)
  have hn := sum_nonneg (s := univ) fun i _ => sq_nonneg (M₁ i)
  linarith only [h1, hn, signal_sq hd Q ε h p x w η a ht hw]

end CritFPTAS.CA1V2J.P16.P16K3.Multi.Signal
end
