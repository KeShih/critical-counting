import CritFPTAS.CA1V2_P16K3_LinkBudget
import CritFPTAS.CA1V2_P16K3_ShortMenu
import CritFPTAS.CA1V2_P16K3_ELog
import CritFPTAS.CA1V2_P16K3_JointUnits

/-! A common issuer charge for stopped links and short corrections. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.Multi
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SCProb Predict P16 P16K
open altAgy altAgy.W2 P16K.P3acx NormCX LinkSum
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
local notation "B₀" => (D0.Link.budget hd ε h)
local notation "C₀" => (MarkerScale.coef hd ε h)

def scale : ℝ := Real.sqrt (χ₀ / (512 * (B₀ + C₀)))

local notation "α₀" => (scale hd ε h)
local notation "M₀" => (Stop.marker hd Q ε h p x (shifted_mark hd) (shifted_slope hd) w η α₀)

local notation "U₀" => (ShortForm.screenAt hd Q ε h p x w η)

theorem scale_budget_pos : 0 < B₀ := by
  rw [← (stop_constants hd ε h (shifted_mark hd) (shifted_slope hd)).2]
  exact Stop.budget_pos hd ε h (shifted_mark hd) (shifted_slope hd)

theorem scale_pos : 0 < α₀ := by
  have hχ := (D0.tolerance_pos hd ε h).1
  have hb := scale_budget_pos hd ε h
  have hc := MarkerScale.coef_pos hd ε h
  unfold scale
  positivity

def issued (i : T₀) : ℝ := M₀ i + α₀ * U₀ i
local notation "V₀" => (issued hd Q ε h p x w η)

theorem issued_pos (i : T₀) : 0 < V₀ i :=
  add_pos_of_pos_of_nonneg
    (Stop.marker_pos hd Q ε h p x (shifted_mark hd) (shifted_slope hd) w η α₀
      (scale_pos hd ε h) i)
    (mul_nonneg (scale_pos hd ε h).le (ShortForm.screenAt_nn hd Q ε h p x w η i))

theorem issued_sq (ht : 1 ≤ x.t) (hw : (x.P.bareRun w).isSome) :
    ∑ i, V₀ i ^ 2 ≤ χ₀ * E₀ / 128 := by
  have hχ := (D0.tolerance_pos hd ε h).1
  have hb := scale_budget_pos hd ε h
  have hc := MarkerScale.coef_pos hd ε h
  have hm := Stop.marker_sq hd Q ε h p x (shifted_mark hd) (shifted_slope hd) w η α₀ a
  rw [(stop_constants hd ε h (shifted_mark hd) (shifted_slope hd)).2] at hm
  have hM := hm.trans (mul_le_mul_of_nonneg_left
    (Stop.stop_le_jointUnits hd Q ε h p x (shifted_mark hd) (shifted_slope hd) w η a)
    (mul_nonneg (sq_nonneg _) hb.le))
  have hU := (ShortForm.screenAt_sq_sum hd Q ε h p x w η a ht hw).trans
    (mul_le_mul_of_nonneg_left
      (Stop.units_le_jointUnits hd Q ε h p x (shifted_mark hd) (shifted_slope hd) w η a) hc.le)
  have hsum : ∑ i, V₀ i ^ 2 ≤ ∑ i, (2 * M₀ i ^ 2 + (2 * α₀ ^ 2) * U₀ i ^ 2) := by
    refine sum_le_sum fun i _ => ?_
    unfold issued
    nlinarith only [sq_nonneg (M₀ i - α₀ * U₀ i)]
  rw [sum_add_distrib, ← mul_sum, ← mul_sum] at hsum
  refine (hsum.trans (add_le_add
    (mul_le_mul_of_nonneg_left hM (by norm_num : (0:ℝ) ≤ 2))
    (mul_le_mul_of_nonneg_left hU (by positivity : 0 ≤ 2 * α₀ ^ 2)))).trans_eq ?_
  unfold scale
  rw [Real.sq_sqrt (by positivity)]
  have hd' : 0 < B₀ + C₀ := add_pos hb hc
  field_simp
  ring

def charge (i : T₀) : ℝ := Real.log (1 + V₀ i ^ 2) / 2
local notation "H₀" => (charge hd Q ε h p x w η)

theorem charge_nn (i : T₀) : 0 ≤ H₀ i :=
  div_nonneg (Real.log_nonneg (le_add_of_nonneg_right (sq_nonneg _))) (by norm_num)

theorem issued_le (i : T₀) : V₀ i ≤ Real.exp (H₀ i) := by
  refine le_of_sq_le_sq ?_ (Real.exp_pos _).le
  rw [sq (Real.exp _), ← Real.exp_add, charge, add_halves, Real.exp_log (by positivity)]
  exact le_add_of_nonneg_left zero_le_one

def site : Site' x → ℝ := Sum.elim H₀ (fun _ => 0)
local notation "K₀" => (site hd Q ε h p x w η)

theorem site_nn (i : Site' x) : 0 ≤ K₀ i := by
  cases i
  · exact charge_nn hd Q ε h p x w η _
  · exact le_rfl

theorem site_sum (ht : 1 ≤ x.t) (hw : (x.P.bareRun w).isSome) :
    ∑ i, K₀ i ≤ χ₀ * E₀ / 256 := by
  simp only [Fintype.sum_sum_type, site, Sum.elim_inl, Sum.elim_inr, sum_const_zero, add_zero]
  have hp : ∑ i, H₀ i ≤ ∑ i, V₀ i ^ 2 / 2 := by
    refine sum_le_sum fun i _ => div_le_div_of_nonneg_right ?_ (by norm_num)
    exact (Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + V₀ i ^ 2)).trans_eq (by ring)
  rw [← sum_div] at hp
  linarith only [hp, issued_sq hd Q ε h p x w η a ht hw]

local notation "Γ" => (CutOptComp hd Q ε h p x w)
local notation "R₁" => (atRadius hd Q ε h p x w η a)
local notation "b₁" => (χ₀ * E₀ / 128)

/-- Retain one issuer in each corrected component. Its remaining
discounted cost only enters a square test. -/
theorem one_issuer (ht : 1 ≤ x.t) (hw : (x.P.bareRun w).isSome)
    (S : Finset Γ) (j : Γ → T₀) (v : Γ → ℝ)
    (hp : ∀ c ∈ S, Split.discounted F₀ R₁ δ₀ K₀ c ≤ V₀ (j c) * v c)
    (hs : ∑ i, (∑ c ∈ S.filter (fun c => j c = i), v c) ^ 2 ≤ b₁) :
    ∑ c ∈ S, Real.log (1 + Split.discounted F₀ R₁ δ₀ K₀ c) ≤ b₁ := by
  let L (i : T₀) := ∑ c ∈ S.filter (fun c => j c = i), v c
  have hR (c : Γ) : 0 ≤ R₁ c := by
    have := D0.tube_pos hd ε h
    unfold atRadius
    positivity
  have h1 : (∑ c ∈ S, V₀ (j c) * v c) = ∑ i, V₀ i * L i := by
    rw [← sum_fiberwise_of_maps_to (s := S) (t := univ) (g := j)
      (fun _ _ => mem_univ _)]
    refine sum_congr rfl fun i _ => ?_
    unfold L
    rw [mul_sum]
    exact sum_congr rfl fun c hc => by rw [(mem_filter.mp hc).2]
  refine le_trans (b := ∑ c ∈ S, V₀ (j c) * v c) ?_ ?_
  · refine sum_le_sum fun c hc => ?_
    have hn := Split.discounted_nn F₀ R₁ δ₀ hR K₀ c
    refine (Real.log_le_sub_one_of_pos (add_pos_of_pos_of_nonneg one_pos hn)).trans ?_
    rw [add_comm, add_sub_cancel_right]
    exact hp c hc
  rw [h1]
  have hh : (∑ i, V₀ i * L i) ≤ ∑ i, (V₀ i ^ 2 + L i ^ 2) / 2 := by
    refine sum_le_sum fun i _ => ?_
    nlinarith only [sq_nonneg (V₀ i - L i)]
  rw [← sum_div, sum_add_distrib] at hh
  change ∑ i, L i ^ 2 ≤ b₁ at hs
  linarith only [hh, hs, issued_sq hd Q ε h p x w η a ht hw]

end CritFPTAS.CA1V2J.P16.P16K3.Multi
end
