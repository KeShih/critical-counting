import CritFPTAS.CA1V2_P16K3_TimeGeom
import CritFPTAS.CA1V2_P16K3_DartEarly
import CritFPTAS.CA1V2_P16K3_ArrowSlice

/-! Bounds for tilted profiles in terms of prices chosen before fixing
the instance. The last estimate absorbs the sum over orbit lengths
and the convolution in the time variable. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.Arrow
open AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words P16 altAgy altAgy.ETilt LinkSum
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

variable {d : ℕ} (hd : 2 ≤ d) (ε : ℝ) (h : 0 < ε)
local notation "s₀" => (D0.small hd ε)
local notation "ω₀" => (D0.Time.speed hd ε)
local notation "ν₀" => (D0.tube hd ε h)
local notation "B₀" => (D0.Time.rowPrice hd ε h)
local notation "T₀" => (D0.Time.total hd ε h)
local notation "C₀" => (D0.Time.kernel hd ε)
local notation "Z₀" => (D0.Time.target hd ε h)

theorem sliceConst_le :
    sliceConst hd ε h ω₀ ≤ D0.Time.slice hd ε h := by
  have hA := a20_pos hd ε h
  have hpf := (early_factors hd ε h).2
  have hK := (frontMass_pos hd ε h).le
  have hD := (early_bounds hd ε h _ hK).1
  have hD₀ := profileDegree_nn hd ε h hK
  have hp := pref_pos hd ε h
  unfold sliceConst sliceBase D0.Time.slice
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hpf (by positivity)) (by norm_num)) hD hD₀
        (mul_nonneg (by norm_num) (mul_nonneg (by positivity) (hp.le.trans hpf))))
    (Real.exp_pos _).le) zero_le_two

theorem time_row_nn : 0 ≤ B₀ := by
  have hg := D0.Time.geomPrice_pos hd ε h
  have hs := (sliceConst_nn hd ε h ω₀).trans (sliceConst_le hd ε h)
  have hK := (MatJoint.early_nonneg hd ε h).2.2.2
  exact mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hg.le) hs) (hK.trans (le_max_left _ _))

theorem time_total_nn : 0 ≤ T₀ := by
  have hl := sub_pos.mpr (D0.Time.tilted_lt hd ε h)
  have hs := D0.small_pos hd h
  have hb := D0.beta_pos hd h
  have hg : 0 < 1 - Real.exp (-(s₀ / 2)) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith only [hs]))
  have hm : 0 < 1 - Real.exp (-D0.beta hd ε) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith only [hb]))
  have ht : 0 < 1 - Real.exp (-(4*s₀)) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith only [hs]))
  have hB := time_row_nn hd ε h
  unfold D0.Time.total
  positivity

theorem time_budget :
    0 ≤ ν₀ * T₀ ∧ ν₀ * T₀ < 1 ∧
    ∀ E : ℝ, 0 ≤ E → C₀^2 * (((ν₀ * T₀) / (1 - ν₀ * T₀)^2)^2 * E) ≤ Z₀ * E := by
  have hcap := D0.tube_le_time hd ε h
  have hν := D0.tube_pos hd ε h
  have ht := time_total_nn hd ε h
  have hk := D0.Time.kernel_pos hd ε h
  have hz := D0.Time.target_pos hd ε h
  have hp := mul_nonneg hν.le ht
  have h₁ : ν₀ ≤ 1 / (2 * (1 + |T₀|)) := hcap.trans (min_le_left _ _)
  have h₂ : ν₀ ≤ Real.sqrt Z₀ / (4 * C₀ * (1 + |T₀|)) := hcap.trans (min_le_right _ _)
  have hv : ν₀ * T₀ ≤ ν₀ * (1 + |T₀|) := mul_le_mul_of_nonneg_left
    ((le_abs_self _).trans (le_add_of_nonneg_left zero_le_one)) hν.le
  have hr : ν₀ * T₀ ≤ 1 / 2 := by
    linarith only [hv,(le_div_iff₀ (by positivity)).mp h₁]
  refine ⟨hp,hr.trans_lt (by norm_num),fun E hE => ?_⟩
  have hw : C₀ * (4 * (ν₀ * T₀)) ≤ Real.sqrt Z₀ := by
    linarith only [mul_le_mul_of_nonneg_left hv hk.le,(le_div_iff₀ (by positivity)).mp h₂]
  have hd' : (1:ℝ)/2 ≤ 1 - ν₀ * T₀ := by linarith only [hr]
  have hsq := pow_le_pow_left₀ (by norm_num) hd' 2
  have ha : (ν₀ * T₀) / (1 - ν₀ * T₀)^2 ≤ 4 * (ν₀ * T₀) := by
    refine (div_le_iff₀ (by linarith only [hsq])).mpr ?_
    linarith only [mul_le_mul_of_nonneg_left hsq hp]
  have hl := (mul_le_mul_of_nonneg_left ha hk.le).trans hw
  have h0 := mul_nonneg hk.le (div_nonneg hp (sq_nonneg (1 - ν₀ * T₀)))
  have hs := pow_le_pow_left₀ h0 hl 2
  rw [mul_pow,Real.sq_sqrt hz.le] at hs
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hs hE

end CritFPTAS.CA1V2J.P16.P16K3.Arrow
end
