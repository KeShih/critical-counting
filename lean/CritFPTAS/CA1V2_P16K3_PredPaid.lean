import CritFPTAS.CA1V2_P16K3_PredSq
import CritFPTAS.CA1V2_P16K3_ETiltCap

/-! The predicted component load uses a uniform fraction of the static score. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.NormCX.PredSq
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words D4 P21 P16
open altAgy P16K P16K.P3acx
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

variable {d : ℕ} (hd : 2 ≤ d) (ε : ℝ) (h : 0 < ε)

/-- The price at the actual tilted variation coefficient, including the
square of the analytic radius. All quantities depend only on d and ε. -/
private theorem payment :
    D0.tube hd ε h ^ 2 * price hd ε h
      ((d : ℝ) * ETilt.series hd ε h * n16ASumConst hd ε h) ≤
      (D0.tolerance hd ε h).χ / 1024 := by
  have hc : 0 ≤ (d : ℝ) * ETilt.series hd ε h * n16ASumConst hd ε h :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (ETilt.series_nn hd ε h)) (n16ASumConst_nonneg hd ε h)
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : 0 ≤ (d : ℝ) - 1 := by linarith only [hd']
  have hb := (P16K2.b20C_pos _ (δK_pos hd ε h)).le
  have hp : price hd ε h ((d : ℝ) * ETilt.series hd ε h * n16ASumConst hd ε h) ≤
      D0.predSqPrice hd ε h := by
    change _ ≤ price hd ε h (D0.forecastVar hd ε h)
    unfold price
    have he := D0.envelope_pos hd ε h
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg hd0 hc)
        (mul_le_mul_of_nonneg_left (ETilt.var_le hd ε h) hd0) 2) hb) (sq_nonneg _)) (by positivity)
  have hχ := (D0.tolerance_pos hd ε h).1
  have ht2 := pow_le_pow_left₀ (D0.tube_pos hd ε h).le (D0.tube_le_predSqCap hd ε h) 2
  unfold D0.predSqCap at ht2
  rw [Real.sq_sqrt (by positivity)] at ht2
  have hdv := (le_div_iff₀ (by positivity)).mp ht2
  refine (mul_le_mul_of_nonneg_left (hp.trans ((le_abs_self _).trans
    (le_add_of_nonneg_left zero_le_one))) (sq_nonneg _)).trans ?_
  linarith only [hdv]

/-- The B20 quadratic cost is paid for every horizon. -/
theorem paid {m : ℕ} (Q : Quadrature d m) (p : Par) (x : Instc d)
    (hx : OK (plan hd Q ε h).K ε p x) (w : Word d x.t) (hw : x.P.live w)
    (η : D6.Sample (plan hd Q ε h) p x) (a : D7.Cover (plan hd Q ε h) p x) :
    SCCube.b20C (δK hd ε h) * predictableSq hd Q ε h p x w η a ≤
      (D0.tolerance hd ε h).χ * P16K.scoreE hd Q ε h p x w η a / 1024 := by
  have hs : 0 ≤ P16K.scoreE hd Q ε h p x w η a :=
    zero_le_one.trans (SCB25.scoreB26_ge_one _ _ _ _
      (fun w _ _ a => altAgy.euStatic_nonneg hd Q ε h p x w a _) (P16.obstacle_ge hd ε) w η a)
  by_cases ht : (plan hd Q ε h).block.g + 1 < x.t
  · have hb := (P16K2.b20C_pos _ (δK_pos hd ε h)).le
    refine (mul_le_mul_of_nonneg_left (predictableSq_le hd Q ε h p x w η a
      (ETilt.tube_base hd ε h) hx ht hw) hb).trans ?_
    rw [mul_div_right_comm]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (payment hd ε h) hs)
    unfold price
    ring
  have hempty : predOptComps hd Q ε h p x w = ∅ := eq_empty_of_forall_notMem fun c _ => by
    have := P16K.P3acx.horizon hd Q ε h p x w c
    omega
  have hχ := (D0.tolerance_pos hd ε h).1
  simpa only [predictableSq, SCCube.PlacementSys.Qsum, SCCube.PlacementSys.load,
      hempty, filter_empty, sum_empty, zero_pow (by decide : (2 : ℕ) ≠ 0), sum_const_zero, mul_zero]
    using div_nonneg (mul_nonneg hχ.le hs) (by norm_num : (0:ℝ) ≤ 1024)

end CritFPTAS.CA1V2J.P16.P16K3.NormCX.PredSq
end
