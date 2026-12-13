import CriticalCounting.HardCore.Geometry.G5Capture

/-! # Polynomial choice of the D.2 tolerance after the (G5) capture step

Integration notes (review). Status: a scalar parameter schedule for the D.2 restart. There is no graph, no probability and no cost model. capture_schedule (d, Cb>0) fixes δ = δ(d, Cb) with 2^δ > 4+2CB, where B = 2·captureM(d)²(d+2) and C = radiusCoeff d Cb = 4(2Cb+3)(d+2)·captureH d + 2. Then for all n≥1, L ≥ 2+log(n+2), a>0 with a⁻¹ ≤ L^m and every r, set ε = L^{-(2m+2+r+δ)}, b = ⌈Cb L⌉ and R = captureRadius d b (captureH d) a. It proves 0<ε, 4ε<a, R+1 ≤ C·L^{m+1}, and 2(R+1)·B·log(2n)·ε/a ≤ L^{-r}. For n = Fintype.card V the last left side is exactly the right side of Geometry.SmallCell.restart. So the paper's Θ = C(R+1)log(2n)ε₀/a is at most L^{-r} ≤ 2^{-r} for an inverse-polynomial ε₀ chosen after a. That is stronger than the paper's 'any small fixed constant'. r=0 need not contract. The proof also gives ε < 1/4 (used at a restart by no_hit_of_greenN_lt_one), but this is not exported. scheduled_exponent is the omega identity κ+4+e+3j = κ+10+e+6m+3r+3δ: it reads the AnytimeWindows count (Geometry/WindowScale) at window exponent j = 2m+2+r+δ. Closes: the D.2 tolerance choice, at the scalar level. The composition of stopped_windows_of_degree with SmallCell.restart and this schedule, recorded here as not written at the time of this review, is now `ForecastSwap.LiftedPulse.stopped_chart_crossings` (Forecast/PhysicalCrossing.lean). The hypothesis L ≥ 2+log(n+2) holds for the paper's L = C_d⌈1+log((n+2)/ε)⌉ once C_d ≥ 2 and ε ≤ 1. Depends on G5Capture (the (G5) 'consequently' clause and the restart bound, reviewed and integrated). Still open: the D.2 stage iteration 1+1/(1−Θ), the pre-crossing O(a) hit bound (needs a ≤ 1), the charts and (H1)/(H1b), the bare-to-erasure transfer, and any conditional-on-past form (SmallCell.restart is a bare-law bound, uniform over live histories). D.2 is not proved.

Contributed through the Dot helper handoff resumed-forecast-20261213/hc-capture-schedule (sha256 26d04c44...; lint fixes: a no-op change and an unreachable ring removed); rechecked here.
-/

noncomputable section

open Real

namespace CriticalCounting.HardCore.Geometry

/-- Uniform factor in the cap for b=⌈Cb L⌉ and a⁻¹≤L^m. -/
def radiusCoeff (d : ℕ) (Cb : ℝ) : ℝ :=
  4 * (2*Cb+3) * ((d:ℝ)+2) * captureH d + 2

private lemma radius_scale (d : ℕ) {Cb L a : ℝ} {m : ℕ} (hCb : 0 < Cb)
    (hL : 1 ≤ L) (ha : 0 < a) (hm : a⁻¹ ≤ L^m) :
    (captureRadius d ⌈Cb*L⌉₊ (captureH d) a:ℝ) + 1 ≤
      radiusCoeff d Cb * L^(m+1) := by
  have hL0 : 0 < L := by linarith
  have hH : 0 ≤ captureH d := by
    unfold captureH captureM Walk.g1Const
    positivity
  have hb : (⌈Cb*L⌉₊:ℝ) ≤ Cb*L+1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hb' : 2*(⌈Cb*L⌉₊:ℝ)+1 ≤ (2*Cb+3)*L := by linarith
  let U := 4 * (2*(⌈Cb*L⌉₊:ℝ)+1) * ((d:ℝ)+2) * captureH d
  have hu : 0 ≤ U / a := by unfold U; positivity
  calc
    _ ≤ U / a + 2 := by
      change (⌈U/a⌉₊:ℝ) + 1 ≤ _
      linarith only [Nat.ceil_lt_add_one hu]
    _ = U*a⁻¹ + 2 := by rw [div_eq_mul_inv]
    _ ≤ 4*((2*Cb+3)*L)*((d:ℝ)+2)*captureH d*L^m + 2*L^(m+1) := by
      refine add_le_add ?_ (le_mul_of_one_le_right (by norm_num) (one_le_pow₀ hL))
      unfold U
      exact mul_le_mul (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb' (by norm_num))
          (by positivity)) hH) hm (by positivity) (by positivity)
    _ = _ := by unfold radiusCoeff; rw [pow_succ]; ring

/-- No loss from passing the schedule to the common-window count. -/
lemma scheduled_exponent (κ e m r δ : ℕ) :
    κ+4+e+3*(2*m+2+r+δ) = κ+10+e+6*m+3*r+3*δ := by omega

/-- Choose one exponent offset *before* the requested order r and
the crossing threshold. Any a with a⁻¹ ≤ L^m then admits a tolerance
ε = L^(-(2m+2+r+δ)) satisfying both the strict capture inequality and
the requested L^(-r) next-crossing bound. -/
theorem capture_schedule (d : ℕ) {Cb : ℝ} (hCb : 0 < Cb) :
    ∃ δ : ℕ, ∀ {n m r : ℕ} {L a : ℝ},
      1 ≤ n → 2 + log ((n:ℝ)+2) ≤ L → 0 < a → a⁻¹ ≤ L^m →
      let ε := (L^(2*m+2+r+δ))⁻¹
      let R := captureRadius d ⌈Cb*L⌉₊ (captureH d) a
      0 < ε ∧ 4*ε < a ∧ ε⁻¹ = L^(2*m+2+r+δ) ∧
      (R:ℝ)+1 ≤ radiusCoeff d Cb * L^(m+1) ∧
      2 * ((R:ℝ)+1) * (2*(captureM d)^2*((d:ℝ)+2)*log (2*n)) * ε/a ≤ (L^r)⁻¹ := by
  let B := 2 * (captureM d)^2 * ((d:ℝ)+2)
  let C := radiusCoeff d Cb
  have hB : 0 ≤ B := by unfold B; positivity
  have hC : 0 ≤ C := by unfold C radiusCoeff captureH captureM Walk.g1Const; positivity
  obtain ⟨δ, hδ⟩ := pow_unbounded_of_one_lt (4+2*C*B) (by norm_num : (1:ℝ)<2)
  refine ⟨δ, ?_⟩
  intro n m r L a hn hL ha hm
  let R := captureRadius d ⌈Cb*L⌉₊ (captureH d) a
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := by linarith
  have hL2 : 2 ≤ L := by linarith [log_nonneg (by linarith : (1:ℝ) ≤ n+2)]
  have hL1 : 1 ≤ L := by linarith
  have hL0 : 0 < L := by linarith
  have hlog : log (2*(n:ℝ)) ≤ L := by
    rw [log_mul (by norm_num) hn0.ne']
    linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2),
      log_le_log hn0 (by linarith : (n:ℝ) ≤ n+2)]
  have hlog0 : 0 ≤ log (2*(n:ℝ)) := log_nonneg (by linarith)
  have hc := hδ.trans_le (pow_le_pow_left₀ (by norm_num) hL2 δ)
  have h4 : 4 < L^δ := by linarith [mul_nonneg hC hB]
  have hcoef : 2*C*B ≤ L^δ := by linarith
  have hR : (R:ℝ)+1 ≤ C * L^(m+1) := radius_scale d hCb hL1 ha hm
  refine ⟨by positivity, ?_, inv_inv _, hR, ?_⟩
  · rw [← div_eq_mul_inv, div_lt_iff₀ (by positivity)]
    have h1 : 1 ≤ a*L^m := (div_le_iff₀' ha).1 (by simpa only [one_div] using hm)
    have h2 := pow_le_pow_right₀ hL1 (show m ≤ 2*m+2+r by omega)
    rw [pow_add L (2*m+2+r) δ, ← mul_assoc]
    exact h4.trans_le (le_mul_of_one_le_left (by positivity)
      (h1.trans (mul_le_mul_of_nonneg_left h2 ha.le)))
  · calc
      _ = (2*((R:ℝ)+1) * (B*log (2*n)) * a⁻¹) * (L^(2*m+2+r+δ))⁻¹ := by
        unfold B R
        ring
      _ ≤ (2*(C*L^(m+1))*(B*L)*L^m)*(L^(2*m+2+r+δ))⁻¹ := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hR (by norm_num))
          (mul_le_mul_of_nonneg_left hlog hB) (by positivity) (by positivity))
          hm (by positivity) (by positivity)
      _ = (2*C*B * L^(2*m+2)) * (L^(2*m+2+r+δ))⁻¹ := by
        rw [pow_add L (2*m) 2, Nat.mul_comm 2 m, pow_mul L m 2, pow_succ L m]; ring
      _ ≤ L^δ * L^(2*m+2) * (L^(2*m+2+r+δ))⁻¹ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoef (by positivity)) (by positivity)
      _ = _ := by
        rw [pow_add L (2*m+2+r) δ, pow_add L (2*m+2) r]
        field_simp

end CriticalCounting.HardCore.Geometry
