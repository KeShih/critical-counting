import CritFPTAS.CA1V2_P16K3_WallMenu

/-! # Absorbing the width of an anchored block

The three endpoint choices and the sparse source estimate use at most
eight copies of the small exponential rate per unit of width. The event
offsets use two further copies per unit of continuation.
-/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.ReqWall

set_option autoImplicit false
set_option maxHeartbeats 800000

def xi (s : ℝ) : ℝ := min (1/64) (s/64)

def ratio (s : ℝ) : ℝ := Real.exp (-(xi s))

def base (d g : ℕ) (s : ℝ) : ℝ :=
  max 1 (max 1 ((xi s)⁻¹ ^ 3 * (d : ℝ) * 2) *
    ((Spread.sourceRate d / xi s)^2 * Spread.univRoute d (ratio s)^2) *
    Real.exp (xi s * (900*((g : ℝ)+1)+4)))

theorem xi_pos {s : ℝ} (hs : 0 < s) : 0 < xi s := by
  unfold xi
  positivity

theorem xi_le_one (s : ℝ) : xi s ≤ 1 := by
  unfold xi
  exact (min_le_left _ _).trans (by norm_num)

theorem ratio_pos (s : ℝ) : 0 < ratio s := Real.exp_pos _

theorem ratio_lt {s : ℝ} (hs : 0 < s) : ratio s < 1 :=
  Real.exp_lt_one_iff.mpr (neg_neg_of_pos (xi_pos hs))

theorem base_one (d g : ℕ) (s : ℝ) : 1 ≤ base d g s := le_max_left _ _

private theorem width_charge {s : ℝ} (hs : 0 < s) (g k T G : ℕ) (hk : 1 ≤ k) :
    let m := 2*(100*(g+1)*k+T+G)+1
    let H := 100*(g+1)*k+2*T
    Real.exp (xi s * m)^3 * Real.exp (xi s * m) * Real.exp (xi s * H) ≤
      Real.exp (xi s * (900*((g : ℝ)+1)+4))^k * Real.exp (s*((T:ℝ)+G)/4) := by
  have hδ := xi_pos hs
  have hsmall : 10 * xi s ≤ s / 4 := by
    have h : xi s ≤ s / 64 := min_le_right _ _
    linarith
  have hT := mul_le_mul_of_nonneg_right hsmall (show 0 ≤ (T:ℝ)+G by positivity)
  have hG : 0 ≤ xi s * G := by positivity
  have hk' := mul_le_mul_of_nonneg_left (show (1:ℝ) ≤ k by exact_mod_cast hk) hδ.le
  dsimp only
  rw [← Real.exp_nat_mul,← Real.exp_nat_mul,← Real.exp_add,← Real.exp_add,← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  push_cast
  linarith only [hT,hG,hk']

theorem cap_le {s : ℝ} (hs : 0 < s) (d g k T G : ℕ) (hk : 1 ≤ k) :
    cap d g k T G (xi s) (ratio s) ≤ base d g s ^ k * Real.exp (s*((T:ℝ)+G)/4) := by
  let m := 2*(100*(g+1)*k+T+G)+1
  let H := 100*(g+1)*k+2*T
  let D := (xi s)⁻¹ ^ 3 * (d : ℝ) * 2
  let B := (Spread.sourceRate d / xi s)^2 * Spread.univRoute d (ratio s)^2
  let A := Real.exp (xi s * (900*((g : ℝ)+1)+4))
  have hδ := xi_pos hs
  have hu := zero_le_one.trans (Spread.univRoute_ge_one d (ratio s))
  have hr : 0 ≤ Spread.sourceRate d := by unfold Spread.sourceRate; positivity
  have hd : 0 ≤ D := by unfold D; positivity
  have hb : 0 ≤ B := by unfold B; positivity
  have ha : 0 ≤ A := (Real.exp_pos _).le
  have hm : (m:ℝ)^3 ≤ ((xi s)⁻¹ * Real.exp (xi s * m))^3 := by
    apply pow_le_pow_left₀ (by positivity)
    rw [← div_eq_inv_mul,le_div_iff₀ hδ,mul_comm]
    exact (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
  have hw : (1+xi s)^m ≤ Real.exp (xi s * m) := by
    rw [mul_comm (xi s),Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by positivity) (by rw [add_comm]; exact Real.add_one_le_exp _) _
  have hq : (ratio s)⁻¹ ^ H = Real.exp (xi s * H) := by
    rw [ratio,Real.exp_neg,inv_inv,mul_comm (xi s),Real.exp_nat_mul]
  have hD : D ≤ (max 1 D)^k :=
    (le_max_right 1 D).trans ((pow_one (max 1 D)).symm.le.trans
      (pow_le_pow_right₀ (le_max_left _ _) hk))
  change (m:ℝ)^3 * d * (2 * (Spread.sourceRate d / xi s)^(2*k) * (1+xi s)^m) *
    (Spread.univRoute d (ratio s)^(2*k) * (ratio s)⁻¹ ^ H) ≤ _
  rw [hq]
  calc
    _ ≤ ((xi s)⁻¹ * Real.exp (xi s * m))^3 * d *
          (2 * (Spread.sourceRate d / xi s)^(2*k) * Real.exp (xi s * m)) *
          (Spread.univRoute d (ratio s)^(2*k) * Real.exp (xi s * H)) := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul (mul_le_mul_of_nonneg_right hm (by positivity))
          (mul_le_mul_of_nonneg_left hw (by positivity)) (by positivity) (by positivity))
        (by positivity)
    _ = D * B^k * (Real.exp (xi s * m)^3 * Real.exp (xi s * m) *
          Real.exp (xi s * H)) := by
      unfold D B
      simp only [mul_pow,pow_mul]
      ring
    _ ≤ (max 1 D)^k * B^k * (A^k * Real.exp (s*((T:ℝ)+G)/4)) :=
      mul_le_mul (mul_le_mul_of_nonneg_right hD (by positivity))
        (width_charge hs g k T G hk) (by positivity) (by positivity)
    _ = (max 1 D * B * A)^k * Real.exp (s*((T:ℝ)+G)/4) := by
      rw [mul_pow (max 1 D * B) A, mul_pow (max 1 D) B, ← mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) (le_max_right 1 (max 1 D * B * A)) k)
      (Real.exp_pos _).le


end CritFPTAS.CA1V2J.P16.P16K3.ReqWall
end
