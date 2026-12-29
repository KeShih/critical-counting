import CritFPTAS.CA1V2_P16K3_ArrowTimeBudget
import CritFPTAS.CA1V2_P16K3_TimeVolume
import CritFPTAS.CA1V2_P16K3_TimeModeSum

/-! The price of a single mode before and after the geometric estimate.
One factor of the geometric constant is allocated to each position.
The decay from its arm pays for the growth in the terminal bound. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.TimeMode
open Finset P16 altAgy Arrow
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

variable {d n : ℕ} (hd : 2 ≤ d) (ε : ℝ) (h : 0 < ε)
local notation "s₀" => (D0.small hd ε)
local notation "β₀" => (D0.beta hd ε)
local notation "ω₀" => (D0.Time.speed hd ε)
local notation "λ₀" => (D0.Time.tilted hd ε)
local notation "ν₀" => (D0.tube hd ε h)
local notation "A₀" => (D0.Time.geomPrice hd ε h)
local notation "K₀" => (max (D0.Dart.optCoef hd ε h) (D0.Time.foreRow hd ε))
local notation "B₀" => (D0.Time.rowPrice hd ε h)
local notation "C₀" => (D0.Time.slice hd ε h)
local notation "T₀" => (D0.Time.total hd ε h)

def factors (b : Mode) : ℝ :=
  (3/4:ℝ)^(b.k-1) * λ₀^b.l * Real.exp (-(s₀/2))^b.G * Real.exp (-β₀)^b.m *
    Real.exp (-β₀)^b.altIndex * Real.exp (-(4*s₀))^(MatJoint.uDepth b.term)

def slotPrice (b : Mode) : ℝ :=
  2 * ν₀ * C₀ * K₀ * factors hd ε b * Real.exp (20 * β₀ * (b.m : ℝ))

def price (b : Mode) : ℝ := ν₀ * B₀ * factors hd ε b

theorem factors_nn (b : Mode) : 0 ≤ factors hd ε b := by
  have := D0.Time.tilted_pos hd ε
  unfold factors
  positivity

theorem slotPrice_nn (b : Mode) : 0 ≤ slotPrice hd ε h b := by
  have hν := D0.tube_pos hd ε h
  have hC := (sliceConst_nn hd ε h ω₀).trans (sliceConst_le hd ε h)
  have hK : 0 ≤ K₀ := (MatJoint.early_nonneg hd ε h).2.2.2.trans (le_max_left _ _)
  have hf := factors_nn hd ε b
  unfold slotPrice
  positivity

theorem price_nn (b : Mode) : 0 ≤ price hd ε h b :=
  mul_nonneg (mul_nonneg (D0.tube_pos hd ε h).le (time_row_nn hd ε h)) (factors_nn hd ε b)

theorem slotPrice_bound (b : Mode) {F μ : ℝ} (hμ : 0 ≤ μ)
    (hF : F ≤ K₀ * μ * Real.exp (19 * β₀ * b.m - 2 * β₀ * b.altIndex) *
        Real.exp (-(4 * s₀ * (MatJoint.uDepth b.term : ℝ)))) :
    ν₀ * sliceConst hd ε h ω₀ * (3/4:ℝ)^(b.k-1) * (ETilt.cont hd ε * Real.exp ω₀)^b.l *
      Real.exp (-(s₀/2)*(b.G:ℝ)) * Real.exp (ω₀ * (b.altIndex : ℝ)) * F ≤
        slotPrice hd ε h b * μ / 2 := by
  have he : Real.exp (ω₀ * (b.altIndex : ℝ)) ≤ Real.exp (β₀ * (b.altIndex : ℝ)) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (D0.Time.speed_beta hd ε) (Nat.cast_nonneg _))
  have hν := D0.tube_pos hd ε h
  have hC := sliceConst_nn hd ε h ω₀
  have hK : 0 ≤ K₀ := (MatJoint.early_nonneg hd ε h).2.2.2.trans (le_max_left _ _)
  have htilt := D0.Time.tilted_pos hd ε
  let M := (3/4:ℝ)^(b.k-1) * λ₀^b.l * Real.exp (-(s₀/2)*(b.G:ℝ))
  let R := K₀ * μ * Real.exp (19 * β₀ * b.m - 2 * β₀ * b.altIndex) *
    Real.exp (-(4 * s₀ * (MatJoint.uDepth b.term : ℝ)))
  have hM : 0 ≤ M := by unfold M; positivity
  have hR : 0 ≤ R := by unfold R; positivity
  calc
    _ = ν₀ * sliceConst hd ε h ω₀ * M * Real.exp (ω₀ * (b.altIndex : ℝ)) * F := by
      unfold M
      change ν₀ * sliceConst hd ε h ω₀ * (3/4:ℝ)^(b.k-1) * λ₀^b.l *
        Real.exp (-(s₀/2)*(b.G:ℝ)) * Real.exp (ω₀ * (b.altIndex : ℝ)) * F = _
      ring
    _ ≤ ν₀ * C₀ * M * Real.exp (β₀ * (b.altIndex : ℝ)) * R := by
      refine (mul_le_mul_of_nonneg_left hF (by positivity)).trans ?_
      exact mul_le_mul_of_nonneg_right (mul_le_mul
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (sliceConst_le hd ε h) hν.le) hM) he (Real.exp_pos _).le
          (mul_nonneg (mul_nonneg hν.le (hC.trans (sliceConst_le hd ε h))) hM)) hR
    _ = _ := by
      have hex : Real.exp (β₀ * (b.altIndex : ℝ)) *
          Real.exp (19 * β₀ * b.m - 2 * β₀ * b.altIndex) *
          Real.exp (-(4 * s₀ * (MatJoint.uDepth b.term : ℝ))) =
          Real.exp (-β₀)^b.m * Real.exp (-β₀)^b.altIndex *
          Real.exp (-(4*s₀))^(MatJoint.uDepth b.term) * Real.exp (20 * β₀ * (b.m : ℝ)) := by
        simp only [← Real.exp_nat_mul, ← Real.exp_add]
        congr 1
        ring
      calc
        _ = ν₀ * C₀ * M * (K₀ * μ) * (Real.exp (β₀ * (b.altIndex : ℝ)) *
            Real.exp (19 * β₀ * b.m - 2 * β₀ * b.altIndex) *
            Real.exp (-(4 * s₀ * (MatJoint.uDepth b.term : ℝ)))) := by unfold R; ring
        _ = _ := by
          rw [hex]
          unfold M slotPrice factors
          rw [mul_comm (-(s₀/2)),Real.exp_nat_mul]
          ring

theorem slotPrice_discount (b : Mode) :
    slotPrice hd ε h b * A₀ * Real.exp (-(95 * β₀) * (b.m : ℝ)) ≤ price hd ε h b := by
  have hb := D0.beta_pos hd h
  have he : Real.exp ((20 * β₀) * (b.m : ℝ)) * Real.exp (-(95 * β₀) * (b.m : ℝ)) ≤ 1 := by
    rw [← Real.exp_add, Real.exp_le_one_iff]
    linarith only [mul_nonneg hb.le (Nat.cast_nonneg (α := ℝ) b.m)]
  refine le_trans (le_of_eq ?_) (mul_le_of_le_one_right (price_nn hd ε h b) he)
  unfold slotPrice price D0.Time.rowPrice
  ring

theorem slotPrice_prod (b : Fin (n+1) → Mode) {E : ℝ} (hE : 0 ≤ E) :
    (∏ i, slotPrice hd ε h (b i))^2 *
      ((A₀^(n+1))^2 * Real.exp (-(95 * β₀) * ∑ i, ((b i).m : ℝ))^2 * E) ≤
      (∏ i, price hd ε h (b i))^2 * E := by
  have ha := D0.Time.geomPrice_pos hd ε h
  have he : ∏ i, (slotPrice hd ε h (b i) * A₀ *
      Real.exp (-(95 * β₀) * ((b i).m : ℝ))) ≤ ∏ i, price hd ε h (b i) :=
    prod_le_prod₀ (fun i _ => mul_nonneg (mul_nonneg (slotPrice_nn hd ε h _) ha.le)
      (Real.exp_pos _).le) (fun i _ => slotPrice_discount hd ε h _)
  rw [prod_mul_distrib, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin,
    ← Real.exp_sum, ← Finset.mul_sum] at he
  have hp := prod_nonneg (s := univ) (f := fun i => slotPrice hd ε h (b i))
    (fun _ _ => slotPrice_nn hd ε h _)
  have hs := pow_le_pow_left₀ (mul_nonneg (mul_nonneg hp (pow_nonneg ha.le _))
    (Real.exp_pos _).le) he 2
  rw [mul_pow, mul_pow] at hs
  rw [← mul_assoc, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hs hE

theorem price_sum (S : Finset Mode) (hv : ∀ b ∈ S, b.Valid) :
    ∑ b ∈ S, price hd ε h b ≤ ν₀ * T₀ := by
  have hν := D0.tube_pos hd ε h
  have hs := D0.small_pos hd h
  have hb := D0.beta_pos hd h
  have hsum := mode_sum S Mode.code (Mode.volume S hv)
    λ₀ (Real.exp (-(s₀ / 2))) (Real.exp (-β₀)) (Real.exp (-(4*s₀)))
    (D0.Time.tilted_pos hd ε).le (D0.Time.tilted_lt hd ε h)
    (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by linarith only [hs]))
    (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by linarith only [hb]))
    (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by linarith only [hs]))
  unfold price D0.Time.total
  rw [← Finset.mul_sum, ← mul_assoc]
  exact mul_le_mul_of_nonneg_left hsum (mul_nonneg hν.le (time_row_nn hd ε h))

end CritFPTAS.CA1V2J.P16.P16K3.TimeMode
end
