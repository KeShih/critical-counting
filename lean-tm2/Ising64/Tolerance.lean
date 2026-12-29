import Ising64.Prefix
import Ising64.Schedule

/-! The difference of two lengths suffices to set the precision.
The numerator and denominator may both be much larger than 1/ε. -/
namespace FPTASBoth.Ising.Explicit
open CriticalCounting.Threshold.Spin.Fast

def precision (ε : ℚ) : ℕ := 8 * 2^(ε.den.size - ε.num.natAbs.size)

theorem pow_size_le {a : ℕ} (ha : 0 < a) : 2^a.size ≤ 2*a := by
  have hs := Nat.size_pos.mpr ha
  have h : 2^(a.size - 1) ≤ a := Nat.lt_size.mp (by omega)
  calc
    _ = 2*2^(a.size - 1) := by rw [← pow_succ',Nat.sub_add_cancel hs]
    _ ≤ _ := Nat.mul_le_mul_left _ h

theorem precision_ratio {a b : ℕ} (ha : 0 < a) (hb : a ≤ b) :
    4*b ≤ 8*2^(b.size - a.size)*a ∧ 8*2^(b.size - a.size)*a ≤ 16*b := by
  have hi := pow_size_le (ha.trans_le hb)
  have lo := pow_size_le ha
  have he : 2^(b.size - a.size) * 2^a.size = 2^b.size := by
    rw [← pow_add,Nat.sub_add_cancel (Nat.size_le_size hb)]
  constructor
  · have h := Nat.mul_le_mul_left (2^(b.size - a.size)) lo
    rw [he] at h
    linarith only [h,Nat.lt_size_self b]
  · have h := Nat.mul_le_mul_left (2^(b.size - a.size)) (Nat.lt_size_self a).le
    rw [he] at h
    linarith only [h,hi]

theorem precision_pos (ε : ℚ) : 1 ≤ precision ε := by
  unfold precision
  exact Nat.succ_le_of_lt (by positivity)

variable {ε : ℚ} (hp : 0 < ε) (he : ε ≤ 1)
include hp he

theorem precision_bounds : 4 ≤ (precision ε:ℚ) * ε ∧ (precision ε:ℚ) * ε ≤ 16 := by
  have h : (0:ℚ) < ε.den := by exact_mod_cast ε.den_pos
  have h₁ : 0 < ε.num.natAbs := by
    have hx := mul_pos hp h
    rw [scale_num hp.le] at hx
    exact_mod_cast hx
  have h₂ : ε.num.natAbs ≤ ε.den := by
    have hx := mul_le_mul_of_nonneg_right he h.le
    rw [scale_num hp.le,one_mul] at hx
    exact_mod_cast hx
  have hs := precision_ratio h₁ h₂
  constructor <;> apply le_of_mul_le_mul_right _ h <;>
    rw [mul_assoc,scale_num hp.le] <;> unfold precision
  · exact_mod_cast hs.1
  · exact_mod_cast hs.2

theorem precision_error : 3 * (1 / (precision ε:ℝ)) ≤ (ε:ℝ) := by
  have h : (0:ℝ) < precision ε := by exact_mod_cast precision_pos _
  have hu : 4 ≤ (precision ε:ℝ) * ε := by exact_mod_cast (precision_bounds hp he).1
  rw [← mul_div_assoc,div_le_iff₀ h]
  linarith

theorem scale_comparison (n : ℕ) :
    (unitSize (scale n (precision ε)):ℝ) ≤ 34 * (((n:ℝ)+3) / ε) := by
  have h : (0:ℝ) < ε := by exact_mod_cast hp
  have h' : (ε:ℝ) ≤ 1 := by exact_mod_cast he
  have hu : (precision ε:ℝ) * ε ≤ 16 := by exact_mod_cast (precision_bounds hp he).2
  have bl : (unitSize (scale n (precision ε)):ℝ) ≤
      2*(((n:ℝ)+3)*((precision ε:ℝ)+1)) := by exact_mod_cast unit_upper n (precision ε)
  refine bl.trans ?_
  rw [← mul_div_assoc,le_div_iff₀ h]
  linarith only [mul_le_mul_of_nonneg_left (add_le_add hu h') (by positivity : 0 ≤ (n:ℝ)+3)]

#print axioms scale_comparison
end FPTASBoth.Ising.Explicit
