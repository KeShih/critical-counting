import DegreeFree.Ising.Integrated
import Mathlib.Data.Nat.Log

/-!
All algorithmic parameters depend on the number m of real edges, the
block length d, and the requested inverse accuracy q. The width and
height are fixed polynomials and the retry count is logarithmic.
-/

namespace CriticalCounting.Threshold.Spin
open Finset Slot

def steps (m d : ℕ) := d*m + d
def divisor (m q : ℕ) := 8 * (m+1) * (q+1)
def keyCount (m d : ℕ) := 2*m*d*d
def radiusDen (m d q : ℕ) := 67 * (steps m d + 1) * (3*(2*m)+1) * divisor m q
def baseCount (m d q : ℕ) := 8 * (keyCount m d + 1) * radiusDen m d q ^ 3
def width (m d q : ℕ) := 4 * (2*m+1) * baseCount m d q
def rounds (m d q : ℕ) := Nat.log 2 (baseCount m d q) + 1

theorem divisor_pos (m q : ℕ) : 0 < divisor m q := by unfold divisor; positivity
theorem radiusDen_pos (m d q : ℕ) : 0 < radiusDen m d q := by unfold radiusDen divisor; positivity
theorem baseCount_pos (m d q : ℕ) : 0 < baseCount m d q := by unfold baseCount radiusDen divisor; positivity
theorem width_pos (m d q : ℕ) : 1 ≤ width m d q := by
  have h := baseCount_pos m d q
  exact Nat.succ_le_of_lt (show 0 < width m d q by unfold width; positivity)

variable {E : Type} [Fintype E] {d : ℕ}

theorem slot_count (E : Type) [Fintype E] : Fintype.card (Slot E) = 2 * Fintype.card E := by
  simp [Slot,mul_comm]

theorem key_count (E : Type) [Fintype E] (d : ℕ) :
    Fintype.card (Key E d) = keyCount (Fintype.card E) d := by
  simp [Key,keyCount,Slot]
  ring

def configure (L : Layout E d) (t : E → ℚ) (q : ℕ) : Program E d :=
  ⟨L,t,width (Fintype.card E) d q,rounds (Fintype.card E) d q⟩

theorem configured {t : E → ℚ} (ht : Bounded t d) (L : Layout E d) (q : ℕ) :
    (configure L t q).Valid := ⟨ht,width_pos _ _ _⟩

theorem rounds_bound (m d q : ℕ) : (1/2:ℝ)^rounds m d q ≤ 1 / (baseCount m d q:ℝ) := by
  have hb : (0:ℝ) < baseCount m d q := by exact_mod_cast baseCount_pos m d q
  rw [div_pow,one_pow]
  apply one_div_le_one_div_of_le hb
  exact_mod_cast (Nat.lt_pow_succ_log_self (b := 2) (by norm_num) (baseCount m d q)).le

theorem width_bound (m d q : ℕ) :
    4 * (((2*m:ℕ):ℝ) / width m d q) ≤ 1 / (baseCount m d q:ℝ) := by
  have hb : (0:ℝ) < baseCount m d q := by exact_mod_cast baseCount_pos m d q
  have hw : (0:ℝ) < width m d q := by exact_mod_cast width_pos m d q
  rw [← mul_div_assoc,div_le_div_iff₀ hw hb,width]
  push_cast
  linarith only [hb]

theorem base_bound (m d q : ℕ) :
    4 * (keyCount m d : ℝ) * (1 / (baseCount m d q:ℝ) + 1 / (baseCount m d q:ℝ)) ≤
      (1 / (radiusDen m d q:ℝ))^3 := by
  have hb : (0:ℝ) < baseCount m d q := by exact_mod_cast baseCount_pos m d q
  have hr : (0:ℝ) < radiusDen m d q := by exact_mod_cast radiusDen_pos m d q
  rw [← add_div,← mul_div_assoc,div_pow,div_le_div_iff₀ hb (by positivity),baseCount]
  push_cast
  linarith only [pow_nonneg hr.le 3]

theorem configured_bound (L : Layout E d) (t : E → ℚ) (q : ℕ) :
    (configure L t q).stepError ≤ (1 / (radiusDen (Fintype.card E) d q:ℝ))^3 := by
  rw [Program.stepError,Program.localError,key_count,slot_count]
  exact (mul_le_mul_of_nonneg_left (add_le_add (rounds_bound _ _ _) (width_bound _ _ _))
    (by positivity)).trans (base_bound _ _ _)

theorem radius_bound (E : Type) [Fintype E] (d q : ℕ) :
    67 * (height E d:ℝ) * (1 / (radiusDen (Fintype.card E) d q:ℝ)) * sizeFactor (Slot E) ≤
      1 / (divisor (Fintype.card E) q:ℝ) := by
  have hr : (0:ℝ) < radiusDen (Fintype.card E) d q := by exact_mod_cast radiusDen_pos _ _ _
  have hd : (0:ℝ) < divisor (Fintype.card E) q := by exact_mod_cast divisor_pos _ _
  rw [← mul_div_assoc,div_mul_eq_mul_div,div_le_div_iff₀ hr hd,sizeFactor,slot_count,radiusDen]
  change 67 * (steps (Fintype.card E) d:ℝ) * 1 * _ * _ ≤ _
  push_cast
  linarith only [hd,mul_nonneg (Nat.cast_nonneg (α := ℝ) (Fintype.card E)) hd.le]

#print axioms configured_bound
end CriticalCounting.Threshold.Spin
