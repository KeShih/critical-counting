import Ising64.Scale
import Mathlib.Data.Nat.Size
import CriticalCounting.Walks.Cost.IsingBase

/-!
Truncate the numerator and denominator by the same binary shift.
The candidate interval contains the old weight. Taking the point in
that interval closest to 1 preserves both endpoints of every admissible
band. The degree bound is therefore unnecessary even for rounding.
-/
namespace FPTASBoth.Ising.Explicit
open CriticalCounting.Threshold.Spin.Fast

def shift (s : ℕ) (x : ℚ) := x.den.size - (s*2+10)
def top (s : ℕ) (x : ℚ) := x.num.natAbs / 2^shift s x
def bottom (s : ℕ) (x : ℚ) := x.den / 2^shift s x
def margin (s : ℕ) (x : ℚ) : ℕ := if shift s x = 0 then 0 else 4

def rounded (s : ℕ) (x : ℚ) : ℚ :=
  max (((top s x:ℚ) - margin s x) / bottom s x)
    (min 1 (((top s x:ℚ) + margin s x) / bottom s x))

variable {x : ℚ} {s : ℕ}

theorem band_bounds {Δ : ℕ} (hd : 3 ≤ Δ)
    (h : ((Δ:ℚ)-2)/Δ ≤ x ∧ x ≤ (Δ:ℚ)/(Δ-2)) :
    1/3 ≤ x ∧ x ≤ 3 := by
  have h3 : (3:ℚ) ≤ Δ := by exact_mod_cast hd
  exact ⟨le_trans ((le_div_iff₀ (by linarith : (0:ℚ) < Δ)).2 (by linarith)) h.1,
    h.2.trans ((div_le_iff₀ (by linarith : (0:ℚ) < Δ-2)).2 (by linarith))⟩

theorem scale_num (hx : 0 ≤ x) : x * (x.den:ℚ) = x.num.natAbs := by
  rw [Rat.mul_den_eq_num,Nat.cast_natAbs,abs_of_nonneg (Rat.num_nonneg.mpr hx)]

theorem bottom_hi (s : ℕ) (x : ℚ) : bottom s x < 2^(s*2+10) := by
  rw [bottom,Nat.div_lt_iff_lt_mul (by positivity),← pow_add]
  exact (Nat.lt_size_self _).trans_le (Nat.pow_le_pow_right (by norm_num)
    (by unfold shift; omega))

theorem bottom_lo (h : shift s x ≠ 0) : 512 * unitSize s ^ 2 ≤ bottom s x := by
  have he : s*2+9+shift s x < x.den.size := by unfold shift at *; omega
  rw [bottom,Nat.le_div_iff_mul_le (by positivity)]
  have ht := Nat.lt_size.mp he
  rw [pow_add,pow_add,pow_mul,mul_comm _ ((2:ℕ)^9)] at ht
  exact ht

theorem bottom_pos (s : ℕ) (x : ℚ) : 0 < bottom s x := by
  by_cases h : shift s x = 0
  · simpa [bottom,h] using x.den_pos
  · have := unit_pos s
    exact lt_of_lt_of_le (by positivity) (bottom_lo h)

theorem top_hi (s : ℕ) (hx : 1/3 ≤ x ∧ x ≤ 3) : top s x < 2^(s*2+12) := by
  have hz : x.num.natAbs ≤ 3*x.den := by
    have hu := mul_le_mul_of_nonneg_right hx.2 (Nat.cast_nonneg (α := ℚ) x.den)
    rw [scale_num (by linarith [hx.1])] at hu
    exact_mod_cast hu
  rw [top,Nat.div_lt_iff_lt_mul (by positivity)]
  have hu := (Nat.div_lt_iff_lt_mul (by positivity : 0 < 2 ^ shift s x)).mp (bottom_hi s x)
  rw [show s*2+12 = (s*2+10)+2 by omega,pow_add]
  nlinarith only [hz,hu,Nat.zero_le x.den]

theorem cut_range (a : ℕ) {k : ℕ} (hk : 0 < k) :
    ((a/k:ℕ):ℚ) * k ≤ (a:ℚ) ∧ (a:ℚ) ≤ ((a/k:ℕ):ℚ) * k + k := by
  exact ⟨by exact_mod_cast Nat.div_mul_le_self a k,
    by exact_mod_cast (Nat.lt_div_mul_add (a := a) hk).le⟩

theorem window (s : ℕ) (hx : 1/3 ≤ x ∧ x ≤ 3) :
    (top s x:ℚ) - margin s x ≤ x * bottom s x ∧
      x * bottom s x ≤ (top s x:ℚ) + margin s x := by
  have hp : 0 ≤ x := by linarith [hx.1]
  by_cases he : shift s x = 0
  · simp [margin,top,bottom,he,scale_num hp]
  let k := 2^shift s x
  have hk : 0 < k := by unfold k; positivity
  have hk' : (0:ℚ) < k := by exact_mod_cast hk
  obtain ⟨ha,hb⟩ := cut_range x.num.natAbs hk
  obtain ⟨hc,hd⟩ := cut_range x.den hk
  rw [← scale_num hp] at ha hb
  rw [margin,ite_eq_right he]
  change (top s x:ℚ) * k ≤ _ at ha
  change _ ≤ (top s x:ℚ) * k + k at hb
  change (bottom s x:ℚ) * k ≤ _ at hc
  change _ ≤ (bottom s x:ℚ) * k + k at hd
  constructor <;> apply le_of_mul_le_mul_right _ hk' <;> push_cast
  · linarith only [ha,mul_le_mul_of_nonneg_left hd hp,
      mul_le_mul_of_nonneg_right hx.2 hk'.le,hk']
  · linarith only [hb,mul_le_mul_of_nonneg_left hc hp,hk']

#print axioms window
end FPTASBoth.Ising.Explicit
