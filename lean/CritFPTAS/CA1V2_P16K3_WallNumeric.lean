import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

namespace CritFPTAS.CA1V2J.P16.P16K3.ReqWall

set_option autoImplicit false
set_option maxHeartbeats 950000

theorem fee_le {s r δ : ℝ} {g k n T G B L M Z : ℕ}
    (hs : 0 < s) (hr : r ≤ s/16) (hδ : δ ≤ s/16) (hk : 1 ≤ k)
    (hn : n ≤ 100*(g+1)*k + T + G)
    (hb : B ≤ (g+4)*k + T + n)
    (hl : L ≤ n+(g+4)*k) (hm : M ≤ n+(g+4)*k) (hz : Z ≤ n+G+1) :
    1 + δ * M + r * B + (s * n / 2 - 2 * s * T) +
      (2 * (s/65536) * L + (s/65536) * (Z : ℝ)) ≤
    (k:ℝ) * (1 + s * (100*((g:ℝ)+1) + ((g:ℝ)+4) + 1)) +
      (-(s * T) + s * G) := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hsk : s ≤ s * k := le_mul_of_one_le_right hs.le hk'
  have hδM := mul_le_mul_of_nonneg_right hδ (Nat.cast_nonneg (α := ℝ) M)
  have hrB := mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg (α := ℝ) B)
  have hsB : s * B ≤ s * (((g:ℝ)+4)*k + T + n) :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast hb) hs.le
  have hsL : s * L ≤ s * ((n:ℝ)+((g:ℝ)+4)*k) :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast hl) hs.le
  have hsM : s * M ≤ s * ((n:ℝ)+((g:ℝ)+4)*k) :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast hm) hs.le
  have hsn : s * n ≤ s * (100*((g:ℝ)+1)*k + T + G) :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast hn) hs.le
  have hsgk : 0 ≤ s * g * k := by positivity
  have hsT : 0 ≤ s * T := by positivity
  have hsG : 0 ≤ s * G := by positivity
  have hsn₀ : 0 ≤ s * n := by positivity
  have hz' : s * Z ≤ s * ((n:ℝ)+G+1) :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast hz) hs.le
  linarith only [hs,hk',hsk,hδM,hrB,hsB,hsL,hsM,hsn,hsgk,hsT,hsG,hsn₀,hz']


end CritFPTAS.CA1V2J.P16.P16K3.ReqWall
