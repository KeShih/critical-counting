import CriticalCounting.Threshold.Rotations
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.GCongr

/-!
# The arithmetic of the final cost estimate

These are inequalities for the counts in Section 4, with an explicit common
constant C. They do not provide an implementation or a bound on a Lean program.
-/

namespace CriticalCounting.Threshold
open Real

/-- The two logarithms in the list width cost at most one extra power. -/
lemma log_square {x : ℝ} (hx : 1 ≤ x) : log (2*x)^2 ≤ 4*x := by
  have h := pow_div_factorial_le_exp (log (2*x)) (log_nonneg (show 1 ≤ 2*x by linarith)) 2
  rw [exp_log (by linarith : 0 < 2*x)] at h
  norm_num [Nat.factorial] at h
  linarith

lemma log_cube {x : ℝ} (hx : 1 ≤ x) : log (2*x)^3 ≤ 12*x := by
  have h := pow_div_factorial_le_exp (log (2*x)) (log_nonneg (show 1 ≤ 2*x by linarith)) 3
  rw [exp_log (by linarith : 0 < 2*x)] at h
  norm_num [Nat.factorial] at h
  linarith

theorem list_width {x C N L v M : ℝ} (hx : 1 ≤ x) (hc : 1 ≤ C)
    (_hn : 0 ≤ N) (hl : 0 ≤ L) (hv : 0 ≤ v)
    (hN : N ≤ C*x^2) (hL : L ≤ C*x^2) (hV : v ≤ C*x^2)
    (hM : M ≤ C*N*(L*v)^3*log (2*x)^2) :
    M ≤ 4*C^8*x^15 := by
  have hx' : 0 < x := by linarith
  have hc' : 0 < C := by linarith
  calc
    _ ≤ C*N*(L*v)^3*log (2*x)^2 := hM
    _ ≤ C*(C*x^2)*((C*x^2)*(C*x^2))^3*(4*x) := by
      have := log_square hx
      gcongr
    _ = _ := by ring

/-- Multiply entry, iteration, batch, and Gram costs. Here `g` includes
the bit cost for one Gram entry and the corresponding score arithmetic. -/
theorem bit_bound {x C e j d m g : ℝ} (hx : 1 ≤ x) (hc : 1 ≤ C)
    (_he : 0 ≤ e) (hj : 0 ≤ j) (hd : 0 ≤ d) (hm : 0 ≤ m) (hg : 0 ≤ g)
    (he' : e ≤ C*x^7) (hj' : j ≤ C*log (2*x)) (hd' : d ≤ C*x)
    (hm' : m ≤ 4*C^8*x^15) (hg' : g ≤ C*x^10*log (2*x)^2) :
    e * (j*d*m) * (m^2*g) ≤ 768*C^28*x^64 := by
  have hx' : 0 < x := by linarith
  have hc' : 0 < C := by linarith
  have hl := log_nonneg (show 1 ≤ 2*x by linarith)
  calc
    _ ≤ (C*x^7) * (C*log (2*x)*(C*x)*(4*C^8*x^15)) *
        ((4*C^8*x^15)^2*(C*x^10*log (2*x)^2)) := by gcongr
    _ = 64*C^28*x^63*log (2*x)^3 := by ring
    _ ≤ 64*C^28*x^63*(12*x) :=
      mul_le_mul_of_nonneg_left (log_cube hx) (by positivity)
    _ = _ := by ring

end CriticalCounting.Threshold
