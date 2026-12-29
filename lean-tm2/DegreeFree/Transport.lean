import DegreeFree.Threshold.Moment

/-!
A cubic error estimate written in dual form. At an edge the slope
parameter q is multiplied by the square root of the amplification.
The local cubic cost is unchanged. In this form all averages are linear.
-/

namespace CriticalCounting.Threshold
open Finset
noncomputable section

def blend (d j : ℕ) (l r : ℝ) := (((d:ℝ)-j-1) * l + r) / ((d:ℝ)-j)

def average (d : ℕ) (f : Fin d → ℝ) := (∑ i, f i) / (d:ℝ)

def Control (e b u : ℝ) : Prop := ∀ q : ℝ, 0 ≤ q → 3*q^2*e ≤ 2*q^3*b + u

namespace Control

variable {d j : ℕ} {e b u e' b' u' z z' p a : ℝ}

theorem mono (h : Control e b u) (he : e' ≤ e) (hb : b ≤ b') (hu : u ≤ u') :
    Control e' b' u' := by
  intro q hq
  exact (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 3*q^2)).trans
    ((h q hq).trans (add_le_add (mul_le_mul_of_nonneg_left hb (by positivity)) hu))

theorem zero (hb : 0 ≤ b) (hu : 0 ≤ u) : Control 0 b u := by
  intro q hq
  rw [mul_zero]
  positivity

theorem add (h : Control e b u) (h' : Control e' b' u') :
    Control (e+e') (b+b') (u+u') := by
  intro q hq
  linarith only [h q hq,h' q hq]

theorem local_cost (hz : 0 ≤ z) (hz' : z ≤ 2) : Control z 1 (2*z^2) := by
  intro q hq
  linarith only [mul_nonneg (sq_nonneg (q-z)) (show 0 ≤ 2*q+z by positivity),
    mul_le_mul_of_nonneg_right hz' (sq_nonneg z)]

theorem scale (h : Control e b u) (hc : 0 ≤ z) : Control (z*e) (z*b) (z*u) := by
  intro q hq
  linarith only [mul_le_mul_of_nonneg_left (h q hq) hc]

theorem divide (h : Control e b u) (hc : 0 ≤ z) : Control (e/z) (b/z) (u/z) := by
  simpa only [div_eq_inv_mul] using h.scale (inv_nonneg.mpr hc)

theorem mix (hj : j < d) (h : Control e b u) (h' : Control e' b' u') :
    Control (blend d j e e') (blend d j b b') (blend d j u u') := by
  have hj' : (j:ℝ)+1 ≤ d := by exact_mod_cast hj
  exact ((h.scale (by linarith : 0 ≤ (d:ℝ)-j-1)).add h').divide (by linarith)

theorem avg {e b u : Fin d → ℝ} (h : ∀ i, Control (e i) (b i) (u i)) :
    Control (average d e) (average d b) (average d u) := by
  refine divide ?_ (Nat.cast_nonneg _)
  intro q hq
  rw [mul_sum,mul_sum,← sum_add_distrib]
  exact sum_le_sum fun i _ => h i _ hq

theorem stretch (h : Control e b u) (hb : 0 ≤ b) (hp : |p| ≤ a) (ha : a ≤ 1/3) :
    Control (e / (1 - |p|)) (b / (1 - 3/2*a)) u := by
  intro q hq
  have hm : 0 < 1 - |p| := by linarith
  have hs := h (q / Real.sqrt (1 - |p|)) (by positivity)
  have hv : (q / Real.sqrt (1 - |p|)) ^ 3 = q^3 * factor p := by
    have hw : Real.sqrt ((1 - |p|)^3) = Real.sqrt (1 - |p|)^3 := by
      rw [Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity),← pow_mul, Nat.mul_comm 3 2,
        pow_mul,Real.sq_sqrt hm.le]
    rw [div_pow,factor,hw]
    ring
  rw [hv,div_pow,Real.sq_sqrt hm.le] at hs
  calc
    _ = 3 * (q^2/(1 - |p|)) * e := by ring
    _ ≤ _ := hs.trans (by
      have hq' := mul_le_mul_of_nonneg_left (factor_le hp ha)
        (by positivity : 0 ≤ 2*q^3*b)
      exact (congrArg (· + u) (show 2 * (q^3 * factor p) * b = 2 * q^3 * b * factor p by ring)).le.trans
        ((add_le_add hq' (le_refl u)).trans_eq (by ring)))

theorem insert (h : Control e b u) (hb : 0 ≤ b) (hp : |p| ≤ a) (ha : a ≤ 1/3)
    (hf : e' ≤ e / (1 - |p|) + z) (hz : 0 ≤ z) (hz' : z ≤ 2) :
    Control e' (b / (1 - 3/2*a) + 1) (u + 2*z^2) :=
  ((h.stretch hb hp ha).add (local_cost hz hz')).mono hf le_rfl le_rfl

theorem conclude {L r : ℝ} (h : Control e b u) (hb : b ≤ 100*L) (hr : 0 < r)
    (hz : u ≤ L * r^3) : e ≤ 67 * L * r := by
  have hu := h r hr.le
  have hu' := mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ 2*r^3)
  apply le_of_mul_le_mul_left _ (show 0 < 3*r^2 by positivity)
  linarith only [hu,hu',hz]

end Control
end
end CriticalCounting.Threshold
