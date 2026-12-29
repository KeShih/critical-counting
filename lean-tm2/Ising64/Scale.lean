import Ising64.Control
import DegreeFree.Ising.Parameters

/-! The size parameter s will be a binary length. Use X = 2^s,
so that the number of edges and the product of edge count with
inverse tolerance are both at most a constant times X squared. -/
namespace CriticalCounting.Threshold.Spin.Fast
open Finset
def unitSize (s : ℕ) := 2^s
def breadth (s : ℕ) := 2^84 * unitSize s ^ 14 * s^2
def radius (s : ℕ) := 2^20 * unitSize s ^ 4
def rounds (s : ℕ) := 80*s
def height (m d s : ℕ) := m + d * rounds s

variable {s d m : ℕ}

theorem unit_pos (s : ℕ) : 0 < unitSize s := by unfold unitSize; positivity

theorem len_le (s : ℕ) : s ≤ unitSize s := Nat.lt_two_pow_self.le

theorem breadth_pos (hs : 1 ≤ s) : 1 ≤ breadth s := by
  have hp := unit_pos s
  exact Nat.succ_le_of_lt (by unfold breadth; positivity : 0 < breadth s)

theorem radius_pos (s : ℕ) : 0 < radius s := by unfold radius unitSize; positivity

theorem height_le (hm : m ≤ unitSize s ^ 2) (hd : d ≤ unitSize s) :
    height m d s + 1 ≤ 82 * unitSize s ^ 2 := by
  have hp : 1 ≤ unitSize s ^ 2 := Nat.one_le_pow 2 _ (unit_pos _)
  have h := Nat.mul_le_mul hd (Nat.mul_le_mul_left 80 (len_le s))
  unfold height rounds
  nlinarith only [hm,hp,h]

theorem levels_le (hs : 1 ≤ s) (hd : d ≤ unitSize s) :
    levels d (breadth s) + 1 ≤ 128*s := by
  have h : 16*d*breadth s ≤ 2^(88+s*17) := by
    refine le_trans (Nat.mul_le_mul (Nat.mul_le_mul_left 16 hd)
      (Nat.mul_le_mul_left (2^84 * unitSize s ^ 14) (Nat.pow_le_pow_left (len_le s) 2))) ?_
    rw [pow_add,pow_mul,unitSize]
    exact le_of_eq (by ring)
  have hu := Nat.log_mono_right (b := 2) h
  rw [Nat.log_pow (by norm_num : 1 < 2)] at hu
  unfold levels
  omega

theorem width_scale (hs : 1 ≤ s) (hd : d ≤ unitSize s) (hm : m ≤ unitSize s ^ 2) :
    32 * (2*m) * (levels d (breadth s)+1)^2 * radius s ^ 3 ≤ breadth s := by
  have hb := levels_le hs hd
  calc
    _ ≤ 32 * (2 * unitSize s ^ 2) * (128*s)^2 * radius s ^ 3 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hm))
        (Nat.pow_le_pow_left hb _))
    _ ≤ breadth s := by
      unfold radius breadth
      have hx : 0 ≤ unitSize s ^ 14 * s^2 := Nat.zero_le _
      nlinarith only [hx]

theorem round_scale (hs : 1 ≤ s) : 8 * radius s ^ 3 ≤ 2 ^ rounds s := by
  have h : 63+s*12 ≤ rounds s := by unfold rounds; omega
  refine le_trans ?_ (Nat.pow_le_pow_right (by norm_num : 0 < 2) h)
  rw [pow_add,pow_mul,radius,unitSize]
  exact le_of_eq (by ring)

theorem decay (hs : 1 ≤ s) :
    (1/2:ℝ)^rounds s ≤ (1/(radius s:ℝ))^3 / 8 := by
  have hr : (0:ℝ) < radius s := by exact_mod_cast radius_pos s
  rw [div_pow,one_pow,div_pow,one_pow,div_div,div_le_div_iff₀ (by positivity) (by positivity)]
  rw [one_mul,one_mul,mul_comm]
  exact_mod_cast round_scale hs

theorem width_real (hs : 1 ≤ s) (hd : d ≤ unitSize s) (hm : m ≤ unitSize s ^ 2) :
    4 * ((((2*m:ℕ):ℝ)) * (((levels d (breadth s):ℝ)+1)^2 / breadth s)) ≤
      (1/(radius s:ℝ))^3 / 8 := by
  have hr : (0:ℝ) < radius s := by exact_mod_cast radius_pos s
  have hb : (0:ℝ) < breadth s := by exact_mod_cast breadth_pos hs
  have hh : 32 * (2*(m:ℝ)) * ((levels d (breadth s):ℝ)+1)^2 * (radius s:ℝ)^3 ≤ breadth s := by
    exact_mod_cast width_scale hs hd hm
  push_cast
  rw [div_pow,one_pow,div_div,← mul_div_assoc,← mul_div_assoc,
    div_le_div_iff₀ hb (by positivity)]
  linarith only [hh]

#print axioms width_real
#print axioms decay
end CriticalCounting.Threshold.Spin.Fast
