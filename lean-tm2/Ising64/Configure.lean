import Ising64.Scale
import DegreeFree.Ising.Product

/-! From one bit length to the geometric tail and the entire compression budget. -/
namespace CriticalCounting.Threshold.Spin.Fast
open Finset

structure Fits (m d q s : ℕ) : Prop where
  positive : 1 ≤ s
  block : d ≤ unitSize s
  total : (m+1)*(q+1) ≤ unitSize s ^ 2

variable {s d m q : ℕ}

theorem Fits.edges (f : Fits m d q s) : m ≤ unitSize s ^ 2 :=
  le_trans (by nlinarith : m ≤ (m+1)*(q+1)) f.total

theorem Fits.precision (f : Fits m d q s) :
    67 * ((height m d s:ℝ)+1) * (1 / (radius s:ℝ)) ≤ 1 / (divisor m q:ℝ) := by
  have hr : (0:ℝ) < radius s := by exact_mod_cast radius_pos s
  have hd : (0:ℝ) < divisor m q := by exact_mod_cast divisor_pos m q
  have hn : 67 * (height m d s+1) * divisor m q ≤ radius s := by
    have ht : divisor m q ≤ 8 * unitSize s ^ 2 := by
      rw [divisor,mul_assoc]; exact Nat.mul_le_mul_left 8 f.total
    refine le_trans (Nat.mul_le_mul (Nat.mul_le_mul_left 67 (height_le f.edges f.block)) ht) ?_
    unfold radius
    nlinarith only [Nat.zero_le (unitSize s ^ 4)]
  rw [← mul_div_assoc,mul_one,div_le_div_iff₀ hr hd,one_mul]
  exact_mod_cast hn

variable {E : Type} [Fintype E]

def program (L : Layout E d) (t : E → ℚ) (s : ℕ) : Program E d :=
  ⟨L,t,breadth s,rounds s⟩

omit [Fintype E] in
theorem ready (L : Layout E d) {t : E → ℚ} (ht : Bounded t d) (hs : 1 ≤ s) :
    (program L t s).Valid := ⟨ht,breadth_pos hs⟩

theorem Fits.local_error (f : Fits (Fintype.card E) d q s) (L : Layout E d) (t : E → ℚ) :
    4 * localBound (program L t s) ≤ (1 / (radius s:ℝ))^3 := by
  rw [localBound,slot_count]
  dsimp only [program]
  linarith only [width_real f.positive f.block f.edges,decay f.positive]

theorem Fits.tail (f : Fits (Fintype.card E) d q s) (hd : 2 ≤ d) (A : Finset E) :
    remainder d (height (Fintype.card E) d s) A.card ≤ (1 / (radius s:ℝ))^3 := by
  refine (rem_bound (k := rounds s) hd (card_le_univ A)).trans ((decay f.positive).trans ?_)
  exact div_le_self (by positivity) (by norm_num)

#print axioms Fits.precision
#print axioms Fits.local_error
end CriticalCounting.Threshold.Spin.Fast
