import Ising64.Scale
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Size

/-!
Each cost is a function of the binary length s. The degree tracks powers
of X = 2^s. Logarithms and fixed constants are kept in the coefficient
(s+1)^k until the last bound. All operations below carry proofs.
-/
namespace CriticalCounting.Threshold.Spin.Fast

structure Work (f : ℕ → ℕ) where
  degree : ℕ
  bound : ∃ k : ℕ, ∀ s : ℕ, 1 ≤ s → f s ≤ (s+1)^k * (unitSize s)^degree

namespace Work

variable {f g : ℕ → ℕ}

theorem const_le (n : ℕ) {s : ℕ} (hs : 1 ≤ s) : n ≤ (s+1)^n :=
  (Nat.lt_two_pow_self (n := n)).le.trans (Nat.pow_le_pow_left (by omega : 2 ≤ s+1) _)

def const (n : ℕ) : Work (fun _ => n) :=
  ⟨0,n,fun _ hs => by simpa using const_le n hs⟩

def bits : Work (fun s => s) :=
  ⟨0,1,fun s _ => by simp⟩

def unit : Work unitSize :=
  ⟨1,0,fun s _ => by simp⟩

def add (a : Work f) (b : Work g) : Work (fun s => f s + g s) := by
  refine ⟨max a.degree b.degree,?_⟩
  obtain ⟨k,hk⟩ := a.bound
  obtain ⟨l,hl⟩ := b.bound
  refine ⟨max k l + 1, fun s hs => ?_⟩
  have hp := unit_pos s
  let z := (s+1)^max k l * unitSize s ^ max a.degree b.degree
  have h₁ : f s ≤ z := (hk s hs).trans (Nat.mul_le_mul
    (Nat.pow_le_pow_right (by omega) (le_max_left _ _))
    (Nat.pow_le_pow_right hp (le_max_left _ _)))
  have h₂ : g s ≤ z := (hl s hs).trans (Nat.mul_le_mul
    (Nat.pow_le_pow_right (by omega) (le_max_right _ _))
    (Nat.pow_le_pow_right hp (le_max_right _ _)))
  rw [pow_succ',mul_assoc]
  exact (Nat.add_le_add h₁ h₂).trans
    ((two_mul z).symm.le.trans (Nat.mul_le_mul_right _ (by omega)))

def mul (a : Work f) (b : Work g) : Work (fun s => f s * g s) := by
  refine ⟨a.degree+b.degree,?_⟩
  obtain ⟨k,hk⟩ := a.bound
  obtain ⟨l,hl⟩ := b.bound
  refine ⟨k+l,fun s hs => (Nat.mul_le_mul (hk s hs) (hl s hs)).trans_eq ?_⟩
  rw [pow_add,pow_add]
  ring

def pow (a : Work f) (j : ℕ) : Work (fun s => f s ^ j) := by
  refine ⟨a.degree*j,?_⟩
  obtain ⟨k,hk⟩ := a.bound
  refine ⟨k*j,fun s hs => (Nat.pow_le_pow_left (hk s hs) j).trans_eq ?_⟩
  rw [mul_pow,pow_mul,pow_mul]

def size (a : Work f) : Work (fun s => (f s).size) := by
  refine ⟨0,?_⟩
  obtain ⟨k,hk⟩ := a.bound
  refine ⟨k+a.degree+1,fun s hs => ?_⟩
  have h : f s ≤ 2^(s*(k+a.degree)) := by
    rw [pow_mul,pow_add]
    exact (hk s hs).trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left Nat.lt_two_pow_self _))
  have u := Nat.size_le_size h
  rw [Nat.size_pow] at u
  rw [pow_zero,mul_one,pow_succ']
  exact u.trans (by
    rw [add_mul,one_mul]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (const_le _ hs))
      (Nat.one_le_pow _ _ (by omega)))

def mono (a : Work f) (hle : ∀ s, 1 ≤ s → g s ≤ f s) : Work g := by
  refine ⟨a.degree,?_⟩
  obtain ⟨k,hk⟩ := a.bound
  exact ⟨k,fun s hs => (hle s hs).trans (hk s hs)⟩

open Real in
theorem absorb (k : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ s : ℕ, 1 ≤ s →
    ((s:ℝ)+1)^k ≤ C * (unitSize s:ℝ) := by
  have hl : 0 < log 2 := log_pos (by norm_num)
  refine ⟨(2 / log 2)^k * k.factorial,by positivity,fun s hs => ?_⟩
  have hs' : (1:ℝ) ≤ s := by exact_mod_cast hs
  have h := pow_div_factorial_le_exp ((s:ℝ)*log 2) (by positivity) k
  rw [exp_natCast_mul,exp_log (by norm_num : (0:ℝ)<2),div_le_iff₀ (by positivity)] at h
  have hu : (unitSize s:ℝ) = (2:ℝ)^s := by simp [unitSize]
  calc
    _ ≤ ((2 / log 2) * ((s:ℝ)*log 2))^k := by
      apply pow_le_pow_left₀ (by positivity)
      rw [div_mul_eq_mul_div,le_div_iff₀ hl]
      linarith [mul_le_mul_of_nonneg_right hs' hl.le]
    _ ≤ (2 / log 2)^k * (2^s * k.factorial) := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by rw [hu]; ring

theorem finish (a : Work f) {d : ℕ} (hd : a.degree ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℕ, 1 ≤ s → (f s:ℝ) ≤ C * (unitSize s:ℝ)^(d+1) := by
  obtain ⟨k,hk⟩ := a.bound
  obtain ⟨C,hC,h⟩ := absorb k
  refine ⟨C,hC,fun s hs => ?_⟩
  have hv : (f s:ℝ) ≤ ((s:ℝ)+1)^k * (unitSize s:ℝ)^d := by
    exact_mod_cast (hk s hs).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (unit_pos _) hd))
  rw [pow_succ',← mul_assoc]
  exact hv.trans (mul_le_mul_of_nonneg_right (h s hs) (by positivity))

#print axioms finish
end Work
end CriticalCounting.Threshold.Spin.Fast
