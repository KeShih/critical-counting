import FPTASBoth.BitLength

/-! Relate binary operand lengths and rational power iterations to the
specific charges in the shared cost model. These bounds concern storage
and loop counts only. -/

open CriticalCounting.Ising.Cost Turing.MultiTapeTM
namespace FPTASBoth.BitLength

theorem natural_pair (a b : ℕ) :
    (encProd encNat encNat (a,b)).length ≤ 2 * (sizeN a + sizeN b + 1) := by
  simp only [length_encProd, binary]
  omega

theorem natural_operations {a b t : ℕ} (ht : sizeN a + sizeN b + 1 ≤ t) :
    (encNat (a+b)).length ≤ t ∧ (encNat (a-b)).length ≤ t ∧
    (encNat (a*b)).length ≤ t ∧ (encNat (a/b)).length ≤ t ∧
    (encNat (a%b)).length ≤ t := by
  simp only [binary, sizeN] at ht ⊢
  have ha : a.size ≤ t := by omega
  have hm := size_mul_le a b
  exact ⟨(size_add_le a b).trans ht, (size_mono (Nat.sub_le a b)).trans ha,
    hm.trans (by omega), (size_mono (Nat.div_le_self a b)).trans ha,
    (size_mono (Nat.mod_le a b)).trans ha⟩

theorem cast_width (n : ℕ) : (encRat (n : ℚ)).length = 2 * (castQ n).time + 2 := by
  rw [length_encRat]
  simp [castQ, sizeN, size_one, Nat.mul_add, Nat.add_assoc]

theorem clog_width (n : ℕ) : (encNat (Nat.clog 2 n)).length ≤ (encNat n).length :=
  by
    rw [binary, binary, sizeN, sizeN]
    exact (size_le_self _).trans (clog_le_size n)

theorem charge_lower (a b : ℚ) :
    3 * (sizeQ a + sizeQ b + 1) ≤ (sizeQ a + sizeQ b + 1) ^ 2 := by
  rw [pow_two]
  exact Nat.mul_le_mul_right _ (by have := sizeQ_pos a; have := sizeQ_pos b; omega)

theorem operands {a b : ℚ} {t : ℕ} (ht : (sizeQ a + sizeQ b + 1) ^ 2 ≤ t) :
    (encProd encRat encRat (a,b)).length ≤ 2 * t := by
  have := (charge_lower a b).trans ht
  have := pair a b
  have := sizeQ_pos a
  have := sizeQ_pos b
  omega

theorem operations {a b : ℚ} {t : ℕ} (ht : (sizeQ a + sizeQ b + 1) ^ 2 ≤ t) :
    (encRat (a+b)).length ≤ 2*t ∧ (encRat (a-b)).length ≤ 2*t ∧
    (encRat (a*b)).length ≤ 2*t ∧ (encRat (a/b)).length ≤ 2*t := by
  have := (charge_lower a b).trans ht
  have := of_size (sizeQ_add_le a b)
  have := of_size (sizeQ_sub_le a b)
  have := of_size (sizeQ_mul_le a b)
  have := of_size (sizeQ_div_le a b)
  omega

theorem ceil {x : ℚ} {t : ℕ} (ht : (ceilQ x).time ≤ t) :
    (encNat ⌈x⌉₊).length ≤ t := by
  change (sizeQ x + 1) ^ 2 ≤ t at ht
  rw [binary, sizeN]
  refine (size_ceil_le x).trans (le_trans ?_ ht)
  rw [pow_two]
  exact Nat.le_mul_of_pos_right _ (Nat.succ_pos _)

theorem power_step (x : ℚ) (n : ℕ) :
    (powQ x (n+1)).time =
      (powQ x n).time + (sizeQ (x^n) + sizeQ x + 1) ^ 2 := by
  simp only [powQ, TimeM.time_bind, powQ_val, mulQ, TimeM.time_charge]

theorem power_steps (x : ℚ) (n : ℕ) : 9*n ≤ (powQ x n).time := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ, power_step]
    have ht : 3 ≤ sizeQ (x^n) + sizeQ x + 1 := by
      have := sizeQ_pos (x^n)
      have := sizeQ_pos x
      omega
    exact Nat.add_le_add ih (Nat.pow_le_pow_left ht 2)

theorem power_mono (x : ℚ) : Monotone (fun n => (powQ x n).time) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [power_step]
  exact Nat.le_add_right _ _

/-- The initial value has six encoded bits even when zero multiplications are charged. -/
theorem power_prefix {x : ℚ} {n t : ℕ} (ht : (powQ x n).time ≤ t) (i : ℕ) (hi : i ≤ n) :
    (encRat (x^i)).length ≤ max 6 (2*t) := by
  cases i with
  | zero =>
    rw [pow_zero]
    exact (of_size sizeQ_one.le).trans (le_max_left _ _)
  | succ i =>
    have h := (power_mono x hi).trans ht
    change (powQ x (i+1)).time ≤ t at h
    rw [power_step] at h
    have hq : (sizeQ (x^i) + sizeQ x + 1) ^ 2 ≤ t := by omega
    rw [pow_succ]
    exact (operations hq).2.2.1.trans (le_max_right _ _)

theorem power_budget {x : ℚ} {n t : ℕ} (ht : (powQ x n).time ≤ t) :
    n ≤ t ∧ (encRat (powQ x n).val).length ≤ max 6 (2*t) := by
  rw [powQ_val]
  exact ⟨by have := (power_steps x n).trans ht; omega, power_prefix ht n le_rfl⟩

end FPTASBoth.BitLength

