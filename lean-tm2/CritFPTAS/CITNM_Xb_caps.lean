import CritFPTAS.CITNMDefs

/-! # Elementary caps for `CITN.Xb` -/

set_option maxHeartbeats 50000

namespace CritFPTAS.CITNM

open CriticalCounting.Ising.Cost
open CritFPTAS.CITN

/-- `Xb` is at most `S^10` for `S = n+h+sizeQ η+ceil(η⁻¹)+2`. -/
theorem Xb_cap10 (n h : ℕ) (η : ℚ) :
    Xb n h η ≤ (n + h + sizeQ η + ⌈η⁻¹⌉₊ + 2) ^ 10 := by
  let S := n + h + sizeQ η + ⌈η⁻¹⌉₊ + 2
  change Xb n h η ≤ S ^ 10
  have hS2 : 2 ≤ S := by dsimp [S]; omega
  have hn : n + 2 ≤ S := by dsimp [S]; omega
  have hh : h + 1 ≤ S := by dsimp [S]; omega
  have hc : ⌈η⁻¹⌉₊ + 1 ≤ S := by dsimp [S]; omega
  have h64 : 64 ≤ S ^ 6 := by
    calc 64 = 2 ^ 6 := by norm_num
      _ ≤ S ^ 6 := Nat.pow_le_pow_left hS2 6
  have hX4 : Xb n h η ≤ 64 * S ^ 4 := by
    unfold Xb
    calc 64 * (n + 2) ^ 2 * (h + 1) * (⌈η⁻¹⌉₊ + 1)
        ≤ 64 * S ^ 2 * S * S := by gcongr
      _ = 64 * S ^ 4 := by
        have e : S ^ 4 = S ^ 2 * S * S := by
          rw [show 4 = 2 + 1 + 1 by omega, pow_add, pow_add, pow_one]
        rw [e]
        simp only [mul_assoc]
  calc Xb n h η ≤ 64 * S ^ 4 := hX4
    _ ≤ S ^ 6 * S ^ 4 := Nat.mul_le_mul_right _ h64
    _ = S ^ 10 := by rw [show 10 = 6 + 4 by omega, pow_add]

/-- One more than `Xb` is at most `S^11`. -/
theorem Xb_succ_cap (n h : ℕ) (η : ℚ) :
    Xb n h η + 1 ≤ (n + h + sizeQ η + ⌈η⁻¹⌉₊ + 2) ^ 11 := by
  let S := n + h + sizeQ η + ⌈η⁻¹⌉₊ + 2
  change Xb n h η + 1 ≤ S ^ 11
  have hS2 : 2 ≤ S := by dsimp [S]; omega
  have hS1 : 1 ≤ S := by omega
  have hX10 := Xb_cap10 n h η
  change Xb n h η ≤ S ^ 10 at hX10
  have h2 : 2 * S ^ 10 ≤ S ^ 11 := by
    calc 2 * S ^ 10 ≤ S * S ^ 10 := Nat.mul_le_mul_right _ hS2
      _ = S ^ 11 := by rw [show 11 = 1 + 10 by omega, pow_add, pow_one]
  calc Xb n h η + 1 ≤ S ^ 10 + 1 := Nat.add_le_add_right hX10 1
    _ ≤ 2 * S ^ 10 := by have := Nat.one_le_pow 10 S (by omega); omega
    _ ≤ S ^ 11 := h2

/-- `Jc` dominated using `Nat.log_le_self`. -/
theorem Jc_le_cap (p : Prec) (n h : ℕ) (η : ℚ) :
    Jc p (Xb n h η) ≤
      (p.kθ + 1) * (4 * p.kp + p.kθ + 9) *
        (64 * (n + h + sizeQ η + ⌈η⁻¹⌉₊ + 2) ^ 4 + 1) := by
  unfold Jc
  have hX : Xb n h η ≤ 64 * (n + h + sizeQ η + ⌈η⁻¹⌉₊ + 2) ^ 4 := by
    unfold Xb
    set S := n + h + sizeQ η + ⌈η⁻¹⌉₊ + 2 with hS
    have h1 : n + 2 ≤ S := by omega
    have h2 : h + 1 ≤ S := by omega
    have h3 : ⌈η⁻¹⌉₊ + 1 ≤ S := by omega
    have h4 : (n + 2) ^ 2 ≤ S ^ 2 := Nat.pow_le_pow_left h1 2
    calc 64 * (n + 2) ^ 2 * (h + 1) * (⌈η⁻¹⌉₊ + 1)
        ≤ 64 * S ^ 2 * S * S := by gcongr
      _ = 64 * S ^ 4 := by ring
  have hlog : Nat.log 2 (Xb n h η) ≤ Xb n h η := Nat.log_le_self 2 (Xb n h η)
  gcongr
  omega

/-- `Jc` at the common exponent `2A+50`. -/
theorem Jc_cap (kθ kp kc n h : ℕ) (η : ℚ) :
    Jc ⟨kθ, kp, kc⟩ (Xb n h η) ≤
      (n + h + sizeQ η + ⌈η⁻¹⌉₊ + 2) ^
        (4 * ((kθ + 1) * (4 * kp + kθ + 9)) + 50) := by
  let S := n + h + sizeQ η + ⌈η⁻¹⌉₊ + 2
  let A := (kθ + 1) * (4 * kp + kθ + 9)
  change Jc ⟨kθ, kp, kc⟩ (Xb n h η) ≤ S ^ (4 * A + 50)
  have hS2 : 2 ≤ S := by dsimp [S]; omega
  have hS1 : 1 ≤ S := by omega
  have hself (a : ℕ) : a ≤ S ^ a :=
    (Nat.lt_two_pow_self (n := a)).le.trans (Nat.pow_le_pow_left hS2 a)
  have hX10 : Xb n h η ≤ S ^ 10 := by
    change Xb n h η ≤ (n + h + sizeQ η + ⌈η⁻¹⌉₊ + 2) ^ 10
    exact Xb_cap10 n h η
  have h1 : 64 * S ^ 4 + 1 ≤ S ^ 11 := by
    have h2 : 2 * S ^ 10 ≤ S ^ 11 := by
      calc 2 * S ^ 10 ≤ S * S ^ 10 := Nat.mul_le_mul_right _ hS2
        _ = S ^ 11 := by rw [show 11 = 1 + 10 by omega, pow_add, pow_one]
    have h64 : 64 ≤ S ^ 6 := by
      calc 64 = 2 ^ 6 := by norm_num
        _ ≤ S ^ 6 := Nat.pow_le_pow_left hS2 6
    have h0 : 64 * S ^ 4 ≤ S ^ 10 := by
      calc 64 * S ^ 4 ≤ S ^ 6 * S ^ 4 := Nat.mul_le_mul_right _ h64
        _ = S ^ 10 := by rw [show 10 = 6 + 4 by omega, pow_add]
    have hpos : 1 ≤ S ^ 10 := Nat.one_le_pow 10 S (by omega)
    omega
  refine (Jc_le_cap ⟨kθ, kp, kc⟩ n h η).trans ?_
  change A * (64 * S ^ 4 + 1) ≤ S ^ (4 * A + 50)
  calc A * (64 * S ^ 4 + 1) ≤ S ^ A * S ^ 11 := Nat.mul_le_mul (hself A) h1
    _ = S ^ (A + 11) := by rw [pow_add]
    _ ≤ S ^ (4 * A + 50) := Nat.pow_le_pow_right hS1 (by omega)

/-- The raw `clog` product obeys the same cap. -/
theorem Jc_clog_cap (kθ kp n h : ℕ) (η : ℚ) :
    ((kθ + 1) * (4 * kp + kθ + 9)) * (Nat.clog 2 (Xb n h η + 1) - 1 + 1) ≤
      (n + h + sizeQ η + ⌈η⁻¹⌉₊ + 2) ^
        (4 * ((kθ + 1) * (4 * kp + kθ + 9)) + 50) := by
  let S := n + h + sizeQ η + ⌈η⁻¹⌉₊ + 2
  let A := (kθ + 1) * (4 * kp + kθ + 9)
  change A * (Nat.clog 2 (Xb n h η + 1) - 1 + 1) ≤ S ^ (4 * A + 50)
  have hS2 : 2 ≤ S := by dsimp [S]; omega
  have hS1 : 1 ≤ S := by omega
  have hself (a : ℕ) : a ≤ S ^ a :=
    (Nat.lt_two_pow_self (n := a)).le.trans (Nat.pow_le_pow_left hS2 a)
  have hX1S : Xb n h η + 1 ≤ S ^ 11 := by
    change Xb n h η + 1 ≤ (n + h + sizeQ η + ⌈η⁻¹⌉₊ + 2) ^ 11
    exact Xb_succ_cap n h η
  have hcl : Nat.clog 2 (Xb n h η + 1) - 1 + 1 ≤ S ^ 11 := by
    have h1 := (clog_le_size (Xb n h η + 1)).trans (size_le_self _)
    omega
  calc A * (Nat.clog 2 (Xb n h η + 1) - 1 + 1) ≤ S ^ A * S ^ 11 :=
        Nat.mul_le_mul (hself A) hcl
    _ = S ^ (A + 11) := by rw [pow_add]
    _ ≤ S ^ (4 * A + 50) := Nat.pow_le_pow_right hS1 (by omega)

/-- `θ` and `1+θ` at the common parameter cap. -/
theorem thQ_caps (kθ kp kc n h : ℕ) (η : ℚ) :
    sizeQ (thQ ⟨kθ, kp, kc⟩) ≤
        (n + h + sizeQ η + ⌈η⁻¹⌉₊ + 2) ^
          (4 * ((kθ + 1) * (4 * kp + kθ + 9)) + 50) ∧
      sizeQ (1 + thQ ⟨kθ, kp, kc⟩) ≤
        (n + h + sizeQ η + ⌈η⁻¹⌉₊ + 2) ^
          (4 * ((kθ + 1) * (4 * kp + kθ + 9)) + 50) := by
  let S := n + h + sizeQ η + ⌈η⁻¹⌉₊ + 2
  let A := (kθ + 1) * (4 * kp + kθ + 9)
  change sizeQ (thQ ⟨kθ, kp, kc⟩) ≤ S ^ (4 * A + 50) ∧
    sizeQ (1 + thQ ⟨kθ, kp, kc⟩) ≤ S ^ (4 * A + 50)
  have hS2 : 2 ≤ S := by dsimp [S]; omega
  have hS1 : 1 ≤ S := by omega
  have hkA : kθ ≤ A := by dsimp [A]; nlinarith
  have hA9 : 9 ≤ A := by dsimp [A]; nlinarith
  have hself (a : ℕ) : a ≤ S ^ a :=
    (Nat.lt_two_pow_self (n := a)).le.trans (Nat.pow_le_pow_left hS2 a)
  have hk : sizeQ (kθ : ℚ) ≤ kθ + 1 := by
    rw [sizeQ_natCast]
    have := size_le_self kθ
    omega
  have hk1 : sizeQ ((kθ : ℚ) + 1) ≤ 2 * kθ + 7 := by
    have h := sizeQ_add_le (kθ : ℚ) 1
    rw [sizeQ_one] at h
    omega
  have hdiv := sizeQ_div_le (1 : ℚ) ((kθ : ℚ) + 1)
  rw [sizeQ_one] at hdiv
  have hthA : sizeQ (thQ ⟨kθ, kp, kc⟩) ≤ 2 * A + 10 := by
    change sizeQ (1 / ((kθ : ℚ) + 1)) ≤ _
    omega
  have htbA : sizeQ (1 + thQ ⟨kθ, kp, kc⟩) ≤ 4 * A + 25 := by
    calc sizeQ (1 + thQ ⟨kθ, kp, kc⟩)
        ≤ 2 * (sizeQ (1 : ℚ) + sizeQ (thQ ⟨kθ, kp, kc⟩)) + 1 := sizeQ_add_le _ _
      _ ≤ 2 * (2 + (2 * A + 10)) + 1 := by
        rw [sizeQ_one]
        exact Nat.add_le_add_right (Nat.mul_le_mul_left 2 (Nat.add_le_add_left hthA 2)) 1
      _ = 4 * A + 25 := by ring
  have hE1 : 2 * A + 10 ≤ 4 * A + 50 := by omega
  have hE2 : 4 * A + 25 ≤ 4 * A + 50 := by omega
  constructor
  · exact hthA.trans ((hself (2 * A + 10)).trans (Nat.pow_le_pow_right hS1 hE1))
  · exact htbA.trans ((hself (4 * A + 25)).trans (Nat.pow_le_pow_right hS1 hE2))

/-- `Xb` is nonzero. -/
theorem Xb_ne_zero (n h : ℕ) (η : ℚ) : Xb n h η ≠ 0 := by
  unfold Xb
  positivity

end CritFPTAS.CITNM
