import CritFPTAS.CITNM_mkParM_base

set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000

namespace CritFPTAS.CITNM.MPT

open CriticalCounting.Ising.Cost CriticalCounting.Ising.Cost.TimeM CriticalCounting.Walks.Cost
open CritFPTAS.CITN

/-- Time of the `X` segment by its nine explicit charges. -/
theorem mkXT_time (kθ kp n h : ℕ) (η : ℚ) :
    (mkXT n h η).time ≤ reps 9
      (((n + h + sizeQ η + ⌈η⁻¹⌉₊ + 2) ^ 10) ^ 100) := by
  let S := n + h + sizeQ η + ⌈η⁻¹⌉₊ + 2
  let R := S ^ 10
  change (mkXT n h η).time ≤ reps 9 (R ^ 100)
  have hS2 : 2 ≤ S := by dsimp [S]; omega
  have hS1 : 1 ≤ S := by omega
  have hSR : S ≤ R := by
    have h : S ^ 1 ≤ S ^ 10 := Nat.pow_le_pow_right hS1 (by omega)
    simpa only [pow_one] using h
  have hR : 2 ≤ R := hS2.trans hSR
  have hR1 : 1 ≤ R := by omega
  have hR44 : R ≤ R ^ 44 := by
    simpa only [pow_one] using Nat.pow_le_pow_right hR1 (show 1 ≤ 44 by omega)
  have hOne : (1 : ℕ) ≤ R ^ 44 := Nat.one_le_pow _ _ hR1
  have hηR : sizeQ η ≤ R := (by dsimp [S]; omega : sizeQ η ≤ S).trans hSR
  have h64S : 64 ≤ S ^ 6 := by
    calc 64 = 2 ^ 6 := by norm_num
      _ ≤ S ^ 6 := Nat.pow_le_pow_left hS2 6
  have h64R : (64 : ℕ) ≤ R := h64S.trans (by
    change S ^ 6 ≤ S ^ 10
    exact Nat.pow_le_pow_right hS1 (by omega))
  simp only [mkXT, time_bind, divQ, ceilQ, addN, mulN, time_charge, val_charge]
  set ie : ℚ := 1 / η
  set ce := ⌈ie⌉₊
  set ce1 := ce + 1
  set n2 := n + 2
  set n22 := n2 * n2
  set a1 := 64 * n22
  set h1 := h + 1
  set a2 := a1 * h1
  have hie : sizeQ ie ≤ R := by
    have h := sizeQ_div_le (1 : ℚ) η
    rw [sizeQ_one] at h
    exact h.trans (by omega)
  have hce : sizeN ce ≤ R ^ 2 := by
    exact (size_ceil_le ie).trans (by
      have h1 : R + 1 ≤ R ^ 2 := by nlinarith [Nat.one_le_pow 2 R (by omega), Nat.le_self_pow (n := 2) (by omega) R]
      omega)
  have hce1 : sizeN ce1 ≤ R := by
    have hceS : ce1 ≤ S := by
      dsimp [ce1, ce, ie]
      rw [one_div]
      dsimp [S]
      omega
    exact (size_le_self ce1).trans (hceS.trans hSR)
  have hn2 : sizeN n2 ≤ R := by
    have hn : n2 ≤ S := by dsimp [n2, S]; omega
    exact (size_le_self n2).trans (hn.trans hSR)
  have hn22 : sizeN n22 ≤ R ^ 2 := by
    have hn2S : n2 ≤ S := by dsimp [n2, S]; omega
    have hn : n22 ≤ S ^ 2 := by
      simpa only [n22, pow_two] using Nat.mul_le_mul hn2S hn2S
    have hS2R : S ^ 2 ≤ R := by
      change S ^ 2 ≤ S ^ 10
      exact Nat.pow_le_pow_right hS1 (by omega)
    have hRR : R ≤ R ^ 2 := Nat.le_self_pow (n := 2) (by omega) R
    exact (size_le_self n22).trans (hn.trans (hS2R.trans hRR))
  have ha1 : sizeN a1 ≤ R ^ 8 := by
    have hn2S : n2 ≤ S := by dsimp [n2, S]; omega
    have hn : n22 ≤ S ^ 2 := by
      simpa only [n22, pow_two] using Nat.mul_le_mul hn2S hn2S
    have ha0 : a1 ≤ 64 * S ^ 2 := Nat.mul_le_mul_left _ hn
    have ha : a1 ≤ S ^ 8 := by
      calc a1 ≤ 64 * S ^ 2 := ha0
        _ ≤ S ^ 6 * S ^ 2 := Nat.mul_le_mul_right _ h64S
        _ = S ^ 8 := by ring
    have hS8R : S ^ 8 ≤ R := by
      change S ^ 8 ≤ S ^ 10
      exact Nat.pow_le_pow_right hS1 (by omega)
    have hRR : R ≤ R ^ 8 := by
      simpa only [pow_one] using Nat.pow_le_pow_right hR1 (show 1 ≤ 8 by omega)
    exact (size_le_self a1).trans (ha.trans (hS8R.trans hRR))
  have hh1 : sizeN h1 ≤ R := by
    have hh : h1 ≤ S := by dsimp [h1, S]; omega
    exact (size_le_self h1).trans (hh.trans hSR)
  have ha2 : sizeN a2 ≤ R := by
    have ha1v : a1 ≤ S ^ 8 := by
      have hn2S : n2 ≤ S := by dsimp [n2, S]; omega
      have hn : n22 ≤ S ^ 2 := by
        simpa only [n22, pow_two] using Nat.mul_le_mul hn2S hn2S
      have ha0 : a1 ≤ 64 * S ^ 2 := Nat.mul_le_mul_left _ hn
      calc a1 ≤ 64 * S ^ 2 := ha0
        _ ≤ S ^ 6 * S ^ 2 := Nat.mul_le_mul_right _ h64S
        _ = S ^ 8 := by ring
    have ha : a2 ≤ R := by
      calc a2 ≤ S ^ 8 * S := Nat.mul_le_mul ha1v (by dsimp [h1, S]; omega)
        _ = S ^ 9 := by ring
        _ ≤ R := Nat.pow_le_pow_right hS1 (by omega)
    exact (size_le_self a2).trans ha
  have hcap (a : ℕ) (ha : a ≤ R) : a ≤ R ^ 44 := ha.trans hR44
  have t1 : (sizeQ (1 : ℚ) + sizeQ η + 1) ^ 2 ≤ R ^ 100 :=
    bin100 hR (by rw [sizeQ_one]; exact hR.trans hR44) (hcap _ hηR)
  have t2 : (sizeQ ie + 1) ^ 2 ≤ R ^ 100 := un100 hR (hcap _ hie)
  have t3 : sizeN ce + sizeN 1 + 1 ≤ R ^ 100 :=
    lin100 hR (hce.trans (Nat.pow_le_pow_right hR1 (show 2 ≤ 44 by omega))) (by simpa [sizeN, size_one] using hOne)
  have t4 : sizeN n + sizeN 2 + 1 ≤ R ^ 100 := by
    apply lin100 hR ((size_le_self n).trans (by dsimp [S]; omega) |>.trans hSR |>.trans hR44)
    have h2 : sizeN 2 ≤ 2 := size_le_self 2
    exact hcap _ (h2.trans (by omega) |>.trans hSR)
  have t5 : (sizeN n2 + sizeN n2 + 1) ^ 2 ≤ R ^ 100 := bin100 hR (hcap _ hn2) (hcap _ hn2)
  have t6 : (sizeN 64 + sizeN n22 + 1) ^ 2 ≤ R ^ 100 :=
    bin100 hR (hcap _ ((size_le_self 64).trans h64R))
      (hn22.trans (Nat.pow_le_pow_right hR1 (show 2 ≤ 44 by omega)))
  have t7 : sizeN h + sizeN 1 + 1 ≤ R ^ 100 :=
    lin100 hR ((size_le_self h).trans (by dsimp [S]; omega) |>.trans hSR |>.trans hR44)
      (by simpa [sizeN, size_one] using hOne)
  have t8 : (sizeN a1 + sizeN h1 + 1) ^ 2 ≤ R ^ 100 :=
    bin100 hR (ha1.trans (Nat.pow_le_pow_right hR1 (show 8 ≤ 44 by omega))) (hcap _ hh1)
  have t9 : (sizeN a2 + sizeN ce1 + 1) ^ 2 ≤ R ^ 100 := bin100 hR (hcap _ ha2) (hcap _ hce1)
  rw [reps_eq]
  omega

end CritFPTAS.CITNM.MPT
