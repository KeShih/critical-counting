import CritFPTAS.CITNM_mkParM_chain
import CritFPTAS.CITNM_Xb_caps

/-!
# CN-M2e `mkParM_time_le` (proved)

`mkParM = mkXT >>= sufM` (`MPC.mkParM_eq`, `CITNM_mkParM_chain.lean`); the `X` segment is
`MPT.mkXT_time` (`CITNM_mkParM_time_1.lean:12`) and the suffix `MPC.sufM_time` at the scale
`R = S ^ (kθ + kp + 10)`, `S = n + h + sizeQ η + ⌈η⁻¹⌉₊ + 2`. Reused: `powQ_time`, the `TimeM`
size lemmas, `Xb_cap10` (`CITNM_Xb_caps.lean:13`), `MPT.mkXT_val`, `MPT.reps_eq`.
Negative search: no previous `mkParM_time_le` existed in `CritFPTAS`.
-/

set_option linter.unusedSectionVars false

namespace CritFPTAS.CITNM

open CriticalCounting.Ising.Cost CriticalCounting.Ising.Cost.TimeM CriticalCounting.Walks.Cost
open CritFPTAS.CITN

/-- Linear primitive charge cap. -/
theorem lin_cap {a b M : ℕ} (ha : a ≤ M) (hb : b ≤ M) : a + b + 1 ≤ 2 * M + 1 := by omega

/-- Squared primitive charge cap. -/
theorem sq_cap {a b M : ℕ} (ha : a ≤ M) (hb : b ≤ M) : (a + b + 1) ^ 2 ≤ (2 * M + 1) ^ 2 :=
  Nat.pow_le_pow_left (lin_cap ha hb) 2

/-- `powQ_time` at a common cap on exponent and base size (`TimeM.lean:331`). -/
theorem powQ_time_le_cap {x : ℚ} {n M : ℕ} (hn : n ≤ M) (hx : sizeQ x ≤ M) :
    (powQ x n).time ≤ M * ((M + 1) * M + 3) ^ 2 := by
  have h := powQ_time x n
  have h1 : (n + 1) * sizeQ x + 3 ≤ (M + 1) * M + 3 := by
    have := Nat.mul_le_mul (show n + 1 ≤ M + 1 by omega) hx
    omega
  have h2 : ((n + 1) * sizeQ x + 3) ^ 2 ≤ ((M + 1) * M + 3) ^ 2 := Nat.pow_le_pow_left h1 2
  calc (powQ x n).time ≤ n * ((n + 1) * sizeQ x + 3) ^ 2 := h
    _ ≤ M * ((M + 1) * M + 3) ^ 2 := Nat.mul_le_mul hn h2

/-- `Xb` is quartic in the frozen time scale (`CITNDefs.lean:339`). -/
theorem Xb_le (n h : ℕ) (η : ℚ) :
    Xb n h η ≤ 64 * (n + h + sizeQ η + ⌈η⁻¹⌉₊ + 2) ^ 4 := by
  unfold Xb
  set S := n + h + sizeQ η + ⌈η⁻¹⌉₊ + 2 with hS
  have h1 : n + 2 ≤ S := by omega
  have h2 : h + 1 ≤ S := by omega
  have h3 : ⌈η⁻¹⌉₊ + 1 ≤ S := by omega
  have h4 : (n + 2) ^ 2 ≤ S ^ 2 := Nat.pow_le_pow_left h1 2
  calc 64 * (n + 2) ^ 2 * (h + 1) * (⌈η⁻¹⌉₊ + 1)
      ≤ 64 * S ^ 2 * S * S := by gcongr
    _ = 64 * S ^ 4 := by ring

/-- `Jc` is bounded using `Nat.log_le_self` (`CITNDefs.lean:345`). -/
theorem Jc_le (p : Prec) (n h : ℕ) (η : ℚ) :
    Jc p (Xb n h η) ≤
      (p.kθ + 1) * (4 * p.kp + p.kθ + 9) *
        (64 * (n + h + sizeQ η + ⌈η⁻¹⌉₊ + 2) ^ 4 + 1) := by
  unfold Jc
  have hX := Xb_le n h η
  have hlog : Nat.log 2 (Xb n h η) ≤ Xb n h η := Nat.log_le_self 2 (Xb n h η)
  gcongr
  omega

/-- `k < S ^ k` for `S ≥ 2`. -/
theorem lt_pow_self' {S : ℕ} (hS : 2 ≤ S) (k : ℕ) : k < S ^ k :=
  k.lt_two_pow_self.trans_le (Nat.pow_le_pow_left hS k)

/-- Packing `9` and `48` copies of `S ^ M` into `S ^ (M + 6)`. -/
theorem pack {S A B M : ℕ} (hS : 2 ≤ S) (hA : A ≤ 9 * S ^ M) (hB : B ≤ 48 * S ^ M) :
    A + B ≤ S ^ (M + 6) := by
  have e3 : 64 ≤ S ^ 6 := by
    calc 64 = 2 ^ 6 := by norm_num
      _ ≤ S ^ 6 := Nat.pow_le_pow_left hS 6
  rw [pow_add]
  nlinarith

/-- **CN-M2e**: the parameter mirror runs in polynomial time, degree depending on `kθ, kp`. -/
theorem mkParM_time_le : ∀ kθ kp : ℕ, ∃ C : ℕ, ∀ (kc n h : ℕ) (η : ℚ), 0 < η →
    (mkParM ⟨kθ, kp, kc⟩ n h η).time ≤ (n + h + sizeQ η + ⌈η⁻¹⌉₊ + 2) ^ C := by
  intro kθ kp
  refine ⟨1006 + 60 * (kθ + kp + 10), fun kc n h η _ => ?_⟩
  set S := n + h + sizeQ η + ⌈η⁻¹⌉₊ + 2 with hS
  have hS2 : 2 ≤ S := by omega
  have hS1 : 1 ≤ S := by omega
  set E := kθ + kp + 10 with hE
  set R := S ^ E with hRdef
  have hSR : ∀ j, j ≤ E → S ^ j ≤ R := fun j hj => Nat.pow_le_pow_right hS1 hj
  have hR : 10 ≤ R := by
    have := lt_pow_self' hS2 10; have := hSR 10 (by omega); omega
  have hX : Xb n h η ≤ R ^ 1 := by
    rw [pow_one]; exact (Xb_cap10 n h η).trans (hSR 10 (by omega))
  have hk : kθ ≤ R ^ 1 := by
    rw [pow_one]; exact (lt_pow_self' hS2 kθ).le.trans (hSR kθ (by omega))
  have hp : kp ≤ R ^ 1 := by
    rw [pow_one]; exact (lt_pow_self' hS2 kp).le.trans (hSR kp (by omega))
  have hh : h ≤ R ^ 1 := by
    rw [pow_one]; exact (show h ≤ S ^ 1 by rw [pow_one]; omega).trans (hSR 1 (by omega))
  rw [MPC.mkParM_eq, time_bind, MPT.mkXT_val]
  have h1 := MPT.mkXT_time kθ kp n h η
  rw [MPT.reps_eq, ← hS, ← pow_mul] at h1
  have h2 := MPC.sufM_time hR ⟨kθ, kp, kc⟩ h (Xb n h η) hX hk hp hh
  rw [hRdef, ← pow_mul] at h2
  have e1 : S ^ (10 * 100) ≤ S ^ (1000 + 60 * E) := by
    apply Nat.pow_le_pow_right hS1; omega
  have e2 : S ^ (E * 60) ≤ S ^ (1000 + 60 * E) := by
    apply Nat.pow_le_pow_right hS1; omega
  refine (pack hS2 (h1.trans (Nat.mul_le_mul_left 9 e1))
    (h2.trans (Nat.mul_le_mul_left 48 e2))).trans (Nat.pow_le_pow_right hS1 (by omega))

end CritFPTAS.CITNM
