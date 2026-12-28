import CritFPTAS.CITNMDefs
import CriticalCounting.Walks.Cost.HCLevelCheck

/-!
# Segmented time bounds for `mkParM`

The four segments mirror `CITNM_mkParM_val.lean:82-204`; their separate proofs keep shared
intermediate values out of one large kernel term. Reused: `tb`, `TimeM` size and charge lemmas,
`powQ_time_le_cap` from `CITNM_mkParM_time_le.lean` is restated as `pow100` to avoid an import cycle.
-/

set_option linter.unusedSectionVars false
set_option maxHeartbeats 200000

namespace CritFPTAS.CITNM.MPT

open CriticalCounting.Ising.Cost CriticalCounting.Ising.Cost.TimeM CriticalCounting.Walks.Cost
open CritFPTAS.CITN

/-- First arithmetic segment of `mkParM` (`CITNMDefs.lean:557-565`). -/
def mkXT (n h : ℕ) (η : ℚ) : TimeM ℕ := do
  let ie ← divQ 1 η
  let ce ← ceilQ ie
  let ce1 ← addN ce 1
  let n2 ← addN n 2
  let n22 ← mulN n2 n2
  let a1 ← mulN 64 n22
  let h1 ← addN h 1
  let a2 ← mulN a1 h1
  mulN a2 ce1

/-- Second arithmetic segment of `mkParM` (`CITNMDefs.lean:566-586`). -/
def mkJBDT (p : Prec) (X : ℕ) : TimeM (ℚ × ℕ × ℚ × ℚ) := do
  let Xq ← castQ X
  let kq ← castQ p.kθ
  let kq1 ← addQ kq 1
  let θ ← divQ 1 kq1
  let X1 ← addN X 1
  let cl ← clog2 X1
  let lg ← subN cl 1
  let lg1 ← addN lg 1
  let kθ1 ← addN p.kθ 1
  let kp4 ← mulN 4 p.kp
  let e1 ← addN kp4 p.kθ
  let e2 ← addN e1 9
  let j1 ← mulN kθ1 e2
  let J ← mulN j1 lg1
  let tb ← addQ 1 θ
  let B ← powQ tb J
  let kp2 ← mulN 2 p.kp
  let ed ← addN kp2 4
  let Xd ← powQ Xq ed
  let δ ← divQ 1 Xd
  pure (θ, J, B, δ)

/-- Third arithmetic segment of `mkParM` (`CITNMDefs.lean:587-600`). -/
def mkEasyT (p : Prec) (h X : ℕ) (δ : ℚ) : TimeM (ℚ × ℚ × ℚ × ℚ) := do
  let Xq ← castQ X
  let er1 ← addN p.kθ p.kp
  let er ← addN er1 2
  let Xr ← powQ Xq er
  let r6 ← mulQ 6 Xr
  let ρ ← divQ 1 r6
  let δ2 ← mulQ δ δ
  let r24 ← mulQ 24 Xr
  let ζG ← divQ δ2 r24
  let ζ ← divQ 1 Xq
  let hq ← castQ h
  let hq1 ← addQ hq 1
  pure (ρ, ζG, ζ, hq1)

/-- Fourth arithmetic segment of `mkParM` (`CITNMDefs.lean:601-621`). -/
def mkMcMA1T (h J : ℕ) (B δ : ℚ) : TimeM (ℕ × ℕ) := do
  let hq ← castQ h
  let hq1 ← addQ hq 1
  let Jq ← castQ J
  let Jq1 ← addQ Jq 1
  let m1 ← mulQ 8 hq1
  let m2 ← mulQ m1 Jq1
  let B4 ← powQ B 4
  let m3 ← mulQ m2 B4
  let δ2 ← mulQ δ δ
  let m4 ← divQ m3 δ2
  let m5 ← mulQ m4 m4
  let mc0 ← ceilQ m5
  let Mc ← addN mc0 1
  let za1 ← divQ δ2 m3
  let za2 ← mulQ za1 za1
  let ζA ← divQ za2 48
  let a3 ← divQ hq1 ζA
  let a4 ← mulQ a3 a3
  let ma0 ← ceilQ a4
  let MA1 ← addN ma0 1
  pure (Mc, MA1)

private theorem addN_v (a b : ℕ) : (addN a b).val = a + b := rfl
private theorem subN_v (a b : ℕ) : (subN a b).val = a - b := rfl
private theorem mulN_v (a b : ℕ) : (mulN a b).val = a * b := rfl
private theorem castQ_v (a : ℕ) : (castQ a).val = (a : ℚ) := rfl
private theorem ceilQ_v (x : ℚ) : (ceilQ x).val = ⌈x⌉₊ := rfl
private theorem clog2_v (a : ℕ) : (clog2 a).val = Nat.clog 2 a := rfl
private theorem divQ_v (a b : ℚ) : (divQ a b).val = a / b := rfl
private theorem addQ_v (a b : ℚ) : (addQ a b).val = a + b := rfl
private theorem mulQ_v (a b : ℚ) : (mulQ a b).val = a * b := rfl

private theorem clog2_succ_log2 (m : ℕ) (hm : m ≠ 0) : Nat.clog 2 (m + 1) = Nat.log 2 m + 1 := by
  apply le_antisymm
  · rw [Nat.clog_le_iff_le_pow (b := 2) (by decide)]
    have h := Nat.lt_pow_succ_log_self (b := 2) (by decide) m
    omega
  · by_contra hc
    have h1 : Nat.clog 2 (m + 1) ≤ Nat.log 2 m := by omega
    rw [Nat.clog_le_iff_le_pow (b := 2) (by decide)] at h1
    have h2 := Nat.pow_log_le_self 2 hm
    omega

/-- Value of `mkXT`, following `CITNM_mkParM_val.lean:97`. -/
theorem mkXT_val (n h : ℕ) (η : ℚ) : (mkXT n h η).val = Xb n h η := by
  unfold mkXT Xb
  simp only [val_bind, divQ_v, ceilQ_v, addN_v, mulN_v, one_div]
  ring

/-- Value of `mkJBDT`, following `CITNM_mkParM_val.lean:128`. -/
theorem mkJBDT_val (p : Prec) (X : ℕ) (hX : X ≠ 0) :
    (mkJBDT p X).val = (thQ p, Jc p X, Bc p X, dlt p X) := by
  unfold mkJBDT
  simp only [val_bind, val_pure, castQ_v, addQ_v, divQ_v, addN_v, clog2_v,
    subN_v, mulN_v, powQ_val]
  rw [clog2_succ_log2 X hX, Nat.add_sub_cancel]
  rfl

/-- Value of `mkEasyT`, following `CITNM_mkParM_val.lean:155`. -/
theorem mkEasyT_val (p : Prec) (h X : ℕ) (δ : ℚ) :
    (mkEasyT p h X δ).val =
      (rho p X, δ ^ 2 / (24 * (X : ℚ) ^ (p.kθ + p.kp + 2)), zetaC X, (h : ℚ) + 1) := by
  unfold mkEasyT rho zetaC
  simp only [val_bind, val_pure, castQ_v, addN_v, powQ_val, mulQ_v, divQ_v,
    addQ_v, Prod.mk.injEq]
  exact ⟨trivial, by ring, trivial⟩

/-- Value of `mkMcMA1T`, following `CITNM_mkParM_val.lean:190`. -/
theorem mkMcMA1T_val (h J : ℕ) (B δ : ℚ) :
    (mkMcMA1T h J B δ).val =
      (⌈(8 * ((h : ℚ) + 1) * ((J : ℚ) + 1) * B ^ 4 / δ ^ 2) ^ 2⌉₊ + 1,
       ⌈(((h : ℚ) + 1) /
            ((δ ^ 2 / (8 * ((h : ℚ) + 1) * ((J : ℚ) + 1) * B ^ 4)) ^ 2 / 48)) ^ 2⌉₊ + 1) := by
  unfold mkMcMA1T
  simp only [val_bind, val_pure, castQ_v, addQ_v, mulQ_v, powQ_val, divQ_v,
    ceilQ_v, addN_v, Prod.mk.injEq]
  refine ⟨?_, ?_⟩
  · congr 2
    ring
  · congr 2
    ring

/-- A square cap used at the end of the Mc/MA1 chain. -/
theorem cap39 {R : ℕ} (hR : 10 ≤ R) : 2 * (R ^ 36 + R ^ 36) + 1 ≤ R ^ 39 := by
  have hR1 : 1 ≤ R := by omega
  have h2 : 4 ≤ R ^ 2 := by nlinarith
  have h3 : 4 * R ^ 36 ≤ R ^ 38 := by
    calc 4 * R ^ 36 ≤ R ^ 2 * R ^ 36 := Nat.mul_le_mul_right _ h2
      _ = R ^ 38 := by rw [← pow_add]
  have h4 : 1 ≤ R ^ 36 := Nat.one_le_pow _ _ hR1
  have h5 : R ^ 38 ≤ R ^ 39 := Nat.pow_le_pow_right hR1 (by omega)
  nlinarith [h3, h4, h5]

/-- `n` additive copies of a charge bound, exposing the remainder to `tb`. -/
def reps : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n + 1, x => x + reps n x

/-- `reps` is multiplication. -/
theorem reps_eq (n x : ℕ) : reps n x = n * x := by
  induction n with
  | zero => simp [reps]
  | succ n ih => simp only [reps, ih, Nat.succ_mul, add_comm]

/-- Binary charge cap used by all four segment proofs. -/
theorem bin100 {R a b : ℕ} (hR : 2 ≤ R) (ha : a ≤ R ^ 44) (hb : b ≤ R ^ 44) :
    (a + b + 1) ^ 2 ≤ R ^ 100 := by
  have hR1 : 1 ≤ R := by omega
  have hR44 : 1 ≤ R ^ 44 := Nat.one_le_pow _ _ hR1
  have hR46 : 2 * R ^ 44 + 1 ≤ R ^ 46 := by
    have h4 : 4 ≤ R ^ 2 := by nlinarith
    have hmul : 4 * R ^ 44 ≤ R ^ 2 * R ^ 44 := Nat.mul_le_mul_right _ h4
    have heq : R ^ 2 * R ^ 44 = R ^ 46 := by ring
    omega
  calc (a + b + 1) ^ 2 ≤ (2 * R ^ 44 + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    _ ≤ (R ^ 46) ^ 2 := Nat.pow_le_pow_left hR46 2
    _ = R ^ 92 := by ring
    _ ≤ R ^ 100 := Nat.pow_le_pow_right hR1 (by omega)

/-- Unary charge cap used by all four segment proofs. -/
theorem un100 {R a : ℕ} (hR : 2 ≤ R) (ha : a ≤ R ^ 44) : (a + 1) ^ 2 ≤ R ^ 100 := by
  simpa using bin100 hR ha (Nat.zero_le _)

/-- Linear natural charge cap used by all four segment proofs. -/
theorem lin100 {R a b : ℕ} (hR : 2 ≤ R) (ha : a ≤ R ^ 44) (hb : b ≤ R ^ 44) :
    a + b + 1 ≤ R ^ 100 := by
  exact (Nat.le_self_pow (n := 2) (by omega) _).trans (bin100 hR ha hb)

/-- Power charge cap used by all four segment proofs. -/
theorem pow100 {R : ℕ} {x : ℚ} {j : ℕ} (hR : 2 ≤ R) (hj : j ≤ R) (hx : sizeQ x ≤ R) :
    (powQ x j).time ≤ R ^ 100 := by
  have hR1 : 1 ≤ R := by omega
  have hbase : (R + 1) * R + 3 ≤ R ^ 4 := by
    have hRle2 : R ≤ R ^ 2 := Nat.le_self_pow (by omega) R
    have h4 : 3 ≤ R ^ 2 := by nlinarith
    calc (R + 1) * R + 3 = R ^ 2 + R + 3 := by ring
      _ ≤ 3 * R ^ 2 := by omega
      _ ≤ R ^ 2 * R ^ 2 := Nat.mul_le_mul_right _ h4
      _ = R ^ 4 := by ring
  calc (powQ x j).time ≤ j * ((j + 1) * sizeQ x + 3) ^ 2 := powQ_time x j
    _ ≤ R * ((R + 1) * R + 3) ^ 2 := by
      apply Nat.mul_le_mul hj
      apply Nat.pow_le_pow_left _ 2
      have h := Nat.mul_le_mul (show j + 1 ≤ R + 1 by omega) hx
      omega
    _ ≤ R * (R ^ 4) ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hbase 2)
    _ = R ^ 9 := by ring
    _ ≤ R ^ 100 := Nat.pow_le_pow_right hR1 (by omega)

/-- Power charge when the base has size at most `R^3`. -/
theorem pow100_3 {R : ℕ} {x : ℚ} {j : ℕ} (hR : 2 ≤ R) (hj : j ≤ R)
    (hx : sizeQ x ≤ R ^ 3) : (powQ x j).time ≤ R ^ 100 := by
  have hR1 : 1 ≤ R := by omega
  have hj3 : j ≤ R ^ 3 := hj.trans (by
    simpa only [pow_one] using Nat.pow_le_pow_right hR1 (show 1 ≤ 3 by omega))
  have hbase : (R ^ 3 + 1) * R ^ 3 + 3 ≤ R ^ 8 := by
    have h36 : R ^ 3 ≤ R ^ 6 := Nat.pow_le_pow_right hR1 (by omega)
    have h36' : 3 ≤ R ^ 6 := by
      have h2 : 3 ≤ R ^ 2 := by nlinarith
      exact h2.trans (Nat.pow_le_pow_right hR1 (by omega))
    calc (R ^ 3 + 1) * R ^ 3 + 3 = R ^ 6 + R ^ 3 + 3 := by ring
      _ ≤ 3 * R ^ 6 := by omega
      _ ≤ R ^ 2 * R ^ 6 := Nat.mul_le_mul_right _ (by nlinarith)
      _ = R ^ 8 := by ring
  calc (powQ x j).time ≤ j * ((j + 1) * sizeQ x + 3) ^ 2 := powQ_time x j
    _ ≤ R ^ 3 * ((R ^ 3 + 1) * R ^ 3 + 3) ^ 2 := by
      apply Nat.mul_le_mul hj3
      apply Nat.pow_le_pow_left _ 2
      have h := Nat.mul_le_mul (show j + 1 ≤ R ^ 3 + 1 by omega) hx
      omega
    _ ≤ R ^ 3 * (R ^ 8) ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hbase 2)
    _ = R ^ 19 := by ring
    _ ≤ R ^ 100 := Nat.pow_le_pow_right hR1 (by omega)


end CritFPTAS.CITNM.MPT
