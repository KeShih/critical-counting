import CriticalCounting.Ising.Cost.TimeM
import CriticalCounting.Ising.SpineOuter

/-!
# Cost of the outer numerical parameters

Paper (§1.2): "It justifies truncating at `K = O_Δ(log((n+2)/ε))` at `z = 1`." and (§1.4) the
per-ratio accuracy `O_Δ(ε/n)`. The formalized parameters (`Ising/SpineOuter.lean`) are the
rational ratio floor `ρ = ratioQ Δ`, the truncation depth
`K = depth d N ε ρ = d · clog₂ ⌈12 d² N/(ε ρ)⌉` and the local oracle tolerance
`η = localError K N ε ρ = ε ρ /(4 N (K+1))`.

Monadic mirrors with value theorems: `ratioM_val`, `depthM_val`, `localErrorM_val`.
Explicit bounds (bit model of `Ising/Cost/TimeM.lean`):
* `ratioM_time_le`: `time ≤ (6Δ+12)(2R_Δ+1)²`, `R_Δ = 6Δ(8 size Δ + 46) + 12 size Δ + 75`,
  and `sizeQ_ratioQ_le`: `sizeQ ρ ≤ R_Δ` (a constant for fixed `Δ`);
* `depthM_time_le`: `time ≤ 10(2H+3)²` with `H = 2 size d + size N + sizeQ ε + sizeQ ρ + 8`,
  and `depth_le`: `K ≤ d·(H+1)` — the explicit form of `K = O_Δ(log(N/ε))`;
* `localErrorM_time_le`: `time ≤ 7(L+1)²`, `L = sizeQ ε + sizeQ ρ + size N + size K + 8`,
  and `sizeQ_localError_le`: `sizeQ η ≤ L`.

Deviations: `x^n` is charged as `n` multiplications (`powQ`); `ratioM` assumes nothing on `Δ`
for its value, while its time bound holds for every `Δ`.
-/

namespace CriticalCounting.Ising.Cost
open TimeM
open CriticalCounting.Ising.Spine.Plan

theorem sizeQ_ofNat_12 : sizeQ (12 : ℚ) = 5 := by decide
theorem sizeQ_ofNat_4 : sizeQ (4 : ℚ) = 4 := by decide
theorem size_six : Nat.size 6 = 3 := by decide

/-! ## The ratio floor `ρ` -/

/-- Monadic `ratioQ`. -/
def ratioM (Δ : ℕ) : TimeM ℚ := do
  let D ← castQ Δ
  let d ← subQ D 1
  let i ← divQ 1 d
  let a ← subQ 1 i
  let c ← addQ 1 i
  let g ← divQ a c
  let n ← mulN 6 Δ
  let p ← powQ g n
  let p3 ← powQ a 3
  mulQ p p3

theorem ratioM_val (Δ : ℕ) : (ratioM Δ).val = ratioQ Δ := by
  simp only [ratioM, val_bind, castQ, subQ, divQ, addQ, mulN, mulQ, val_charge, powQ_val, ratioQ]

/-- Size budget of the ratio computation. -/
def ratioSize (Δ : ℕ) : ℕ := 6 * Δ * (8 * Nat.size Δ + 46) + 12 * Nat.size Δ + 75

def ratioBound (Δ : ℕ) : ℕ := (6 * Δ + 12) * (2 * ratioSize Δ + 1) ^ 2

/-- The intermediate values of `ratioQ`. -/
def rd (Δ : ℕ) : ℚ := (Δ:ℚ) - 1
def ri (Δ : ℕ) : ℚ := 1 / rd Δ
def ra (Δ : ℕ) : ℚ := 1 - ri Δ
def rc (Δ : ℕ) : ℚ := 1 + ri Δ
def rg (Δ : ℕ) : ℚ := ra Δ / rc Δ

theorem ratioQ_eq (Δ : ℕ) : ratioQ Δ = rg Δ ^ (6 * Δ) * ra Δ ^ 3 := rfl

private theorem ratio_sizes (Δ : ℕ) :
    sizeQ (Δ:ℚ) = Nat.size Δ + 1 ∧ sizeQ (rd Δ) ≤ 2 * Nat.size Δ + 7 ∧
    sizeQ (ri Δ) ≤ 2 * Nat.size Δ + 9 ∧
    sizeQ (ra Δ) ≤ 4 * Nat.size Δ + 23 ∧ sizeQ (rc Δ) ≤ 4 * Nat.size Δ + 23 ∧
    sizeQ (rg Δ) ≤ 8 * Nat.size Δ + 46 := by
  have hD : sizeQ (Δ:ℚ) = Nat.size Δ + 1 := sizeQ_natCast Δ
  have hd : sizeQ (rd Δ) ≤ 2 * Nat.size Δ + 7 := by
    have := sizeQ_sub_le (Δ:ℚ) 1; rw [sizeQ_one] at this; unfold rd; omega
  have hi : sizeQ (ri Δ) ≤ 2 * Nat.size Δ + 9 := by
    have := sizeQ_div_le 1 (rd Δ); rw [sizeQ_one] at this; unfold ri; omega
  have ha : sizeQ (ra Δ) ≤ 4 * Nat.size Δ + 23 := by
    have := sizeQ_sub_le 1 (ri Δ); rw [sizeQ_one] at this; unfold ra; omega
  have hc : sizeQ (rc Δ) ≤ 4 * Nat.size Δ + 23 := by
    have := sizeQ_add_le 1 (ri Δ); rw [sizeQ_one] at this; unfold rc; omega
  have hg : sizeQ (rg Δ) ≤ 8 * Nat.size Δ + 46 := by
    have := sizeQ_div_le (ra Δ) (rc Δ); unfold rg; omega
  exact ⟨hD, hd, hi, ha, hc, hg⟩

theorem sizeQ_ratioQ_le (Δ : ℕ) : sizeQ (ratioQ Δ) ≤ ratioSize Δ := by
  obtain ⟨-, -, -, ha, -, hg⟩ := ratio_sizes Δ
  have h1 := sizeQ_mul_le (rg Δ ^ (6 * Δ)) (ra Δ ^ 3)
  have h2 := sizeQ_pow_le (rg Δ) (6 * Δ)
  have h3 := sizeQ_pow_le (ra Δ) 3
  have h4 : 6 * Δ * sizeQ (rg Δ) ≤ 6 * Δ * (8 * Nat.size Δ + 46) := Nat.mul_le_mul_left _ hg
  rw [ratioQ_eq]
  unfold ratioSize
  omega

theorem ratioM_time_le (Δ : ℕ) : (ratioM Δ).time ≤ ratioBound Δ := by
  obtain ⟨hD, hd, hi, ha, hc, hg⟩ := ratio_sizes Δ
  set s := Nat.size Δ with hs
  set R := ratioSize Δ with hR
  set P := 6 * Δ * (8 * s + 46) with hP
  have hRP : R = P + 12 * s + 75 := by simp only [hR, ratioSize, hP, hs]
  set Q := (2 * R + 1) ^ 2 with hQ
  have sq : ∀ x, x ≤ 2 * R + 1 → x ^ 2 ≤ Q := fun x hx => Nat.pow_le_pow_left hx 2
  have hp := powQ_time (rg Δ) (6 * Δ)
  have hp' : (6 * Δ + 1) * sizeQ (rg Δ) + 3 ≤ 2 * R + 1 := by
    have : (6 * Δ + 1) * sizeQ (rg Δ) ≤ (6 * Δ + 1) * (8 * s + 46) := Nat.mul_le_mul_left _ hg
    have e : (6 * Δ + 1) * (8 * s + 46) = P + (8 * s + 46) := by simp only [hP]; ring
    omega
  have hpow : (powQ (rg Δ) (6 * Δ)).time ≤ 6 * Δ * Q :=
    hp.trans (Nat.mul_le_mul_left _ (sq _ hp'))
  have hp3 := powQ_time (ra Δ) 3
  have hpow3 : (powQ (ra Δ) 3).time ≤ 3 * Q :=
    hp3.trans (Nat.mul_le_mul_left _ (sq _ (by omega)))
  have hsp : sizeQ (rg Δ ^ (6 * Δ)) ≤ P + 2 := by
    have := sizeQ_pow_le (rg Δ) (6 * Δ)
    have : 6 * Δ * sizeQ (rg Δ) ≤ P := Nat.mul_le_mul_left _ hg
    omega
  have hsp3 := sizeQ_pow_le (ra Δ) 3
  have h6 : Nat.size 6 = 3 := size_six
  have t1 : Nat.size Δ + 1 ≤ Q := by
    have := sq (Nat.size Δ + 1) (by omega); nlinarith
  have t2 := sq (sizeQ (Δ:ℚ) + sizeQ 1 + 1) (by rw [sizeQ_one]; omega)
  have t3 := sq (sizeQ 1 + sizeQ (rd Δ) + 1) (by rw [sizeQ_one]; omega)
  have t4 := sq (sizeQ 1 + sizeQ (ri Δ) + 1) (by rw [sizeQ_one]; omega)
  have t6 := sq (sizeQ (ra Δ) + sizeQ (rc Δ) + 1) (by omega)
  have t7 := sq (3 + Nat.size Δ + 1) (by omega)
  have t8 := sq (sizeQ (rg Δ ^ (6 * Δ)) + sizeQ (ra Δ ^ 3) + 1) (by omega)
  have e : (6 * Δ + 12) * Q = 6 * Δ * Q + 12 * Q := by ring
  simp only [ratioM, time_bind, castQ, subQ, divQ, addQ, mulN, mulQ, time_charge,
    val_charge, powQ_val, sizeN]
  change _ + ((sizeQ (Δ:ℚ) + sizeQ 1 + 1) ^ 2 + ((sizeQ 1 + sizeQ (rd Δ) + 1) ^ 2 +
    ((sizeQ 1 + sizeQ (ri Δ) + 1) ^ 2 + ((sizeQ 1 + sizeQ (ri Δ) + 1) ^ 2 +
    ((sizeQ (ra Δ) + sizeQ (rc Δ) + 1) ^ 2 + ((Nat.size 6 + Nat.size Δ + 1) ^ 2 +
    ((powQ (rg Δ) (6 * Δ)).time + ((powQ (ra Δ) 3).time +
    (sizeQ (rg Δ ^ (6 * Δ)) + sizeQ (ra Δ ^ 3) + 1) ^ 2)))))))) ≤ _
  rw [h6]
  unfold ratioBound
  rw [← hR, ← hQ, e]
  omega

/-! ## The truncation depth `K` -/

/-- Monadic `height d N ε ρ = 12 d² N/(ε ρ)`. -/
def heightM (d N : ℕ) (ε ρ : ℚ) : TimeM ℚ := do
  let dq ← castQ d
  let d2 ← mulQ dq dq
  let a ← mulQ 12 d2
  let nq ← castQ N
  let h1 ← mulQ a nq
  let er ← mulQ ε ρ
  divQ h1 er

/-- Monadic `depth d N ε ρ = d · clog₂ ⌈height⌉`. -/
def depthM (d N : ℕ) (ε ρ : ℚ) : TimeM ℕ := do
  let h ← heightM d N ε ρ
  let t ← ceilQ h
  let c ← clog2 t
  mulN d c

theorem heightM_val (d N : ℕ) (ε ρ : ℚ) : (heightM d N ε ρ).val = height d N ε ρ := by
  simp only [heightM, val_bind, castQ, mulQ, divQ, val_charge, height, sq]

theorem depthM_val (d N : ℕ) (ε ρ : ℚ) : (depthM d N ε ρ).val = depth d N ε ρ := by
  simp only [depthM, val_bind, heightM_val, ceilQ, clog2, mulN, val_charge, depth, threshold]

/-- Size budget of the depth computation. -/
def depthSize (d N : ℕ) (ε ρ : ℚ) : ℕ := 2 * Nat.size d + Nat.size N + sizeQ ε + sizeQ ρ + 8

def depthBound (d N : ℕ) (ε ρ : ℚ) : ℕ := 10 * (2 * depthSize d N ε ρ + 3) ^ 2

theorem sizeQ_height_le (d N : ℕ) (ε ρ : ℚ) : sizeQ (height d N ε ρ) ≤ depthSize d N ε ρ := by
  have h1 := sizeQ_mul_le (d:ℚ) (d:ℚ)
  have h2 := sizeQ_mul_le 12 ((d:ℚ) * d)
  have h3 := sizeQ_mul_le (12 * ((d:ℚ) * d)) (N:ℚ)
  have h4 := sizeQ_mul_le ε ρ
  have h5 := sizeQ_div_le (12 * ((d:ℚ) * d) * N) (ε * ρ)
  rw [sizeQ_natCast] at h1 h3
  rw [sizeQ_ofNat_12] at h2
  unfold height depthSize
  rw [sq]
  omega

theorem depth_le (d N : ℕ) (ε ρ : ℚ) : depth d N ε ρ ≤ d * (depthSize d N ε ρ + 1) := by
  unfold depth threshold
  apply Nat.mul_le_mul_left
  have h1 := clog_le_size ⌈height d N ε ρ⌉₊
  have h2 := size_ceil_le (height d N ε ρ)
  have h3 := sizeQ_height_le d N ε ρ
  omega

theorem depthM_time_le (d N : ℕ) (ε ρ : ℚ) : (depthM d N ε ρ).time ≤ depthBound d N ε ρ := by
  set H := depthSize d N ε ρ with hH
  set Q := (2 * H + 3) ^ 2 with hQ
  have sq' : ∀ x, x ≤ 2 * H + 3 → x ^ 2 ≤ Q := fun x hx => Nat.pow_le_pow_left hx 2
  have h1 := sizeQ_mul_le (d:ℚ) (d:ℚ)
  have h2 := sizeQ_mul_le 12 ((d:ℚ) * d)
  have h3 := sizeQ_mul_le (12 * ((d:ℚ) * d)) (N:ℚ)
  have h4 := sizeQ_mul_le ε ρ
  have h5 := sizeQ_height_le d N ε ρ
  have hn1 := sizeQ_natCast d
  have hn2 := sizeQ_natCast N
  rw [sizeQ_natCast] at h1 h3
  rw [sizeQ_ofNat_12] at h2
  have hc := size_ceil_le (height d N ε ρ)
  have hcl := clog_le_size ⌈height d N ε ρ⌉₊
  have hcs := size_le_self (Nat.clog 2 ⌈height d N ε ρ⌉₊)
  simp only [depthM, heightM, time_bind, val_bind, castQ, mulQ, divQ, ceilQ, clog2, mulN,
    time_charge, val_charge, sizeN]
  have e : (12 * ((d:ℚ) * d) * N) / (ε * ρ) = height d N ε ρ := by
    unfold height; rw [sq]
  rw [e]
  have hH2 : H = 2 * Nat.size d + Nat.size N + sizeQ ε + sizeQ ρ + 8 := by
    simp only [hH, depthSize]
  have t1 : Nat.size d + 1 ≤ Q := by have := sq' (Nat.size d + 1) (by omega); nlinarith
  have t2 := sq' (sizeQ (d:ℚ) + sizeQ (d:ℚ) + 1) (by omega)
  have t3 := sq' (sizeQ 12 + sizeQ ((d:ℚ) * d) + 1) (by rw [sizeQ_ofNat_12]; omega)
  have t4 : Nat.size N + 1 ≤ Q := by have := sq' (Nat.size N + 1) (by omega); nlinarith
  have t5 := sq' (sizeQ (12 * ((d:ℚ) * d)) + sizeQ (N:ℚ) + 1) (by omega)
  have t6 := sq' (sizeQ ε + sizeQ ρ + 1) (by omega)
  have t7 := sq' (sizeQ (12 * ((d:ℚ) * d) * N) + sizeQ (ε * ρ) + 1) (by omega)
  have t8 := sq' (sizeQ (height d N ε ρ) + 1) (by omega)
  have t9 := sq' (Nat.size ⌈height d N ε ρ⌉₊ + 1) (by omega)
  have t10 := sq' (Nat.size d + Nat.size (Nat.clog 2 ⌈height d N ε ρ⌉₊) + 1) (by omega)
  show _ ≤ 10 * Q
  omega

/-! ## The local tolerance `η` -/

/-- Monadic `localError K N ε ρ = ε ρ/(4 N (K+1))`. -/
def localErrorM (K N : ℕ) (ε ρ : ℚ) : TimeM ℚ := do
  let er ← mulQ ε ρ
  let nq ← castQ N
  let a ← mulQ 4 nq
  let k1 ← addN K 1
  let kq ← castQ k1
  let b ← mulQ a kq
  divQ er b

theorem localErrorM_val (K N : ℕ) (ε ρ : ℚ) :
    (localErrorM K N ε ρ).val = localError K N ε ρ := by
  simp only [localErrorM, val_bind, mulQ, castQ, addN, divQ, val_charge, localError]
  push_cast
  ring

def localSize (K N : ℕ) (ε ρ : ℚ) : ℕ := sizeQ ε + sizeQ ρ + Nat.size N + Nat.size K + 8

def localBound (K N : ℕ) (ε ρ : ℚ) : ℕ := 7 * (localSize K N ε ρ + 1) ^ 2

theorem localErrorM_time_le (K N : ℕ) (ε ρ : ℚ) :
    (localErrorM K N ε ρ).time ≤ localBound K N ε ρ ∧
    sizeQ (localError K N ε ρ) ≤ localSize K N ε ρ := by
  set L := localSize K N ε ρ with hL
  set Q := (L + 1) ^ 2 with hQ
  have sq' : ∀ x, x ≤ L + 1 → x ^ 2 ≤ Q := fun x hx => Nat.pow_le_pow_left hx 2
  have h1 := sizeQ_mul_le ε ρ
  have h2 := sizeQ_mul_le 4 (N:ℚ)
  have h3 := sizeQ_mul_le (4 * (N:ℚ)) ((K + 1 : ℕ) : ℚ)
  have h4 := sizeQ_div_le (ε * ρ) (4 * (N:ℚ) * ((K + 1 : ℕ) : ℚ))
  have hK := size_add_le K 1
  rw [size_one] at hK
  rw [sizeQ_natCast] at h2 h3
  rw [sizeQ_ofNat_4] at h2
  have hv : localError K N ε ρ = ε * ρ / (4 * (N:ℚ) * ((K + 1 : ℕ) : ℚ)) := by
    unfold localError; push_cast; ring
  have hL2 : L = sizeQ ε + sizeQ ρ + Nat.size N + Nat.size K + 8 := by simp only [hL, localSize]
  refine ⟨?_, by rw [hv]; omega⟩
  simp only [localErrorM, time_bind, mulQ, castQ, addN, divQ, time_charge,
    val_charge, sizeN]
  have t1 := sq' (sizeQ ε + sizeQ ρ + 1) (by omega)
  have t2 : Nat.size N + 1 ≤ Q := by have := sq' (Nat.size N + 1) (by omega); nlinarith
  have t3 := sq' (sizeQ 4 + sizeQ (N:ℚ) + 1) (by rw [sizeQ_ofNat_4, sizeQ_natCast]; omega)
  have t4 : Nat.size K + Nat.size 1 + 1 ≤ Q := by
    have := sq' (Nat.size K + Nat.size 1 + 1) (by rw [size_one]; omega); nlinarith
  have t5 : Nat.size (K + 1) + 1 ≤ Q := by
    have := sq' (Nat.size (K + 1) + 1) (by omega); nlinarith
  have t6 := sq' (sizeQ (4 * (N:ℚ)) + sizeQ ((K + 1 : ℕ) : ℚ) + 1)
    (by rw [sizeQ_natCast]; omega)
  have t7 := sq' (sizeQ (ε * ρ) + sizeQ (4 * (N:ℚ) * ((K + 1 : ℕ) : ℚ)) + 1) (by omega)
  show _ ≤ 7 * Q
  omega

end CriticalCounting.Ising.Cost
