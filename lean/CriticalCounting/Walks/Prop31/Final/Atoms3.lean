import CriticalCounting.Walks.Prop31.Final.Atoms2

/-!
# Walks Prop 3.1, lane L18 (Final): polynomial bounds of the factors of (eq:one), part 3

Lane L13's coefficients `coefR` (prediction, B4.2.11: `(dP_c)² 384 k (m+1)²`, `m` the number of
dyadic bins at `η = e^{-L²}`), `coefM` (B4.2.11 crossing and slot terms) and the bound `N` on the
number of exceptional departures (B4.2.8: `2k(V_b + S) + τ₀⁻¹S`).

## Main statements
`coefR_PB`, `coefM_PB`, `N1_le`, `N1_PB`.
-/

noncomputable section

open Real

namespace CriticalCounting.Walks.Prop31.Final

open CriticalCounting.Walks.Prop31 CriticalCounting.Walks.Prop31.Moment
  CriticalCounting.Walks.Prop31.WordA CriticalCounting.Walks.Prop31.Word
  CriticalCounting.Walks.Prop31.Wire9 CriticalCounting.Walks.Prop31.Predict
  CriticalCounting.Walks.Prop31.Predict.FinFilt

variable {d : ℕ} {L : ℝ}

lemma one_le_Cβ : (1 : ℝ) ≤ √(22 + 18 * (d : ℝ)) := by
  rw [Real.le_sqrt (by norm_num) (by positivity)]; have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  linarith

/-- The constant of `coefR_PB`. -/
def cCR (d : ℕ) (Cm : ℝ) : ℝ :=
  (d : ℝ) ^ 2 * (cPc d Cm * cbf d ^ 3) ^ 2 * (384 * 11 *
    (2 * √(22 + 18 * (d : ℝ)) * (320 * exp 5 * cbf d ^ 2) + 3) ^ 2)

/-- **`coefR` is polynomial** (`k = ⌈10L²⌉`, `η = e^{-L²}`). -/
lemma coefR_PB (hL : 1 ≤ L) {Cm β : ℝ} (hCm : 0 ≤ Cm) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) :
    PB (coefR (d := d) (√(22 + 18 * d)) (cM (bf d L)) (ηf L) (Pcan d (bf d L) (2 + 2 * Cm * β))
      (kf L)) L (cCR d Cm) 22 := by
  have hcb : 0 ≤ cbf d := by linarith [one_le_cbf (d := d)]
  have hcPc : 0 ≤ cPc d Cm := by unfold cPc; positivity
  have hPc := Pcan_PB (d := d) hCm hβ0 hβ1 (one_le_bf L) (bf_PB' hL) hcb hcPc
  have hPc0 : 0 ≤ Pcan d (bf d L) (2 + 2 * Cm * β) := by
    unfold Pcan Kc
    have hb := one_le_bf (d := d) L
    have : 0 ≤ 2 + 2 * Cm * β := by positivity
    have hKT := KT_nonneg (d := d)
    have : (0 : ℝ) ≤ bf d L := by linarith
    positivity
  have hCM1 := cM_ge_one (one_le_bf (d := d) L)
  have hCβ := one_le_Cβ (d := d)
  have hbin := binCount_le (L := L) (show 1 ≤ √(22 + 18 * (d : ℝ)) * cM (bf d L) by nlinarith)
  have hCMp := cMb_PB (d := d) hL
  unfold PB at hPc hCMp
  have hL2 : L ^ 2 ≤ L ^ 4 := pow_le_pow_right₀ hL (by norm_num)
  have hL4 : 1 ≤ L ^ 4 := one_le_pow₀ hL
  have hbin' : (binCount (ηf L) (√(22 + 18 * (d : ℝ))) (cM (bf d L)) : ℝ) + 1 ≤
      (2 * √(22 + 18 * (d : ℝ)) * (320 * exp 5 * cbf d ^ 2) + 3) * L ^ 4 := by
    have h1 : √(22 + 18 * (d : ℝ)) * cM (bf d L) ≤
        √(22 + 18 * (d : ℝ)) * ((320 * exp 5 * cbf d ^ 2) * L ^ 4) :=
      mul_le_mul_of_nonneg_left hCMp (by linarith)
    nlinarith
  have hk := kf_le hL
  have hbin0 : (0 : ℝ) ≤ (binCount (ηf L) (√(22 + 18 * (d : ℝ))) (cM (bf d L)) : ℝ) + 1 := by
    positivity
  have hdP : ((d : ℝ) * Pcan d (bf d L) (2 + 2 * Cm * β)) ^ 2 ≤
      (d : ℝ) ^ 2 * (cPc d Cm * cbf d ^ 3) ^ 2 * L ^ 12 := by
    rw [mul_pow]
    have : Pcan d (bf d L) (2 + 2 * Cm * β) ^ 2 ≤ (cPc d Cm * cbf d ^ 3 * L ^ 6) ^ 2 :=
      pow_le_pow_left₀ hPc0 hPc 2
    calc (d : ℝ) ^ 2 * Pcan d (bf d L) (2 + 2 * Cm * β) ^ 2
        ≤ (d : ℝ) ^ 2 * (cPc d Cm * cbf d ^ 3 * L ^ 6) ^ 2 :=
          mul_le_mul_of_nonneg_left this (by positivity)
      _ = _ := by ring
  have hsq : ((binCount (ηf L) (√(22 + 18 * (d : ℝ))) (cM (bf d L)) : ℝ) + 1) ^ 2 ≤
      ((2 * √(22 + 18 * (d : ℝ)) * (320 * exp 5 * cbf d ^ 2) + 3) * L ^ 4) ^ 2 :=
    pow_le_pow_left₀ hbin0 hbin' 2
  have hk0 : (0 : ℝ) ≤ kf L := Nat.cast_nonneg _
  unfold PB coefR cCR
  have hA0 : 0 ≤ ((d : ℝ) * Pcan d (bf d L) (2 + 2 * Cm * β)) ^ 2 := sq_nonneg _
  calc ((d : ℝ) * Pcan d (bf d L) (2 + 2 * Cm * β)) ^ 2 *
        (384 * (kf L : ℝ) * ((binCount (ηf L) (√(22 + 18 * (d : ℝ))) (cM (bf d L)) : ℝ) + 1) ^ 2)
      ≤ ((d : ℝ) ^ 2 * (cPc d Cm * cbf d ^ 3) ^ 2 * L ^ 12) *
        (384 * (11 * L ^ 2) * (((2 * √(22 + 18 * (d : ℝ)) * (320 * exp 5 * cbf d ^ 2) + 3) *
          L ^ 4) ^ 2)) := by
        apply mul_le_mul hdP _ (by positivity) (by positivity)
        apply mul_le_mul (by linarith) hsq (by positivity) (by positivity)
    _ = _ := by ring

/-- The constant of `coefM_PB`. -/
def cCMf (d : ℕ) (Cm : ℝ) : ℝ :=
  ((1 + d) ^ 2 + 18 * (2 * (1 + 2 * |kappa d| + d)) ^ 2 * 121 + 4 * kappa d ^ 2) *
    ((2 + 2 * Cm) * (64 * exp 5) * cbf d ^ 2) ^ 2

/-- **`coefM` is polynomial.** -/
lemma coefM_PB (hL : 1 ≤ L) {Cm β : ℝ} (hCm : 0 ≤ Cm) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) :
    PB (coefM (d := d) (cD Cm β (bf d L)) (kf L)) L (cCMf d Cm) 12 := by
  have hcb : 0 ≤ cbf d := by linarith [one_le_cbf (d := d)]
  have hC := cD_PB hCm hβ0 hβ1 (bf_PB' (d := d) hL) (bf_pos L).le hcb
  set c1 := (2 + 2 * Cm) * (64 * exp 5) * cbf d ^ 2
  have hC0 : 0 ≤ cD Cm β (bf d L) := by
    unfold cD; have := bf_pos (d := d) L; have : 0 ≤ 2 + 2 * Cm * β := by positivity
    positivity
  unfold PB at hC
  have hC2 : cD Cm β (bf d L) ^ 2 ≤ c1 ^ 2 * L ^ 8 := by
    calc cD Cm β (bf d L) ^ 2 ≤ (c1 * L ^ 4) ^ 2 := pow_le_pow_left₀ hC0 hC 2
      _ = _ := by ring
  have hk := kf_le hL
  have hk0 : (0 : ℝ) ≤ kf L := Nat.cast_nonneg _
  have hk2 : (kf L : ℝ) ^ 2 ≤ 121 * L ^ 4 := by nlinarith
  have hL8 : L ^ 8 ≤ L ^ 12 := pow_le_pow_right₀ hL (by norm_num)
  have hL1 : 1 ≤ L ^ 4 := one_le_pow₀ hL
  unfold PB coefM cCMf cXi
  set κ := kappa d
  set C := cD Cm β (bf d L)
  have ha : 0 ≤ (1 + (d : ℝ)) ^ 2 := sq_nonneg _
  have hb : 0 ≤ (2 * (1 + 2 * |κ| + d)) ^ 2 := sq_nonneg _
  have hc : 0 ≤ 4 * κ ^ 2 := by positivity
  have hc12 : 0 ≤ c1 ^ 2 := sq_nonneg _
  have e : (2 * (1 + 2 * |κ| + d) * C) ^ 2 = (2 * (1 + 2 * |κ| + d)) ^ 2 * C ^ 2 := by ring
  rw [e]
  have t1 : (1 + (d : ℝ)) ^ 2 * C ^ 2 ≤ (1 + d) ^ 2 * (c1 ^ 2 * L ^ 12) :=
    mul_le_mul_of_nonneg_left (hC2.trans (mul_le_mul_of_nonneg_left hL8 hc12)) ha
  have t2 : 18 * ((2 * (1 + 2 * |κ| + d)) ^ 2 * C ^ 2) * (kf L : ℝ) ^ 2 ≤
      18 * (2 * (1 + 2 * |κ| + d)) ^ 2 * 121 * (c1 ^ 2 * L ^ 12) := by
    have h1 : C ^ 2 * (kf L : ℝ) ^ 2 ≤ (c1 ^ 2 * L ^ 8) * (121 * L ^ 4) :=
      mul_le_mul hC2 hk2 (sq_nonneg _) (by positivity)
    have h2 : (c1 ^ 2 * L ^ 8) * (121 * L ^ 4) = 121 * (c1 ^ 2 * L ^ 12) := by ring
    nlinarith
  have t3 : 4 * κ ^ 2 * C ^ 2 ≤ 4 * κ ^ 2 * (c1 ^ 2 * L ^ 12) :=
    mul_le_mul_of_nonneg_left (hC2.trans (mul_le_mul_of_nonneg_left hL8 hc12)) hc
  nlinarith

/-- The constant of `N1_le`. -/
def cNf (d : ℕ) : ℝ := 132066 + 256 * d * cbf d ^ 2 + 3

/-- **The count `N + 1`**: `⌈2k(V_b + S) + τ₀⁻¹S⌉ + 1 ≤ c_N L⁴ S`. -/
lemma N1_le (hd : 2 ≤ d) (hL : 1 ≤ L) {S Vb : ℝ} (hS1 : 1 ≤ S) (hSVb : S ≤ Vb)
    (hVb : Vb ≤ 2000 * (L + 2) * S) :
    ((⌈2 * (kf L : ℝ) * (Vb + S) + (τf d (bf d L))⁻¹ * S⌉₊ : ℕ) : ℝ) + 1 ≤ cNf d * L ^ 4 * S := by
  have hk := kf_le hL
  have hτ := τinv_PB (d := d) hd hL
  unfold PB at hτ
  have hx : 0 ≤ 2 * (kf L : ℝ) * (Vb + S) + (τf d (bf d L))⁻¹ * S := by
    have : 0 ≤ (τf d (bf d L))⁻¹ := by rw [τinv_eq hd (bf_pos L)]; positivity
    have : (0 : ℝ) ≤ kf L := Nat.cast_nonneg _
    have : 0 ≤ Vb + S := by linarith
    positivity
  have hc := Nat.ceil_lt_add_one hx
  have hL4 : 1 ≤ L ^ 4 := one_le_pow₀ hL
  have hL3 : L ^ 3 ≤ L ^ 4 := pow_le_pow_right₀ hL (by norm_num)
  have hS0 : 0 ≤ S := by linarith
  have h1 : 2 * (kf L : ℝ) * (Vb + S) ≤ 132066 * L ^ 4 * S := by
    have hVS : Vb + S ≤ 6003 * L * S := by nlinarith
    have hk0 : (0 : ℝ) ≤ kf L := Nat.cast_nonneg _
    calc 2 * (kf L : ℝ) * (Vb + S) ≤ 2 * (11 * L ^ 2) * (6003 * L * S) := by
          apply mul_le_mul (by linarith) hVS (by linarith) (by positivity)
      _ = 132066 * L ^ 3 * S := by ring
      _ ≤ 132066 * L ^ 4 * S := by gcongr
  have h2 : (τf d (bf d L))⁻¹ * S ≤ 256 * d * cbf d ^ 2 * L ^ 4 * S :=
    mul_le_mul_of_nonneg_right hτ hS0
  have h3 : (2 : ℝ) ≤ 3 * L ^ 4 * S := by nlinarith
  unfold cNf
  nlinarith

end CriticalCounting.Walks.Prop31.Final
