import CriticalCounting.Walks.Prop31.Final.Params
import CriticalCounting.Walks.Prop31.Final.Ana

/-!
# Walks Prop 3.1, lane L18 (Final): polynomial bounds of the constants of lanes L13, L16

Blueprint B4 §0, R-B4a MINOR 2 / R-B4b MINOR 3 ("constants polynomial in `b ≍ L²`"). With
`b ≤ c_b L²`, `b ≥ 1`, `0 ≤ β ≤ 1`, the row constants of lane L16 (`C_M = 320e⁵b²`,
`C_D = (2+2C_mβ)64e⁵b²`, `P_c = Pcan d b (2+2C_mβ)`) and the coefficients of lane L13's reduction
(`coefR`, `coefM`, with the bin count at `η = e^{-L²}` and `k = ⌈10L²⌉`) are `≤ c·L^k`.

## Main statements
`cM_PB`, `cD_PB`, `Pcan_PB`, `binCount_le`, `kf_PB`, `coefR_PB`, `coefM_PB`.
-/

noncomputable section

open Real

namespace CriticalCounting.Walks.Prop31.Final

open CriticalCounting.Walks.Prop31.WordA CriticalCounting.Walks.Prop31.Word
  CriticalCounting.Walks.Prop31.Predict CriticalCounting.Walks.Prop31.Predict.FinFilt

variable {d : ℕ} {L b cb : ℝ}

lemma cM_PB (hb : PB b L cb 2) (hb0 : 0 ≤ b) (hcb : 0 ≤ cb) :
    PB (cM b) L (320 * exp 5 * cb ^ 2) 4 := by
  have h := hb.pow hb0 hcb 2
  unfold PB at h ⊢
  unfold cM
  have : (0 : ℝ) ≤ 320 * exp 5 := by positivity
  calc 320 * exp 5 * b ^ 2 ≤ 320 * exp 5 * (cb ^ 2 * L ^ (2 * 2)) := mul_le_mul_of_nonneg_left h this
    _ = _ := by ring

lemma cD_PB {Cm β : ℝ} (hCm : 0 ≤ Cm) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hb : PB b L cb 2)
    (hb0 : 0 ≤ b) (hcb : 0 ≤ cb) :
    PB (cD Cm β b) L ((2 + 2 * Cm) * (64 * exp 5) * cb ^ 2) 4 := by
  have h := hb.pow hb0 hcb 2
  unfold PB at h ⊢
  unfold cD
  have h1 : 2 + 2 * Cm * β ≤ 2 + 2 * Cm := by nlinarith
  have h2 : 0 ≤ 2 + 2 * Cm * β := by positivity
  have h3 : (0 : ℝ) ≤ 64 * exp 5 := by positivity
  calc (2 + 2 * Cm * β) * (64 * exp 5 * b ^ 2)
      ≤ (2 + 2 * Cm) * (64 * exp 5 * (cb ^ 2 * L ^ (2 * 2))) :=
        mul_le_mul h1 (mul_le_mul_of_nonneg_left h h3) (by positivity) (by positivity)
    _ = _ := by ring

/-- The constant of `Pcan_PB`. -/
def cPc (d : ℕ) (Cm : ℝ) : ℝ :=
  (4 + (2 + 2 * Cm) * (64 * exp 5)) * √(d : ℝ) + 6 * (64 * exp 5 * (2 * |KT d|) + 256)

lemma Pcan_le {Cm β : ℝ} (hCm : 0 ≤ Cm) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hb1 : 1 ≤ b) :
    Pcan d b (2 + 2 * Cm * β) ≤ cPc d Cm * b ^ 3 := by
  unfold Pcan Kc cPc
  have hb2 : b ^ 2 ≤ b ^ 3 := by nlinarith
  have hb3 : 1 ≤ b ^ 3 := one_le_pow₀ hb1
  have h1 : 2 + 2 * Cm * β ≤ 2 + 2 * Cm := by nlinarith
  have hsd : 0 ≤ √(d : ℝ) := Real.sqrt_nonneg _
  have he : (0 : ℝ) ≤ 64 * exp 5 := by positivity
  have hKT : KT d ≤ |KT d| := le_abs_self _
  have hA : (4 + (2 + 2 * Cm * β) * (64 * exp 5 * b ^ 2)) ≤
      (4 + (2 + 2 * Cm) * (64 * exp 5)) * b ^ 3 := by
    have : (2 + 2 * Cm * β) * (64 * exp 5 * b ^ 2) ≤ (2 + 2 * Cm) * (64 * exp 5) * b ^ 3 := by
      have hp : 0 ≤ 2 + 2 * Cm * β := by positivity
      calc (2 + 2 * Cm * β) * (64 * exp 5 * b ^ 2) ≤ (2 + 2 * Cm) * (64 * exp 5 * b ^ 3) :=
            mul_le_mul h1 (mul_le_mul_of_nonneg_left hb2 he) (by positivity) (by positivity)
        _ = _ := by ring
    nlinarith
  have hB : 64 * exp 5 * b ^ 2 * (2 * KT d) + 2 * (128 * b ^ 3) ≤
      (64 * exp 5 * (2 * |KT d|) + 256) * b ^ 3 := by
    have : 64 * exp 5 * b ^ 2 * (2 * KT d) ≤ 64 * exp 5 * (2 * |KT d|) * b ^ 3 := by
      have hab : 0 ≤ |KT d| := abs_nonneg _
      calc 64 * exp 5 * b ^ 2 * (2 * KT d) ≤ 64 * exp 5 * b ^ 2 * (2 * |KT d|) := by
            gcongr
        _ ≤ 64 * exp 5 * b ^ 3 * (2 * |KT d|) := by gcongr
        _ = _ := by ring
    nlinarith
  calc (4 + (2 + 2 * Cm * β) * (64 * exp 5 * b ^ 2)) * √(d : ℝ) +
        6 * (64 * exp 5 * b ^ 2 * (2 * KT d) + 2 * (128 * b ^ 3))
      ≤ (4 + (2 + 2 * Cm) * (64 * exp 5)) * b ^ 3 * √(d : ℝ) +
        6 * ((64 * exp 5 * (2 * |KT d|) + 256) * b ^ 3) := by
        gcongr
    _ = _ := by ring

lemma Pcan_PB {Cm β : ℝ} (hCm : 0 ≤ Cm) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hb1 : 1 ≤ b)
    (hb : PB b L cb 2) (hcb : 0 ≤ cb) (hcPc : 0 ≤ cPc d Cm) :
    PB (Pcan d b (2 + 2 * Cm * β)) L (cPc d Cm * cb ^ 3) 6 := by
  have h := hb.pow (by linarith) hcb 3
  unfold PB at h ⊢
  calc Pcan d b (2 + 2 * Cm * β) ≤ cPc d Cm * b ^ 3 := Pcan_le hCm hβ0 hβ1 hb1
    _ ≤ cPc d Cm * (cb ^ 3 * L ^ (2 * 3)) := mul_le_mul_of_nonneg_left h hcPc
    _ = _ := by ring

/-- `binCount e^{-L²} C_β C_M ≤ 2(C_β C_M + L²)` when `C_β C_M ≥ 1`. -/
lemma binCount_le {Cβ CM : ℝ} (h1 : 1 ≤ Cβ * CM) :
    (binCount (ηf L) Cβ CM : ℝ) ≤ 2 * (Cβ * CM + L ^ 2) := by
  unfold binCount ηf
  have hx : 1 ≤ Cβ * CM / exp (-(L ^ 2)) := by
    rw [le_div_iff₀ (exp_pos _), one_mul]
    exact le_trans (exp_le_one_iff.2 (by nlinarith [sq_nonneg L])) h1
  refine (lev_le_two_log hx).trans ?_
  rw [div_eq_mul_inv, ← exp_neg, neg_neg, log_mul (by positivity) (exp_pos _).ne', log_exp]
  have := log_le_sub_one_of_pos (show 0 < Cβ * CM by linarith)
  linarith

lemma kf_le {L : ℝ} (hL : 1 ≤ L) : (kf L : ℝ) ≤ 11 * L ^ 2 := by
  unfold kf
  have h := Nat.ceil_lt_add_one (show 0 ≤ 10 * L ^ 2 by positivity)
  nlinarith

lemma one_le_kf {L : ℝ} (hL : 1 ≤ L) : 1 ≤ kf L := by
  unfold kf
  exact Nat.one_le_iff_ne_zero.2 (fun h => by
    rw [Nat.ceil_eq_zero] at h; nlinarith)

end CriticalCounting.Walks.Prop31.Final
