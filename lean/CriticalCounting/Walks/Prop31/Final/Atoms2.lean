import CriticalCounting.Walks.Prop31.Final.Atoms
import CriticalCounting.Walks.Prop31.Wire9.OneWordClosed

/-!
# Walks Prop 3.1, lane L18 (Final): polynomial bounds of the factors of (eq:one), part 2

The coefficient `C_rb = C_b · rbConst(C, P₁, γ, c_M)` of (eq:rbound) (lanes L10/L17, bounded by
L18-P's `rbConst_le_of_gam` with `C = CcalR ≤ crC b^{2d+4}`), lane L13's `coefR`, `coefM`, and the
count `N + 1` of exceptional departures (B4.2.8) are polynomial in `L` (with `S = c_S L^{K_S}`,
`V_b ≤ 2000(L+2)S`).

## Main statements
`Crb_PB`, `coefR_PB`, `coefM_PB`, `N1_PB`.
-/

noncomputable section

open Real

namespace CriticalCounting.Walks.Prop31.Final

open CriticalCounting.Walks.Prop31 CriticalCounting.Walks.Prop31.Moment
  CriticalCounting.Walks.Prop31.WordA CriticalCounting.Walks.Prop31.Word
  CriticalCounting.Walks.Prop31.Wire9 CriticalCounting.Walks.Prop31.Predict
  CriticalCounting.Walks.Prop31.Predict.FinFilt

variable {d : ℕ} {L : ℝ}

/-- The constant of `Crb_PB`. -/
def cCrb (d : ℕ) (hd : 2 ≤ d) : ℝ :=
  CbC d * rbC d * (crC d hd * cbf d ^ (2 * d + 4)) ^ 3 * 10 * (1 + 128 * d * (d + 1) * cbf d ^ 2)

lemma cCrb_nonneg (hd : 2 ≤ d) : 0 ≤ cCrb d hd := by
  unfold cCrb
  have h1 : 0 ≤ CbC d := le_trans zero_le_one (le_max_left _ _)
  have h2 := (rbC_pos hd).le
  have h3 := (crC_pos hd).le
  have h4 : 0 ≤ cbf d := by linarith [one_le_cbf (d := d)]
  positivity

/-- **`C_rb = C_b · rbConst(…)` is polynomial.** -/
lemma Crb_PB (hd : 2 ≤ d) (hL : 1 ≤ L) (n : ℕ) :
    PB (CbC d * rbConst d (Ctx'.CcalR (d := d) (κf d) (bf d L) (max (Ccal d hd (bf d L)) 1))
      (cR d) (P1f L) (Ctx'.CKc d (Ctx'.CcalR (d := d) (κf d) (bf d L) (max (Ccal d hd (bf d L)) 1))
        (γf d hd L n)) (max 1 (2 * cM0 d (bf d L)))) L (cCrb d hd) (3 * (2 * (2 * d + 4)) + 2 + 4) := by
  set b := bf d L
  have hb1 : 1 ≤ b := one_le_bf L
  have hκ1 : κf d ≤ 1 := κf_le.trans (by norm_num)
  set C := Ctx'.CcalR (d := d) (κf d) b (max (Ccal d hd b) 1)
  have hC1 : 1 ≤ C := one_le_CcalR (le_max_right _ _)
  have hcc : 0 ≤ cM0 d b := cM0_nonneg hd (by linarith)
  obtain ⟨hγ0, hγs, -, -⟩ := γf_spec hd L n
  have hP1 : 1 ≤ P1f L := by have := four_le_P1f L; omega
  have hrb := rbConst_le_of_gam hd hC1 hP1 hcc hγ0.le hγs
  have hCb : 0 ≤ CbC d := le_trans zero_le_one (le_max_left _ _)
  have hcb : 0 ≤ cbf d := by linarith [one_le_cbf (d := d)]
  -- `C ≤ crC b^{2d+4}`
  have hCp : PB C L (crC d hd * cbf d ^ (2 * d + 4)) (2 * (2 * d + 4)) := by
    have h := (bf_PB' (d := d) hL).pow (bf_pos L).le hcb (2 * d + 4)
    unfold PB at h ⊢
    calc C ≤ crC d hd * b ^ (2 * d + 4) := CcalR_cal_le hd hκ1 hb1
      _ ≤ crC d hd * (cbf d ^ (2 * d + 4) * L ^ (2 * (2 * d + 4))) := by
          refine mul_le_mul_of_nonneg_left ?_ (crC_pos hd).le
          exact h
      _ = _ := by ring
  have hC3 := hCp.pow (by linarith) (by have := (crC_pos hd).le; positivity) 3
  have hPP : PB (P1f L : ℝ) L 10 2 := by unfold PB; exact P1f_le hL
  have hcc' : PB (1 + cM0 d b) L (1 + 128 * d * (d + 1) * cbf d ^ 2) 4 := by
    have h := cM0_PB (d := d) hd hL
    unfold PB at h ⊢
    have hL4 : 1 ≤ L ^ 4 := one_le_pow₀ hL
    nlinarith
  have hprod := ((hC3.mul hPP (by positivity) (by positivity)
    (by have := (crC_pos hd).le; positivity)).mul hcc' (by positivity) (by positivity)
    (by have := (crC_pos hd).le; positivity))
  have hrb0 : 0 ≤ rbConst d C (cR d) (P1f L) (Ctx'.CKc d C (γf d hd L n)) (max 1 (2 * cM0 d b)) :=
    rbConst_nonneg' hd hC1 (four_le_P1f L)
  unfold PB at hprod ⊢
  calc CbC d * rbConst d C (cR d) (P1f L) (Ctx'.CKc d C (γf d hd L n)) (max 1 (2 * cM0 d b))
      ≤ CbC d * (rbC d * C ^ 3 * (P1f L : ℝ) * (1 + cM0 d b)) :=
        mul_le_mul_of_nonneg_left hrb hCb
    _ = CbC d * rbC d * (C ^ 3 * (P1f L : ℝ) * (1 + cM0 d b)) := by ring
    _ ≤ CbC d * rbC d * ((crC d hd * cbf d ^ (2 * d + 4)) ^ 3 * 10 *
          (1 + 128 * d * (d + 1) * cbf d ^ 2) * L ^ (2 * (2 * d + 4) * 3 + 2 + 4)) :=
        mul_le_mul_of_nonneg_left hprod (mul_nonneg hCb (rbC_pos hd).le)
    _ = _ := by unfold cCrb; ring

end CriticalCounting.Walks.Prop31.Final
