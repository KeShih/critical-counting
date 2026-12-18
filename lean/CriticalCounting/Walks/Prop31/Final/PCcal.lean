import CriticalCounting.Walks.Prop31.WordA.CalPert

/-!
# Walks Prop 3.1, lane L18 (Final, helper P): the constant `C_cal` of (eq:pert) is polynomial in `b`

Paper (*Critical Ising and hard-core counting by compressing walks*, §9.1): "The functions are
analytic on a polynomially thin tube about the real box [...] So the analytic observation gives
(eq:pert) with a polynomial constant."

Lane L16 (`WordA/CalPert.lean`) defines
`Ccal d hd b = aoConst (2d+1) (K₀ …) (K₁ …) 1 (M_Ch e²) r_cal 0 (1/√d)` with
`r_cal = min(r_Ch, r_F/2, 1/(4b(K_F+1)))` (`WordA/CalRow.lean`), `K₀ = ∏_l (2(hi_l−lo_l)+8ρ)/(πρ)`,
`K₁ = (N/ρ)K₀` at `ρ = r_cal/2` (`FC/Lifted.lean`). Here we make "polynomial constant" explicit.

## Main statements
* `cRinv d = 1/r_Ch + 2/r_F + 4(K_F+1)` and **`inv_rcal_le`**: `1/r_cal ≤ cRinv d · b` (`b ≥ 1`);
  `rcal_ge`: `1/(cRinv d · b) ≤ r_cal`; `le_rcal_div_four`: `γ ≤ 1/(4 cRinv d · b) ⟹ γ ≤ r_cal/4`.
* `K0cal_le`: `K₀ ≤ (4/r_cal)^{2d+1}`; `Mch_nonneg`: `0 ≤ M_Ch`.
* `ccalC d hd` (explicit) and **`Ccal_le`**: `Ccal d hd b ≤ ccalC d hd · b^{2d+4}` for `b ≥ 1`.
* **`Ccal_nonneg`**: `0 ≤ Ccal d hd b` for `b ≥ 1`.
* **`ccal_poly`**: `∃ c k, 0 < c ∧ ∀ b ≥ 1, Ccal d hd b ≤ c · b^k`.

## Deviations
None (pure bookkeeping; `r_Ch, r_F, K_F, M_Ch` are L8/L16's fixed constants depending on `d`).
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset

namespace CriticalCounting.Walks.Prop31.Final

open CriticalCounting.Walks.Prop31 CriticalCounting.Walks.Prop31.WordA
  CriticalCounting.Walks.Prop31.Sec8.Holo CriticalCounting.Walks.Prop31.FC

variable {d : ℕ}

/-- `c₀ = 1/r_Ch + 2/r_F + 4(K_F+1)`, so that `1/r_cal ≤ c₀ b` for `b ≥ 1`. -/
def cRinv (d : ℕ) : ℝ := 1 / rCh d + 2 / rF d + 4 * (KF d + 1)

lemma cRinv_pos : 0 < cRinv d := by
  have h1 := rCh_pos d; have h2 := rF_pos (d := d); have h3 := KF_nonneg (d := d)
  unfold cRinv; positivity

/-- **`1/r_cal ≤ c₀ b`** for `b ≥ 1`. -/
lemma inv_rcal_le {b : ℝ} (hb : 1 ≤ b) : 1 / rcal d b ≤ cRinv d * b := by
  have h1 := rCh_pos d; have h2 := rF_pos (d := d); have h3 := KF_nonneg (d := d)
  have hb0 : 0 < b := by linarith
  have hX0 : 0 < cRinv d * b := mul_pos cRinv_pos hb0
  have ha : 0 ≤ 1 / rCh d := by positivity
  have hb' : 0 ≤ 2 / rF d := by positivity
  have hc : 0 ≤ 4 * (KF d + 1) := by positivity
  rw [one_div_le (rcal_pos hb) hX0]
  unfold rcal
  refine le_min ?_ (le_min ?_ ?_)
  · have : 1 / rCh d ≤ cRinv d * b := by unfold cRinv; nlinarith
    calc 1 / (cRinv d * b) ≤ 1 / (1 / rCh d) :=
          one_div_le_one_div_of_le (by positivity) this
      _ = rCh d := one_div_one_div _
  · have : 2 / rF d ≤ cRinv d * b := by unfold cRinv; nlinarith
    calc 1 / (cRinv d * b) ≤ 1 / (2 / rF d) :=
          one_div_le_one_div_of_le (by positivity) this
      _ = rF d / 2 := one_div_div _ _
  · have : 4 * b * (KF d + 1) ≤ cRinv d * b := by unfold cRinv; nlinarith
    exact one_div_le_one_div_of_le (by positivity) this

/-- `r_cal ≥ 1/(c₀ b)`, so `γ ≤ 1/(4 c₀ b)` gives L16's `γ ≤ r_cal/4` (`pertHyp_cal`). -/
lemma rcal_ge {b : ℝ} (hb : 1 ≤ b) : 1 / (cRinv d * b) ≤ rcal d b := by
  have := inv_rcal_le (d := d) hb
  rwa [one_div_le (rcal_pos hb) (mul_pos cRinv_pos (by linarith))] at this

lemma le_rcal_div_four {b γ : ℝ} (hb : 1 ≤ b) (hγ : γ ≤ 1 / (4 * (cRinv d * b))) :
    γ ≤ rcal d b / 4 := by
  have := rcal_ge (d := d) hb
  have e : 1 / (4 * (cRinv d * b)) = 1 / (cRinv d * b) / 4 := by
    rw [div_div, mul_comm]
  rw [e] at hγ; linarith

lemma one_le_cRinv_mul {b : ℝ} (hb : 1 ≤ b) : 4 ≤ cRinv d * b := by
  have hq := rcal_le_quarter (d := d) hb
  have hr := rcal_pos (d := d) hb
  have : 4 ≤ 1 / rcal d b := by
    rw [le_div_iff₀ hr]; linarith
  exact this.trans (inv_rcal_le hb)

/-- Each factor of `K₀` at `ρ = r/2` is at most `4/r` (for `0 < r ≤ 1/4`). -/
lemma K0_factor_le {r : ℝ} (hr : 0 < r) (hr4 : r ≤ 1 / 4) (l : Fin (2 * d + 1)) :
    (2 * (hiCh d l - loCh d l) + 8 * (r / 2)) / (Real.pi * (r / 2)) ≤ 4 / r := by
  have hpi := Real.pi_gt_three
  have hhl : hiCh d l - loCh d l ≤ 2 := by
    unfold hiCh loCh; split_ifs <;> norm_num
  rw [div_le_div_iff₀ (by positivity) hr]
  nlinarith

lemma K0_factor_nonneg {r : ℝ} (hr : 0 < r) (l : Fin (2 * d + 1)) :
    0 ≤ (2 * (hiCh d l - loCh d l) + 8 * (r / 2)) / (Real.pi * (r / 2)) := by
  have := loCh_le_hiCh d l
  have := Real.pi_pos
  exact div_nonneg (by linarith) (by positivity)

/-- `K₀ ≤ (4/r)^{2d+1}` at `ρ = r/2`. -/
lemma K0cal_le {r : ℝ} (hr : 0 < r) (hr4 : r ≤ 1 / 4) :
    K0 (loCh d) (hiCh d) (r / 2) ≤ (4 / r) ^ (2 * d + 1) := by
  unfold K0
  calc ∏ l, (2 * (hiCh d l - loCh d l) + 8 * (r / 2)) / (Real.pi * (r / 2))
      ≤ ∏ _l : Fin (2 * d + 1), 4 / r :=
        Finset.prod_le_prod (fun l _ => K0_factor_nonneg hr l) (fun l _ => K0_factor_le hr hr4 l)
    _ = (4 / r) ^ (2 * d + 1) := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

lemma K0cal_nonneg {r : ℝ} (hr : 0 < r) : 0 ≤ K0 (loCh d) (hiCh d) (r / 2) :=
  K0_nonneg (by linarith) (loCh_le_hiCh d)

lemma K1cal_eq (r : ℝ) :
    FC.K1 (loCh d) (hiCh d) (r / 2) = 2 * (2 * d + 1) / r * K0 (loCh d) (hiCh d) (r / 2) := by
  unfold FC.K1; push_cast; ring

/-- `0 ≤ M_Ch` (the chord rows are bounded by `M_Ch` at the real point `0` of the tube). -/
lemma Mch_nonneg (hd : 2 ≤ d) : 0 ≤ Mch d hd := by
  have hr := rCh_pos d
  have hmem : (fun _ => (0 : ℂ)) ∈ polyRect (loCh d) (hiCh d) (rCh d) := by
    intro l
    have := loCh_le_hiCh d l
    simp only [Complex.zero_re, Complex.zero_im, Set.mem_Icc, loCh] at this ⊢
    refine ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  exact (norm_nonneg _).trans ((Mch_spec hd).hM ⟨0, by omega⟩ _ hmem)

/-- The explicit polynomial coefficient of `C_cal`. -/
def ccalC (d : ℕ) (hd : 2 ≤ d) : ℝ :=
  36 * ((2 * d + 1 : ℕ) + 1 : ℝ) ^ 2 * (1 + 2 * (2 * d + 1) * cRinv d) * (4 * cRinv d) ^ (2 * d + 1) *
    (Mch d hd * Real.exp 2) * cRinv d ^ 2 * (1 + √(d : ℝ)) ^ 2

lemma ccalC_nonneg (hd : 2 ≤ d) : 0 ≤ ccalC d hd := by
  have := Mch_nonneg hd; have := cRinv_pos (d := d)
  unfold ccalC; positivity

lemma cBcal_inv : (cBcal d)⁻¹ = √(d : ℝ) := by unfold cBcal; rw [inv_inv]

/-- **`C_cal` is polynomial in `b`**: `Ccal d hd b ≤ ccalC d hd · b^{2d+4}` for `b ≥ 1`. -/
theorem Ccal_le (hd : 2 ≤ d) {b : ℝ} (hb : 1 ≤ b) : Ccal d hd b ≤ ccalC d hd * b ^ (2 * d + 4) := by
  have hr := rcal_pos (d := d) hb
  have hr4 := rcal_le_quarter (d := d) hb
  have hx := inv_rcal_le (d := d) hb
  have hx4 := one_le_cRinv_mul (d := d) hb
  have hM := Mch_nonneg hd
  have hc0 := cRinv_pos (d := d)
  have hb0 : 0 < b := by linarith
  set r := rcal d b with hr_def
  set X := cRinv d * b with hX_def
  set M := Mch d hd * Real.exp 2 with hM_def
  have hM0 : 0 ≤ M := by positivity
  have hxr : 4 / r ≤ 4 * X := by
    have : 4 / r = 4 * (1 / r) := by ring
    rw [this]; linarith
  have hx1 : 1 ≤ 1 / r := by rw [le_div_iff₀ hr]; linarith
  have hK0 := K0cal_le (d := d) hr hr4
  have hK00 := K0cal_nonneg (d := d) hr
  have hK0' : K0 (loCh d) (hiCh d) (r / 2) ≤ (4 * X) ^ (2 * d + 1) :=
    hK0.trans (pow_le_pow_left₀ (by positivity) hxr _)
  -- `K₀ + K₁ ≤ (1 + 2(2d+1)X)(4X)^{2d+1}`
  have hKK : K0 (loCh d) (hiCh d) (r / 2) + FC.K1 (loCh d) (hiCh d) (r / 2) ≤
      (1 + 2 * (2 * d + 1) * X) * (4 * X) ^ (2 * d + 1) := by
    rw [K1cal_eq]
    have e : 2 * (2 * (d : ℝ) + 1) / r * K0 (loCh d) (hiCh d) (r / 2) =
        2 * (2 * d + 1) * (1 / r) * K0 (loCh d) (hiCh d) (r / 2) := by ring
    rw [e]
    have h1 : 2 * (2 * (d : ℝ) + 1) * (1 / r) * K0 (loCh d) (hiCh d) (r / 2) ≤
        2 * (2 * d + 1) * X * (4 * X) ^ (2 * d + 1) := by
      have hd0 : (0 : ℝ) ≤ 2 * (2 * d + 1) := by positivity
      calc 2 * (2 * (d : ℝ) + 1) * (1 / r) * K0 (loCh d) (hiCh d) (r / 2)
          ≤ 2 * (2 * d + 1) * X * K0 (loCh d) (hiCh d) (r / 2) := by gcongr
        _ ≤ 2 * (2 * d + 1) * X * (4 * X) ^ (2 * d + 1) := by
          gcongr
    nlinarith
  -- the middle factor: `2M/r + 16M/r² ≤ 18 M X²`
  have hmid : 1 * (2 * M / r) + 0 + 1 ^ 2 * (16 * M / r ^ 2) ≤ 18 * M * X ^ 2 := by
    have e : 1 * (2 * M / r) + 0 + 1 ^ 2 * (16 * M / r ^ 2) = M * (2 * (1 / r) + 16 * (1 / r) ^ 2) := by
      field_simp; ring
    rw [e]
    have h2 : 2 * (1 / r) + 16 * (1 / r) ^ 2 ≤ 18 * X ^ 2 := by nlinarith
    nlinarith
  have hmid0 : 0 ≤ 1 * (2 * M / r) + 0 + 1 ^ 2 * (16 * M / r ^ 2) := by positivity
  have hKK0 : 0 ≤ K0 (loCh d) (hiCh d) (r / 2) + FC.K1 (loCh d) (hiCh d) (r / 2) := by
    rw [K1cal_eq]; positivity
  have hstep : Ccal d hd b ≤ 2 * ((2 * d + 1 : ℕ) + 1 : ℝ) ^ 2 *
      ((1 + 2 * (2 * d + 1) * X) * (4 * X) ^ (2 * d + 1)) * (18 * M * X ^ 2) *
      (1 + √(d : ℝ)) ^ 2 := by
    unfold Ccal aoConst
    rw [cBcal_inv]
    gcongr
  -- `X = c₀ b`; collect the powers of `b`
  have hlin : 1 + 2 * (2 * (d : ℝ) + 1) * X ≤ (1 + 2 * (2 * d + 1) * cRinv d) * b := by
    rw [hX_def]; have : (0 : ℝ) ≤ 2 * (2 * d + 1) := by positivity
    nlinarith
  refine hstep.trans ?_
  have e1 : (4 * X) ^ (2 * d + 1) = (4 * cRinv d) ^ (2 * d + 1) * b ^ (2 * d + 1) := by
    rw [hX_def, ← mul_pow]; ring
  have e2 : X ^ 2 = cRinv d ^ 2 * b ^ 2 := by rw [hX_def]; ring
  rw [e1, e2]
  calc 2 * ((2 * d + 1 : ℕ) + 1 : ℝ) ^ 2 *
        ((1 + 2 * (2 * d + 1) * X) * ((4 * cRinv d) ^ (2 * d + 1) * b ^ (2 * d + 1))) *
        (18 * M * (cRinv d ^ 2 * b ^ 2)) * (1 + √(d : ℝ)) ^ 2
      ≤ 2 * ((2 * d + 1 : ℕ) + 1 : ℝ) ^ 2 *
        (((1 + 2 * (2 * d + 1) * cRinv d) * b) * ((4 * cRinv d) ^ (2 * d + 1) * b ^ (2 * d + 1))) *
        (18 * M * (cRinv d ^ 2 * b ^ 2)) * (1 + √(d : ℝ)) ^ 2 := by gcongr
    _ = ccalC d hd * b ^ (2 * d + 4) := by
        unfold ccalC; rw [← hM_def]; ring

/-- **`0 ≤ C_cal`** for `b ≥ 1`. -/
theorem Ccal_nonneg (hd : 2 ≤ d) {b : ℝ} (hb : 1 ≤ b) : 0 ≤ Ccal d hd b := by
  have hr := rcal_pos (d := d) hb
  have hM := Mch_nonneg hd
  have hK00 := K0cal_nonneg (d := d) hr
  have hK10 : 0 ≤ FC.K1 (loCh d) (hiCh d) (rcal d b / 2) := by rw [K1cal_eq]; positivity
  unfold Ccal aoConst
  positivity

/-- **(P1) `C_cal` grows at most polynomially in `b`.** -/
theorem ccal_poly (hd : 2 ≤ d) :
    ∃ c : ℝ, ∃ k : ℕ, 0 < c ∧ ∀ b : ℝ, 1 ≤ b → Ccal d hd b ≤ c * b ^ k := by
  refine ⟨ccalC d hd + 1, 2 * d + 4, by linarith [ccalC_nonneg hd], fun b hb => ?_⟩
  have hbk : 0 ≤ b ^ (2 * d + 4) := by positivity
  calc Ccal d hd b ≤ ccalC d hd * b ^ (2 * d + 4) := Ccal_le hd hb
    _ ≤ (ccalC d hd + 1) * b ^ (2 * d + 4) := by nlinarith

end CriticalCounting.Walks.Prop31.Final
