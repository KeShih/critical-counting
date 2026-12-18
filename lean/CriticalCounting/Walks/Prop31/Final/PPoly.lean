import CriticalCounting.Walks.Prop31.Final.PCcal
import CriticalCounting.Walks.Prop31.Final.PGam

/-!
# Walks Prop 3.1, lane L18 (Final, helper P): polynomial bookkeeping of the row constants

Paper (*Critical Ising and hard-core counting by compressing walks*, §9.1): "(eq:row) by
(eq:realcal), and (eq:pert) by the analytic observation [...] with a polynomial constant"; the row
constant `C` of Lemma 7.1 is polynomial in `b` (hence in `L`), and the perturbation size `γ` is an
inverse polynomial.

Lane L17 (`Wire9/CalTHyp.lean`) uses the row constant `CcalR κ₀ b Cp = max (C̄_R + C_R) Cp`
(`C̄_R = CRbar d κ₀ b = C₁ + dκ₀b(32d²+d+2)/2`, L10 `Moment/Calib.lean`).

## Main statements
* (P2) `crl d = C₁ + d(32d²+d+2)/2 + C_R`; **`CcalR_le`**: `CcalR κ₀ b Cp ≤ crl d · b + Cp`
  (`κ₀ ≤ 1` (e.g. `κ₀ ≤ kap d`, L10 `kap_le`), `b ≥ 1`, `Cp ≥ 0`); **`one_le_CcalR`**; `CcalR_poly_of` (`Cp ≤ c bᵏ`).
* **`CcalR_cal_le`**: `CcalR κ₀ b (max (Ccal d hd b) 1) ≤ crC d hd · b^{2d+4}`;
  `rowC_cal_le`: the same for L16's `rowHyp_cal` constant `max (max C_cal (C̄_R + C_R)) 1`.
* (P5) **`le_poly_comp`**: `x ≤ c bᵏ`, `b ≤ c' L²` ⟹ `x ≤ (c c'ᵏ) L^{2k}`;
  `div_le_div_poly` (`1/x`-form); **`gamStar_ge_poly`**: polynomial upper bounds on `C, P₁, K+1,
  1+cc` give `γ₀/(c_C⁶ c_P c_K c₄) / L^{6a+e+f+g} ≤ γ_*`.
* `gamSel d C P₁ K cc b = min(γ_*, 1/(4 c₀ b))` and **`gamSel_spec`**: `0 < γ_sel ≤ γ_*`,
  `γ_sel ≤ r_cal/4` (L16 `pertHyp_cal`), `γ_sel ≤ 1`; `le_gamSel`.

## Deviations
None (bookkeeping only).
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace CriticalCounting.Walks.Prop31.Final

open CriticalCounting.Walks.Prop31 CriticalCounting.Walks.Prop31.Moment
  CriticalCounting.Walks.Prop31.WordA

variable {d : ℕ}

/-! ### (P5) generic composition helpers -/

/-- **(P5)** `x ≤ c bᵏ` and `b ≤ c' L²` give `x ≤ (c c'ᵏ) L^{2k}`. -/
lemma le_poly_comp {x c c' b L : ℝ} {k : ℕ} (hc : 0 ≤ c) (hb : 0 ≤ b) (hx : x ≤ c * b ^ k)
    (hbL : b ≤ c' * L ^ 2) : x ≤ (c * c' ^ k) * L ^ (2 * k) := by
  have hbk : b ^ k ≤ (c' * L ^ 2) ^ k := pow_le_pow_left₀ hb hbL k
  calc x ≤ c * b ^ k := hx
    _ ≤ c * (c' * L ^ 2) ^ k := mul_le_mul_of_nonneg_left hbk hc
    _ = c * c' ^ k * L ^ (2 * k) := by rw [mul_pow, ← pow_mul]; ring

/-- `1/x`-form: `x ≤ c Lᵏ` (`0 < x`) gives `(a/c)/Lᵏ ≤ a/x` for `a ≥ 0`. -/
lemma div_le_div_poly {a x c L : ℝ} {k : ℕ} (ha : 0 ≤ a) (hx : 0 < x) (hxc : x ≤ c * L ^ k) :
    a / c / L ^ k ≤ a / x := by
  rw [div_div]; exact div_le_div_of_nonneg_left ha hx hxc

/-- **(P5) for `γ_*`**: polynomial upper bounds on `C`, `P₁`, `K+1`, `1+cc` in a parameter `L`
give an inverse-polynomial lower bound on `γ_* = gamStar d C P₁ K cc`. -/
lemma gamStar_ge_poly (hd : 2 ≤ d) {C cc L cC cP cK c4 : ℝ} {P1 K a e f g : ℕ} (hC : 0 < C)
    (hP1 : 1 ≤ P1) (hcc : 0 ≤ cc) (hCL : C ≤ cC * L ^ a) (hPL : (P1 : ℝ) ≤ cP * L ^ e)
    (hKL : (K : ℝ) + 1 ≤ cK * L ^ f) (hcL : 1 + cc ≤ c4 * L ^ g) :
    gamC d / (cC ^ 6 * cP * cK * c4) / L ^ (6 * a + e + f + g) ≤ gamStar d C P1 K cc := by
  have h := le_gamStar hd hC hP1 hcc hCL hPL hKL hcL
  have e1 : (cC * L ^ a) ^ 6 * (cP * L ^ e) * (cK * L ^ f) * (c4 * L ^ g) =
      cC ^ 6 * cP * cK * c4 * L ^ (6 * a + e + f + g) := by ring
  rw [e1, ← div_div] at h; exact h

/-! ### (P2) the row constant `CcalR` -/

/-- `crl d = C₁ + d(32d²+d+2)/2 + C_R`: `CRbar d κ₀ b + CR d ≤ crl d · b`. -/
def crl (d : ℕ) : ℝ := Sec8.C1 d + d * (32 * (d : ℝ) ^ 2 + d + 2) / 2 + CR d

lemma crl_nonneg : 0 ≤ crl d := by
  have := CR_nonneg' (d := d)
  unfold crl Sec8.C1; positivity

lemma CRbar_CR_le {κ₀ b : ℝ} (hκ1 : κ₀ ≤ 1) (hb : 1 ≤ b) :
    CRbar d κ₀ b + CR d ≤ crl d * b := by
  have hCR := CR_nonneg' (d := d)
  have hC1 : 0 ≤ Sec8.C1 d := by unfold Sec8.C1; positivity
  have hq : 0 ≤ (d : ℝ) * (32 * (d : ℝ) ^ 2 + d + 2) / 2 := by positivity
  have h1 : (d : ℝ) * κ₀ * b * (32 * (d : ℝ) ^ 2 + d + 2) / 2 ≤
      (d : ℝ) * (32 * (d : ℝ) ^ 2 + d + 2) / 2 * b := by
    have e : (d : ℝ) * κ₀ * b * (32 * (d : ℝ) ^ 2 + d + 2) / 2 =
        (d : ℝ) * (32 * (d : ℝ) ^ 2 + d + 2) / 2 * b * κ₀ := by ring
    rw [e]; exact mul_le_of_le_one_right (by positivity) hκ1
  unfold CRbar crl
  nlinarith

lemma CRbar_CR_nonneg {κ₀ b : ℝ} (hκ0 : 0 ≤ κ₀) (hb : 0 ≤ b) : 0 ≤ CRbar d κ₀ b + CR d := by
  have := CR_nonneg' (d := d)
  unfold CRbar Sec8.C1; positivity

/-- **(P2)** `CcalR κ₀ b Cp ≤ crl d · b + Cp` for `κ₀ ≤ 1`, `b ≥ 1`, `Cp ≥ 0`. -/
theorem CcalR_le {κ₀ b Cp : ℝ} (hκ1 : κ₀ ≤ 1) (hb : 1 ≤ b) (hCp : 0 ≤ Cp) :
    Wire9.Ctx'.CcalR (d := d) κ₀ b Cp ≤ crl d * b + Cp := by
  have h := CRbar_CR_le (d := d) hκ1 hb
  have h0 : 0 ≤ crl d * b := mul_nonneg crl_nonneg (by linarith)
  unfold Wire9.Ctx'.CcalR
  exact max_le (by linarith) (by linarith)

/-- **(P2)** `1 ≤ CcalR κ₀ b Cp` for `Cp ≥ 1`. -/
theorem one_le_CcalR {κ₀ b Cp : ℝ} (hCp : 1 ≤ Cp) : 1 ≤ Wire9.Ctx'.CcalR (d := d) κ₀ b Cp :=
  hCp.trans (le_max_right _ _)

/-- `CcalR` is polynomial in `b` as soon as `Cp` is. -/
theorem CcalR_poly_of {κ₀ b Cp c : ℝ} {k : ℕ} (hk : 1 ≤ k) (hκ1 : κ₀ ≤ 1)
    (hb : 1 ≤ b) (hCp0 : 0 ≤ Cp) (hCp : Cp ≤ c * b ^ k) :
    Wire9.Ctx'.CcalR (d := d) κ₀ b Cp ≤ (crl d + c) * b ^ k := by
  have h := CcalR_le (d := d) hκ1 hb hCp0
  have hbk : b ≤ b ^ k := by
    calc b = b ^ 1 := (pow_one b).symm
      _ ≤ b ^ k := pow_le_pow_right₀ hb hk
  have := mul_le_mul_of_nonneg_left hbk (crl_nonneg (d := d))
  nlinarith

/-- The coefficient `crC d hd = crl d + ccalC d hd + 1`. -/
def crC (d : ℕ) (hd : 2 ≤ d) : ℝ := crl d + ccalC d hd + 1

lemma crC_pos (hd : 2 ≤ d) : 0 < crC d hd := by
  have := crl_nonneg (d := d); have := ccalC_nonneg hd
  unfold crC; linarith

lemma max_Ccal_le (hd : 2 ≤ d) {b : ℝ} (hb : 1 ≤ b) :
    max (Ccal d hd b) 1 ≤ (ccalC d hd + 1) * b ^ (2 * d + 4) := by
  have h := Ccal_le hd hb
  have h1 : 1 ≤ b ^ (2 * d + 4) := one_le_pow₀ hb
  have := ccalC_nonneg hd
  have : 0 ≤ ccalC d hd * b ^ (2 * d + 4) := by positivity
  exact max_le (by nlinarith) (by nlinarith)

/-- **(P1+P2)** `CcalR κ₀ b (max C_cal 1) ≤ crC d hd · b^{2d+4}` for `κ₀ ≤ 1`, `b ≥ 1`. -/
theorem CcalR_cal_le (hd : 2 ≤ d) {κ₀ b : ℝ} (hκ1 : κ₀ ≤ 1) (hb : 1 ≤ b) :
    Wire9.Ctx'.CcalR (d := d) κ₀ b (max (Ccal d hd b) 1) ≤ crC d hd * b ^ (2 * d + 4) := by
  have h := CcalR_poly_of (d := d) (by omega : 1 ≤ 2 * d + 4) hκ1 hb
    (le_trans zero_le_one (le_max_right _ _)) (max_Ccal_le hd hb)
  unfold crC; linarith

/-- The same bound for L16's `rowHyp_cal` constant `max (max C_cal (C̄_R + C_R)) 1`. -/
theorem rowC_cal_le (hd : 2 ≤ d) {κ₀ b : ℝ} (hκ1 : κ₀ ≤ 1) (hb : 1 ≤ b) :
    max (max (Ccal d hd b) (CRbar d κ₀ b + CR d)) 1 ≤ crC d hd * b ^ (2 * d + 4) := by
  have h1 := Ccal_le hd hb
  have h2 := CRbar_CR_le (d := d) hκ1 hb
  have hbk : b ≤ b ^ (2 * d + 4) := by
    calc b = b ^ 1 := (pow_one b).symm
      _ ≤ b ^ (2 * d + 4) := pow_le_pow_right₀ hb (by omega)
  have h3 : 1 ≤ b ^ (2 * d + 4) := one_le_pow₀ hb
  have hc0 := crl_nonneg (d := d); have hc1 := ccalC_nonneg hd
  have := mul_le_mul_of_nonneg_left hbk hc0
  have : 0 ≤ ccalC d hd * b ^ (2 * d + 4) := by positivity
  have : 0 ≤ crl d * b ^ (2 * d + 4) := by positivity
  unfold crC
  refine max_le (max_le ?_ ?_) ?_ <;> nlinarith

/-! ### A choice of `γ` serving both `hRB_of` and L16's `pertHyp_cal` -/

/-- `γ_sel = min(γ_*, 1/(4 c₀ b))`: below the smallness threshold and below `r_cal/4`. -/
def gamSel (d : ℕ) (C : ℝ) (P1 K : ℕ) (cc b : ℝ) : ℝ :=
  min (gamStar d C P1 K cc) (1 / (4 * (cRinv d * b)))

theorem gamSel_spec (hd : 2 ≤ d) {C cc b : ℝ} {P1 K : ℕ} (hC : 1 ≤ C) (hP1 : 1 ≤ P1)
    (hcc : 0 ≤ cc) (hb : 1 ≤ b) :
    0 < gamSel d C P1 K cc b ∧ gamSel d C P1 K cc b ≤ gamStar d C P1 K cc ∧
      gamSel d C P1 K cc b ≤ rcal d b / 4 ∧ gamSel d C P1 K cc b ≤ 1 := by
  have h1 := gamStar_pos hd K (by linarith : (0 : ℝ) < C) hP1 hcc
  have h2 : 0 < 1 / (4 * (cRinv d * b)) := by
    have := cRinv_pos (d := d); have : (0 : ℝ) < b := by linarith
    positivity
  refine ⟨lt_min h1 h2, min_le_left _ _, le_rcal_div_four hb (min_le_right _ _), ?_⟩
  exact (min_le_left _ _).trans (gamStar_le_one hd K hC hP1 hcc)

lemma le_gamSel {x C cc b : ℝ} {P1 K : ℕ} (h1 : x ≤ gamStar d C P1 K cc)
    (h2 : x ≤ 1 / (4 * (cRinv d * b))) : x ≤ gamSel d C P1 K cc b := le_min h1 h2

end CriticalCounting.Walks.Prop31.Final
