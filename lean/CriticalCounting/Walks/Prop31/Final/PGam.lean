import CriticalCounting.Walks.Prop31.Wire9.CalRB2

/-!
# Walks Prop 3.1, lane L18 (Final, helper P): the smallness conditions of `hRB_of` and `rbConst`

Paper (*Critical Ising and hard-core counting by compressing walks*, §9.1–9.2): the perturbation
size `γ` of the lifted inputs is polynomially small, "so that the error terms are absorbed". Lane
L17's `Wire9.hRB_of` (`Wire9/OneWordRB.lean`) carries three explicit smallness hypotheses on `γ`
(with `C = CcalR κ₀ b Cp`, `c = cR d`):
* `hsm`: `(K+1)² γ² (3·10⁷ C⁷) ≤ c³`;
* `hγP`: `24576 C² d³ P₁ γ ≤ c`;
* `hβ`:  `rbD d C c P₁ (C_K) (max 1 (2cc)) · betaW d C c γ K ≤ gainC d C c P₁ / 4`,
and its output constant is `C_b · rbConst d C c P₁ (C_K) (max 1 (2cc))`, `C_K = CKc d C γ`.

Here, for a general `C ≥ 1` in place of `CcalR …`:
## Main statements
* `ckA d = 5 + 3√C_R` and `CKc_le`: `C_K ≤ ckA d · C` (`0 ≤ γ ≤ 1`).
* `rbC d` and **`rbConst_le`**: `rbConst … ≤ rbC d · C³ · P₁ · (1 + cc)`.
* `gamC d = c² / (1572864 d³ · rbDc d · xC d)` (fixed, `> 0`) and
  `gamStar d C P₁ K cc = gamC d / (C⁶ · P₁ · (K+1) · (1+cc))`.
* `gamStar_pos`, `gamStar_le_one`, `le_gamStar` (antitone `1/x`-form), `gamC_mul`.
* `rbD_mul_le`: `rbD · c ≤ rbDc d · C⁵ P₁ (1+cc)`; `xW_mul_le`: `X c² ≤ xC d · C⁶` (the factor `X`
  of L10's `hβ_of_small`). The smallness theorem `hRB_small` itself is in `PSmall.lean`.

## Deviations
None (pure bookkeeping on the explicit constants of L4/L10/L17).
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace CriticalCounting.Walks.Prop31.Final

open CriticalCounting.Walks.Prop31 CriticalCounting.Walks.Prop31.Moment
  CriticalCounting.Walks.Prop31.Transport

variable {d : ℕ}

lemma cR_pos' (hd : 2 ≤ d) : 0 < cR d :=
  lt_min (by have := Sec8.cP_pos hd; linarith) (by norm_num)

lemma cR_le_ninth (d : ℕ) : cR d ≤ 1 / 9 := min_le_right _ _

lemma CR_nonneg' : 0 ≤ CR d := by
  have := Cl2_ge_one (d := d); unfold CR; positivity

/-- `A₀ = 5 + 3√C_R`, so that `C_K ≤ A₀ C`. -/
def ckA (d : ℕ) : ℝ := 5 + 3 * √(CR d)

lemma ckA_pos : 0 < ckA d := by unfold ckA; positivity

lemma CKc_nonneg {C γ : ℝ} (hC : 0 ≤ C) (hγ0 : 0 ≤ γ) : 0 ≤ Wire9.Ctx'.CKc d C γ := by
  unfold Wire9.Ctx'.CKc; positivity

lemma CKc_le {C γ : ℝ} (hC : 1 ≤ C) (hγ1 : γ ≤ 1) :
    Wire9.Ctx'.CKc d C γ ≤ ckA d * C := by
  unfold Wire9.Ctx'.CKc ckA
  have hs : 0 ≤ √(CR d) := Real.sqrt_nonneg _
  nlinarith [mul_nonneg hs (by linarith : (0 : ℝ) ≤ C - 1)]

lemma CKd_sq_le {C γ : ℝ} (hC : 1 ≤ C) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    (Wire9.Ctx'.CKc d C γ * d) ^ 2 ≤ ckA d ^ 2 * C ^ 2 * (d : ℝ) ^ 2 := by
  have h0 := CKc_nonneg (d := d) (C := C) (γ := γ) (by linarith) hγ0
  have h1 := CKc_le (d := d) hC hγ1
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  calc (Wire9.Ctx'.CKc d C γ * d) ^ 2 ≤ (ckA d * C * d) ^ 2 :=
        pow_le_pow_left₀ (mul_nonneg h0 hd0) (mul_le_mul_of_nonneg_right h1 hd0) 2
    _ = _ := by ring

lemma maxPPi_le {cc : ℝ} (hcc : 0 ≤ cc) : max 1 (2 * cc) ≤ 2 * (1 + cc) :=
  max_le (by linarith) (by linarith)

lemma maxPPi_nonneg (cc : ℝ) : 0 ≤ max 1 (2 * cc) := le_trans zero_le_one (le_max_left _ _)

/-! ### (P3) the constant of (eq:rbound) -/

/-- The coefficient `rbC d = 4096 d³/c · (1 + 8 A₀² d²)`. -/
def rbC (d : ℕ) : ℝ := 4096 * (d : ℝ) ^ 3 / cR d * (1 + 8 * ckA d ^ 2 * (d : ℝ) ^ 2)

lemma rbC_pos (hd : 2 ≤ d) : 0 < rbC d := by
  have := cR_pos' hd; have := Sec8.d_pos hd; unfold rbC; positivity

/-- **(P3)** `rbConst d C c P₁ C_K (max 1 (2cc)) ≤ rbC d · C³ · P₁ · (1 + cc)`. -/
theorem rbConst_le (hd : 2 ≤ d) {C γ cc : ℝ} {P1 : ℕ} (hC : 1 ≤ C) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hP1 : 1 ≤ P1) (hcc : 0 ≤ cc) :
    rbConst d C (cR d) P1 (Wire9.Ctx'.CKc d C γ) (max 1 (2 * cc)) ≤
      rbC d * C ^ 3 * P1 * (1 + cc) := by
  have hc := cR_pos' hd
  have hd0 := Sec8.d_pos hd
  have hP : (1 : ℝ) ≤ P1 := by exact_mod_cast hP1
  have hK := CKd_sq_le (d := d) hC hγ0 hγ1
  have hPP := maxPPi_le hcc
  have hPP0 := maxPPi_nonneg cc
  have hC2 : 1 ≤ C ^ 2 := one_le_pow₀ hC
  have hin : 1 + 4 * (Wire9.Ctx'.CKc d C γ * d) ^ 2 * max 1 (2 * cc) ≤
      (1 + 8 * ckA d ^ 2 * (d : ℝ) ^ 2) * C ^ 2 * (1 + cc) := by
    have h1 : 4 * (Wire9.Ctx'.CKc d C γ * d) ^ 2 * max 1 (2 * cc) ≤
        4 * (ckA d ^ 2 * C ^ 2 * (d : ℝ) ^ 2) * (2 * (1 + cc)) := by
      gcongr
    have h2 : 1 ≤ C ^ 2 * (1 + cc) := by nlinarith
    nlinarith
  unfold rbConst gainC
  rw [div_div_eq_mul_div]
  calc 4 * (1024 * C * (d : ℝ) ^ 3 * P1) / cR d *
        (1 + 4 * (Wire9.Ctx'.CKc d C γ * d) ^ 2 * max 1 (2 * cc))
      ≤ 4 * (1024 * C * (d : ℝ) ^ 3 * P1) / cR d *
        ((1 + 8 * ckA d ^ 2 * (d : ℝ) ^ 2) * C ^ 2 * (1 + cc)) := by
        gcongr
    _ = rbC d * C ^ 3 * P1 * (1 + cc) := by unfold rbC; ring

/-! ### (P4) the smallness threshold `γ_*` -/

/-- `rbD · c ≤ rbDc d · C⁵ · P₁ · (1 + cc)`. -/
def rbDc (d : ℕ) : ℝ := 2 * ckA d ^ 2 * (d : ℝ) ^ 2 * (186 + 45056 * (d : ℝ) ^ 3) + 1

/-- `X · c² ≤ xC d · C⁶` for `X = (8 + 128A₂ + 16d)(2A₂) + 4d`. -/
def xC (d : ℕ) : ℝ := (233480 + 16 * (d : ℝ)) * 3648 + 4 * d

/-- The fixed numerator `γ₀ = c² / (1572864 d³ · rbDc · xC)` of the threshold. -/
def gamC (d : ℕ) : ℝ := cR d ^ 2 / (1572864 * (d : ℝ) ^ 3 * rbDc d * xC d)

/-- **The threshold** `γ_* = γ₀ / (C⁶ · P₁ · (K+1) · (1+cc))`. -/
def gamStar (d : ℕ) (C : ℝ) (P1 K : ℕ) (cc : ℝ) : ℝ :=
  gamC d / (C ^ 6 * P1 * ((K : ℝ) + 1) * (1 + cc))

lemma rbDc_ge_one : 1 ≤ rbDc d := by
  have := ckA_pos (d := d); unfold rbDc; have : 0 ≤ 2 * ckA d ^ 2 * (d : ℝ) ^ 2 *
    (186 + 45056 * (d : ℝ) ^ 3) := by positivity
  linarith

lemma xC_ge_one : 1 ≤ xC d := by
  unfold xC; have : (0 : ℝ) ≤ d := Nat.cast_nonneg d; nlinarith

lemma gamC_pos (hd : 2 ≤ d) : 0 < gamC d := by
  have := cR_pos' hd; have := Sec8.d_pos hd
  have := rbDc_ge_one (d := d); have := xC_ge_one (d := d)
  unfold gamC; positivity

lemma gamC_mul (hd : 2 ≤ d) :
    gamC d * (1572864 * (d : ℝ) ^ 3 * rbDc d * xC d) = cR d ^ 2 := by
  have := Sec8.d_pos hd
  have := rbDc_ge_one (d := d); have := xC_ge_one (d := d)
  unfold gamC; field_simp

lemma gamStar_pos (hd : 2 ≤ d) {C cc : ℝ} {P1 : ℕ} (K : ℕ) (hC : 0 < C) (hP1 : 1 ≤ P1)
    (hcc : 0 ≤ cc) : 0 < gamStar d C P1 K cc := by
  have := gamC_pos hd
  have hP : (1 : ℝ) ≤ P1 := by exact_mod_cast hP1
  have hK0 : (0 : ℝ) < (K : ℝ) + 1 := by positivity
  unfold gamStar
  exact div_pos (gamC_pos hd)
    (mul_pos (mul_pos (mul_pos (pow_pos hC 6) (by linarith)) hK0) (by linarith))

lemma gamC_le_sq (hd : 2 ≤ d) : 1572864 * (d : ℝ) ^ 3 * gamC d ≤ cR d ^ 2 := by
  have hg := (gamC_pos hd).le
  have e := gamC_mul hd
  have h1 := rbDc_ge_one (d := d); have h2 := xC_ge_one (d := d)
  have hd0 := Sec8.d_pos hd
  have h12 : 1 ≤ rbDc d * xC d := one_le_mul_of_one_le_of_one_le h1 h2
  have : 1572864 * (d : ℝ) ^ 3 * gamC d * 1 ≤ 1572864 * (d : ℝ) ^ 3 * gamC d * (rbDc d * xC d) :=
    mul_le_mul_of_nonneg_left h12 (by positivity)
  nlinarith

lemma gamStar_le_one (hd : 2 ≤ d) {C cc : ℝ} {P1 : ℕ} (K : ℕ) (hC : 1 ≤ C) (hP1 : 1 ≤ P1)
    (hcc : 0 ≤ cc) : gamStar d C P1 K cc ≤ 1 := by
  have hg := (gamC_pos hd).le
  have hgs := gamC_le_sq hd
  have hc1 := cR_le_ninth d; have hc0 := cR_pos' hd
  have hd8 : (8 : ℝ) ≤ (d : ℝ) ^ 3 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    have := pow_le_pow_left₀ (by norm_num) this 3
    norm_num at this; linarith
  have hg1 : gamC d ≤ 1 := by nlinarith
  have hP : (1 : ℝ) ≤ P1 := by exact_mod_cast hP1
  have hD : 1 ≤ C ^ 6 * P1 * ((K : ℝ) + 1) * (1 + cc) := by
    have h6 : 1 ≤ C ^ 6 := one_le_pow₀ hC
    have hK : (1 : ℝ) ≤ (K : ℝ) + 1 := by linarith [(Nat.cast_nonneg K : (0 : ℝ) ≤ K)]
    have := one_le_mul_of_one_le_of_one_le h6 hP
    have := one_le_mul_of_one_le_of_one_le this hK
    exact one_le_mul_of_one_le_of_one_le this (by linarith)
  unfold gamStar
  rw [div_le_one (by linarith)]; linarith

/-- `γ_*` is antitone in `C, P₁, K+1, 1+cc` (convenient `1/x`-form). -/
lemma le_gamStar (hd : 2 ≤ d) {C cc C' P' K' c' : ℝ} {P1 K : ℕ} (hC : 0 < C) (hP1 : 1 ≤ P1)
    (hcc : 0 ≤ cc) (hCC : C ≤ C') (hPP : (P1 : ℝ) ≤ P') (hKK : (K : ℝ) + 1 ≤ K')
    (hcc' : 1 + cc ≤ c') :
    gamC d / (C' ^ 6 * P' * K' * c') ≤ gamStar d C P1 K cc := by
  have hg := (gamC_pos hd).le
  have hP : (1 : ℝ) ≤ P1 := by exact_mod_cast hP1
  have hK0 : (0 : ℝ) < (K : ℝ) + 1 := by positivity
  unfold gamStar
  apply div_le_div_of_nonneg_left hg
    (mul_pos (mul_pos (mul_pos (pow_pos hC 6) (by linarith)) hK0) (by linarith))
  have h6 : C ^ 6 ≤ C' ^ 6 := pow_le_pow_left₀ hC.le hCC 6
  have hC6 : 0 < C ^ 6 := pow_pos hC 6
  have hA : C ^ 6 * P1 ≤ C' ^ 6 * P' := mul_le_mul h6 hPP (by linarith) (by linarith)
  have hB : C ^ 6 * P1 * ((K : ℝ) + 1) ≤ C' ^ 6 * P' * K' :=
    mul_le_mul hA hKK hK0.le (by nlinarith)
  have hpos : 0 < C ^ 6 * P1 * ((K : ℝ) + 1) := mul_pos (mul_pos hC6 (by linarith)) hK0
  exact mul_le_mul hB hcc' (by linarith) (by linarith)

/-- `rbD · c ≤ rbDc d · C⁵ · P₁ · (1 + cc)`. -/
lemma rbD_mul_le (hd : 2 ≤ d) {C γ cc : ℝ} {P1 : ℕ} (hC : 1 ≤ C) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hP1 : 1 ≤ P1) (hcc : 0 ≤ cc) :
    rbD d C (cR d) P1 (Wire9.Ctx'.CKc d C γ) (max 1 (2 * cc)) * cR d ≤
      rbDc d * C ^ 5 * P1 * (1 + cc) := by
  have : NeZero d := ⟨by omega⟩
  have hc := cR_pos' hd
  have hc1 : cR d ≤ 1 := (cR_le_ninth d).trans (by norm_num)
  have hd0 := Sec8.d_pos hd
  have h2d : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd1 : (1 : ℝ) ≤ d := by linarith
  have hd3 : (1 : ℝ) ≤ (d : ℝ) ^ 3 := one_le_pow₀ hd1
  have hP : (1 : ℝ) ≤ P1 := by exact_mod_cast hP1
  have hK := CKd_sq_le (d := d) hC hγ0 hγ1
  have hK0 : 0 ≤ (Wire9.Ctx'.CKc d C γ * d) ^ 2 := sq_nonneg _
  have hPP := maxPPi_le hcc
  have hPP0 := maxPPi_nonneg cc
  have hC0 : 0 < C := by linarith
  have hC2 : 1 ≤ C ^ 2 := one_le_pow₀ hC
  have hC23 : C ^ 2 ≤ C ^ 3 := pow_le_pow_right₀ hC (by norm_num)
  have hC3 : 1 ≤ C ^ 3 := one_le_pow₀ hC
  have hC35 : C ^ 3 ≤ C ^ 5 := pow_le_pow_right₀ hC (by norm_num)
  set u := C ^ 3 * P1 * (1 + cc) with hu
  have hPc : 1 ≤ (P1 : ℝ) * (1 + cc) := one_le_mul_of_one_le_of_one_le hP (by linarith)
  have hu3 : C ^ 3 ≤ u := by
    rw [hu, mul_assoc]; exact le_mul_of_one_le_right (by linarith) hPc
  have hu1 : 1 + cc ≤ u := by
    rw [hu]; have : 1 ≤ C ^ 3 * P1 := one_le_mul_of_one_le_of_one_le hC3 hP
    nlinarith
  -- `(DcoefC + 2 P_Π) c ≤ (186 + 45056 d³) u`
  have hDc : (DcoefC d C (cR d) P1 + 2 * max 1 (2 * cc)) * cR d ≤ (186 + 45056 * (d : ℝ) ^ 3) * u := by
    have e : (DcoefC d C (cR d) P1 + 2 * max 1 (2 * cc)) * cR d =
        176 * C ^ 3 + 45056 * (d : ℝ) ^ 3 * (C ^ 3 * P1) + (6 * C ^ 2 + 2 * max 1 (2 * cc)) * cR d := by
      unfold DcoefC; field_simp; ring
    rw [e]
    have h1 : (6 * C ^ 2 + 2 * max 1 (2 * cc)) * cR d ≤ 6 * C ^ 2 + 2 * max 1 (2 * cc) := by
      have : 0 ≤ 6 * C ^ 2 + 2 * max 1 (2 * cc) := by positivity
      nlinarith
    have h2 : (d : ℝ) ^ 3 * (C ^ 3 * P1) ≤ (d : ℝ) ^ 3 * u := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [hu]; exact le_mul_of_one_le_right (by positivity) (by linarith)
    nlinarith
  have hDc0 : 0 ≤ (DcoefC d C (cR d) P1 + 2 * max 1 (2 * cc)) * cR d := by
    have := DcoefC_nonneg (d := d) hC hc P1; positivity
  -- `(g/2) c ≤ 1 ≤ C⁵ P₁ (1 + cc)`
  have hg : gainC d C (cR d) P1 / 2 * cR d ≤ C ^ 5 * P1 * (1 + cc) := by
    have hg1 : gainC d C (cR d) P1 ≤ 1 := by
      unfold gainC
      have : 1 ≤ 1024 * C * (d : ℝ) ^ 3 * P1 := by
        have := one_le_mul_of_one_le_of_one_le hC hd3
        have := one_le_mul_of_one_le_of_one_le this hP
        nlinarith
      rw [div_le_one (by linarith)]; linarith
    have hg0 : 0 ≤ gainC d C (cR d) P1 := by unfold gainC; positivity
    have : 1 ≤ C ^ 5 * P1 * (1 + cc) := by
      have h5 : 1 ≤ C ^ 5 := one_le_pow₀ hC
      have := one_le_mul_of_one_le_of_one_le h5 hP
      exact one_le_mul_of_one_le_of_one_le this (by linarith)
    nlinarith
  have hrbD : rbD d C (cR d) P1 (Wire9.Ctx'.CKc d C γ) (max 1 (2 * cc)) * cR d =
      2 * (Wire9.Ctx'.CKc d C γ * d) ^ 2 * ((DcoefC d C (cR d) P1 + 2 * max 1 (2 * cc)) * cR d) +
        gainC d C (cR d) P1 / 2 * cR d := by
    unfold rbD; ring
  rw [hrbD]
  have hA : 2 * (Wire9.Ctx'.CKc d C γ * d) ^ 2 *
      ((DcoefC d C (cR d) P1 + 2 * max 1 (2 * cc)) * cR d) ≤
      2 * (ckA d ^ 2 * C ^ 2 * (d : ℝ) ^ 2) * ((186 + 45056 * (d : ℝ) ^ 3) * u) := by
    gcongr
  have e2 : 2 * (ckA d ^ 2 * C ^ 2 * (d : ℝ) ^ 2) * ((186 + 45056 * (d : ℝ) ^ 3) * u) =
      (rbDc d - 1) * C ^ 5 * P1 * (1 + cc) := by
    rw [hu]; unfold rbDc; ring
  have e3 : rbDc d * C ^ 5 * P1 * (1 + cc) =
      (rbDc d - 1) * C ^ 5 * P1 * (1 + cc) + C ^ 5 * P1 * (1 + cc) := by ring
  rw [e3]; linarith

lemma rbD_nonneg (hd : 2 ≤ d) {C γ cc : ℝ} {P1 : ℕ} (hC : 1 ≤ C) :
    0 ≤ rbD d C (cR d) P1 (Wire9.Ctx'.CKc d C γ) (max 1 (2 * cc)) := by
  have : NeZero d := ⟨by omega⟩
  have hc := cR_pos' hd
  have := DcoefC_nonneg (d := d) hC hc P1
  have := maxPPi_nonneg cc
  have hg0 : 0 ≤ gainC d C (cR d) P1 := by
    unfold gainC; have : (0 : ℝ) ≤ C := by linarith
    positivity
  unfold rbD; positivity

/-- `X · c² ≤ xC d · C⁶`, `X = (8 + 128 A₂ + 16 d)(2 A₂) + 4 d` (the factor of `hβ_of_small`). -/
lemma xW_mul_le (hd : 2 ≤ d) {C : ℝ} (hC : 1 ≤ C) :
    ((8 + 128 * A2 C (cR d) + 16 * d) * (2 * A2 C (cR d)) + 4 * d) * cR d ^ 2 ≤ xC d * C ^ 6 := by
  have hc := cR_pos' hd
  have hc1 : cR d ≤ 1 := (cR_le_ninth d).trans (by norm_num)
  have hd0 := Sec8.d_pos hd
  have hC0 : 0 < C := by linarith
  have hC2 : C ^ 2 ≤ C ^ 3 := pow_le_pow_right₀ hC (by norm_num)
  have hC3 : 1 ≤ C ^ 3 := one_le_pow₀ hC
  have ea : A2 C (cR d) * cR d = 528 * C ^ 3 + 1296 * C ^ 2 := by
    unfold A2 A1; field_simp; ring
  have hA0 : 0 ≤ A2 C (cR d) := by unfold A2 A1; positivity
  have ha : A2 C (cR d) * cR d ≤ 1824 * C ^ 3 := by rw [ea]; linarith
  have h1 : (8 + 128 * A2 C (cR d) + 16 * d) * cR d ≤ (233480 + 16 * (d : ℝ)) * C ^ 3 := by
    have : (8 + 128 * A2 C (cR d) + 16 * d) * cR d =
        (8 + 16 * d) * cR d + 128 * (A2 C (cR d) * cR d) := by ring
    rw [this]
    have : (8 + 16 * (d : ℝ)) * cR d ≤ (8 + 16 * d) * C ^ 3 :=
      mul_le_mul_of_nonneg_left (hc1.trans hC3) (by positivity)
    nlinarith
  have h2 : 2 * A2 C (cR d) * cR d ≤ 3648 * C ^ 3 := by linarith
  have h10 : 0 ≤ (8 + 128 * A2 C (cR d) + 16 * d) * cR d := by positivity
  have h20 : 0 ≤ 2 * A2 C (cR d) * cR d := by positivity
  have h3 : 4 * (d : ℝ) * cR d ^ 2 ≤ 4 * d * C ^ 6 := by
    have : cR d ^ 2 ≤ C ^ 6 := by
      have : cR d ^ 2 ≤ 1 := by nlinarith
      exact this.trans (one_le_pow₀ hC)
    exact mul_le_mul_of_nonneg_left this (by positivity)
  have e : ((8 + 128 * A2 C (cR d) + 16 * d) * (2 * A2 C (cR d)) + 4 * d) * cR d ^ 2 =
      ((8 + 128 * A2 C (cR d) + 16 * d) * cR d) * (2 * A2 C (cR d) * cR d) + 4 * d * cR d ^ 2 := by
    ring
  rw [e]
  have h12 := mul_le_mul h1 h2 h20 (by positivity)
  have e2 : xC d * C ^ 6 = (233480 + 16 * (d : ℝ)) * C ^ 3 * (3648 * C ^ 3) + 4 * d * C ^ 6 := by
    unfold xC; ring
  rw [e2]; linarith

end CriticalCounting.Walks.Prop31.Final
