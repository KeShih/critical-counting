import CriticalCounting.Walks.Prop31.Final.PGam

/-!
# Walks Prop 3.1, lane L18 (Final, helper P): `γ ≤ γ_*` implies the smallness hypotheses of `hRB_of`

Paper (*Critical Ising and hard-core counting by compressing walks*, §9.2): the lifted inputs
differ by at most `γ` in norm, and `γ` is an inverse polynomial, small enough that the
perturbation terms are absorbed by the gain of (eq:rbound).

Lane L17's `Wire9.hRB_of` (`Wire9/OneWordRB.lean`) carries, with `C = CcalR κ₀ b Cp`, `c = cR d`:
`hsm : (K+1)² γ² (3·10⁷ C⁷) ≤ c³`, `hγP : 24576 C² d³ P₁ γ ≤ c`,
`hβ : rbD d C c P₁ (CKc d C γ) (max 1 (2cc)) · betaW d C c γ K ≤ gainC d C c P₁ / 4`.

## Main statements (for a general `C ≥ 1` in place of `CcalR …`)
* `gam_mul_le`: `γ ≤ γ_*` ⟹ `γ · C⁶ P₁ (K+1)(1+cc) ≤ γ₀ = gamC d`.
* `hsm_of_gam`, `hγP_of_gam`, `hβ_of_gam`: the three hypotheses separately.
* **`hRB_small`**: all three, for `C ≥ 1`, `4 ≤ P₁`, `cc ≥ 0`, `0 ≤ γ ≤ gamStar d C P₁ K cc`.

## Deviations
None (bookkeeping only; `hβ` is obtained from L10's `hβ_of_small`).
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace CriticalCounting.Walks.Prop31.Final

open CriticalCounting.Walks.Prop31 CriticalCounting.Walks.Prop31.Moment
  CriticalCounting.Walks.Prop31.Transport

variable {d : ℕ}

lemma one_le_gamDen {C cc : ℝ} {P1 : ℕ} (K : ℕ) (hC : 1 ≤ C) (hP1 : 1 ≤ P1) (hcc : 0 ≤ cc) :
    1 ≤ C ^ 6 * P1 * ((K : ℝ) + 1) * (1 + cc) := by
  have hP : (1 : ℝ) ≤ P1 := by exact_mod_cast hP1
  have hK1 : (1 : ℝ) ≤ (K : ℝ) + 1 := by linarith [(Nat.cast_nonneg K : (0 : ℝ) ≤ K)]
  have h6 : 1 ≤ C ^ 6 := one_le_pow₀ hC
  have := one_le_mul_of_one_le_of_one_le h6 hP
  have := one_le_mul_of_one_le_of_one_le this hK1
  exact one_le_mul_of_one_le_of_one_le this (by linarith)

/-- `γ ≤ γ_*` ⟺ `γ · C⁶ P₁ (K+1)(1+cc) ≤ γ₀`. -/
lemma gam_mul_le {C γ cc : ℝ} {P1 K : ℕ} (hC : 1 ≤ C) (hP1 : 1 ≤ P1) (hcc : 0 ≤ cc)
    (hγ : γ ≤ gamStar d C P1 K cc) : γ * (C ^ 6 * P1 * ((K : ℝ) + 1) * (1 + cc)) ≤ gamC d := by
  have hD := one_le_gamDen K hC hP1 hcc
  unfold gamStar at hγ
  rwa [le_div_iff₀ (by linarith)] at hγ

lemma gamC_le_sq' (hd : 2 ≤ d) : gamC d ≤ cR d ^ 2 / 1572864 := by
  have hg := (gamC_pos hd).le
  have hgs := gamC_le_sq hd
  have h2d : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd3 : (1 : ℝ) ≤ (d : ℝ) ^ 3 := one_le_pow₀ (by linarith)
  have : 1572864 * gamC d ≤ 1572864 * (d : ℝ) ^ 3 * gamC d := by
    have := mul_le_mul_of_nonneg_left hd3 hg
    nlinarith
  rw [le_div_iff₀ (by norm_num)]; linarith

/-- **`hsm`** from `γ ≤ γ_*`. -/
lemma hsm_of_gam (hd : 2 ≤ d) {C γ cc : ℝ} {P1 K : ℕ} (hC : 1 ≤ C) (hP1 : 1 ≤ P1) (hcc : 0 ≤ cc)
    (hγ0 : 0 ≤ γ) (hγ : γ ≤ gamStar d C P1 K cc) :
    ((K : ℝ) + 1) ^ 2 * γ ^ 2 * (3 * 10 ^ 7 * C ^ 7) ≤ cR d ^ 3 := by
  have hc := cR_pos' hd
  have hc1 : cR d ≤ 1 := (cR_le_ninth d).trans (by norm_num)
  have hγD := gam_mul_le hC hP1 hcc hγ
  have hg1 := gamC_le_sq' hd
  have hP : (1 : ℝ) ≤ P1 := by exact_mod_cast hP1
  have hK1 : (1 : ℝ) ≤ (K : ℝ) + 1 := by linarith [(Nat.cast_nonneg K : (0 : ℝ) ≤ K)]
  have hD4 : ((K : ℝ) + 1) * C ^ 4 ≤ C ^ 6 * P1 * ((K : ℝ) + 1) * (1 + cc) := by
    have h64 : C ^ 4 ≤ C ^ 6 := pow_le_pow_right₀ hC (by norm_num)
    have hPc : 1 ≤ (P1 : ℝ) * (1 + cc) := one_le_mul_of_one_le_of_one_le hP (by linarith)
    have h4 : C ^ 4 ≤ C ^ 6 * (P1 * (1 + cc)) := h64.trans (le_mul_of_one_le_right (by positivity) hPc)
    have e : C ^ 6 * P1 * ((K : ℝ) + 1) * (1 + cc) = ((K : ℝ) + 1) * (C ^ 6 * (P1 * (1 + cc))) := by
      ring
    rw [e]; exact mul_le_mul_of_nonneg_left h4 (by linarith)
  have hq : γ * (((K : ℝ) + 1) * C ^ 4) ≤ gamC d := (mul_le_mul_of_nonneg_left hD4 hγ0).trans hγD
  have hq0 : 0 ≤ γ * (((K : ℝ) + 1) * C ^ 4) := by positivity
  have hq2 : γ * (((K : ℝ) + 1) * C ^ 4) ≤ cR d ^ 2 / 1572864 := hq.trans hg1
  have hsq : (γ * (((K : ℝ) + 1) * C ^ 4)) ^ 2 ≤ (cR d ^ 2 / 1572864) ^ 2 :=
    pow_le_pow_left₀ hq0 hq2 2
  have hC78 : C ^ 7 ≤ C ^ 8 := pow_le_pow_right₀ hC (by norm_num)
  have hc43 : cR d ^ 4 ≤ cR d ^ 3 := pow_le_pow_of_le_one hc.le hc1 (by norm_num)
  calc ((K : ℝ) + 1) ^ 2 * γ ^ 2 * (3 * 10 ^ 7 * C ^ 7)
      ≤ ((K : ℝ) + 1) ^ 2 * γ ^ 2 * (3 * 10 ^ 7 * C ^ 8) := by gcongr
    _ = 3 * 10 ^ 7 * (γ * (((K : ℝ) + 1) * C ^ 4)) ^ 2 := by ring
    _ ≤ 3 * 10 ^ 7 * (cR d ^ 2 / 1572864) ^ 2 := by gcongr
    _ ≤ cR d ^ 4 := by
        have : 0 ≤ cR d ^ 4 := by positivity
        have e : 3 * 10 ^ 7 * (cR d ^ 2 / 1572864) ^ 2 = cR d ^ 4 * (3 * 10 ^ 7 / 1572864 ^ 2) := by
          ring
        rw [e]; exact mul_le_of_le_one_right this (by norm_num)
    _ ≤ cR d ^ 3 := hc43

/-- **`hγP`** from `γ ≤ γ_*`. -/
lemma hγP_of_gam (hd : 2 ≤ d) {C γ cc : ℝ} {P1 K : ℕ} (hC : 1 ≤ C) (hP1 : 1 ≤ P1) (hcc : 0 ≤ cc)
    (hγ0 : 0 ≤ γ) (hγ : γ ≤ gamStar d C P1 K cc) :
    24576 * C ^ 2 * (d : ℝ) ^ 3 * P1 * γ ≤ cR d := by
  have hc := cR_pos' hd
  have hc1 : cR d ≤ 1 := (cR_le_ninth d).trans (by norm_num)
  have hγD := gam_mul_le hC hP1 hcc hγ
  have hg := (gamC_pos hd).le
  have hgE := gamC_mul hd
  have hr1 := rbDc_ge_one (d := d)
  have hx1 := xC_ge_one (d := d)
  have hd0 := Sec8.d_pos hd
  have hP : (1 : ℝ) ≤ P1 := by exact_mod_cast hP1
  have hK1 : (1 : ℝ) ≤ (K : ℝ) + 1 := by linarith [(Nat.cast_nonneg K : (0 : ℝ) ≤ K)]
  have hD2 : C ^ 2 * P1 ≤ C ^ 6 * P1 * ((K : ℝ) + 1) * (1 + cc) := by
    have h26 : C ^ 2 ≤ C ^ 6 := pow_le_pow_right₀ hC (by norm_num)
    have hKc : 1 ≤ ((K : ℝ) + 1) * (1 + cc) := one_le_mul_of_one_le_of_one_le hK1 (by linarith)
    have h1 : C ^ 2 * P1 ≤ C ^ 6 * P1 := mul_le_mul_of_nonneg_right h26 (by linarith)
    have e : C ^ 6 * ↑P1 * ((K : ℝ) + 1) * (1 + cc) = C ^ 6 * P1 * (((K : ℝ) + 1) * (1 + cc)) := by
      ring
    rw [e]
    exact h1.trans (le_mul_of_one_le_right (by positivity) hKc)
  have hq : γ * (C ^ 2 * P1) ≤ gamC d := (mul_le_mul_of_nonneg_left hD2 hγ0).trans hγD
  have hE : 24576 * (d : ℝ) ^ 3 * gamC d ≤ cR d ^ 2 := by
    have h12 : 1 ≤ rbDc d * xC d := one_le_mul_of_one_le_of_one_le hr1 hx1
    have h64 : 24576 * (d : ℝ) ^ 3 * gamC d * 1 ≤
        24576 * (d : ℝ) ^ 3 * gamC d * (64 * (rbDc d * xC d)) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have e : 24576 * (d : ℝ) ^ 3 * gamC d * (64 * (rbDc d * xC d)) =
        gamC d * (1572864 * (d : ℝ) ^ 3 * rbDc d * xC d) := by ring
    rw [e, hgE] at h64; linarith
  have hc2 : cR d ^ 2 ≤ cR d := by
    have := mul_le_mul_of_nonneg_left hc1 hc.le
    nlinarith
  calc 24576 * C ^ 2 * (d : ℝ) ^ 3 * P1 * γ = 24576 * (d : ℝ) ^ 3 * (γ * (C ^ 2 * P1)) := by ring
    _ ≤ 24576 * (d : ℝ) ^ 3 * gamC d := by gcongr
    _ ≤ cR d := hE.trans hc2

/-- `4096 d³ · rbDc · xC · γ₀² ≤ c⁴`. -/
lemma gamC_sq_le (hd : 2 ≤ d) : 4096 * (d : ℝ) ^ 3 * rbDc d * xC d * gamC d ^ 2 ≤ cR d ^ 4 := by
  have hg := (gamC_pos hd).le
  have hgE := gamC_mul hd
  have hg1 := gamC_le_sq' hd
  have hc := cR_pos' hd
  have e : 4096 * (d : ℝ) ^ 3 * rbDc d * xC d * gamC d ^ 2 =
      gamC d * (gamC d * (1572864 * (d : ℝ) ^ 3 * rbDc d * xC d)) / 384 := by ring
  rw [e, hgE]
  have h1 : gamC d ≤ cR d ^ 2 := hg1.trans (by
    have : 0 ≤ cR d ^ 2 := by positivity
    linarith)
  have h2 : gamC d * cR d ^ 2 ≤ cR d ^ 2 * cR d ^ 2 := mul_le_mul_of_nonneg_right h1 (by positivity)
  have h3 : 0 ≤ gamC d * cR d ^ 2 := by positivity
  have e2 : cR d ^ 2 * cR d ^ 2 = cR d ^ 4 := by ring
  rw [e2] at h2
  linarith

/-- **`hβ`** from `γ ≤ γ_*` (via L10's `hβ_of_small`). -/
lemma hβ_of_gam (hd : 2 ≤ d) {C γ cc : ℝ} {P1 K : ℕ} (hC : 1 ≤ C) (hP1 : 1 ≤ P1) (hcc : 0 ≤ cc)
    (hγ0 : 0 ≤ γ) (hγ : γ ≤ gamStar d C P1 K cc) :
    rbD d C (cR d) P1 (Wire9.Ctx'.CKc d C γ) (max 1 (2 * cc)) * betaW d C (cR d) γ K ≤
      gainC d C (cR d) P1 / 4 := by
  have : NeZero d := ⟨by omega⟩
  have hc := cR_pos' hd
  have hc1 : cR d ≤ 1 := (cR_le_ninth d).trans (by norm_num)
  have hd0 := Sec8.d_pos hd
  have hP : (1 : ℝ) ≤ P1 := by exact_mod_cast hP1
  have hC0 : 0 < C := by linarith
  have hγ1 : γ ≤ 1 := hγ.trans (gamStar_le_one hd K hC hP1 hcc)
  have hγD := gam_mul_le hC hP1 hcc hγ
  have hgc := gamC_sq_le hd
  have hR0 := rbD_nonneg (γ := γ) (cc := cc) hd (P1 := P1) hC
  refine hβ_of_small (d := d) (γ := γ) hC hc hc1 hR0 ?_
  have hRc := rbD_mul_le hd hC hγ0 hγ1 hP1 hcc (γ := γ) (P1 := P1)
  have hXc := xW_mul_le hd hC
  have hA2 := A2_ge hC hc hc1
  set R := rbD d C (cR d) P1 (Wire9.Ctx'.CKc d C γ) (max 1 (2 * cc)) with hR_def
  set X := (8 + 128 * A2 C (cR d) + 16 * d) * (2 * A2 C (cR d)) + 4 * d with hX_def
  have hX0 : 0 ≤ X := by rw [hX_def]; positivity
  have hRc0 : 0 ≤ R * cR d := by positivity
  have hXc0 : 0 ≤ X * cR d ^ 2 := by positivity
  have hcc1 : 1 + cc ≤ (1 + cc) ^ 2 := by nlinarith
  have hγD0 : 0 ≤ γ * (C ^ 6 * P1 * ((K : ℝ) + 1) * (1 + cc)) := by positivity
  have hr0 : 0 ≤ rbDc d := by linarith [rbDc_ge_one (d := d)]
  have hx0 : 0 ≤ xC d := by linarith [xC_ge_one (d := d)]
  -- the key estimate, multiplied by `c³`
  have key : ((K : ℝ) + 1) ^ 2 * γ ^ 2 * (R * X) * (4096 * C * (d : ℝ) ^ 3 * P1) * cR d ^ 3 ≤
      cR d * cR d ^ 3 := by
    calc ((K : ℝ) + 1) ^ 2 * γ ^ 2 * (R * X) * (4096 * C * (d : ℝ) ^ 3 * P1) * cR d ^ 3
        = ((K : ℝ) + 1) ^ 2 * γ ^ 2 * (4096 * C * (d : ℝ) ^ 3 * P1) * ((R * cR d) * (X * cR d ^ 2)) := by
          ring
      _ ≤ ((K : ℝ) + 1) ^ 2 * γ ^ 2 * (4096 * C * (d : ℝ) ^ 3 * P1) *
            ((rbDc d * C ^ 5 * P1 * (1 + cc)) * (xC d * C ^ 6)) := by
          apply mul_le_mul_of_nonneg_left (mul_le_mul hRc hXc hXc0 (by positivity))
          positivity
      _ = 4096 * (d : ℝ) ^ 3 * rbDc d * xC d * (γ * ((K : ℝ) + 1) * C ^ 6 * P1) ^ 2 * (1 + cc) := by
          ring
      _ ≤ 4096 * (d : ℝ) ^ 3 * rbDc d * xC d * (γ * ((K : ℝ) + 1) * C ^ 6 * P1) ^ 2 *
            (1 + cc) ^ 2 := by
          apply mul_le_mul_of_nonneg_left hcc1; positivity
      _ = 4096 * (d : ℝ) ^ 3 * rbDc d * xC d *
            (γ * (C ^ 6 * P1 * ((K : ℝ) + 1) * (1 + cc))) ^ 2 := by ring
      _ ≤ 4096 * (d : ℝ) ^ 3 * rbDc d * xC d * gamC d ^ 2 := by
          apply mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hγD0 hγD 2); positivity
      _ ≤ cR d ^ 4 := hgc
      _ = cR d * cR d ^ 3 := by ring
  have key' := le_of_mul_le_mul_right key (by positivity)
  unfold gainC
  rw [div_div, le_div_iff₀ (by positivity)]
  calc ((K : ℝ) + 1) ^ 2 * γ ^ 2 * (R * X) * (1024 * C * (d : ℝ) ^ 3 * P1 * 4)
      = ((K : ℝ) + 1) ^ 2 * γ ^ 2 * (R * X) * (4096 * C * (d : ℝ) ^ 3 * P1) := by ring
    _ ≤ cR d := key'

/-- **(P4) The smallness hypotheses of `Wire9.hRB_of`** (`hsm`, `hγP`, `hβ`), for a general row
constant `C ≥ 1` in place of `CcalR κ₀ b Cp`, hold as soon as `0 ≤ γ ≤ γ_*(d, C, P₁, K, cc)`. -/
theorem hRB_small (hd : 2 ≤ d) {C γ cc : ℝ} {P1 K : ℕ} (hC : 1 ≤ C) (hP1 : 4 ≤ P1) (hcc : 0 ≤ cc)
    (hγ0 : 0 ≤ γ) (hγ : γ ≤ gamStar d C P1 K cc) :
    ((K : ℝ) + 1) ^ 2 * γ ^ 2 * (3 * 10 ^ 7 * C ^ 7) ≤ cR d ^ 3 ∧
    24576 * C ^ 2 * (d : ℝ) ^ 3 * P1 * γ ≤ cR d ∧
    rbD d C (cR d) P1 (Wire9.Ctx'.CKc d C γ) (max 1 (2 * cc)) * betaW d C (cR d) γ K ≤
      gainC d C (cR d) P1 / 4 :=
  ⟨hsm_of_gam hd hC (by omega) hcc hγ0 hγ, hγP_of_gam hd hC (by omega) hcc hγ0 hγ,
    hβ_of_gam hd hC (by omega) hcc hγ0 hγ⟩

/-- With `γ ≤ γ_*` also `γ ≤ 1`, so `rbConst_le` applies:
`rbConst … ≤ rbC d · C³ · P₁ · (1 + cc)`. -/
theorem rbConst_le_of_gam (hd : 2 ≤ d) {C γ cc : ℝ} {P1 K : ℕ} (hC : 1 ≤ C) (hP1 : 1 ≤ P1)
    (hcc : 0 ≤ cc) (hγ0 : 0 ≤ γ) (hγ : γ ≤ gamStar d C P1 K cc) :
    rbConst d C (cR d) P1 (Wire9.Ctx'.CKc d C γ) (max 1 (2 * cc)) ≤
      rbC d * C ^ 3 * P1 * (1 + cc) :=
  rbConst_le hd hC hγ0 (hγ.trans (gamStar_le_one hd K hC hP1 hcc)) hP1 hcc

end CriticalCounting.Walks.Prop31.Final
