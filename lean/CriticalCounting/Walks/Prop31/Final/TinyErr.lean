import CriticalCounting.Walks.Prop31.Final.Atoms3

/-!
# Walks Prop 3.1, lane L18 (Final): the exceptional-word errors of (eq:one) are small

Blueprint B4.4 ("Where densities `e^{2L²}` are paid. Only for raw-exceptional events of the fresh
word [...]"; B4.2.14 (3)): lane L13's per-type error `errT` pays the density `e^{2L²}` and the crude
bound `(8(m+1))^s ≤ e^{2L²}` against the raw masses `2^{-k}`, `k = ⌈10L²⌉`; `errW` carries the bin
width `η = e^{-L²}`.

## Main statements
`errT_le_fac`, `errW_le_fac`.
-/

noncomputable section

open Real

namespace CriticalCounting.Walks.Prop31.Final

open CriticalCounting.Walks.Prop31 CriticalCounting.Walks.Prop31.Word
  CriticalCounting.Walks.Prop31.Predict CriticalCounting.Walks.Prop31.Predict.FinFilt

variable {d : ℕ} {L : ℝ}

/-- **`errT` factorises** through `C_cr · Dens · 2^{-k}`. -/
lemma errT_le_fac (hL1 : 1 ≤ L) {n ℓ : ℕ} (hℓ1 : 1 ≤ ℓ) (hℓn : ℓ ≤ n)
    (hn : log ((n : ℝ) + 2) ≤ L) {Ccr Dens Cβ CM : ℝ} (hCcr : 0 ≤ Ccr) (hDens : 0 ≤ Dens)
    (hCβ : 1 ≤ Cβ) (hCM : 1 ≤ CM) (k : ℕ) :
    errT Ccr Dens Cβ CM (ηf L) ((1 / 2 : ℝ) ^ k) k k ℓ ≤
      Ccr * Dens * (1 / 2 : ℝ) ^ k * (n * (2 * (Cβ * CM + L ^ 2) + 1) ^ 2 * (2 * L + 1) +
        2 * n * (2 * (L + 2 * CM + L ^ 2) + 2) + 1) := by
  unfold errT
  have hbc := binCount_le (L := L) (show 1 ≤ Cβ * CM by nlinarith)
  have hbc0 : (0 : ℝ) ≤ binCount (ηf L) Cβ CM := Nat.cast_nonneg _
  have hℓR : (1 : ℝ) ≤ ℓ := by exact_mod_cast hℓ1
  have hℓnR : (ℓ : ℝ) ≤ n := by exact_mod_cast hℓn
  have hlog : (Nat.log 2 ℓ : ℝ) ≤ 2 * L :=
    le_trans (by exact_mod_cast Nat.log_mono_right hℓn) (log2_le hn)
  -- crossing levels
  have hx : 1 ≤ ℓ * CM ^ 2 / ηf L := by
    unfold ηf
    rw [le_div_iff₀ (exp_pos _), one_mul]
    have : 1 ≤ (ℓ : ℝ) * CM ^ 2 := by nlinarith
    exact le_trans (exp_le_one_iff.2 (by nlinarith [sq_nonneg L])) this
  have hcl := crossLevels_le (T := ℓ) hx
  have hlogb : logb 2 (ℓ * CM ^ 2 / ηf L) ≤ 2 * (L + 2 * CM + L ^ 2) := by
    have h1 : logb 2 (ℓ * CM ^ 2 / ηf L) ≤ 2 * log (ℓ * CM ^ 2 / ηf L) := by
      rw [logb, div_le_iff₀ (log_pos (by norm_num))]
      have := log_two_ge_half
      have : 0 ≤ log (ℓ * CM ^ 2 / ηf L) := log_nonneg hx
      nlinarith
    have h2 : log (ℓ * CM ^ 2 / ηf L) = log ℓ + 2 * log CM + L ^ 2 := by
      unfold ηf
      rw [div_eq_mul_inv, ← exp_neg, neg_neg, log_mul (by positivity) (exp_pos _).ne',
        log_exp, log_mul (by positivity) (by positivity), log_pow]
      push_cast; ring
    have h3 : log (ℓ : ℝ) ≤ L := by
      calc log (ℓ : ℝ) ≤ log ((n : ℝ) + 2) := log_le_log (by linarith) (by linarith)
        _ ≤ L := hn
    have h4 : log CM ≤ CM := by have := log_le_sub_one_of_pos (show 0 < CM by linarith); linarith
    rw [h2] at h1
    linarith
  have hcl' : (crossLevels (ηf L) CM ℓ : ℝ) + 1 ≤ 2 * (L + 2 * CM + L ^ 2) + 2 := by linarith
  have hh : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ k := by positivity
  have hCD : 0 ≤ Ccr * Dens := mul_nonneg hCcr hDens
  have t1 : (ℓ : ℝ) * (((binCount (ηf L) Cβ CM : ℝ) + 1) ^ 2 * (Nat.log 2 ℓ + 1) *
      (1 / 2 : ℝ) ^ k) ≤ (1 / 2 : ℝ) ^ k * (n * (2 * (Cβ * CM + L ^ 2) + 1) ^ 2 * (2 * L + 1)) := by
    have hb2 : ((binCount (ηf L) Cβ CM : ℝ) + 1) ^ 2 ≤ (2 * (Cβ * CM + L ^ 2) + 1) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 2
    have hl1 : (Nat.log 2 ℓ : ℝ) + 1 ≤ 2 * L + 1 := by linarith
    have : (ℓ : ℝ) * (((binCount (ηf L) Cβ CM : ℝ) + 1) ^ 2 * (Nat.log 2 ℓ + 1)) ≤
        n * ((2 * (Cβ * CM + L ^ 2) + 1) ^ 2 * (2 * L + 1)) :=
      mul_le_mul hℓnR (mul_le_mul hb2 hl1 (by positivity) (by positivity)) (by positivity)
        (by positivity)
    nlinarith
  have t2 : (ℓ : ℝ) * (((crossLevels (ηf L) CM ℓ : ℝ) + 1) * (2 * (1 / 2 : ℝ) ^ k)) ≤
      (1 / 2 : ℝ) ^ k * (2 * n * (2 * (L + 2 * CM + L ^ 2) + 2)) := by
    have : (ℓ : ℝ) * ((crossLevels (ηf L) CM ℓ : ℝ) + 1) ≤ n * (2 * (L + 2 * CM + L ^ 2) + 2) :=
      mul_le_mul hℓnR hcl' (by positivity) (by positivity)
    nlinarith
  calc Ccr * Dens * ((ℓ : ℝ) * (((binCount (ηf L) Cβ CM : ℝ) + 1) ^ 2 * (Nat.log 2 ℓ + 1) *
        (1 / 2 : ℝ) ^ k) + ℓ * ((crossLevels (ηf L) CM ℓ + 1) * (2 * (1 / 2 : ℝ) ^ k)) +
        (1 / 2 : ℝ) ^ k)
      ≤ Ccr * Dens * ((1 / 2 : ℝ) ^ k * (n * (2 * (Cβ * CM + L ^ 2) + 1) ^ 2 * (2 * L + 1)) +
          (1 / 2 : ℝ) ^ k * (2 * n * (2 * (L + 2 * CM + L ^ 2) + 2)) + (1 / 2 : ℝ) ^ k) := by
        gcongr
    _ = _ := by ring

/-- **`errW` factorises** through `η = e^{-L²}`. -/
lemma errW_le_fac {n ℓ : ℕ} (hℓn : ℓ ≤ n) {Pc C : ℝ} (k : ℕ) :
    errW (d := d) Pc C (ηf L) k ℓ ≤
      (((d : ℝ) * Pc) ^ 2 * (2 * (n : ℝ) ^ 2) + 18 * cXi d C ^ 2 * (k : ℝ) ^ 2) * ηf L := by
  unfold errW
  have hη0 : 0 ≤ ηf L := (exp_pos _).le
  have hη1 : ηf L ≤ 1 := exp_le_one_iff.2 (by nlinarith [sq_nonneg L])
  have hη2 : ηf L ^ 2 ≤ ηf L := by nlinarith
  have hℓ : (ℓ : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hℓn) 2
  have h1 : ((d : ℝ) * Pc) ^ 2 * (2 * (ℓ : ℝ) ^ 2 * ηf L ^ 2) ≤
      ((d : ℝ) * Pc) ^ 2 * (2 * (n : ℝ) ^ 2) * ηf L := by
    have : 2 * (ℓ : ℝ) ^ 2 * ηf L ^ 2 ≤ 2 * (n : ℝ) ^ 2 * ηf L :=
      mul_le_mul (by linarith) hη2 (sq_nonneg _) (by positivity)
    nlinarith [sq_nonneg ((d : ℝ) * Pc)]
  nlinarith

end CriticalCounting.Walks.Prop31.Final
