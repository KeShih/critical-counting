import CriticalCounting.Walks.Prop31.Final.RB
import CriticalCounting.Walks.Prop31.Final.Coef
import CriticalCounting.Walks.Prop31.Final.Rhs

/-!
# Walks Prop 3.1, lane L18 (Final): polynomial bounds of the factors of (eq:one), part 1

Blueprint B4.4 ("every constant above is built from `d`, `P₁ = L² + 8`, `b = C₀P₁`, `R₀`, `λ₀`, `τ₀`,
the exponents of `S`, `V/S ≤ 2000(R+2)`, Lemmas 5.1/5.2/7.1, (eq:join)"). With `b = bf d L ≤ c_b L²`
(`c_b = 10 max(1, C₀)`), each factor of the right-hand side of `oneWord_le_rhs` is `≤ c L^k` with
`c` depending only on `d` (and `c_S`, the constants of lanes L15/L16/L17).

## Main statements
`cbf`, `τinv_eq`, `τinv_PB`, `R1_PB`, `cM_ge_one`, `Cr_PB`, `cM0_eq`.
-/

noncomputable section

open Real

namespace CriticalCounting.Walks.Prop31.Final

open CriticalCounting.Walks.Prop31 CriticalCounting.Walks.Prop31.Moment
  CriticalCounting.Walks.Prop31.WordA CriticalCounting.Walks.Prop31.Word
  CriticalCounting.Walks.Prop31.Wire9 CriticalCounting.Walks.Prop31.Predict
  CriticalCounting.Walks.Prop31.Predict.FinFilt

variable {d : ℕ} {L : ℝ}

/-- `c_b = 10 max(1, C₀(d, κ₀))`: `b ≤ c_b L²`. -/
def cbf (d : ℕ) : ℝ := max 1 (hmC0 d (κf d)) * 10

lemma one_le_cbf : 1 ≤ cbf d := by
  unfold cbf; nlinarith [le_max_left 1 (hmC0 d (κf d))]

lemma bf_PB' (hL : 1 ≤ L) : PB (bf d L) L (cbf d) 2 := bf_PB hL

lemma bf_pos (L : ℝ) : 0 < bf d L := by linarith [one_le_bf (d := d) L]

lemma bf_sq_PB (hL : 1 ≤ L) : PB (bf d L ^ 2) L (cbf d ^ 2) 4 :=
  (bf_PB' (d := d) hL).pow (bf_pos L).le (by linarith [one_le_cbf (d := d)]) 2

/-- `τ₀⁻¹ = 256 d b²`. -/
lemma τinv_eq (hd : 2 ≤ d) {b : ℝ} (hb : 0 < b) : (τf d b)⁻¹ = 256 * d * b ^ 2 := by
  unfold τf lam0
  have : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  field_simp
  ring

lemma τinv_PB (hd : 2 ≤ d) (hL : 1 ≤ L) :
    PB (τf d (bf d L))⁻¹ L (256 * d * cbf d ^ 2) 4 := by
  rw [τinv_eq hd (bf_pos L)]
  have h := bf_sq_PB (d := d) hL
  unfold PB at h ⊢
  have hd0 : (0 : ℝ) ≤ 256 * d := by positivity
  calc 256 * (d : ℝ) * bf d L ^ 2 ≤ 256 * d * (cbf d ^ 2 * L ^ 4) :=
        mul_le_mul_of_nonneg_left h hd0
    _ = _ := by ring

lemma R1_PB (hd : 2 ≤ d) (hL : 1 ≤ L) :
    PB ((R0f d (bf d L) : ℝ) + 1) L ((4 * AngularLoss.decayDen d + 3) * cbf d ^ 2) 4 := by
  have hb1 := one_le_bf (d := d) L
  have hdd := AngularLoss.four_le_decayDen hd
  have hceil : (R0f d (bf d L) : ℝ) ≤ 4 * AngularLoss.decayDen d * bf d L ^ 2 + 2 := by
    unfold R0f
    have := Nat.ceil_lt_add_one
      (show 0 ≤ 4 * AngularLoss.decayDen d * bf d L ^ 2 + 1 by positivity)
    linarith
  have hb2 : 1 ≤ bf d L ^ 2 := one_le_pow₀ hb1
  have h := bf_sq_PB (d := d) hL
  unfold PB at h ⊢
  calc (R0f d (bf d L) : ℝ) + 1 ≤ (4 * AngularLoss.decayDen d + 3) * bf d L ^ 2 := by nlinarith
    _ ≤ (4 * AngularLoss.decayDen d + 3) * (cbf d ^ 2 * L ^ 4) :=
        mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by ring

lemma cM_ge_one {b : ℝ} (hb : 1 ≤ b) : 1 ≤ cM b := by
  unfold cM
  have h1 : 1 ≤ b ^ 2 := one_le_pow₀ hb
  have h2 : 1 ≤ Real.exp 5 := Real.one_le_exp (by norm_num)
  nlinarith

lemma cMb_PB (hL : 1 ≤ L) : PB (cM (bf d L)) L (320 * Real.exp 5 * cbf d ^ 2) 4 :=
  cM_PB (bf_PB' (d := d) hL) (bf_pos L).le (by linarith [one_le_cbf (d := d)])

/-- `(C_M)^r ≤ C_M²` (`r ≤ 2`, `C_M ≥ 1`). -/
lemma Cr_PB (hL : 1 ≤ L) {r : ℝ} (hr : r ≤ 2) :
    PB (cM (bf d L) ^ r) L ((320 * Real.exp 5 * cbf d ^ 2) ^ 2) 8 := by
  have h1 := cM_ge_one (one_le_bf (d := d) L)
  have h2 : cM (bf d L) ^ r ≤ cM (bf d L) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le h1 hr
  rw [Real.rpow_two] at h2
  have h3 := (cMb_PB (d := d) hL).pow (by linarith) (by positivity) 2
  exact h3.of_le h2

lemma cM0_eq (hd : 2 ≤ d) {b : ℝ} (hb : 0 < b) : cM0 d b = 128 * d * (d + 1) * b ^ 2 := by
  unfold cM0 lam0
  have : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  field_simp
  ring

lemma cM0_PB (hd : 2 ≤ d) (hL : 1 ≤ L) :
    PB (cM0 d (bf d L)) L (128 * d * (d + 1) * cbf d ^ 2) 4 := by
  rw [cM0_eq hd (bf_pos L)]
  have h := bf_sq_PB (d := d) hL
  unfold PB at h ⊢
  calc 128 * (d : ℝ) * (d + 1) * bf d L ^ 2 ≤ 128 * d * (d + 1) * (cbf d ^ 2 * L ^ 4) :=
        mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by ring

end CriticalCounting.Walks.Prop31.Final
