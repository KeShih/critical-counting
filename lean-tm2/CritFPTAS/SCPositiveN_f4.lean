import CritFPTAS.SCPositiveStmts
import CritFPTAS.snangFinal

/-!
# SC-POSITIVE node `[F4]` (sorry-free)

Design report: `formalization/reports/SCPOSITIVE-design.md` §5 / §14 (handoff "F4"). Proves
`f4_proof : PosF4Stmt d` (frozen statement `SCPositiveStmts.lean:346`).

Source (positive.md (F4); CORRECTIONS R-G16): "Indeed keep the old parent activity first. By (C5)
and its squared deficit, interpolating the row norm to a power `p'` strictly between `2` and `p_*`
gives a deficit at least a constant times squared distance to the neutral angles. … The integrated
squared distance is at least `Σ_i z_i²/12`. Hölder with `q=p'/(p'−1)` gives (F4) without the source
in this first step. Changing the parent activity costs at most `b(v)/2`, and the cubic map is
Lipschitz on this compact interval."

## Proof

Write `y_i = angY p_i = artanh √p_i`, `Y = angY (parentOcc λ p) = angF λ y` (`angY_parentOcc`, from
`SCAng.angF_ang`). Take `ρ > 2`, `c₀ > 0` from `SCAng.c5t_raised_full` (at `t = 0`) and the exponent
`p' = ρ` itself (so `q = ρ/(ρ−1) → 2` exactly as the row exponent allows; never a fixed number).

1. **Activity change** (`angF_exp_sub_le`): `|angF (λe^h) y − angF λ y| ≤ |h|/2`
   (`∂_θ arsinh(e^{θ/2}a) ≤ 1/2`, by `CritFPTAS.cs_compare`).
2. **Segment** (`seg_contract`): along `u(t) = y + t(y'−y)` the derivative of `angF λ u(t)` is
   `−√P Σ tanh(u_i) δ_i` with `√(P p_i) = w_i/d`, `w = infW d λ 0 p(t)`, `p_i(t) = 1 − sech² u_i(t)`
   (`deriv_le_infW`); Hölder (`holder_avg`) and the raised row inequality give
   `|φ'(t)| ≤ (rowMean ρ w)^{1/ρ} N ≤ (1 − (c₀/ρ) angDef p(t)) N` (Bernoulli, `rpow_inv_le_of_le`),
   `N = (d⁻¹Σ|δ_i|^q)^{1/q}`; integrating (`cs_compare` against an explicit cubic) and
   `a² + aδ + δ²/3 ≥ δ²/12` give `|angF λ y' − angF λ y| ≤ N(1 − c₀/(12ρ) · d⁻¹Σδ²)`, and the power
   mean (`pmean_sq_le`, `N² ≤ d⁻¹Σδ²` since `q ≤ 2`) gives `≤ N − cN³`, `c = c₀/(12ρ)`.
3. **Cubic** (`f4_proof`): `z ≤ z_s + b/2`, `z_s + c z_s³ ≤ N`, `z_s ≤ A₀ = am_A0 d`, so
   `z + cz³ ≤ N + C₄ b` with `C₄ = (1 + c(3A₀² + 3A₀ + 1))/2`.

Reused (exact names): `SCAng.c5t_raised_full` (snangFinal), `SCAng.infW`, `SCAng.angW`,
`SCAng.rowMean`, `SCAng.angDef`, `SCAng.angF_ang`, `CritFPTAS.cs_compare`, `CritFPTAS.am_ang`,
`am_cosh_ang_sq`, `am_ang_nonneg`, `am_A0`, `cs_tanh_nonneg`, `parentOcc`;
`CriticalCounting.angF`, `hasDerivAt_angF_line`, `angF_nonneg`, `angF_le`, `one_sub_tanh_sq`;
Mathlib `Real.inner_le_Lp_mul_Lq_of_nonneg`, `Real.rpow_arith_mean_le_arith_mean_rpow`,
`one_add_mul_self_le_rpow_one_add`, `Real.holderConjugate_iff_eq_conjExponent`,
`Real.exp_half`, `Real.arsinh_sinh`, `Real.cosh_sq`, `Real.cosh_le_cosh`, `HasDerivAt.arsinh`.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.SCPositive

open Finset

namespace F4

/-! ### Angles of occupancies -/

/-- `am_ang (sech² y) = y` for `y ≥ 0`. -/
lemma am_ang_sech_sq {y : ℝ} (hy : 0 ≤ y) : am_ang ((Real.cosh y ^ 2)⁻¹) = y := by
  unfold am_ang
  rw [one_div, inv_inv, Real.cosh_sq, add_sub_cancel_right,
    Real.sqrt_sq (Real.sinh_nonneg_iff.2 hy), Real.arsinh_sinh]

lemma angY_nonneg (p : ℝ) : 0 ≤ angY p := am_ang_nonneg _

lemma angY_le {p pbar : ℝ} (hp : p ≤ pbar) (hpb : pbar < 1) : angY p ≤ angY pbar := by
  unfold angY am_ang
  rw [Real.arsinh_le_arsinh]
  apply Real.sqrt_le_sqrt
  have h1p : 0 < 1 - pbar := by linarith
  have : 1 / (1 - p) ≤ 1 / (1 - pbar) := one_div_le_one_div_of_le h1p (by linarith)
  linarith

/-- The parent angle is the angular recursion of the child angles:
`angY (parentOcc λ p) = angF λ (angY ∘ p)` (`SCAng.angF_ang` in occupancy form). -/
lemma angY_parentOcc {d : ℕ} {lam : ℝ} (hl : 0 ≤ lam) {p : Fin d → ℝ} (h0 : ∀ i, 0 ≤ p i)
    (h1 : ∀ i, p i < 1) :
    angY (parentOcc lam p) = CriticalCounting.angF lam (fun i => angY (p i)) := by
  have hW : 0 < ∏ i, (1 - p i) := prod_pos fun i _ => by linarith [h1 i]
  have hrec : 1 / (1 - parentOcc lam p) = 1 + lam * ∏ i, (1 - p i) := by
    unfold parentOcc
    rw [prod_inv_distrib]
    set W := ∏ i, (1 - p i)
    have hWi : 0 < W⁻¹ := inv_pos.2 hW
    have hden : W⁻¹ + lam ≠ 0 := by positivity
    rw [show 1 - lam / (W⁻¹ + lam) = W⁻¹ / (W⁻¹ + lam) by field_simp; ring]
    field_simp
  exact (SCAng.angF_ang hl (fun i => 1 - p i) (fun i => by linarith [h1 i])
    (fun i => by linarith [h0 i]) hrec).symm

/-! ### Step 1: the parent activity change -/

/-- **Changing the parent activity costs at most half the log change**:
`|angF (λ e^h) y − angF λ y| ≤ |h|/2` (`∂_θ arsinh(e^{θ/2}a) ≤ 1/2`). -/
lemma angF_exp_sub_le {k : ℕ} {lam : ℝ} (hl : 0 ≤ lam) (h : ℝ) (y : Fin k → ℝ) :
    |CriticalCounting.angF (lam * Real.exp h) y - CriticalCounting.angF lam y| ≤ |h| / 2 := by
  set a := Real.sqrt lam * ∏ i, (Real.cosh (y i))⁻¹ with ha
  have ha0 : 0 ≤ a := mul_nonneg (Real.sqrt_nonneg _)
    (prod_nonneg fun i _ => (inv_pos.2 (Real.cosh_pos _)).le)
  have e1 : CriticalCounting.angF (lam * Real.exp h) y = Real.arsinh (Real.exp (1 * (h / 2)) * a) := by
    unfold CriticalCounting.angF
    rw [Real.sqrt_mul hl, ← Real.exp_half, one_mul, ha]
    congr 1; ring
  have e0 : CriticalCounting.angF lam y = Real.arsinh (Real.exp (0 * (h / 2)) * a) := by
    unfold CriticalCounting.angF
    rw [zero_mul, Real.exp_zero, one_mul]
  have hφ : ∀ r : ℝ, HasDerivAt (fun r => Real.arsinh (Real.exp (r * (h / 2)) * a))
      ((Real.sqrt (1 + (Real.exp (r * (h / 2)) * a) ^ 2))⁻¹ •
        (Real.exp (r * (h / 2)) * (h / 2) * a)) r := by
    intro r
    have h1 : HasDerivAt (fun r => r * (h / 2)) (h / 2) r := by
      simpa using (hasDerivAt_id r).mul_const (h / 2)
    exact ((h1.exp).mul_const a).arsinh
  have hG : ∀ r : ℝ, HasDerivAt (fun r => r * (|h| / 2)) (|h| / 2) r := fun r => by
    simpa using (hasDerivAt_id r).mul_const (|h| / 2)
  have hcmp := cs_compare hφ hG (fun r _ _ => by
    set x := Real.exp (r * (h / 2)) * a with hx
    have hx0 : 0 ≤ x := mul_nonneg (Real.exp_pos _).le ha0
    have hS : 0 < Real.sqrt (1 + x ^ 2) := Real.sqrt_pos.2 (by positivity)
    have hle : x ≤ Real.sqrt (1 + x ^ 2) :=
      calc x = Real.sqrt (x ^ 2) := (Real.sqrt_sq hx0).symm
        _ ≤ Real.sqrt (1 + x ^ 2) := Real.sqrt_le_sqrt (by linarith)
    have e : Real.exp (r * (h / 2)) * (h / 2) * a = x * (h / 2) := by rw [hx]; ring
    rw [e, smul_eq_mul, abs_mul, abs_mul, abs_of_pos (inv_pos.2 hS), abs_of_nonneg hx0,
      abs_div, abs_two]
    calc (Real.sqrt (1 + x ^ 2))⁻¹ * (x * (|h| / 2)) = ((Real.sqrt (1 + x ^ 2))⁻¹ * x) * (|h| / 2) := by
          ring
      _ ≤ 1 * (|h| / 2) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          rw [inv_mul_le_iff₀ hS, mul_one]; exact hle
      _ = |h| / 2 := one_mul _)
  rw [e1, e0]
  simpa using hcmp

/-! ### Step 2: the segment -/

/-- **The derivative along a segment is bounded by the angular weights.** At angles `u ≥ 0` the
derivative of `angF λ` in the direction `δ` (the formula of `hasDerivAt_angF_line`) is at most
`d⁻¹ Σ_i w_i |δ_i|`, `w = infW d λ 0 p`, `p_i = 1 − sech² u_i` (so `w_i/d = √(P p_i)`,
`P = parentOcc λ p`). -/
lemma deriv_le_infW {d : ℕ} (hd : 0 < d) {lam : ℝ} (hl : 0 ≤ lam) (u δ : Fin d → ℝ)
    (hu : ∀ i, 0 ≤ u i) :
    |(Real.sqrt (1 + (Real.sqrt lam * ∏ i, (Real.cosh (u i))⁻¹) ^ 2))⁻¹ *
        (Real.sqrt lam * ((∏ i, (Real.cosh (u i))⁻¹) * -∑ i, Real.tanh (u i) * δ i))| ≤
      (d : ℝ)⁻¹ * ∑ i, SCAng.infW d lam 0 (fun i => 1 - (Real.cosh (u i) ^ 2)⁻¹) i * |δ i| := by
  set S := ∏ i, (Real.cosh (u i))⁻¹ with hS
  set pt : Fin d → ℝ := fun i => 1 - (Real.cosh (u i) ^ 2)⁻¹ with hpt
  have hS0 : 0 < S := prod_pos fun i _ => inv_pos.2 (Real.cosh_pos _)
  set g := (Real.sqrt (1 + (Real.sqrt lam * S) ^ 2))⁻¹ * (Real.sqrt lam * S) with hg
  have hg0 : 0 ≤ g := by positivity
  have hpt_eq : ∀ i, pt i = Real.tanh (u i) ^ 2 := fun i => by
    have := CriticalCounting.one_sub_tanh_sq (u i)
    simp only [hpt, inv_pow] at this ⊢
    linarith
  have hK : (∏ i, (1 - pt i)⁻¹) * S ^ 2 = 1 := by
    rw [hS, ← prod_pow, ← prod_mul_distrib]
    refine prod_eq_one fun i _ => ?_
    simp only [hpt, sub_sub_cancel, inv_inv]
    have := (Real.cosh_pos (u i)).ne'
    field_simp
  have hP : parentOcc lam pt = g ^ 2 := by
    have hg2 : g ^ 2 = lam * S ^ 2 / (1 + lam * S ^ 2) := by
      rw [hg, mul_pow, inv_pow, Real.sq_sqrt (by positivity), mul_pow, Real.sq_sqrt hl]
      field_simp
    rw [hg2]
    unfold parentOcc
    set U := ∏ i, (1 - pt i)⁻¹ with hU
    have hU' : U = (S ^ 2)⁻¹ := eq_inv_of_mul_eq_one_left hK
    rw [hU']
    have : (S ^ 2) ≠ 0 := by positivity
    field_simp
  have hw : ∀ i, SCAng.infW d lam 0 pt i = d * (g * Real.tanh (u i)) := fun i => by
    simp only [SCAng.infW, SCAng.angW, mul_zero, Real.exp_zero, neg_zero, mul_one, one_mul]
    rw [hP, hpt_eq, ← mul_pow, Real.sqrt_sq (mul_nonneg hg0 (cs_tanh_nonneg (hu i)))]
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hR : (d : ℝ)⁻¹ * ∑ i, SCAng.infW d lam 0 pt i * |δ i| =
      g * ∑ i, Real.tanh (u i) * |δ i| := by
    simp only [hw]
    rw [mul_sum, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    field_simp
  rw [hR]
  rw [show (Real.sqrt (1 + (Real.sqrt lam * S) ^ 2))⁻¹ *
      (Real.sqrt lam * (S * -∑ i, Real.tanh (u i) * δ i)) =
      -(g * ∑ i, Real.tanh (u i) * δ i) by rw [hg]; ring]
  rw [abs_neg, abs_mul, abs_of_nonneg hg0]
  refine mul_le_mul_of_nonneg_left ?_ hg0
  refine le_trans (abs_sum_le_sum_abs _ _) (sum_le_sum fun i _ => ?_)
  rw [abs_mul, abs_of_nonneg (cs_tanh_nonneg (hu i))]

/-- **Hölder with the uniform average**: `d⁻¹Σ w_i z_i ≤ (d⁻¹Σw_i^ρ)^{1/ρ} (d⁻¹Σz_i^q)^{1/q}`. -/
lemma holder_avg {d : ℕ} (hd : 0 < d) {ρ q : ℝ} (hpq : ρ.HolderConjugate q) (w z : Fin d → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hz : ∀ i, 0 ≤ z i) :
    (d : ℝ)⁻¹ * ∑ i, w i * z i ≤
      SCAng.rowMean ρ w ^ (1 / ρ) * ((d : ℝ)⁻¹ * ∑ i, z i ^ q) ^ (1 / q) := by
  have hH := Real.inner_le_Lp_mul_Lq_of_nonneg (s := univ) hpq (fun i _ => hw i)
    (fun i _ => hz i)
  unfold SCAng.rowMean
  have hd0 : (0 : ℝ) < (d : ℝ)⁻¹ := by positivity
  rw [Real.mul_rpow hd0.le (sum_nonneg fun i _ => Real.rpow_nonneg (hw i) _),
    Real.mul_rpow hd0.le (sum_nonneg fun i _ => Real.rpow_nonneg (hz i) _)]
  have e : (d : ℝ)⁻¹ ^ (1 / ρ) * (d : ℝ)⁻¹ ^ (1 / q) = (d : ℝ)⁻¹ := by
    rw [← Real.rpow_add hd0, hpq.one_div_add_one_div, div_one, Real.rpow_one]
  calc (d : ℝ)⁻¹ * ∑ i, w i * z i
      ≤ (d : ℝ)⁻¹ * ((∑ i, w i ^ ρ) ^ (1 / ρ) * (∑ i, z i ^ q) ^ (1 / q)) :=
        mul_le_mul_of_nonneg_left hH hd0.le
    _ = ((d : ℝ)⁻¹ ^ (1 / ρ) * (d : ℝ)⁻¹ ^ (1 / q)) *
          ((∑ i, w i ^ ρ) ^ (1 / ρ) * (∑ i, z i ^ q) ^ (1 / q)) := by rw [e]
    _ = _ := by ring

/-- **Bernoulli**: `A ≤ 1 − D`, `A ≥ 0`, `ρ ≥ 1` give `A^{1/ρ} ≤ 1 − D/ρ`. -/
lemma rpow_inv_le_of_le {A D ρ : ℝ} (hA : 0 ≤ A) (hρ : 1 ≤ ρ) (h : A ≤ 1 - D) :
    A ^ (1 / ρ) ≤ 1 - D / ρ := by
  have hρ0 : 0 < ρ := by linarith
  set x := A ^ (1 / ρ) with hx
  have hx0 : 0 ≤ x := Real.rpow_nonneg hA _
  have hxρ : x ^ ρ = A := by rw [hx, one_div, Real.rpow_inv_rpow hA hρ0.ne']
  have hB := one_add_mul_self_le_rpow_one_add (s := x - 1) (by linarith) hρ
  rw [add_sub_cancel, hxρ] at hB
  have h1 : ρ * (x - 1) ≤ -D := by linarith
  have h2 : x - 1 ≤ -D / ρ := by rw [le_div_iff₀ hρ0]; linarith
  rw [neg_div] at h2
  linarith

/-- **Power mean**: `((d⁻¹Σ|z_i|^q)^{1/q})² ≤ d⁻¹Σz_i²` for `0 < q ≤ 2`. -/
lemma pmean_sq_le {d : ℕ} (hd : 0 < d) {q : ℝ} (hq1 : 0 < q) (hq2 : q ≤ 2) (z : Fin d → ℝ) :
    (((d : ℝ)⁻¹ * ∑ i, |z i| ^ q) ^ (1 / q)) ^ 2 ≤ (d : ℝ)⁻¹ * ∑ i, z i ^ 2 := by
  have hd0 : (0 : ℝ) < (d : ℝ)⁻¹ := by positivity
  have hdne : (d : ℝ) ≠ 0 := by positivity
  have hsum : ∑ _i : Fin d, (d : ℝ)⁻¹ = 1 := by
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_inv_cancel₀ hdne]
  have hM := Real.rpow_arith_mean_le_arith_mean_rpow (s := univ) (fun _ => (d : ℝ)⁻¹)
    (fun i => |z i| ^ q) (fun _ _ => hd0.le) hsum
    (fun i _ => Real.rpow_nonneg (abs_nonneg _) _) (p := 2 / q)
    (by rw [le_div_iff₀ hq1]; linarith)
  rw [← mul_sum, ← mul_sum] at hM
  have hS0 : 0 ≤ (d : ℝ)⁻¹ * ∑ i, |z i| ^ q :=
    mul_nonneg hd0.le (sum_nonneg fun i _ => Real.rpow_nonneg (abs_nonneg _) _)
  have h1 : (((d : ℝ)⁻¹ * ∑ i, |z i| ^ q) ^ (1 / q)) ^ 2 =
      ((d : ℝ)⁻¹ * ∑ i, |z i| ^ q) ^ (2 / q) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hS0]
    congr 1; push_cast; ring
  have h2 : ∀ i, (|z i| ^ q) ^ (2 / q) = z i ^ 2 := fun i => by
    rw [← Real.rpow_mul (abs_nonneg _), show q * (2 / q) = ((2 : ℕ) : ℝ) by
      field_simp; norm_num, Real.rpow_natCast, sq_abs]
  rw [h1]
  simpa only [h2] using hM

/-- **The segment form of the raised row inequality** (positive.md (F4), first step: "keep the
old parent activity first … The integrated squared distance is at least `Σ_i z_i²/12`. Hölder with
`q = p'/(p'−1)`"). For child angles `y, y' ∈ [0, angY p̄]^d` and `0 ≤ λ ≤ λ_c`:
`|angF λ y' − angF λ y| ≤ N (1 − c₀/(12ρ) N²)`, `N = (d⁻¹Σ|y'_i − y_i|^q)^{1/q}`. -/
theorem seg_contract {d : ℕ} (hd : 2 ≤ d) {pbar : ℝ} (hp0 : 0 ≤ pbar) (hp1 : pbar < 1)
    {ρ c₀ q : ℝ} (hρ : 2 < ρ) (hc₀ : 0 < c₀) (hq : q = ρ / (ρ - 1))
    (hrow : ∀ lam : ℝ, 0 ≤ lam → lam ≤ lamc d → ∀ p : Fin d → ℝ, (∀ i, 0 ≤ p i) →
      (∀ i, p i ≤ pbar) → SCAng.rowMean ρ (SCAng.infW d lam 0 p) ≤ 1 - c₀ * SCAng.angDef p)
    {lam : ℝ} (hl0 : 0 ≤ lam) (hl : lam ≤ lamc d) (y y' : Fin d → ℝ)
    (hy : ∀ i, 0 ≤ y i ∧ y i ≤ angY pbar) (hy' : ∀ i, 0 ≤ y' i ∧ y' i ≤ angY pbar) :
    |CriticalCounting.angF lam y' - CriticalCounting.angF lam y| ≤
      ((d : ℝ)⁻¹ * ∑ i, |y' i - y i| ^ q) ^ (1 / q) *
        (1 - c₀ / (12 * ρ) * (((d : ℝ)⁻¹ * ∑ i, |y' i - y i| ^ q) ^ (1 / q)) ^ 2) := by
  have hdpos : 0 < d := by omega
  have hd0 : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hdpos
  have hdi : (0 : ℝ) < (d : ℝ)⁻¹ := inv_pos.2 hd0
  have hρ0 : 0 < ρ := by linarith
  have hpq : ρ.HolderConjugate q := by
    rw [hq]; exact (Real.holderConjugate_iff_eq_conjExponent (by linarith)).2 rfl
  have hq0 : 0 < q := hpq.symm.pos
  have hq2 : q ≤ 2 := by
    rw [hq, div_le_iff₀ (by linarith)]; linarith
  set δ : Fin d → ℝ := fun i => y' i - y i with hδ
  set N := ((d : ℝ)⁻¹ * ∑ i, |δ i| ^ q) ^ (1 / q) with hN
  have hN0 : 0 ≤ N := Real.rpow_nonneg
    (mul_nonneg hdi.le (sum_nonneg fun i _ => Real.rpow_nonneg (abs_nonneg _) _)) _
  set κ := c₀ / ρ with hκ
  have hκ0 : 0 ≤ κ := by positivity
  set a : Fin d → ℝ := fun i => y i - am_y0 d with ha
  set A2 := ∑ i, a i ^ 2 with hA2
  set B := ∑ i, a i * δ i with hB
  set C := ∑ i, δ i ^ 2 with hC
  have hexp : ∀ t : ℝ, ∑ i, (a i + t * δ i) ^ 2 = A2 + 2 * t * B + t ^ 2 * C := by
    intro t
    simp only [hA2, hB, hC, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  -- the comparison function
  have hG : ∀ t : ℝ, HasDerivAt
      (fun t => N * (t - κ * (d : ℝ)⁻¹ * (A2 * t + B * t ^ 2 + C * t ^ 3 / 3)))
      (N * (1 - κ * (d : ℝ)⁻¹ * (A2 + 2 * t * B + t ^ 2 * C))) t := by
    intro t
    have h2 : HasDerivAt (fun x : ℝ => x ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
    have h3 : HasDerivAt (fun x : ℝ => x ^ 3) (3 * t ^ 2) t := by simpa using hasDerivAt_pow 3 t
    have h4 : HasDerivAt (fun t => A2 * t + B * t ^ 2 + C * t ^ 3 / 3)
        (A2 * 1 + B * (2 * t) + C * (3 * t ^ 2) / 3) t :=
      (((hasDerivAt_id' t).const_mul A2).add (h2.const_mul B)).add ((h3.const_mul C).div_const 3)
    have h5 := ((hasDerivAt_id' t).sub (h4.const_mul (κ * (d : ℝ)⁻¹))).const_mul N
    refine h5.congr_deriv ?_
    ring
  have hφ := CriticalCounting.hasDerivAt_angF_line lam y δ
  -- the pointwise derivative bound
  have hb : ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      |(Real.sqrt (1 + (Real.sqrt lam * ∏ i, (Real.cosh (y i + t * δ i))⁻¹) ^ 2))⁻¹ *
        (Real.sqrt lam * ((∏ i, (Real.cosh (y i + t * δ i))⁻¹) *
          -∑ i, Real.tanh (y i + t * δ i) * δ i))| ≤
        N * (1 - κ * (d : ℝ)⁻¹ * (A2 + 2 * t * B + t ^ 2 * C)) := by
    intro t ht0 ht1
    have hu : ∀ i, 0 ≤ y i + t * δ i ∧ y i + t * δ i ≤ angY pbar := fun i => by
      have e : y i + t * δ i = (1 - t) * y i + t * y' i := by simp only [hδ]; ring
      rw [e]
      obtain ⟨h1, h2⟩ := hy i
      obtain ⟨h3, h4⟩ := hy' i
      constructor
      · have := mul_nonneg (by linarith : 0 ≤ 1 - t) h1
        have := mul_nonneg ht0 h3
        linarith
      · have := mul_le_mul_of_nonneg_left h2 (by linarith : 0 ≤ 1 - t)
        have := mul_le_mul_of_nonneg_left h4 ht0
        linarith
    set pt : Fin d → ℝ := fun i => 1 - (Real.cosh (y i + t * δ i) ^ 2)⁻¹ with hpt
    have h1p : 0 < 1 - pbar := by linarith
    have hcb : Real.cosh (angY pbar) ^ 2 = (1 - pbar)⁻¹ := by
      rw [← one_div]; exact am_cosh_ang_sq h1p (by linarith)
    have hptr : ∀ i, 0 ≤ pt i ∧ pt i ≤ pbar := fun i => by
      have hc1 : 1 ≤ Real.cosh (y i + t * δ i) ^ 2 := one_le_pow₀ (Real.one_le_cosh _)
      have hc2 : Real.cosh (y i + t * δ i) ≤ Real.cosh (angY pbar) := by
        rw [Real.cosh_le_cosh, abs_of_nonneg (hu i).1, abs_of_nonneg (angY_nonneg _)]
        exact (hu i).2
      have hc3 : Real.cosh (y i + t * δ i) ^ 2 ≤ (1 - pbar)⁻¹ := by
        rw [← hcb]; exact pow_le_pow_left₀ (Real.cosh_pos _).le hc2 2
      constructor
      · simp only [hpt]
        have := inv_le_one_of_one_le₀ hc1
        linarith
      · simp only [hpt]
        have : 1 - pbar ≤ (Real.cosh (y i + t * δ i) ^ 2)⁻¹ := by
          rw [le_inv_comm₀ h1p (by positivity)]; exact hc3
        linarith
    have hA := deriv_le_infW hdpos hl0 (fun i => y i + t * δ i) δ (fun i => (hu i).1)
    have hw : ∀ i, 0 ≤ SCAng.infW d lam 0 pt i := fun i => by
      unfold SCAng.infW SCAng.angW; positivity
    have hH := holder_avg hdpos hpq (SCAng.infW d lam 0 pt) (fun i => |δ i|) hw
      (fun i => abs_nonneg _)
    have hR := hrow lam hl0 hl pt (fun i => (hptr i).1) (fun i => (hptr i).2)
    have hRM0 : 0 ≤ SCAng.rowMean ρ (SCAng.infW d lam 0 pt) :=
      mul_nonneg hdi.le (sum_nonneg fun i _ => Real.rpow_nonneg (hw i) _)
    have hD := rpow_inv_le_of_le (ρ := ρ) hRM0 (by linarith) hR
    have hdef : SCAng.angDef pt = (d : ℝ)⁻¹ * ∑ i, (a i + t * δ i) ^ 2 := by
      unfold SCAng.angDef
      congr 1
      refine sum_congr rfl fun i _ => ?_
      simp only [hpt, sub_sub_cancel, am_ang_sech_sq (hu i).1, ha]
      ring
    calc _ ≤ (d : ℝ)⁻¹ * ∑ i, SCAng.infW d lam 0 pt i * |δ i| := hA
      _ ≤ SCAng.rowMean ρ (SCAng.infW d lam 0 pt) ^ (1 / ρ) * N := hH
      _ ≤ (1 - c₀ * SCAng.angDef pt / ρ) * N := mul_le_mul_of_nonneg_right hD hN0
      _ = N * (1 - κ * (d : ℝ)⁻¹ * (A2 + 2 * t * B + t ^ 2 * C)) := by
          rw [hdef, hexp, hκ]; ring
  have hcmp := cs_compare hφ hG hb
  have e1 : (fun i => y i + 1 * δ i) = y' := by funext i; simp [hδ]
  have e0 : (fun i => y i + 0 * δ i) = y := by funext i; simp
  simp only [e1, e0] at hcmp
  -- `A2 + B + C/3 ≥ C/12` and `N² ≤ d⁻¹ C`
  have hq12 : C / 12 ≤ A2 + B + C / 3 := by
    have : ∑ i, δ i ^ 2 / 12 ≤ ∑ i, (a i ^ 2 + a i * δ i + δ i ^ 2 / 3) :=
      sum_le_sum fun i _ => by nlinarith [sq_nonneg (a i + δ i / 2)]
    rw [sum_add_distrib, sum_add_distrib, ← sum_div, ← sum_div] at this
    simp only [hA2, hB, hC]
    linarith
  have hPM : N ^ 2 ≤ (d : ℝ)⁻¹ * C := pmean_sq_le hdpos hq0 hq2 δ
  have hfin : N * (1 - κ * (d : ℝ)⁻¹ * (A2 + B + C / 3)) ≤ N * (1 - c₀ / (12 * ρ) * N ^ 2) := by
    refine mul_le_mul_of_nonneg_left ?_ hN0
    have h1 : κ * (d : ℝ)⁻¹ * (C / 12) ≤ κ * (d : ℝ)⁻¹ * (A2 + B + C / 3) :=
      mul_le_mul_of_nonneg_left hq12 (by positivity)
    have h2 : c₀ / (12 * ρ) * N ^ 2 ≤ κ * (d : ℝ)⁻¹ * (C / 12) := by
      have : c₀ / (12 * ρ) = κ / 12 := by rw [hκ]; field_simp
      rw [this]
      have := mul_le_mul_of_nonneg_left hPM (by positivity : (0 : ℝ) ≤ κ / 12)
      linarith
    linarith
  calc _ ≤ _ := hcmp
    _ = N * (1 - κ * (d : ℝ)⁻¹ * (A2 + B + C / 3)) := by ring
    _ ≤ _ := hfin

end F4

open F4 in
/-- **[F4]** (positive.md (F4); CORRECTIONS R-G16). On every compact child range `[0, p̄]`,
`p̄ < 1`, there are `1 < q < 2`, `c > 0`, `C₄ ≥ 0` with the update inequality `IsF4 d p̄ q c C₄`:
"Indeed keep the old parent activity first. By (C5) and its squared deficit, interpolating the row
norm to a power `p'` strictly between `2` and `p_*` gives a deficit at least a constant times
squared distance to the neutral angles. … The integrated squared distance is at least `Σ_i z_i²/12`.
Hölder with `q=p'/(p'−1)` gives (F4) without the source in this first step. Changing the parent
activity costs at most `b(v)/2`, and the cubic map is Lipschitz on this compact interval."
Constants: `ρ, c₀` from `SCAng.c5t_raised_full`, `q = ρ/(ρ−1)`, `c = c₀/(12ρ)`,
`C₄ = (1 + c(3A₀² + 3A₀ + 1))/2`, `A₀ = am_A0 d`. -/
theorem f4_proof {d : ℕ} (hd : 2 ≤ d) : PosF4Stmt d := by
  intro pbar hp0 hp1
  obtain ⟨ρ, c₀, hρ, hc₀, hrowF⟩ := SCAng.c5t_raised_full hd hp0 hp1
  have hρ0 : 0 < ρ := by linarith
  have hrow : ∀ lam : ℝ, 0 ≤ lam → lam ≤ lamc d → ∀ p : Fin d → ℝ, (∀ i, 0 ≤ p i) →
      (∀ i, p i ≤ pbar) → SCAng.rowMean ρ (SCAng.infW d lam 0 p) ≤ 1 - c₀ * SCAng.angDef p :=
    fun lam hl0 hl p h0 h1 => hrowF ρ hρ.le le_rfl lam 0 hl0 hl le_rfl p h0 h1
  set q := ρ / (ρ - 1) with hq
  set c := c₀ / (12 * ρ) with hc
  set Z := am_A0 d with hZ
  have hZ0 : 0 ≤ Z := Real.arsinh_nonneg_iff.2 (Real.sqrt_nonneg _)
  have hc0 : 0 < c := by positivity
  refine ⟨q, c, (1 + c * (3 * Z ^ 2 + 3 * Z + 1)) / 2, ?_, ?_, hc0, by positivity, ?_⟩
  · rw [hq, lt_div_iff₀ (by linarith)]; linarith
  · rw [hq, div_lt_iff₀ (by linarith)]; linarith
  intro lam hp b hl0 hl hpb hb1 p p' hpr hpr'
  have hb0 : 0 ≤ b := le_trans (abs_nonneg _) hpb
  have h1 : ∀ i, p i < 1 := fun i => lt_of_le_of_lt (hpr i).2 hp1
  have h1' : ∀ i, p' i < 1 := fun i => lt_of_le_of_lt (hpr' i).2 hp1
  have hle : 0 ≤ lam * Real.exp hp := mul_nonneg hl0 (Real.exp_pos _).le
  rw [angY_parentOcc hle (fun i => (hpr' i).1) h1', angY_parentOcc hl0 (fun i => (hpr i).1) h1]
  set y : Fin d → ℝ := fun i => angY (p i) with hy
  set y' : Fin d → ℝ := fun i => angY (p' i) with hy'
  have hyr : ∀ i, 0 ≤ y i ∧ y i ≤ angY pbar := fun i =>
    ⟨angY_nonneg _, angY_le (hpr i).2 hp1⟩
  have hyr' : ∀ i, 0 ≤ y' i ∧ y' i ≤ angY pbar := fun i =>
    ⟨angY_nonneg _, angY_le (hpr' i).2 hp1⟩
  set N := ((d : ℝ)⁻¹ * ∑ i, |y' i - y i| ^ q) ^ (1 / q) with hN
  have hN0 : 0 ≤ N := Real.rpow_nonneg (mul_nonneg (by positivity)
    (sum_nonneg fun i _ => Real.rpow_nonneg (abs_nonneg _) _)) _
  -- the segment (old parent activity)
  set zs := |CriticalCounting.angF lam y' - CriticalCounting.angF lam y| with hzs
  have hzs0 : 0 ≤ zs := abs_nonneg _
  have hseg : zs ≤ N * (1 - c * N ^ 2) := seg_contract hd hp0 hp1 hρ hc₀ hq hrow hl0 hl y y' hyr hyr'
  have hzsN : zs ≤ N := by nlinarith [pow_nonneg hN0 3]
  have hcub : zs + c * zs ^ 3 ≤ N := by
    have : zs ^ 3 ≤ N ^ 3 := pow_le_pow_left₀ hzs0 hzsN 3
    nlinarith
  have hzsZ : zs ≤ Z := by
    have a1 := CriticalCounting.angF_nonneg lam y
    have a2 := CriticalCounting.angF_nonneg lam y'
    have a3 := CriticalCounting.angF_le lam y
    have a4 := CriticalCounting.angF_le lam y'
    have a5 : Real.arsinh (Real.sqrt lam) ≤ Z := by
      rw [hZ]; unfold am_A0
      exact Real.arsinh_le_arsinh.2 (Real.sqrt_le_sqrt hl)
    rw [hzs, abs_le]; constructor <;> linarith
  -- the parent activity change
  have hact := angF_exp_sub_le hl0 hp y'
  set z := |CriticalCounting.angF (lam * Real.exp hp) y' - CriticalCounting.angF lam y| with hz
  have hz0 : 0 ≤ z := abs_nonneg _
  have hzle : z ≤ zs + b / 2 := by
    have := abs_sub_le (CriticalCounting.angF (lam * Real.exp hp) y')
      (CriticalCounting.angF lam y') (CriticalCounting.angF lam y)
    have : |hp| / 2 ≤ b / 2 := by linarith
    linarith
  -- the cubic map is Lipschitz on the compact interval
  set β := b / 2 with hβ
  have hβ0 : 0 ≤ β := by positivity
  have hβ1 : β ≤ 1 := by linarith
  have hz3 : z ^ 3 ≤ (zs + β) ^ 3 := pow_le_pow_left₀ hz0 hzle 3
  have hk : 3 * zs ^ 2 + 3 * zs * β + β ^ 2 ≤ 3 * Z ^ 2 + 3 * Z + 1 := by
    have k1 : zs ^ 2 ≤ Z ^ 2 := pow_le_pow_left₀ hzs0 hzsZ 2
    have k2 : zs * β ≤ Z * 1 := mul_le_mul hzsZ hβ1 hβ0 hZ0
    have k3 : β ^ 2 ≤ 1 := by nlinarith
    linarith
  have hexp3 : (zs + β) ^ 3 = zs ^ 3 + β * (3 * zs ^ 2 + 3 * zs * β + β ^ 2) := by ring
  have hk' : c * (β * (3 * zs ^ 2 + 3 * zs * β + β ^ 2)) ≤
      c * (β * (3 * Z ^ 2 + 3 * Z + 1)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hk hβ0) hc0.le
  have hcz : c * z ^ 3 ≤ c * (zs + β) ^ 3 := mul_le_mul_of_nonneg_left hz3 hc0.le
  calc z + c * z ^ 3 ≤ (zs + β) + c * (zs ^ 3 + β * (3 * zs ^ 2 + 3 * zs * β + β ^ 2)) := by
        rw [← hexp3]; linarith
    _ ≤ (zs + c * zs ^ 3) + β + c * (β * (3 * Z ^ 2 + 3 * Z + 1)) := by linarith
    _ ≤ N + β + c * (β * (3 * Z ^ 2 + 3 * Z + 1)) := by linarith
    _ = (1 + c * (3 * Z ^ 2 + 3 * Z + 1)) / 2 * b + N := by rw [hβ]; ring

end CritFPTAS.SCPositive
