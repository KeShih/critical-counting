import CriticalCounting.HardCore.Params
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Root-mean-square contraction of the critical angular update

Paper, §2 ("Contraction"): "The update `F` has Lipschitz constant one for root-mean-square
distance. Indeed with `p_i = tanh² y_i` and `D = ∏ (1 − p_i)⁻¹` one has
`1 − d‖∇F‖² = [D + λ(1 − d Σ p_i)]/(D + λ)`. The numerator is convex in `p` since `D` is
log-convex, and vanishes with its gradient at `p_i = 1/d`."

We prove the statement as

* `gap_ineq`: for `p ∈ [0,1]^d`, `λ_c ∏ (1 − p_i) (d Σ p_i − 1) ≤ 1`; multiplying by `D` this is
  exactly the nonnegativity of the numerator `D + λ(1 − d Σ p_i)`.  Our proof replaces the
  convexity argument by two elementary steps: AM–GM (`∏ (1 − p_i) ≤ (1 − s/d)^d`) and the
  one-variable inequality `u^d (d + 1 − d u) ≤ 1` (`pow_mul_tangent_le_one`).
* `angF_sq_sub_le` (main theorem): for **all** real tuples `y, y'`,
  `(F(y') − F(y))² ≤ (1/d) Σ_i (y'_i − y_i)²`, i.e. `F` is `1`-Lipschitz from root-mean-square
  distance to absolute value.  (The paper uses it on `[0, 2]^d`; no restriction is needed.)
-/

noncomputable section

namespace CriticalCounting

open Real Finset

/-- `u^k (k + 1 − k u) ≤ 1` for `u ≥ 0` (tangent-line inequality for `u ↦ u^(k+1)` at `1`). -/
lemma pow_mul_tangent_le_one (k : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    u ^ k * ((k : ℝ) + 1 - k * u) ≤ 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    push_cast
    have h1 : 0 ≤ ((k : ℝ) + 1) * u ^ k * (1 - u) ^ 2 := by positivity
    have e : u ^ (k + 1) * ((k : ℝ) + 1 + 1 - (k + 1) * u)
        = u ^ k * ((k : ℝ) + 1 - k * u) - ((k : ℝ) + 1) * u ^ k * (1 - u) ^ 2 := by ring
    rw [e]; linarith

/-- AM–GM in the form `∏ z_i ≤ ((Σ z_i)/d)^d` for nonnegative `z : Fin d → ℝ`. -/
lemma prod_le_mean_pow {d : ℕ} (hd : 0 < d) (z : Fin d → ℝ) (hz : ∀ i, 0 ≤ z i) :
    ∏ i, z i ≤ ((∑ i, z i) / d) ^ d := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hw := Real.geom_mean_le_arith_mean_weighted (s := Finset.univ) (fun _ => (d : ℝ)⁻¹) z
    (fun _ _ => by positivity)
    (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        exact mul_inv_cancel₀ hdR.ne')
    (fun i _ => hz i)
  have h0 : 0 ≤ ∏ i, z i ^ ((d : ℝ)⁻¹) := prod_nonneg fun i _ => rpow_nonneg (hz i) _
  calc ∏ i, z i = (∏ i, z i ^ ((d : ℝ)⁻¹)) ^ d := by
        rw [← Finset.prod_pow]
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [Real.rpow_inv_natCast_pow (hz i) hd.ne']
    _ ≤ (∑ i, (d : ℝ)⁻¹ * z i) ^ d := pow_le_pow_left₀ h0 hw d
    _ = ((∑ i, z i) / d) ^ d := by rw [← Finset.mul_sum, inv_mul_eq_div]

/-- **Gap inequality.**  For `p ∈ (-∞,1]^d` (in particular `p ∈ [0,1]^d`): `λ_c ∏ (1 − p_i) (d Σ p_i − 1) ≤ 1`.  Equivalently
(divide by `∏ (1 − p_i)` when it is positive) the numerator `D + λ(1 − d Σ p_i)` of the paper
is nonnegative, with equality at `p_i = 1/d`. -/
theorem gap_ineq {d : ℕ} (hd : 2 ≤ d) (p : Fin d → ℝ) (hp1 : ∀ i, p i ≤ 1) :
    lamC d * (∏ i, (1 - p i)) * ((d : ℝ) * ∑ i, p i - 1) ≤ 1 := by
  have h1 : (1 : ℝ) < d := by exact_mod_cast (by omega : 1 < d)
  have hd0 : (0 : ℝ) < d := by linarith
  have hlam := lamC_pos hd
  set s := ∑ i, p i with hs_def
  have hP0 : 0 ≤ ∏ i, (1 - p i) := prod_nonneg fun i _ => by linarith [hp1 i]
  by_cases hneg : (d : ℝ) * s - 1 ≤ 0
  · have : lamC d * (∏ i, (1 - p i)) * ((d : ℝ) * s - 1) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hlam.le hP0) hneg
    linarith
  push Not at hneg
  -- s ≤ d
  have hsd : s ≤ d := by
    calc s = ∑ i, p i := rfl
      _ ≤ ∑ _i : Fin d, (1 : ℝ) := Finset.sum_le_sum fun i _ => hp1 i
      _ = d := by simp
  -- AM–GM
  have hamgm : ∏ i, (1 - p i) ≤ (((d : ℝ) - s) / d) ^ d := by
    have := prod_le_mean_pow (by omega) (fun i => 1 - p i) (fun i => by linarith [hp1 i])
    have hsum : ∑ i, (1 - p i) = (d : ℝ) - s := by
      rw [Finset.sum_sub_distrib]; simp [hs_def]
    rwa [hsum] at this
  -- substitute u = (d - s)/(d - 1)
  set u := ((d : ℝ) - s) / ((d : ℝ) - 1) with hu_def
  have hu0 : 0 ≤ u := div_nonneg (by linarith) (by linarith)
  have hsu : s = d - u * (d - 1) := by
    have hne : (d : ℝ) - 1 ≠ 0 := ne_of_gt (by linarith)
    rw [hu_def, div_mul_cancel₀ _ hne]; ring
  have key : lamC d * (((d : ℝ) - s) / d) ^ d * ((d : ℝ) * s - 1)
      = u ^ d * ((d : ℝ) + 1 - d * u) := by
    rw [hsu, show (d : ℝ) - (d - u * (d - 1)) = u * (d - 1) by ring]
    have hne : (d : ℝ) - 1 ≠ 0 := ne_of_gt (by linarith)
    unfold lamC
    rw [div_pow, mul_pow, pow_succ]
    field_simp
    ring
  calc lamC d * (∏ i, (1 - p i)) * ((d : ℝ) * s - 1)
      ≤ lamC d * (((d : ℝ) - s) / d) ^ d * ((d : ℝ) * s - 1) := by
        apply mul_le_mul_of_nonneg_right _ hneg.le
        exact mul_le_mul_of_nonneg_left hamgm hlam.le
    _ = u ^ d * ((d : ℝ) + 1 - d * u) := key
    _ ≤ 1 := pow_mul_tangent_le_one d hu0

lemma one_sub_tanh_sq (x : ℝ) : 1 - tanh x ^ 2 = ((cosh x)⁻¹) ^ 2 := by
  have hc := (cosh_pos x).ne'
  rw [tanh_eq_sinh_div_cosh, div_pow, inv_pow, sinh_sq]
  field_simp
  ring

lemma tanh_sq_le_one (x : ℝ) : tanh x ^ 2 ≤ 1 := by
  have := one_sub_tanh_sq x
  have : 0 ≤ ((cosh x)⁻¹) ^ 2 := sq_nonneg _
  linarith

/-- The gradient bound `d ‖∇F‖² ≤ 1` written without division:
`d λ S² Σ tanh² y_i ≤ 1 + λ S²` with `S = ∏ sech y_i`. -/
lemma grad_bound {d : ℕ} (hd : 2 ≤ d) (y : Fin d → ℝ) :
    (d : ℝ) * (lamC d * (∏ i, (cosh (y i))⁻¹) ^ 2 * ∑ i, tanh (y i) ^ 2)
      ≤ 1 + lamC d * (∏ i, (cosh (y i))⁻¹) ^ 2 := by
  have h := gap_ineq hd (fun i => tanh (y i) ^ 2) (fun i => tanh_sq_le_one _)
  have hS : (∏ i, (cosh (y i))⁻¹) ^ 2 = ∏ i, (1 - tanh (y i) ^ 2) := by
    rw [← Finset.prod_pow]
    exact Finset.prod_congr rfl fun i _ => (one_sub_tanh_sq _).symm
  rw [hS]
  nlinarith [h]

/-- `∏ sech = exp(−Σ log cosh)`. -/
lemma prod_sech_eq_exp {k : ℕ} (y : Fin k → ℝ) :
    ∏ i, (cosh (y i))⁻¹ = exp (-∑ i, log (cosh (y i))) := by
  rw [exp_neg, exp_sum, ← Finset.prod_inv_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [exp_log (cosh_pos _)]

/-- Derivative of `t ↦ F(a + t b)`. -/
lemma hasDerivAt_angF_line (lam : ℝ) {k : ℕ} (a b : Fin k → ℝ) (t : ℝ) :
    HasDerivAt (fun t => angF lam (fun i => a i + t * b i))
      ((√(1 + (√lam * ∏ i, (cosh (a i + t * b i))⁻¹) ^ 2))⁻¹ *
        (√lam * ((∏ i, (cosh (a i + t * b i))⁻¹) *
          -∑ i, tanh (a i + t * b i) * b i))) t := by
  have hlin : ∀ i, HasDerivAt (fun t => a i + t * b i) (b i) t := fun i => by
    simpa using ((hasDerivAt_id t).mul_const (b i)).const_add (a i)
  have hlog : ∀ i ∈ (Finset.univ : Finset (Fin k)),
      HasDerivAt (fun t => log (cosh (a i + t * b i)))
        (sinh (a i + t * b i) * b i / cosh (a i + t * b i)) t := fun i _ =>
    ((hlin i).cosh).log (cosh_pos _).ne'
  have hsum := HasDerivAt.fun_sum hlog
  have hneg : HasDerivAt (fun t => -∑ i, log (cosh (a i + t * b i)))
      (-∑ i, sinh (a i + t * b i) * b i / cosh (a i + t * b i)) t := hsum.neg
  have hexp := hneg.exp
  have hS : HasDerivAt (fun t => ∏ i, (cosh (a i + t * b i))⁻¹)
      ((∏ i, (cosh (a i + t * b i))⁻¹) * -∑ i, tanh (a i + t * b i) * b i) t := by
    have e1 : (fun t => ∏ i, (cosh (a i + t * b i))⁻¹)
        = fun t => exp (-∑ i, log (cosh (a i + t * b i))) := by
      funext t; exact prod_sech_eq_exp (fun i => a i + t * b i)
    rw [e1]
    convert hexp using 1
    rw [prod_sech_eq_exp (fun i => a i + t * b i)]
    congr 2
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [tanh_eq_sinh_div_cosh]; ring
  have := (hS.const_mul (√lam)).arsinh
  simpa [angF, mul_comm, mul_left_comm, mul_assoc] using this

/-- **RMS contraction of the critical update** (paper §2, "Contraction"):
for all real tuples `y y' : Fin d → ℝ`,
`(F(y') − F(y))² ≤ (1/d) Σ_i (y'_i − y_i)²` at `λ = λ_c(d)`, `d ≥ 2`. -/
theorem angF_sq_sub_le {d : ℕ} (hd : 2 ≤ d) (y y' : Fin d → ℝ) :
    (angF (lamC d) y' - angF (lamC d) y) ^ 2 ≤ (∑ i, (y' i - y i) ^ 2) / d := by
  have h1 : (1 : ℝ) < d := by exact_mod_cast (by omega : 1 < d)
  have hd0 : (0 : ℝ) < d := by linarith
  have hlam := lamC_pos hd
  set b : Fin d → ℝ := fun i => y' i - y i with hb
  set g : ℝ → ℝ := fun t => angF (lamC d) (fun i => y i + t * b i) with hg
  -- derivative of g
  set g' : ℝ → ℝ := fun t =>
    (√(1 + (√(lamC d) * ∏ i, (cosh (y i + t * b i))⁻¹) ^ 2))⁻¹ *
        (√(lamC d) * ((∏ i, (cosh (y i + t * b i))⁻¹) *
          -∑ i, tanh (y i + t * b i) * b i)) with hg'
  have hder : ∀ t, HasDerivAt g (g' t) t := fun t =>
    hasDerivAt_angF_line (lamC d) y b t
  have hcont : ContinuousOn g (Set.Icc 0 1) := fun t _ =>
    (hder t).continuousAt.continuousWithinAt
  obtain ⟨c, -, hc⟩ := exists_hasDerivAt_eq_slope g g' (by norm_num : (0 : ℝ) < 1) hcont
    (fun t _ => hder t)
  have hg1 : g 1 = angF (lamC d) y' := by
    simp only [hg, hb, one_mul]; congr 1; funext i; ring
  have hg0 : g 0 = angF (lamC d) y := by
    simp only [hg, zero_mul, add_zero]
  rw [sub_zero, div_one, hg1, hg0] at hc
  rw [← hc]
  -- bound g'(c)^2
  set S := ∏ i, (cosh (y i + c * b i))⁻¹ with hS
  set T := ∑ i, tanh (y i + c * b i) ^ 2 with hT
  set B := ∑ i, b i ^ 2 with hB
  set X := ∑ i, tanh (y i + c * b i) * b i with hX
  have hCS : X ^ 2 ≤ T * B := Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  have hgrad := grad_bound hd (fun i => y i + c * b i)
  rw [← hS, ← hT] at hgrad
  have hpos : 0 < 1 + lamC d * S ^ 2 := by positivity
  have hsq : (√(1 + (√(lamC d) * S) ^ 2)) ^ 2 = 1 + lamC d * S ^ 2 := by
    rw [sq_sqrt (by positivity), mul_pow, sq_sqrt hlam.le]
  have hval : g' c ^ 2 = lamC d * S ^ 2 * X ^ 2 / (1 + lamC d * S ^ 2) := by
    simp only [hg']
    rw [← hS, ← hX, mul_pow, inv_pow, hsq, mul_pow, mul_pow, sq_sqrt hlam.le, neg_sq]
    field_simp
  rw [hval, div_le_div_iff₀ hpos hd0]
  have hTB : 0 ≤ T * B := mul_nonneg (Finset.sum_nonneg fun i _ => sq_nonneg _)
    (Finset.sum_nonneg fun i _ => sq_nonneg _)
  have hLS : 0 ≤ lamC d * S ^ 2 := by positivity
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun i _ => sq_nonneg _
  calc lamC d * S ^ 2 * X ^ 2 * d ≤ lamC d * S ^ 2 * (T * B) * d := by
        apply mul_le_mul_of_nonneg_right _ hd0.le
        exact mul_le_mul_of_nonneg_left hCS hLS
    _ = (d * (lamC d * S ^ 2 * T)) * B := by ring
    _ ≤ (1 + lamC d * S ^ 2) * B := mul_le_mul_of_nonneg_right hgrad hB0
    _ = B * (1 + lamC d * S ^ 2) := by ring

end CriticalCounting
