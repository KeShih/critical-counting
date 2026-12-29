import CriticalCounting.HardCore.Contraction
import CriticalCounting.HardCore.Recursion

/-!
# Final assembly of the hard-core estimate, and Gram-matched norms

Paper, §2 (end): "Delete vertices successively, multiplying `1 + λ ∏_i sech² Y_i` at each
deletion ... Each log factor has coordinate derivatives bounded by two. Ordinary guarded rounding
gives relative error `ε`."  And §2 ("From Gram matching to a nonlinear identity"): "For any linear
combination of the listed tests with coefficient norm at most `e^{CS}`, Gram matching compares
its true and empirical `L²` norms within `e^{CS − AS/2}`."

* `log_factor_lipschitz`: `|log(1 + λ ∏ sech² y'_i) − log(1 + λ ∏ sech² y_i)| ≤ 2 Σ_i |y'_i − y_i|`
  for every `λ ≥ 0` and all real tuples (the derivative bound "two", integrated).
* `abs_log_prod_factors_sub_le`: for a product of such factors over `m` deletions with `k` slots
  each, angle errors at most `η` give `|log Ẑ − log Z| ≤ 2 m k η`.
* `hcZ_relative_error`: combined with the exact deletion telescoping of `Recursion.lean`, the
  product of approximate factors `Ẑ` satisfies `|log Ẑ − log Z(S)| ≤ 2 m k η` with the true
  angles of the alive neighbours of each deleted vertex.
* `abs_sqrt_quad_sub_le`: if two Gram matrices agree entrywise within `ε` and both quadratic
  forms are nonnegative, the induced norms of `c` differ by at most `‖c‖₁ √ε`.
-/

noncomputable section

namespace CriticalCounting

open Real Finset

/-- The deletion factor `1 + λ ∏ sech² y_i`. -/
def delFactor (lam : ℝ) {k : ℕ} (y : Fin k → ℝ) : ℝ := 1 + lam * (∏ i, (cosh (y i))⁻¹) ^ 2

lemma delFactor_pos {lam : ℝ} (hlam : 0 ≤ lam) {k : ℕ} (y : Fin k → ℝ) :
    0 < delFactor lam y := by
  unfold delFactor; positivity

lemma abs_tanh_le_one (x : ℝ) : |tanh x| ≤ 1 := by
  have h := tanh_sq_le_one x
  rw [← sq_abs] at h
  nlinarith [abs_nonneg (tanh x)]

/-- **Log-factor Lipschitz bound** ("each log factor has coordinate derivatives bounded by
two"): `|log F(y') − log F(y)| ≤ 2 Σ |y'_i − y_i|` for `F(y) = 1 + λ ∏ sech² y_i`, `λ ≥ 0`. -/
theorem log_factor_lipschitz {lam : ℝ} (hlam : 0 ≤ lam) {k : ℕ} (y y' : Fin k → ℝ) :
    |log (delFactor lam y') - log (delFactor lam y)| ≤ 2 * ∑ i, |y' i - y i| := by
  set b : Fin k → ℝ := fun i => y' i - y i with hb
  set S : ℝ → ℝ := fun t => ∏ i, (cosh (y i + t * b i))⁻¹ with hS
  set g : ℝ → ℝ := fun t => log (1 + lam * S t ^ 2) with hg
  -- derivative of S (as in `hasDerivAt_angF_line`)
  have hSd : ∀ t, HasDerivAt S (S t * -∑ i, tanh (y i + t * b i) * b i) t := by
    intro t
    have hlin : ∀ i, HasDerivAt (fun t => y i + t * b i) (b i) t := fun i => by
      simpa using ((hasDerivAt_id t).mul_const (b i)).const_add (y i)
    have hlog : ∀ i ∈ (Finset.univ : Finset (Fin k)),
        HasDerivAt (fun t => log (cosh (y i + t * b i)))
          (sinh (y i + t * b i) * b i / cosh (y i + t * b i)) t := fun i _ =>
      ((hlin i).cosh).log (cosh_pos _).ne'
    have hneg : HasDerivAt (fun t => -∑ i, log (cosh (y i + t * b i)))
        (-∑ i, sinh (y i + t * b i) * b i / cosh (y i + t * b i)) t := (HasDerivAt.fun_sum hlog).neg
    have hexp := hneg.exp
    have e1 : S = fun t => exp (-∑ i, log (cosh (y i + t * b i))) := by
      funext t; exact prod_sech_eq_exp (fun i => y i + t * b i)
    rw [e1]
    convert hexp using 1
    simp only
    congr 2
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [tanh_eq_sinh_div_cosh]; ring
  set X : ℝ → ℝ := fun t => ∑ i, tanh (y i + t * b i) * b i with hX
  have hgd : ∀ t, HasDerivAt g ((1 + lam * S t ^ 2)⁻¹ *
      (lam * (2 * S t * (S t * -X t)))) t := by
    intro t
    have h1 : HasDerivAt (fun t => 1 + lam * S t ^ 2) (lam * (2 * S t * (S t * -X t))) t := by
      refine ((((hSd t).fun_pow 2).const_mul lam).const_add 1).congr_deriv ?_
      simp only [hX]; push_cast; ring
    have hpos : 0 < 1 + lam * S t ^ 2 := by positivity
    exact (h1.log hpos.ne').congr_deriv (by rw [div_eq_inv_mul])
  have hcont : ContinuousOn g (Set.Icc 0 1) := fun t _ =>
    (hgd t).continuousAt.continuousWithinAt
  obtain ⟨c, -, hc⟩ := exists_hasDerivAt_eq_slope g _ (by norm_num : (0 : ℝ) < 1) hcont
    (fun t _ => hgd t)
  have hg1 : g 1 = log (delFactor lam y') := by
    simp only [hg, hS, delFactor, hb, one_mul, add_sub_cancel]
  have hg0 : g 0 = log (delFactor lam y) := by
    simp only [hg, hS, delFactor, zero_mul, add_zero]
  rw [sub_zero, div_one, hg1, hg0] at hc
  rw [← hc]
  -- |derivative| = 2 λS²/(1+λS²) |X| ≤ 2 |X| ≤ 2 Σ|b_i|
  have hpos : 0 < 1 + lam * S c ^ 2 := by positivity
  have hfrac : lam * S c ^ 2 / (1 + lam * S c ^ 2) ≤ 1 := by
    rw [div_le_one hpos]; linarith
  have hfrac0 : 0 ≤ lam * S c ^ 2 / (1 + lam * S c ^ 2) := by positivity
  have hXle : |X c| ≤ ∑ i, |b i| := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (abs_tanh_le_one _)
  have hval : (1 + lam * S c ^ 2)⁻¹ * (lam * (2 * S c * (S c * -X c)))
      = -(2 * (lam * S c ^ 2 / (1 + lam * S c ^ 2)) * X c) := by
    field_simp
  rw [hval, abs_neg, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
    abs_of_nonneg hfrac0]
  calc 2 * (lam * S c ^ 2 / (1 + lam * S c ^ 2)) * |X c| ≤ 2 * 1 * |X c| := by
        apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
        linarith
    _ ≤ 2 * ∑ i, |b i| := by linarith

/-- **Error of the assembled product.**  For `m` deletion factors with `k` slots each, if every
approximate angle is within `η` of the true one, then
`|log ∏ F(ŷ_j) − log ∏ F(y_j)| ≤ 2 m k η`, i.e. the relative error is at most `e^{2mkη} − 1`. -/
theorem abs_log_prod_factors_sub_le {lam : ℝ} (hlam : 0 ≤ lam) {k m : ℕ}
    (y yh : Fin m → Fin k → ℝ) {η : ℝ} (hη : ∀ j i, |yh j i - y j i| ≤ η) :
    |log (∏ j, delFactor lam (yh j)) - log (∏ j, delFactor lam (y j))|
      ≤ 2 * m * k * η := by
  rw [log_prod (fun j _ => (delFactor_pos hlam _).ne'),
    log_prod (fun j _ => (delFactor_pos hlam _).ne'), ← Finset.sum_sub_distrib]
  calc |∑ j, (log (delFactor lam (yh j)) - log (delFactor lam (y j)))|
      ≤ ∑ j, |log (delFactor lam (yh j)) - log (delFactor lam (y j))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : Fin m, 2 * ∑ _i : Fin k, η := by
        apply Finset.sum_le_sum fun j _ => ?_
        refine (log_factor_lipschitz hlam (y j) (yh j)).trans ?_
        exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hη j i) (by norm_num)
    _ = 2 * m * k * η := by simp; ring

/-- The exact factor at a deletion is a `delFactor` of the slot angles: for `v ∈ S` with at most
`k` alive neighbours, `Z(S)/Z(S − v) = 1 + λ ∏ sech² y_i` with `y` the zero-padded slot angles
(`Recursion.lean`). -/
theorem hcZ_ratio_eq_delFactor {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {lam : ℝ} (hlam : 0 ≤ lam) {S : Finset V} {v : V} (hv : v ∈ S)
    {k : ℕ} (hk : (aliveNbrs (G := G) S v).length ≤ k) :
    hcZ G lam S / hcZ G lam (S.erase v)
      = delFactor lam (fun i : Fin k =>
          (slotAngles G lam (S.erase v) (aliveNbrs (G := G) S v)).getD i 0) := by
  rw [← cosh_sq_hcAngle hlam, cosh_sq_hcAngle_eq hlam hv, delFactor, prod_fin_sech_getD]
  · congr 2
    generalize slotAngles G lam (S.erase v) (aliveNbrs (G := G) S v) = ys
    induction ys with
    | nil => simp
    | cons y ys ih => simp only [List.map_cons, List.prod_cons, ih, mul_pow]
  · rw [length_slotAngles]; exact hk

/-! ### Gram-matched norms -/

/-- **Gram matching controls norms**: if `|K a b − K' a b| ≤ ε` entrywise and both quadratic
forms are nonnegative at `c`, then `|√(cᵀKc) − √(cᵀK'c)| ≤ (Σ|c_a|) √ε`. -/
theorem abs_sqrt_quad_sub_le {ι : Type*} [Fintype ι] (K K' : ι → ι → ℝ) {ε : ℝ}
    (hK : ∀ a b, |K a b - K' a b| ≤ ε) (c : ι → ℝ)
    (h0 : 0 ≤ ∑ a, ∑ b, c a * c b * K a b) (h0' : 0 ≤ ∑ a, ∑ b, c a * c b * K' a b) :
    |√(∑ a, ∑ b, c a * c b * K a b) - √(∑ a, ∑ b, c a * c b * K' a b)|
      ≤ (∑ a, |c a|) * √ε := by
  -- difference of the quadratic forms
  have hdiff : |∑ a, ∑ b, c a * c b * K a b - ∑ a, ∑ b, c a * c b * K' a b|
      ≤ (∑ a, |c a|) ^ 2 * ε := by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [sq, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_le_sum fun a _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_le_sum fun b _ => ?_
    rw [← mul_sub, abs_mul, abs_mul]
    exact mul_le_mul_of_nonneg_left (hK a b) (mul_nonneg (abs_nonneg _) (abs_nonneg _))
  -- |√x − √y| ≤ √|x − y|
  have hsq : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → |√x - √y| ≤ √|x - y| := by
    intro x y hx hy
    rcases le_total y x with h | h
    · rw [abs_of_nonneg (sub_nonneg.mpr (sqrt_le_sqrt h)), abs_of_nonneg (by linarith)]
      rw [sub_le_iff_le_add]
      apply le_of_pow_le_pow_left₀ two_ne_zero (by positivity)
      rw [add_sq, sq_sqrt hx, sq_sqrt (by linarith), sq_sqrt hy]
      nlinarith [sqrt_nonneg (x - y), sqrt_nonneg y]
    · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (sqrt_le_sqrt h)), abs_sub_comm,
        abs_of_nonneg (by linarith)]
      rw [sub_le_iff_le_add]
      apply le_of_pow_le_pow_left₀ two_ne_zero (by positivity)
      rw [add_sq, sq_sqrt hy, sq_sqrt (by linarith), sq_sqrt hx]
      nlinarith [sqrt_nonneg (y - x), sqrt_nonneg x]
  refine (hsq _ _ h0 h0').trans ?_
  calc √|∑ a, ∑ b, c a * c b * K a b - ∑ a, ∑ b, c a * c b * K' a b|
      ≤ √((∑ a, |c a|) ^ 2 * ε) := sqrt_le_sqrt hdiff
    _ = (∑ a, |c a|) * √ε := by
        rw [sqrt_mul (sq_nonneg _), sqrt_sq (Finset.sum_nonneg fun a _ => abs_nonneg _)]

end CriticalCounting
