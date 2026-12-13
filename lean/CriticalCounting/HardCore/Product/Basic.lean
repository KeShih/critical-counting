import CriticalCounting.HardCore.Nonlinear.Identity

/-!
# Complex combinations of real tests, weighted seminorms and Gram transfer

Paper, §2 ("From Gram matching to a nonlinear identity"): "For any linear combination of the
listed tests with coefficient norm at most `e^{CS}`, Gram matching compares its true and empirical
`L²` norms within `e^{CS−AS/2} ≤ δ` by taking `A` large enough. ... Use complex-linear extension
when convenient."  And ("Finite measures"): "On each piece list all current base tests, all next
base tests pulled to live slots, and their formal pair products."

This file provides the finite-dimensional tools for the product estimate (`Estimate.lean`):

* `cfit ψ c = Σ_a c_a ψ_a`: complex combinations of real tests, with `ℓ¹` coefficient norm `cl1`.
* Elementary facts on the weighted seminorms `l1`, `l2` of `Nonlinear/Iteration.lean`: triangle
  inequality (also for finite sums), sup-norm factor (`l2_mul_le`), Cauchy–Schwarz
  (`l1_mul_le`), `‖h‖_{1,ν} ≤ √(ν(Ω)) ‖h‖_{2,ν}` (`l1_le_mass`), dependence on the support only.
* `l2_cfit_le_of_gram` (**complex Gram transfer**): if the Gram matrices of the real tests `ψ`
  under `μ` and `ν` agree entrywise within `εG`, then for complex coefficients `c`,
  `‖Σ c_a ψ_a‖_{2,ν} ≤ ‖Σ c_a ψ_a‖_{2,μ} + ‖c‖₁ √εG` (the complex-linear extension of
  `wnorm_fit_le_of_gram`, `Algorithm.lean`).
* `pairList ψ`: the list of the tests and their formal pair products `ψ_a ψ_b`;
  `cfit_pairCoeff`: `Σ_j v_{f_j} w_{g_j} − v_k` is a combination of this list with `ℓ¹`
  coefficient norm `≤ Σ_j ‖c_{f_j}‖₁ ‖c_{w_j}‖₁ + ‖c_k‖₁` (`cl1_pairCoeff_le`).

## Deviations

* Records form a finite type with weights `μ, ν ≥ 0` (one piece; see `Estimate.lean`).
* Tests are real; complex coefficients are used for the analytic readouts.
-/

noncomputable section

namespace CriticalCounting.Product

open Complex Finset CriticalCounting.Nonlinear

variable {Ω : Type*} [Fintype Ω]

/-! ### Complex combinations of real tests -/

/-- The complex combination `Σ_a c_a ψ_a` of real tests. -/
def cfit {ι : Type*} [Fintype ι] (ψ : ι → Ω → ℝ) (c : ι → ℂ) : Ω → ℂ :=
  fun ω => ∑ a, c a * (ψ a ω : ℂ)

/-- The `ℓ¹` norm of a complex coefficient vector. -/
def cl1 {ι : Type*} [Fintype ι] (c : ι → ℂ) : ℝ := ∑ a, ‖c a‖

lemma cl1_nonneg {ι : Type*} [Fintype ι] (c : ι → ℂ) : 0 ≤ cl1 c :=
  Finset.sum_nonneg fun _ _ => norm_nonneg _

lemma cl1_sub_le {ι : Type*} [Fintype ι] (c c' : ι → ℂ) :
    cl1 (fun a => c a - c' a) ≤ cl1 c + cl1 c' := by
  unfold cl1
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun a _ => norm_sub_le _ _

lemma cl1_ofReal {ι : Type*} [Fintype ι] (c : ι → ℝ) : cl1 (fun a => (c a : ℂ)) = ∑ a, |c a| := by
  unfold cl1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Complex.norm_real, Real.norm_eq_abs]

omit [Fintype Ω] in
lemma cfit_ofReal {ι : Type*} [Fintype ι] (ψ : ι → Ω → ℝ) (c : ι → ℝ) (ω : Ω) :
    cfit ψ (fun a => (c a : ℂ)) ω = (fit ψ c ω : ℂ) := by
  simp [cfit, fit]

omit [Fintype Ω] in
lemma cfit_sub {ι : Type*} [Fintype ι] (ψ : ι → Ω → ℝ) (c c' : ι → ℂ) (ω : Ω) :
    cfit ψ (fun a => c a - c' a) ω = cfit ψ c ω - cfit ψ c' ω := by
  simp only [cfit, sub_mul, Finset.sum_sub_distrib]

omit [Fintype Ω] in
/-- Tests bounded by one: the sup norm is at most the `ℓ¹` coefficient norm. -/
lemma norm_cfit_le {ι : Type*} [Fintype ι] {ψ : ι → Ω → ℝ} (hψ : ∀ a ω, |ψ a ω| ≤ 1)
    (c : ι → ℂ) (ω : Ω) : ‖cfit ψ c ω‖ ≤ cl1 c := by
  unfold cfit cl1
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  calc ‖c a‖ * |ψ a ω| ≤ ‖c a‖ * 1 := mul_le_mul_of_nonneg_left (hψ a ω) (norm_nonneg _)
    _ = ‖c a‖ := mul_one _

omit [Fintype Ω] in
lemma abs_fit_le {ι : Type*} [Fintype ι] {ψ : ι → Ω → ℝ} (hψ : ∀ a ω, |ψ a ω| ≤ 1)
    (c : ι → ℝ) (ω : Ω) : |fit ψ c ω| ≤ ∑ a, |c a| := by
  have h := norm_cfit_le hψ (fun a => (c a : ℂ)) ω
  rwa [cfit_ofReal, Complex.norm_real, Real.norm_eq_abs, cl1_ofReal] at h

/-! ### The weighted seminorms -/

lemma l2_nonneg (ν : Ω → ℝ) (f : Ω → ℂ) : 0 ≤ l2 ν f := Real.sqrt_nonneg _

lemma l2_sq {ν : Ω → ℝ} (hν : ∀ ω, 0 ≤ ν ω) (f : Ω → ℂ) :
    l2 ν f ^ 2 = ∑ ω, ν ω * ‖f ω‖ ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun ω _ => mul_nonneg (hν ω) (sq_nonneg _))

lemma l2_ofReal (ν : Ω → ℝ) (f : Ω → ℝ) : l2 ν (fun ω => (f ω : ℂ)) = wnorm ν f := by
  unfold l2 wnorm
  congr 1
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]

lemma l1_ofReal (ν : Ω → ℝ) (f : Ω → ℝ) : l1 ν (fun ω => (f ω : ℂ)) = ∑ ω, ν ω * |f ω| := by
  unfold l1
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [Complex.norm_real, Real.norm_eq_abs]

/-- The isometric embedding `f ↦ (√ν(ω) f(ω))_ω` into `EuclideanSpace ℂ Ω`. -/
def cemb (ν : Ω → ℝ) (f : Ω → ℂ) : EuclideanSpace ℂ Ω :=
  WithLp.toLp 2 (fun ω => ((Real.sqrt (ν ω) : ℝ) : ℂ) * f ω)

lemma l2_eq_norm {ν : Ω → ℝ} (hν : ∀ ω, 0 ≤ ν ω) (f : Ω → ℂ) : l2 ν f = ‖cemb ν f‖ := by
  rw [EuclideanSpace.norm_eq, l2]
  congr 1
  refine Finset.sum_congr rfl fun ω _ => ?_
  simp only [cemb, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs,
    Real.sq_sqrt (hν ω)]

lemma l2_add_le {ν : Ω → ℝ} (hν : ∀ ω, 0 ≤ ν ω) (f g : Ω → ℂ) :
    l2 ν (fun ω => f ω + g ω) ≤ l2 ν f + l2 ν g := by
  rw [l2_eq_norm hν, l2_eq_norm hν, l2_eq_norm hν]
  have : cemb ν (fun ω => f ω + g ω) = cemb ν f + cemb ν g := by
    simp only [cemb, ← WithLp.toLp_add]
    congr 1; funext ω; simp only [Pi.add_apply]; ring
  rw [this]; exact norm_add_le _ _

lemma l2_sum_le {J : Type*} {ν : Ω → ℝ} (hν : ∀ ω, 0 ≤ ν ω) (s : Finset J) (F : J → Ω → ℂ) :
    l2 ν (fun ω => ∑ j ∈ s, F j ω) ≤ ∑ j ∈ s, l2 ν (F j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [l2]
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (l2_add_le hν _ _).trans (add_le_add le_rfl ih)

lemma l2_sub_comm (ν : Ω → ℝ) (f g : Ω → ℂ) :
    l2 ν (fun ω => f ω - g ω) = l2 ν (fun ω => g ω - f ω) := by
  unfold l2
  congr 1
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [norm_sub_rev]

lemma l2_sub_le {ν : Ω → ℝ} (hν : ∀ ω, 0 ≤ ν ω) (f g h : Ω → ℂ) :
    l2 ν (fun ω => f ω - h ω) ≤ l2 ν (fun ω => f ω - g ω) + l2 ν (fun ω => g ω - h ω) := by
  have e : (fun ω => f ω - h ω) = fun ω => (f ω - g ω) + (g ω - h ω) := by
    funext ω; ring
  rw [e]
  exact l2_add_le hν _ _

/-- `l2` only sees the support of the weights. -/
lemma l2_congr {ν : Ω → ℝ} {f g : Ω → ℂ} (h : ∀ ω, ν ω ≠ 0 → f ω = g ω) : l2 ν f = l2 ν g := by
  unfold l2
  congr 1
  refine Finset.sum_congr rfl fun ω _ => ?_
  by_cases hω : ν ω = 0
  · rw [hω, zero_mul, zero_mul]
  · rw [h ω hω]

lemma l2_mono {ν : Ω → ℝ} (hν : ∀ ω, 0 ≤ ν ω) {f g : Ω → ℂ}
    (h : ∀ ω, ν ω ≠ 0 → ‖f ω‖ ≤ ‖g ω‖) : l2 ν f ≤ l2 ν g := by
  unfold l2
  apply Real.sqrt_le_sqrt
  refine Finset.sum_le_sum fun ω _ => ?_
  by_cases hω : ν ω = 0
  · rw [hω, zero_mul, zero_mul]
  · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (h ω hω) 2) (hν ω)

lemma l2_const_mul (ν : Ω → ℝ) (c : ℂ) (f : Ω → ℂ) :
    l2 ν (fun ω => c * f ω) = ‖c‖ * l2 ν f := by
  unfold l2
  have e : (∑ ω, ν ω * ‖c * f ω‖ ^ 2) = ‖c‖ ^ 2 * ∑ ω, ν ω * ‖f ω‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ω _ => ?_
    rw [norm_mul, mul_pow]
    ring
  beta_reduce
  rw [e, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]

lemma l2_one (ν : Ω → ℝ) : l2 ν (fun _ => (1 : ℂ)) = Real.sqrt (∑ ω, ν ω) := by
  unfold l2
  simp

/-- A factor bounded by `S` on the support costs at most `S` in `l2`. -/
lemma l2_mul_le {ν : Ω → ℝ} (hν : ∀ ω, 0 ≤ ν ω) {S : ℝ} (hS : 0 ≤ S) {a : Ω → ℂ}
    (ha : ∀ ω, ν ω ≠ 0 → ‖a ω‖ ≤ S) (b : Ω → ℂ) :
    l2 ν (fun ω => a ω * b ω) ≤ S * l2 ν b := by
  have h := l2_mono hν (f := fun ω => a ω * b ω) (g := fun ω => (S : ℂ) * b ω) fun ω hω => by
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hS]
    exact mul_le_mul_of_nonneg_right (ha ω hω) (norm_nonneg _)
  rw [l2_const_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hS] at h
  exact h

/-- A function bounded by `S` on the support has `l2` norm at most `S √(ν(Ω))`. -/
lemma l2_le_of_bound {ν : Ω → ℝ} (hν : ∀ ω, 0 ≤ ν ω) {S : ℝ} (hS : 0 ≤ S) {a : Ω → ℂ}
    (ha : ∀ ω, ν ω ≠ 0 → ‖a ω‖ ≤ S) : l2 ν a ≤ S * Real.sqrt (∑ ω, ν ω) := by
  have h := l2_mul_le hν hS ha (fun _ => 1)
  simp only [mul_one] at h
  rwa [l2_one] at h

lemma l1_add_le (ν : Ω → ℝ) (hν : ∀ ω, 0 ≤ ν ω) (f g : Ω → ℂ) :
    l1 ν (fun ω => f ω + g ω) ≤ l1 ν f + l1 ν g := by
  unfold l1
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun ω _ => ?_
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (hν ω)

lemma l1_sum_le {J : Type*} {ν : Ω → ℝ} (hν : ∀ ω, 0 ≤ ν ω) (s : Finset J) (F : J → Ω → ℂ) :
    l1 ν (fun ω => ∑ j ∈ s, F j ω) ≤ ∑ j ∈ s, l1 ν (F j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [l1]
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (l1_add_le ν hν _ _).trans (add_le_add le_rfl ih)

/-- **Cauchy–Schwarz**: `‖a b‖_{1,ν} ≤ ‖a‖_{2,ν} ‖b‖_{2,ν}`. -/
lemma l1_mul_le {ν : Ω → ℝ} (hν : ∀ ω, 0 ≤ ν ω) (a b : Ω → ℂ) :
    l1 ν (fun ω => a ω * b ω) ≤ l2 ν a * l2 ν b := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun ω => Real.sqrt (ν ω) * ‖a ω‖) (fun ω => Real.sqrt (ν ω) * ‖b ω‖)
  have e1 : ∀ ω, Real.sqrt (ν ω) * ‖a ω‖ * (Real.sqrt (ν ω) * ‖b ω‖) = ν ω * ‖a ω * b ω‖ := by
    intro ω
    rw [norm_mul]
    have := Real.mul_self_sqrt (hν ω)
    calc Real.sqrt (ν ω) * ‖a ω‖ * (Real.sqrt (ν ω) * ‖b ω‖)
        = (Real.sqrt (ν ω) * Real.sqrt (ν ω)) * (‖a ω‖ * ‖b ω‖) := by ring
      _ = _ := by rw [this]
  have e2 : ∀ (f : Ω → ℂ) ω, (Real.sqrt (ν ω) * ‖f ω‖) ^ 2 = ν ω * ‖f ω‖ ^ 2 := fun f ω => by
    rw [mul_pow, Real.sq_sqrt (hν ω)]
  simp only [e1, e2] at h
  have hS : 0 ≤ l1 ν (fun ω => a ω * b ω) := l1_nonneg hν _
  unfold l2
  rw [← Real.sqrt_mul (Finset.sum_nonneg fun ω _ => mul_nonneg (hν ω) (sq_nonneg _)),
    ← Real.sqrt_sq hS]
  exact Real.sqrt_le_sqrt h

/-- `‖h‖_{1,ν} ≤ √(ν(Ω)) ‖h‖_{2,ν}`. -/
lemma l1_le_mass {ν : Ω → ℝ} (hν : ∀ ω, 0 ≤ ν ω) (h : Ω → ℂ) :
    l1 ν h ≤ Real.sqrt (∑ ω, ν ω) * l2 ν h := by
  have := l1_mul_le hν (fun _ => 1) h
  simp only [one_mul] at this
  rwa [l2_one] at this

/-! ### Complex Gram transfer -/

lemma l2_sq_cfit_eq {ι : Type*} [Fintype ι] {w : Ω → ℝ} (hw : ∀ ω, 0 ≤ w ω)
    (ψ : ι → Ω → ℝ) (c : ι → ℂ) :
    ((l2 w (cfit ψ c) ^ 2 : ℝ) : ℂ)
      = ∑ a, ∑ b, starRingEnd ℂ (c a) * c b * (gram w ψ a b : ℂ) := by
  rw [l2_sq hw]
  push_cast
  have hω : ∀ ω, (w ω : ℂ) * ((‖cfit ψ c ω‖ : ℂ) ^ 2)
      = ∑ a, ∑ b, starRingEnd ℂ (c a) * c b * ((w ω : ℂ) * ((ψ a ω : ℂ) * (ψ b ω : ℂ))) := by
    intro ω
    rw [← Complex.conj_mul']
    have e1 : starRingEnd ℂ (cfit ψ c ω) = ∑ a, starRingEnd ℂ (c a) * (ψ a ω : ℂ) := by
      simp only [cfit, map_sum, map_mul, Complex.conj_ofReal]
    rw [e1]
    simp only [cfit]
    rw [Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    ring
  simp_rw [hω]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [gram]
  push_cast
  rw [Finset.mul_sum]

/-- **Complex Gram transfer**: entrywise Gram matching of real tests within `εG` gives
`‖Σ c_a ψ_a‖_{2,ν} ≤ ‖Σ c_a ψ_a‖_{2,μ} + ‖c‖₁ √εG` for complex coefficients. -/
theorem l2_cfit_le_of_gram {ι : Type*} [Fintype ι] {μ ν : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω)
    (hν : ∀ ω, 0 ≤ ν ω) (ψ : ι → Ω → ℝ) {εG : ℝ}
    (hG : ∀ a b, |gram μ ψ a b - gram ν ψ a b| ≤ εG) (c : ι → ℂ) :
    l2 ν (cfit ψ c) ≤ l2 μ (cfit ψ c) + cl1 c * Real.sqrt εG := by
  have hμ' := l2_sq_cfit_eq hμ ψ c
  have hν' := l2_sq_cfit_eq hν ψ c
  set x := l2 μ (cfit ψ c)
  set y := l2 ν (cfit ψ c)
  have hx : 0 ≤ x := l2_nonneg _ _
  have hy : 0 ≤ y := l2_nonneg _ _
  have hC := cl1_nonneg c
  have hdiff : |x ^ 2 - y ^ 2| ≤ cl1 c ^ 2 * εG := by
    have e : ((x ^ 2 - y ^ 2 : ℝ) : ℂ)
        = ∑ a, ∑ b, starRingEnd ℂ (c a) * c b * ((gram μ ψ a b - gram ν ψ a b : ℝ) : ℂ) := by
      rw [Complex.ofReal_sub, hμ', hν', ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun b _ => ?_
      push_cast
      ring
    have h := congrArg norm e
    rw [Complex.norm_real, Real.norm_eq_abs] at h
    rw [h]
    calc _ ≤ ∑ a, ∑ b, ‖c a‖ * ‖c b‖ * εG := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => ?_)
          rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left (hG a b) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      _ = cl1 c ^ 2 * εG := by
          rw [sq, cl1, Finset.sum_mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_mul]
  rcases le_or_gt 0 εG with hε | hε
  · have hs := Real.sq_sqrt hε
    have hy2 : y ^ 2 ≤ (x + cl1 c * Real.sqrt εG) ^ 2 := by
      have h1 : y ^ 2 - x ^ 2 ≤ cl1 c ^ 2 * εG := by
        have := neg_abs_le (x ^ 2 - y ^ 2); linarith
      have h2 : 0 ≤ x * (cl1 c * Real.sqrt εG) :=
        mul_nonneg hx (mul_nonneg hC (Real.sqrt_nonneg _))
      nlinarith
    exact le_of_pow_le_pow_left₀ two_ne_zero
      (add_nonneg hx (mul_nonneg hC (Real.sqrt_nonneg _))) hy2
  · have h0 : cl1 c ^ 2 * εG ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hε.le
    have hxy : x ^ 2 = y ^ 2 := by
      have := abs_nonneg (x ^ 2 - y ^ 2)
      have : |x ^ 2 - y ^ 2| = 0 := le_antisymm (by linarith) this
      rw [abs_eq_zero, sub_eq_zero] at this
      exact this
    have : y = x := by
      have := (pow_left_inj₀ hy hx two_ne_zero).mp hxy.symm
      exact this
    rw [this, Real.sqrt_eq_zero'.mpr hε.le, mul_zero, add_zero]

/-! ### The list of tests and their formal pair products -/

/-- The list of the tests `ψ_a` and their formal pair products `ψ_a ψ_b`. -/
def pairList {ι : Type*} (ψ : ι → Ω → ℝ) : ι ⊕ (ι × ι) → Ω → ℝ
  | Sum.inl a => ψ a
  | Sum.inr ab => fun ω => ψ ab.1 ω * ψ ab.2 ω

/-- Coefficients of `Σ_j v_{f_j} w_{g_j} − v_k` on `pairList ψ`. -/
def pairCoeff {ι J : Type*} [Fintype J] (cf cw : J → ι → ℂ) (ck : ι → ℂ) : ι ⊕ (ι × ι) → ℂ
  | Sum.inl a => -ck a
  | Sum.inr ab => ∑ j, cf j ab.1 * cw j ab.2

omit [Fintype Ω] in
/-- `Σ_j v_{f_j} w_{g_j} − v_k` as a formal combination of the tests and their pair products. -/
lemma cfit_pairCoeff {ι J : Type*} [Fintype ι] [Fintype J] (ψ : ι → Ω → ℝ)
    (cf cw : J → ι → ℂ) (ck : ι → ℂ) (ω : Ω) :
    cfit (pairList ψ) (pairCoeff cf cw ck) ω
      = ∑ j, cfit ψ (cf j) ω * cfit ψ (cw j) ω - cfit ψ ck ω := by
  simp only [cfit, Fintype.sum_sum_type, pairList, pairCoeff, Fintype.sum_prod_type,
    Finset.sum_mul_sum, neg_mul, Finset.sum_neg_distrib]
  rw [neg_add_eq_sub]
  congr 1
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  push_cast
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

lemma cl1_pairCoeff_le {ι J : Type*} [Fintype ι] [Fintype J] (cf cw : J → ι → ℂ)
    (ck : ι → ℂ) : cl1 (pairCoeff cf cw ck) ≤ ∑ j, cl1 (cf j) * cl1 (cw j) + cl1 ck := by
  unfold cl1
  rw [Fintype.sum_sum_type, add_comm]
  simp only [pairCoeff, norm_neg, Fintype.sum_prod_type]
  refine add_le_add ?_ le_rfl
  simp only [Finset.sum_mul_sum]
  calc ∑ a, ∑ b, ‖∑ j, cf j a * cw j b‖ ≤ ∑ a, ∑ b, ∑ j, ‖cf j a‖ * ‖cw j b‖ :=
        Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ =>
          (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun j _ => norm_mul _ _))
    _ = ∑ j, ∑ a, ∑ b, ‖cf j a‖ * ‖cw j b‖ := by
        conv_rhs => rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        exact Finset.sum_comm

/-- Gram matching of the extended list restricts to the tests themselves. -/
lemma gram_of_pairList {ι : Type*} {μ ν : Ω → ℝ} (ψ : ι → Ω → ℝ) {εG : ℝ}
    (h : ∀ A B, |gram μ (pairList ψ) A B - gram ν (pairList ψ) A B| ≤ εG) (a b : ι) :
    |gram μ ψ a b - gram ν ψ a b| ≤ εG :=
  h (Sum.inl a) (Sum.inl b)

end CriticalCounting.Product
