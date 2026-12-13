import CriticalCounting.Integration.Anova
import CriticalCounting.HardCore.Seeds.Forecast
import CriticalCounting.HardCore.Product.Basic

/-!
# Projection onto `span D(h)` with explicit coefficients (deliverable (c))

Paper, §2 ("Forecast estimate"): "Let `D_t(h)` consist of indicators specifying values of at
most `h` seeds, including `1`. ... `‖f − proj_{span D_t(h)} f‖₂ ≤ e^{−L}` ... The norm uses the
original seed law." and "The projection `v_f` has coefficient `ℓ¹` norm, hence sup norm, at most
`(n + 2)^{C(h+1)}`: each exact subset component is a signed sum of at most `2^h` conditional
means, tabulated on its specified seeds."

On a finite product space `∏_{i < M} Ω_i` with a product probability law `μ`, the `L²(μ)`
projection onto `span D(h)` is the degree-`h` ANOVA truncation `T_h f = Σ_{|A| ≤ h} P_A f`
(`Integration/Anova.lean`). This file writes `T_h f` as an explicit combination of the tests:
the coefficient of the specification `τ` (specified set `B = dom τ`) is

  `projR μ h f τ = N_h(B) · E[f | x_B = τ_B]`,  `N_h(B) = Σ_{B ⊆ A, |A| ≤ h} (−1)^{|A| − |B|}`

(`signCount`), i.e. the conditional mean tabulated on the specified seeds times an integer.

## Main results

* `sum_projR_testFn`, `sum_projR_baseTest`: `Σ_τ projR μ h f τ · 1_τ = T_h f` (over all
  specifications, resp. over `D(h′)` for any `h′ ≥ h`).
* `orth_testFn`: `f − T_h f` is orthogonal in `L²(μ)` to every test of `D(h)`.
* `best_real`: `T_h f` is a best approximation of `f` from `span D(h)`.
* `wnorm_projR_le` (real targets), `l2_projC_le` (complex targets, `projC` with the same real
  kernel): a `SpanApprox` at order `h` with tolerance `δ` (the form of the forecast estimate)
  implies that the explicit projection, written on `D(h′)`, has error `≤ δ`.
* `sum_abs_projR_le`, `cl1_projC_le`: `ℓ¹` coefficient bound `‖f‖_∞ · specBudget M Ω h`,
  where `specBudget M Ω h = Σ_τ |N_h(dom τ)|` (sum over all partial specifications).
* `projR_eq_sum`, `projC_eq_sum`: the coefficients are fixed finite linear combinations of the
  values of `f` (used for linearity of the current projection and continuity in the contour
  point).

## Deviations

* The coefficient bound is `‖f‖_∞ · specBudget M Ω h` with the explicit finite number
  `specBudget M Ω h`; its polynomial size `((M + 1)² max(K, 1))^h` (`K` = alphabet size) is
  `specBudget_le` in `Budget.lean` (it matters only for running time, which is not formalized).
* Complex targets are projected coordinatewise (real and imaginary parts), which is the
  complex-linear extension of the real projection.
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace CriticalCounting.Wiring

open Finset CriticalCounting.Integration CriticalCounting.Seeds CriticalCounting.Nonlinear
  CriticalCounting.Product

variable {M : ℕ} {Ω : Fin M → Type*} [∀ i, Fintype (Ω i)] [∀ i, DecidableEq (Ω i)]

/-! ### Definitions -/

/-- The specified coordinates of a partial specification. -/
def specDom (τ : ∀ i, Option (Ω i)) : Finset (Fin M) := univ.filter fun i => (τ i).isSome

/-- The kernel of the conditional mean given the specified seeds. -/
def specKer (μ : ∀ i, Ω i → ℝ) (τ : ∀ i, Option (Ω i)) (y : ∀ i, Ω i) : ℝ :=
  ∏ i, (τ i).elim (μ i (y i)) (fun b => if y i = b then 1 else 0)

/-- The integer `N_h(B) = Σ_{B ⊆ A, |A| ≤ h} (−1)^{|A| − |B|}`. -/
def signCount (M h : ℕ) (B : Finset (Fin M)) : ℝ :=
  ∑ A ∈ univ.filter (fun A : Finset (Fin M) => B ⊆ A ∧ A.card ≤ h),
    (-1 : ℝ) ^ (A.card - B.card)

/-- The coefficient of the specification `τ` in the degree-`h` projection of a real `f`. -/
def projR (μ : ∀ i, Ω i → ℝ) (h : ℕ) (f : (∀ i, Ω i) → ℝ) (τ : ∀ i, Option (Ω i)) : ℝ :=
  signCount M h (specDom τ) * ∑ y, specKer μ τ y * f y

/-- The same coefficient for a complex `f` (complex-linear extension). -/
def projC (μ : ∀ i, Ω i → ℝ) (h : ℕ) (f : (∀ i, Ω i) → ℂ) (τ : ∀ i, Option (Ω i)) : ℂ :=
  (signCount M h (specDom τ) : ℂ) * ∑ y, (specKer μ τ y : ℂ) * f y

/-- The explicit coefficient budget `Σ_τ |N_h(dom τ)|` over all partial specifications. -/
def specBudget (M : ℕ) (Ω : Fin M → Type*) [∀ i, Fintype (Ω i)] (h : ℕ) : ℝ :=
  ∑ τ : (∀ i, Option (Ω i)), |signCount M h (specDom τ)|

/-- The restriction of `x` to `B`, as a partial specification. -/
def restr (x : ∀ i, Ω i) (B : Finset (Fin M)) : ∀ i, Option (Ω i) :=
  fun i => if i ∈ B then some (x i) else none

/-! ### Elementary facts -/

lemma specDom_restr (x : ∀ i, Ω i) (B : Finset (Fin M)) : specDom (restr x B) = B := by
  ext i
  by_cases hi : i ∈ B <;> simp [specDom, restr, hi]

lemma specKer_restr (μ : ∀ i, Ω i → ℝ) (x : ∀ i, Ω i) (B : Finset (Fin M)) (y : ∀ i, Ω i) :
    specKer μ (restr x B) y = condKernel μ B x y := by
  unfold specKer condKernel
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases hi : i ∈ B <;> simp [restr, condFac, hi]

lemma testFn_of_dom {τ : ∀ i, Option (Ω i)} {B : Finset (Fin M)} (hτ : specDom τ = B)
    (x : ∀ i, Ω i) : testFn τ x = if τ = restr x B then 1 else 0 := by
  rw [testFn_eq_ind]
  congr 1
  apply propext
  constructor
  · intro H
    funext i
    by_cases hi : i ∈ B
    · have hs : (τ i).isSome := by
        rw [← hτ] at hi; simpa [specDom] using hi
      obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp hs
      rw [hb]
      simp [restr, hi, H i b hb]
    · have hn : (τ i).isSome = false := by
        rw [← hτ] at hi; simpa [specDom] using hi
      simp only [restr, hi, if_false]
      exact Option.not_isSome_iff_eq_none.mp (by simp [hn])
  · rintro rfl i b hb
    by_cases hi : i ∈ B
    · simp only [restr, hi, if_true, Option.some.injEq] at hb
      exact hb
    · simp [restr, hi] at hb

lemma signCount_eq_zero {h : ℕ} {B : Finset (Fin M)} (hB : h < B.card) :
    signCount M h B = 0 := by
  unfold signCount
  rw [Finset.sum_eq_zero]
  intro A hA
  simp only [mem_filter, mem_univ, true_and] at hA
  exact absurd (le_trans (card_le_card hA.1) hA.2) (by omega)

lemma specKer_nonneg {μ : ∀ i, Ω i → ℝ} (hμ0 : ∀ i ω, 0 ≤ μ i ω) (τ : ∀ i, Option (Ω i))
    (y : ∀ i, Ω i) : 0 ≤ specKer μ τ y := by
  refine Finset.prod_nonneg fun i _ => ?_
  rcases τ i with _ | b
  · exact hμ0 i (y i)
  · simp only [Option.elim]; split_ifs <;> norm_num

lemma sum_specKer {μ : ∀ i, Ω i → ℝ} (hμ1 : ∀ i, ∑ ω, μ i ω = 1) (τ : ∀ i, Option (Ω i)) :
    ∑ y, specKer μ τ y = 1 := by
  unfold specKer
  rw [← Fintype.prod_sum (fun i (ω : Ω i) => (τ i).elim (μ i ω) (fun b => if ω = b then 1 else 0))]
  refine Finset.prod_eq_one fun i _ => ?_
  rcases τ i with _ | b
  · exact hμ1 i
  · simp

/-! ### The explicit projection is the ANOVA truncation -/

/-- On the fibre `dom τ = B`, only the restriction of `x` passes the test. -/
lemma sum_fiber_testFn (B : Finset (Fin M)) (x : ∀ i, Ω i) (g : (∀ i, Option (Ω i)) → ℝ) :
    ∑ τ ∈ univ.filter (fun τ : (∀ i, Option (Ω i)) => specDom τ = B), testFn τ x * g τ
      = g (restr x B) := by
  rw [Finset.sum_eq_single_of_mem (restr x B) (by simp [specDom_restr])]
  · rw [testFn_of_dom (specDom_restr x B), if_pos rfl, one_mul]
  · intro τ hτ hne
    simp only [mem_filter, mem_univ, true_and] at hτ
    rw [testFn_of_dom hτ, if_neg hne, zero_mul]

/-- `Σ_τ projR μ h f τ · 1_τ = T_h f` (all partial specifications). -/
theorem sum_projR_testFn (μ : ∀ i, Ω i → ℝ) (h : ℕ) (f : (∀ i, Ω i) → ℝ) (x : ∀ i, Ω i) :
    ∑ τ : (∀ i, Option (Ω i)), projR μ h f τ * testFn τ x = anovaTrunc μ h f x := by
  -- group by the specified set
  rw [← Finset.sum_fiberwise (univ : Finset (∀ i, Option (Ω i))) specDom]
  have hfib : ∀ B : Finset (Fin M),
      ∑ τ ∈ univ.filter (fun τ : (∀ i, Option (Ω i)) => specDom τ = B), projR μ h f τ * testFn τ x
        = signCount M h B * condMean μ B f x := by
    intro B
    have e : ∀ τ ∈ univ.filter (fun τ : (∀ i, Option (Ω i)) => specDom τ = B),
        projR μ h f τ * testFn τ x
          = testFn τ x * (signCount M h (specDom τ) * ∑ y, specKer μ τ y * f y) := by
      intro τ _; unfold projR; ring
    rw [Finset.sum_congr rfl e, sum_fiber_testFn, specDom_restr]
    unfold condMean
    simp_rw [specKer_restr]
  simp_rw [hfib]
  -- the ANOVA truncation, regrouped by the conditioning set
  unfold anovaTrunc anova
  rw [Finset.sum_comm' (t' := univ)
    (s' := fun B => univ.filter (fun A : Finset (Fin M) => B ⊆ A ∧ A.card ≤ h))]
  · refine Finset.sum_congr rfl fun B _ => ?_
    unfold signCount
    rw [Finset.sum_mul]
  · intro A B
    simp only [mem_filter, mem_univ, true_and, mem_powerset, and_true]
    tauto

/-- Sums over `D(h′)` are sums over the specifications with at most `h′` specified seeds. -/
lemma sum_baseTest_eq {R : Type*} [AddCommMonoid R] (h' : ℕ) (F : (∀ i, Option (Ω i)) → R) :
    ∑ τ : BaseTest Ω h', F τ.1
      = ∑ τ ∈ univ.filter (fun τ : (∀ i, Option (Ω i)) => (specDom τ).card ≤ h'), F τ :=
  (Finset.sum_subtype (F := (inferInstance : Fintype (BaseTest Ω h')))
    (p := fun τ : (∀ i, Option (Ω i)) => (specDom τ).card ≤ h')
    (univ.filter fun τ : (∀ i, Option (Ω i)) => (specDom τ).card ≤ h') (by simp) F).symm

/-- `Σ_{τ ∈ D(h′)} projR μ h f τ · 1_τ = T_h f` for `h ≤ h′`. -/
theorem sum_projR_baseTest (μ : ∀ i, Ω i → ℝ) {h h' : ℕ} (hh : h ≤ h') (f : (∀ i, Ω i) → ℝ)
    (x : ∀ i, Ω i) :
    ∑ τ : BaseTest Ω h', projR μ h f τ.1 * testFn τ.1 x = anovaTrunc μ h f x := by
  rw [← sum_projR_testFn μ h f x]
  refine (sum_baseTest_eq h' (fun τ => projR μ h f τ * testFn τ x)).trans ?_
  refine Finset.sum_subset (filter_subset _ _) fun τ _ hτ => ?_
  simp only [mem_filter, mem_univ, true_and, not_le] at hτ
  unfold projR
  rw [signCount_eq_zero (show h < (specDom τ).card from lt_of_le_of_lt hh hτ)]
  ring

/-! ### Orthogonality and best approximation -/

/-- A single ANOVA component with `A ⊄ dom τ` is orthogonal to the test `1_τ`. -/
lemma anova_orth_testFn {μ : ∀ i, Ω i → ℝ} (hμ1 : ∀ i, ∑ ω, μ i ω = 1)
    {A : Finset (Fin M)} {τ : ∀ i, Option (Ω i)} (hA : ¬ A ⊆ specDom τ)
    (f : (∀ i, Ω i) → ℝ) :
    ∑ x, pmass μ x * anova μ A f x * testFn τ x = 0 := by
  obtain ⟨i₀, hiA, hiτ⟩ := Finset.not_subset.mp hA
  have hτ0 : τ i₀ = none := by
    have : ¬ (τ i₀).isSome := by simpa [specDom] using hiτ
    exact Option.not_isSome_iff_eq_none.mp this
  have key : ∀ y : ∀ i, Ω i,
      ∑ x, pmass μ x * anovaKernel μ A x y * testFn τ x = 0 := by
    intro y
    have hfac : ∀ x : ∀ i, Ω i, pmass μ x * anovaKernel μ A x y * testFn τ x
        = ∏ i, (μ i (x i) *
            (if i ∈ A then (if y i = x i then (1 : ℝ) else 0) - μ i (y i) else μ i (y i)) *
            (τ i).elim 1 (fun b => if x i = b then 1 else 0)) := by
      intro x
      simp only [pmass, anovaKernel, testFn, Finset.prod_mul_distrib]
      rfl
    simp_rw [hfac]
    rw [← Fintype.prod_sum (fun i (ω : Ω i) => μ i ω *
      (if i ∈ A then (if y i = ω then (1 : ℝ) else 0) - μ i (y i) else μ i (y i)) *
      (τ i).elim 1 (fun b => if ω = b then 1 else 0))]
    refine Finset.prod_eq_zero (mem_univ i₀) ?_
    simp only [hiA, if_true, hτ0, Option.elim, mul_one]
    simp only [mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, if_true, ← Finset.sum_mul, hμ1 i₀]
    ring
  have hexp : ∀ x : ∀ i, Ω i, pmass μ x * anova μ A f x * testFn τ x
      = ∑ y, f y * (pmass μ x * anovaKernel μ A x y * testFn τ x) := by
    intro x
    rw [anova_eq_sum_anovaKernel, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun y _ => ?_
    ring
  rw [Finset.sum_congr rfl fun x _ => hexp x, Finset.sum_comm]
  refine Finset.sum_eq_zero fun y _ => ?_
  rw [← Finset.mul_sum, key y, mul_zero]

/-- `f − T_h f` is orthogonal to every test of `D(h)`. -/
theorem orth_testFn {μ : ∀ i, Ω i → ℝ} (hμ1 : ∀ i, ∑ ω, μ i ω = 1) {h : ℕ}
    {τ : ∀ i, Option (Ω i)} (hτ : (specDom τ).card ≤ h) (f : (∀ i, Ω i) → ℝ) :
    ∑ x, pmass μ x * (f x - anovaTrunc μ h f x) * testFn τ x = 0 := by
  have hrest : ∀ x, f x - anovaTrunc μ h f x
      = ∑ A ∈ univ.filter (fun A : Finset (Fin M) => ¬ A.card ≤ h), anova μ A f x := by
    intro x
    have hs := sum_anova μ f x
    rw [← Finset.sum_filter_add_sum_filter_not univ (fun A : Finset (Fin M) => A.card ≤ h)] at hs
    unfold anovaTrunc
    linarith
  simp_rw [hrest, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun A hA => ?_
  simp only [mem_filter, mem_univ, true_and, not_le] at hA
  refine anova_orth_testFn hμ1 (fun hsub => ?_) f
  have := card_le_card hsub
  omega

/-- **Best approximation**: `T_h f` is at least as close to `f` in `L²(μ)` as any combination
of the tests of `D(h)`. -/
theorem best_real {μ : ∀ i, Ω i → ℝ} (hμ0 : ∀ i ω, 0 ≤ μ i ω) (hμ1 : ∀ i, ∑ ω, μ i ω = 1)
    (h : ℕ) (f : (∀ i, Ω i) → ℝ) (c : BaseTest Ω h → ℝ) :
    ∑ x, pmass μ x * (f x - anovaTrunc μ h f x) ^ 2
      ≤ ∑ x, pmass μ x * (f x - ∑ τ : BaseTest Ω h, c τ * testFn τ.1 x) ^ 2 := by
  set g : (∀ i, Ω i) → ℝ := fun x => ∑ τ : BaseTest Ω h, c τ * testFn τ.1 x with hg
  set e : (∀ i, Ω i) → ℝ := fun x => f x - anovaTrunc μ h f x with he
  have hu : ∀ x, anovaTrunc μ h f x - g x
      = ∑ τ : BaseTest Ω h, (projR μ h f τ.1 - c τ) * testFn τ.1 x := by
    intro x
    rw [← sum_projR_baseTest μ le_rfl f x, hg]
    simp only [← Finset.sum_sub_distrib, sub_mul]
  have horth : ∑ x, pmass μ x * e x * (anovaTrunc μ h f x - g x) = 0 := by
    simp_rw [hu, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun τ _ => ?_
    have h0 := orth_testFn hμ1 (h := h) (τ := τ.1) τ.2 f
    calc ∑ x, pmass μ x * e x * ((projR μ h f τ.1 - c τ) * testFn τ.1 x)
        = (projR μ h f τ.1 - c τ) * ∑ x, pmass μ x * (f x - anovaTrunc μ h f x) * testFn τ.1 x := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => ?_
          simp only [he]; ring
      _ = 0 := by rw [h0, mul_zero]
  have hsplit : ∀ x, pmass μ x * (f x - g x) ^ 2
      = pmass μ x * e x ^ 2 + 2 * (pmass μ x * e x * (anovaTrunc μ h f x - g x))
        + pmass μ x * (anovaTrunc μ h f x - g x) ^ 2 := by
    intro x; simp only [he]; ring
  rw [Finset.sum_congr rfl fun x _ => hsplit x, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, horth, mul_zero, add_zero]
  have : 0 ≤ ∑ x, pmass μ x * (anovaTrunc μ h f x - g x) ^ 2 :=
    Finset.sum_nonneg fun x _ => mul_nonneg (pmass_nonneg hμ0 x) (sq_nonneg _)
  linarith

/-! ### From a forecast approximant to the explicit projection -/

/-- Real targets: a complex `SpanApprox` at order `h` gives the explicit projection (written on
`D(h′)`, `h ≤ h′`) with the same tolerance. -/
theorem wnorm_projR_le {μ : ∀ i, Ω i → ℝ} (hμ0 : ∀ i ω, 0 ≤ μ i ω)
    (hμ1 : ∀ i, ∑ ω, μ i ω = 1) {h h' : ℕ} (hh : h ≤ h') (f : (∀ i, Ω i) → ℝ) {δ : ℝ}
    (hA : SpanApprox (pmass μ) (fun τ : BaseTest Ω h => testFn τ.1) (fun x => (f x : ℂ)) δ) :
    wnorm (pmass μ) (fun x => fit (fun τ : BaseTest Ω h' => testFn τ.1)
      (fun τ => projR μ h f τ.1) x - f x) ≤ δ := by
  obtain ⟨c, hc⟩ := hA
  refine le_trans ?_ hc
  unfold wnorm
  apply Real.sqrt_le_sqrt
  have hfit : ∀ x, fit (fun τ : BaseTest Ω h' => testFn τ.1) (fun τ => projR μ h f τ.1) x
      = anovaTrunc μ h f x := fun x => sum_projR_baseTest μ hh f x
  simp_rw [hfit]
  calc ∑ x, pmass μ x * (anovaTrunc μ h f x - f x) ^ 2
      = ∑ x, pmass μ x * (f x - anovaTrunc μ h f x) ^ 2 := by
        refine Finset.sum_congr rfl fun x _ => ?_; ring
    _ ≤ ∑ x, pmass μ x * (f x - ∑ τ : BaseTest Ω h, (c τ).re * testFn τ.1 x) ^ 2 :=
        best_real hμ0 hμ1 h f (fun τ => (c τ).re)
    _ ≤ ∑ x, pmass μ x * ‖(f x : ℂ) - ∑ a, c a * (testFn a.1 x : ℂ)‖ ^ 2 := by
        refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (pmass_nonneg hμ0 x)
        have hre : ((f x : ℂ) - ∑ a, c a * (testFn a.1 x : ℂ)).re
            = f x - ∑ τ : BaseTest Ω h, (c τ).re * testFn τ.1 x := by
          simp [Complex.re_sum]
        rw [← hre, ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) 2

lemma re_projC (μ : ∀ i, Ω i → ℝ) (h : ℕ) (f : (∀ i, Ω i) → ℂ) (τ : ∀ i, Option (Ω i)) :
    (projC μ h f τ).re = projR μ h (fun x => (f x).re) τ := by
  simp [projC, projR, Complex.re_sum, Complex.mul_re]

lemma im_projC (μ : ∀ i, Ω i → ℝ) (h : ℕ) (f : (∀ i, Ω i) → ℂ) (τ : ∀ i, Option (Ω i)) :
    (projC μ h f τ).im = projR μ h (fun x => (f x).im) τ := by
  simp [projC, projR, Complex.im_sum, Complex.mul_im]

lemma projC_ofReal (μ : ∀ i, Ω i → ℝ) (h : ℕ) (f : (∀ i, Ω i) → ℝ) (τ : ∀ i, Option (Ω i)) :
    projC μ h (fun x => (f x : ℂ)) τ = (projR μ h f τ : ℂ) := by
  simp [projC, projR]

/-- Complex targets: a `SpanApprox` at order `h` gives the explicit complex projection (written
on `D(h′)`, `h ≤ h′`) with the same tolerance. -/
theorem l2_projC_le {μ : ∀ i, Ω i → ℝ} (hμ0 : ∀ i ω, 0 ≤ μ i ω)
    (hμ1 : ∀ i, ∑ ω, μ i ω = 1) {h h' : ℕ} (hh : h ≤ h') (f : (∀ i, Ω i) → ℂ) {δ : ℝ}
    (hA : SpanApprox (pmass μ) (fun τ : BaseTest Ω h => testFn τ.1) f δ) :
    l2 (pmass μ) (fun x => cfit (fun τ : BaseTest Ω h' => testFn τ.1)
      (fun τ => projC μ h f τ.1) x - f x) ≤ δ := by
  obtain ⟨c, hc⟩ := hA
  refine le_trans ?_ hc
  unfold l2
  apply Real.sqrt_le_sqrt
  set fr : (∀ i, Ω i) → ℝ := fun x => (f x).re
  set fi : (∀ i, Ω i) → ℝ := fun x => (f x).im
  have hre : ∀ x, (cfit (fun τ : BaseTest Ω h' => testFn τ.1) (fun τ => projC μ h f τ.1) x).re
      = anovaTrunc μ h fr x := by
    intro x
    rw [← sum_projR_baseTest μ hh fr x]
    simp [cfit, Complex.re_sum, re_projC, fr]
  have him : ∀ x, (cfit (fun τ : BaseTest Ω h' => testFn τ.1) (fun τ => projC μ h f τ.1) x).im
      = anovaTrunc μ h fi x := by
    intro x
    rw [← sum_projR_baseTest μ hh fi x]
    simp [cfit, Complex.im_sum, im_projC, fi]
  have hsq : ∀ z : ℂ, ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    intro z; rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have e1 : ∀ x, pmass μ x * ‖cfit (fun τ : BaseTest Ω h' => testFn τ.1)
        (fun τ => projC μ h f τ.1) x - f x‖ ^ 2
      = pmass μ x * (fr x - anovaTrunc μ h fr x) ^ 2
        + pmass μ x * (fi x - anovaTrunc μ h fi x) ^ 2 := by
    intro x
    rw [hsq, Complex.sub_re, Complex.sub_im, hre, him]
    simp only [fr, fi]; ring
  have e2 : ∀ x, pmass μ x * ‖f x - ∑ a, c a * (testFn a.1 x : ℂ)‖ ^ 2
      = pmass μ x * (fr x - ∑ τ : BaseTest Ω h, (c τ).re * testFn τ.1 x) ^ 2
        + pmass μ x * (fi x - ∑ τ : BaseTest Ω h, (c τ).im * testFn τ.1 x) ^ 2 := by
    intro x
    rw [hsq]
    simp [fr, fi, Complex.re_sum, Complex.im_sum]
    ring
  rw [Finset.sum_congr rfl fun x _ => e1 x, Finset.sum_congr rfl fun x _ => e2 x,
    Finset.sum_add_distrib, Finset.sum_add_distrib]
  exact add_le_add (best_real hμ0 hμ1 h fr _) (best_real hμ0 hμ1 h fi _)

/-! ### Coefficient bounds and linearity -/

lemma sum_subtype_le_budget {h' : ℕ} (F : (∀ i, Option (Ω i)) → ℝ)
    (hF : ∀ τ, 0 ≤ F τ) : ∑ τ : BaseTest Ω h', F τ.1 ≤ ∑ τ : (∀ i, Option (Ω i)), F τ :=
  (sum_baseTest_eq h' F).le.trans
    (Finset.sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun τ _ _ => hF τ)

lemma abs_specMean_le {μ : ∀ i, Ω i → ℝ} (hμ0 : ∀ i ω, 0 ≤ μ i ω)
    (hμ1 : ∀ i, ∑ ω, μ i ω = 1) {f : (∀ i, Ω i) → ℂ} {Bf : ℝ} (hf : ∀ y, ‖f y‖ ≤ Bf)
    (τ : ∀ i, Option (Ω i)) : ‖∑ y, (specKer μ τ y : ℂ) * f y‖ ≤ Bf := by
  calc ‖∑ y, (specKer μ τ y : ℂ) * f y‖ ≤ ∑ y, ‖(specKer μ τ y : ℂ) * f y‖ := norm_sum_le _ _
    _ = ∑ y, specKer μ τ y * ‖f y‖ := by
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (specKer_nonneg hμ0 τ y)]
    _ ≤ ∑ y, specKer μ τ y * Bf :=
        Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hf y) (specKer_nonneg hμ0 τ y)
    _ = Bf := by rw [← Finset.sum_mul, sum_specKer hμ1, one_mul]

/-- `ℓ¹` bound of the complex projection coefficients on `D(h′)`. -/
theorem cl1_projC_le {μ : ∀ i, Ω i → ℝ} (hμ0 : ∀ i ω, 0 ≤ μ i ω)
    (hμ1 : ∀ i, ∑ ω, μ i ω = 1) (h h' : ℕ) {f : (∀ i, Ω i) → ℂ} {Bf : ℝ}
    (hf : ∀ y, ‖f y‖ ≤ Bf) :
    cl1 (fun τ : BaseTest Ω h' => projC μ h f τ.1) ≤ Bf * specBudget M Ω h := by
  unfold cl1 specBudget
  refine le_trans (sum_subtype_le_budget (h' := h') (fun τ => ‖projC μ h f τ‖)
    fun τ => norm_nonneg _) ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun τ _ => ?_
  unfold projC
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm Bf]
  exact mul_le_mul_of_nonneg_left (abs_specMean_le hμ0 hμ1 hf τ) (abs_nonneg _)

/-- `ℓ¹` bound of the real projection coefficients on `D(h′)`. -/
theorem sum_abs_projR_le {μ : ∀ i, Ω i → ℝ} (hμ0 : ∀ i ω, 0 ≤ μ i ω)
    (hμ1 : ∀ i, ∑ ω, μ i ω = 1) (h h' : ℕ) {f : (∀ i, Ω i) → ℝ} {Bf : ℝ}
    (hf : ∀ y, |f y| ≤ Bf) :
    ∑ τ : BaseTest Ω h', |projR μ h f τ.1| ≤ Bf * specBudget M Ω h := by
  have h1 := cl1_projC_le hμ0 hμ1 h h' (f := fun x => (f x : ℂ))
    (fun y => by rw [Complex.norm_real, Real.norm_eq_abs]; exact hf y)
  unfold cl1 at h1
  simp_rw [projC_ofReal, Complex.norm_real, Real.norm_eq_abs] at h1
  exact h1

lemma specBudget_nonneg (M : ℕ) (Ω : Fin M → Type*) [∀ i, Fintype (Ω i)] (h : ℕ) :
    0 ≤ specBudget M Ω h :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

/-- The coefficients are fixed linear combinations of the values of `f`. -/
lemma projC_eq_sum (μ : ∀ i, Ω i → ℝ) (h : ℕ) (f : (∀ i, Ω i) → ℂ) (τ : ∀ i, Option (Ω i)) :
    projC μ h f τ = ∑ y, ((signCount M h (specDom τ) * specKer μ τ y : ℝ) : ℂ) * f y := by
  unfold projC
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  push_cast; ring

end CriticalCounting.Wiring
