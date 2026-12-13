import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Real.Basic
import Mathlib.Order.BooleanAlgebra.Basic

/-!
# ANOVA (Efron–Stein) components on finite product spaces (Appendix B / E)

This file formalizes the sup-norm bound for ANOVA projections used in Appendix B/E of
*Critical Ising and Hard-Core Counting: compact self-contained proof*:

> A degree-`k` ANOVA projection of a bounded function on `m` coordinates has sup norm at most
> `‖f‖_∞ ∑_{j=0}^k C(m,j) 2^j`: each single-support projection is a signed sum of at most
> `2^j` conditional means.

## Setting

Coordinates `i : Fin m`; coordinate `i` takes values in a finite type `Ω i` with a probability
vector `μ i` (`μ i ω ≥ 0`, `∑_ω μ i ω = 1`). For `f : (∀ i, Ω i) → ℝ` and `A ⊆ Fin m`:

* `condMean μ A f x = E_A f (x)`: keep the coordinates in `A` (equal to `x`), average the
  coordinates outside `A` with respect to `∏_{i ∉ A} μ i`. It is given by the product kernel
  `condKernel μ A x y = ∏_i (if i ∈ A then [y i = x i] else μ i (y i))`.
* `anova μ A f = P_A f = ∑_{B ⊆ A} (-1)^{|A| - |B|} E_B f` (the ANOVA / Efron–Stein component).
* `anovaTrunc μ k f = ∑_{|A| ≤ k} P_A f` (the degree-`k` ANOVA projection).

## Main results

* `abs_anova_le` (a): if `|f| ≤ M` everywhere then `|P_A f x| ≤ 2^{|A|} M`.
* `sum_anova` (b): `∑_{A ⊆ Fin m} P_A f = f`.
* `abs_anovaTrunc_le` (c): `|∑_{|A| ≤ k} P_A f x| ≤ M ∑_{j=0}^k C(m,j) 2^j`.
* `anova_eq_sum_anovaKernel`: the product formula
  `P_A f (x) = ∑_y ∏_{i ∈ A} ([y i = x i] - μ i (y i)) ∏_{i ∉ A} μ i (y i) f(y)`.
* `anova_orthogonal` (bonus): for `A ≠ B`, `E[P_A f · P_B g] = 0` under the product law.
* `anovaTrunc_card`: the full expansion (`k = m`) returns `f`.

## Remarks

The bound in (a) is proved exactly as in the paper: `P_A f` is a signed sum of `2^{|A|}`
conditional means, each bounded by `M`. No positivity of the `μ i` is required beyond
nonnegativity (zero-probability states are allowed).
-/

open Finset

namespace CriticalCounting.Integration

variable {m : ℕ} {Ω : Fin m → Type*} [∀ i, Fintype (Ω i)] [∀ i, DecidableEq (Ω i)]

/-! ### Definitions -/

/-- One factor of the conditional-mean kernel: a point mass at `x i` on kept coordinates
(`i ∈ A`), the law `μ i` on averaged coordinates. -/
def condFac (μ : ∀ i, Ω i → ℝ) (A : Finset (Fin m)) (x : ∀ i, Ω i) (i : Fin m) (ω : Ω i) : ℝ :=
  if i ∈ A then (if ω = x i then 1 else 0) else μ i ω

/-- The kernel of the conditional mean `E_A`. -/
def condKernel (μ : ∀ i, Ω i → ℝ) (A : Finset (Fin m)) (x y : ∀ i, Ω i) : ℝ :=
  ∏ i, condFac μ A x i (y i)

/-- The conditional mean `E_A f (x)`: keep the coordinates in `A`, average the others. -/
def condMean (μ : ∀ i, Ω i → ℝ) (A : Finset (Fin m)) (f : (∀ i, Ω i) → ℝ)
    (x : ∀ i, Ω i) : ℝ :=
  ∑ y, condKernel μ A x y * f y

/-- The ANOVA (Efron–Stein) component `P_A f = ∑_{B ⊆ A} (-1)^{|A| - |B|} E_B f`. -/
def anova (μ : ∀ i, Ω i → ℝ) (A : Finset (Fin m)) (f : (∀ i, Ω i) → ℝ) (x : ∀ i, Ω i) : ℝ :=
  ∑ B ∈ A.powerset, (-1 : ℝ) ^ (A.card - B.card) * condMean μ B f x

/-- The degree-`k` ANOVA projection `∑_{|A| ≤ k} P_A f`. -/
def anovaTrunc (μ : ∀ i, Ω i → ℝ) (k : ℕ) (f : (∀ i, Ω i) → ℝ) (x : ∀ i, Ω i) : ℝ :=
  ∑ A ∈ (univ : Finset (Finset (Fin m))).filter (fun A => A.card ≤ k), anova μ A f x

/-- One factor of the ANOVA kernel. -/
def anovaFac (μ : ∀ i, Ω i → ℝ) (A : Finset (Fin m)) (x : ∀ i, Ω i) (i : Fin m) (ω : Ω i) : ℝ :=
  if i ∈ A then (if ω = x i then 1 else 0) - μ i ω else μ i ω

/-- The kernel of `P_A`: `∏_{i ∈ A} ([y i = x i] - μ i (y i)) ∏_{i ∉ A} μ i (y i)`. -/
def anovaKernel (μ : ∀ i, Ω i → ℝ) (A : Finset (Fin m)) (x y : ∀ i, Ω i) : ℝ :=
  ∏ i, anovaFac μ A x i (y i)

/-! ### Conditional means are averages -/

section CondMean

variable {μ : ∀ i, Ω i → ℝ}

omit [∀ i, Fintype (Ω i)] in
theorem condKernel_nonneg (hμ0 : ∀ i ω, 0 ≤ μ i ω) (A : Finset (Fin m)) (x y : ∀ i, Ω i) :
    0 ≤ condKernel μ A x y := by
  refine Finset.prod_nonneg fun i _ => ?_
  unfold condFac
  split_ifs <;> simp [hμ0]

theorem sum_condKernel (hμ1 : ∀ i, ∑ ω, μ i ω = 1) (A : Finset (Fin m)) (x : ∀ i, Ω i) :
    ∑ y, condKernel μ A x y = 1 := by
  unfold condKernel
  rw [← Fintype.prod_sum]
  refine Finset.prod_eq_one fun i _ => ?_
  by_cases hi : i ∈ A
  · simp [condFac, hi]
  · simp [condFac, hi, hμ1 i]

/-- A conditional mean of a function bounded by `M` is bounded by `M`. -/
theorem abs_condMean_le (hμ0 : ∀ i ω, 0 ≤ μ i ω) (hμ1 : ∀ i, ∑ ω, μ i ω = 1)
    {f : (∀ i, Ω i) → ℝ} {M : ℝ} (hf : ∀ y, |f y| ≤ M) (A : Finset (Fin m)) (x : ∀ i, Ω i) :
    |condMean μ A f x| ≤ M := by
  unfold condMean
  calc |∑ y, condKernel μ A x y * f y| ≤ ∑ y, |condKernel μ A x y * f y| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ y, condKernel μ A x y * |f y| := by
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [abs_mul, abs_of_nonneg (condKernel_nonneg hμ0 A x y)]
    _ ≤ ∑ y, condKernel μ A x y * M :=
        Finset.sum_le_sum fun y _ =>
          mul_le_mul_of_nonneg_left (hf y) (condKernel_nonneg hμ0 A x y)
    _ = M := by rw [← Finset.sum_mul, sum_condKernel hμ1, one_mul]

end CondMean

/-! ### (a) The single-support bound -/

/-- **(a)** If `|f| ≤ M` everywhere, then `|P_A f (x)| ≤ 2^{|A|} M`: `P_A f` is a signed sum
of `2^{|A|}` conditional means. -/
theorem abs_anova_le {μ : ∀ i, Ω i → ℝ} (hμ0 : ∀ i ω, 0 ≤ μ i ω)
    (hμ1 : ∀ i, ∑ ω, μ i ω = 1) {f : (∀ i, Ω i) → ℝ} {M : ℝ} (hf : ∀ y, |f y| ≤ M)
    (A : Finset (Fin m)) (x : ∀ i, Ω i) :
    |anova μ A f x| ≤ 2 ^ A.card * M := by
  unfold anova
  calc |∑ B ∈ A.powerset, (-1 : ℝ) ^ (A.card - B.card) * condMean μ B f x|
      ≤ ∑ B ∈ A.powerset, |(-1 : ℝ) ^ (A.card - B.card) * condMean μ B f x| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ B ∈ A.powerset, |condMean μ B f x| := by
        refine Finset.sum_congr rfl fun B _ => ?_
        rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    _ ≤ ∑ _B ∈ A.powerset, M :=
        Finset.sum_le_sum fun B _ => abs_condMean_le hμ0 hμ1 hf B x
    _ = 2 ^ A.card * M := by
        rw [Finset.sum_const, Finset.card_powerset, nsmul_eq_mul]
        push_cast
        ring

/-! ### The product formula for `P_A` -/

section Kernel

variable (μ : ∀ i, Ω i → ℝ)

omit [∀ i, Fintype (Ω i)] in
theorem condKernel_split (B : Finset (Fin m)) (x y : ∀ i, Ω i) :
    condKernel μ B x y =
      (∏ i ∈ B, (if y i = x i then (1 : ℝ) else 0)) * ∏ i ∈ Bᶜ, μ i (y i) := by
  unfold condKernel
  rw [← Finset.prod_mul_prod_compl B]
  congr 1
  · exact Finset.prod_congr rfl fun i hi => by simp [condFac, hi]
  · exact Finset.prod_congr rfl fun i hi => by simp [condFac, Finset.mem_compl.1 hi]

omit [∀ i, Fintype (Ω i)] in
theorem anovaKernel_split (A : Finset (Fin m)) (x y : ∀ i, Ω i) :
    anovaKernel μ A x y =
      (∏ i ∈ A, ((if y i = x i then (1 : ℝ) else 0) - μ i (y i))) * ∏ i ∈ Aᶜ, μ i (y i) := by
  unfold anovaKernel
  rw [← Finset.prod_mul_prod_compl A]
  congr 1
  · exact Finset.prod_congr rfl fun i hi => by simp [anovaFac, hi]
  · exact Finset.prod_congr rfl fun i hi => by simp [anovaFac, Finset.mem_compl.1 hi]

omit [∀ i, Fintype (Ω i)] in
/-- Inclusion–exclusion at the level of kernels:
`∑_{B ⊆ A} (-1)^{|A| - |B|} K_B = ∏_{i ∈ A} (δ_i - μ_i) ∏_{i ∉ A} μ_i`. -/
theorem sum_powerset_condKernel (A : Finset (Fin m)) (x y : ∀ i, Ω i) :
    ∑ B ∈ A.powerset, (-1 : ℝ) ^ (A.card - B.card) * condKernel μ B x y =
      anovaKernel μ A x y := by
  set δ : Fin m → ℝ := fun i => if y i = x i then (1 : ℝ) else 0 with hδ
  set ν : Fin m → ℝ := fun i => μ i (y i) with hν
  have hprod : ∏ i ∈ A, (δ i - ν i) =
      ∑ B ∈ A.powerset, (∏ i ∈ B, δ i) * ((-1 : ℝ) ^ (A \ B).card * ∏ i ∈ A \ B, ν i) := by
    simp_rw [sub_eq_add_neg, Finset.prod_add, Finset.prod_neg]
  rw [anovaKernel_split]
  change _ = (∏ i ∈ A, (δ i - ν i)) * ∏ i ∈ Aᶜ, ν i
  rw [hprod, Finset.sum_mul]
  refine Finset.sum_congr rfl fun B hB => ?_
  have hBA : B ⊆ A := Finset.mem_powerset.1 hB
  rw [condKernel_split, Finset.card_sdiff_of_subset hBA]
  change _ * ((∏ i ∈ B, δ i) * ∏ i ∈ Bᶜ, ν i) = _
  have hc : Aᶜ ⊆ Bᶜ := Finset.compl_subset_compl.2 hBA
  rw [← Finset.prod_sdiff hc, compl_sdiff_compl]
  ring

/-- The product formula
`P_A f (x) = ∑_y ∏_{i ∈ A} ([y i = x i] - μ i (y i)) ∏_{i ∉ A} μ i (y i) · f y`. -/
theorem anova_eq_sum_anovaKernel (A : Finset (Fin m)) (f : (∀ i, Ω i) → ℝ) (x : ∀ i, Ω i) :
    anova μ A f x = ∑ y, anovaKernel μ A x y * f y := by
  unfold anova condMean
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← sum_powerset_condKernel, Finset.sum_mul]
  refine Finset.sum_congr rfl fun B _ => ?_
  ring

end Kernel

/-! ### (b) The components sum to `f` -/

/-- **(b)** `∑_{A ⊆ Fin m} P_A f = f`. -/
theorem sum_anova (μ : ∀ i, Ω i → ℝ) (f : (∀ i, Ω i) → ℝ) (x : ∀ i, Ω i) :
    ∑ A : Finset (Fin m), anova μ A f x = f x := by
  simp_rw [anova_eq_sum_anovaKernel]
  rw [Finset.sum_comm]
  have hk : ∀ y : ∀ i, Ω i, ∑ A : Finset (Fin m), anovaKernel μ A x y =
      if y = x then 1 else 0 := by
    intro y
    simp_rw [anovaKernel_split]
    rw [← Fintype.prod_add]
    simp_rw [sub_add_cancel]
    rw [Fintype.prod_boole]
    congr 1
    exact propext ⟨fun h => funext h, fun h i => by rw [h]⟩
  simp_rw [← Finset.sum_mul, hk, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_ite_eq']
  simp

/-! ### (c) The degree-`k` truncation -/

theorem sum_filter_card_le_two_pow (m k : ℕ) :
    ∑ A ∈ (univ : Finset (Finset (Fin m))).filter (fun A => A.card ≤ k), (2 : ℝ) ^ A.card =
      ∑ j ∈ range (k + 1), (m.choose j : ℝ) * 2 ^ j := by
  rw [Finset.sum_filter, ← Finset.powerset_univ,
    Finset.sum_powerset_apply_card (fun j => if j ≤ k then (2 : ℝ) ^ j else 0)]
  simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_ite, mul_zero]
  rw [← Finset.sum_filter]
  refine Finset.sum_subset (fun j hj => ?_) (fun j hj hj' => ?_)
  · simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢
    omega
  · simp only [Finset.mem_filter, Finset.mem_range, not_and, not_le] at hj hj'
    have hmj : m < j := by
      by_contra h
      exact absurd (hj' (by omega)) (by omega)
    simp [Nat.choose_eq_zero_of_lt hmj]

/-- **(c)** If `|f| ≤ M` everywhere, the degree-`k` ANOVA projection satisfies
`|∑_{|A| ≤ k} P_A f (x)| ≤ M ∑_{j=0}^k C(m,j) 2^j`. -/
theorem abs_anovaTrunc_le {μ : ∀ i, Ω i → ℝ} (hμ0 : ∀ i ω, 0 ≤ μ i ω)
    (hμ1 : ∀ i, ∑ ω, μ i ω = 1) {f : (∀ i, Ω i) → ℝ} {M : ℝ} (hf : ∀ y, |f y| ≤ M)
    (k : ℕ) (x : ∀ i, Ω i) :
    |anovaTrunc μ k f x| ≤ M * ∑ j ∈ range (k + 1), (m.choose j : ℝ) * 2 ^ j := by
  unfold anovaTrunc
  rw [← sum_filter_card_le_two_pow, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun A _ => ?_)
  rw [mul_comm]
  exact abs_anova_le hμ0 hμ1 hf A x

/-- The full expansion: for `k ≥ m` the degree-`k` projection is `f` itself. -/
theorem anovaTrunc_of_le (μ : ∀ i, Ω i → ℝ) {k : ℕ} (hk : m ≤ k) (f : (∀ i, Ω i) → ℝ)
    (x : ∀ i, Ω i) : anovaTrunc μ k f x = f x := by
  unfold anovaTrunc
  rw [Finset.filter_true_of_mem fun A _ => (A.card_le_univ.trans_eq (Fintype.card_fin m)).trans hk]
  exact sum_anova μ f x

/-! ### Bonus: orthogonality of the components -/

omit [∀ i, Fintype (Ω i)] in
theorem anovaKernel_eq_prod (μ : ∀ i, Ω i → ℝ) (A : Finset (Fin m)) (x y : ∀ i, Ω i) :
    anovaKernel μ A x y = ∏ i, anovaFac μ A x i (y i) := rfl

/-- **Orthogonality.** For `A ≠ B`, the components `P_A f` and `P_B g` are orthogonal in
`L²(∏_i μ i)`: `∑_x (∏_i μ i (x i)) P_A f (x) P_B g (x) = 0`. -/
theorem anova_orthogonal {μ : ∀ i, Ω i → ℝ} (hμ1 : ∀ i, ∑ ω, μ i ω = 1)
    {A B : Finset (Fin m)} (hAB : A ≠ B) (f g : (∀ i, Ω i) → ℝ) :
    ∑ x, (∏ i, μ i (x i)) * anova μ A f x * anova μ B g x = 0 := by
  -- the key identity: integrating the product of two kernels against the product law
  have key : ∀ y z : ∀ i, Ω i,
      ∑ x, (∏ i, μ i (x i)) * anovaKernel μ A x y * anovaKernel μ B x z = 0 := by
    intro y z
    have hfac : ∀ x : ∀ i, Ω i, (∏ i, μ i (x i)) * anovaKernel μ A x y * anovaKernel μ B x z =
        ∏ i, (μ i (x i) * anovaFac μ A x i (y i) * anovaFac μ B x i (z i)) := by
      intro x
      simp only [anovaKernel, Finset.prod_mul_distrib]
    -- each factor only depends on `x i`
    have hloc : ∀ (C : Finset (Fin m)) (x : ∀ i, Ω i) (i : Fin m) (ω : Ω i),
        anovaFac μ C x i ω = if i ∈ C then (if ω = x i then 1 else 0) - μ i ω else μ i ω :=
      fun _ _ _ _ => rfl
    simp_rw [hfac, hloc]
    rw [← Fintype.prod_sum (fun i (ω : Ω i) => μ i ω *
      (if i ∈ A then (if y i = ω then (1 : ℝ) else 0) - μ i (y i) else μ i (y i)) *
      (if i ∈ B then (if z i = ω then (1 : ℝ) else 0) - μ i (z i) else μ i (z i)))]
    have hne : ∃ i, (i ∈ A ∧ i ∉ B) ∨ (i ∈ B ∧ i ∉ A) := by
      by_contra h
      apply hAB
      ext i
      constructor
      · intro hi
        by_contra hi'
        exact h ⟨i, Or.inl ⟨hi, hi'⟩⟩
      · intro hi
        by_contra hi'
        exact h ⟨i, Or.inr ⟨hi, hi'⟩⟩
    obtain ⟨i, hi⟩ := hne
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    rcases hi with ⟨hA, hB⟩ | ⟨hB, hA⟩
    · simp only [hA, hB, if_true, if_false]
      simp only [mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq, Finset.mem_univ, if_true, ← Finset.sum_mul, hμ1 i]
      ring
    · simp only [hA, hB, if_true, if_false]
      simp only [mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq, Finset.mem_univ, if_true, ← Finset.sum_mul, hμ1 i]
      ring
  have hexp : ∀ x : ∀ i, Ω i, (∏ i, μ i (x i)) * anova μ A f x * anova μ B g x =
      ∑ y, ∑ z, (f y * g z) *
        ((∏ i, μ i (x i)) * anovaKernel μ A x y * anovaKernel μ B x z) := by
    intro x
    rw [anova_eq_sum_anovaKernel, anova_eq_sum_anovaKernel, mul_assoc, Finset.sum_mul_sum,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    ring
  rw [Finset.sum_congr rfl fun x _ => hexp x, Finset.sum_comm]
  refine Finset.sum_eq_zero fun y _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun z _ => ?_
  rw [← Finset.mul_sum, key y z, mul_zero]

end CriticalCounting.Integration
