import CriticalCounting.Ising.Cycles.Telescoping

/-!
# Signs and the positive envelope of the cycle series

Section 1.2 of *Critical Ising and Hard-Core Counting: compact self-contained proof* states,
after identity (1):

> Expanding the inverses yields ordered trees of cycles. The positive envelope has edge weights
> `w`, and every tree of size `k` has sign `(−1)^{k−1}` before inserting signed edge factors.
> ... One uses the uniform positive envelope also for signed parameters.

The tree expansion is the term-by-term expansion of `(1 + B)⁻¹ = ∑_j (−B)^j` inside (1), iterated:
a tree of size `k` carries `k` cycles, hence the factor `z^k`, and one factor `−1` for each of its
`k − 1` non-root cycles.  This file proves the two coefficientwise consequences used in the paper,
by strong induction on the residual using identity (1) (`Bser_eq_sum_stackProd`):

* `abs_coeff_Bser_le` (**positive envelope**): if `|t_e| ≤ w_e` for every edge, then for every
  residual `U`, root `x` and `k`,
  `|[z^k] B_U(x; t)| ≤ (−1)^{k+1} [z^k] B_U(x; w)`,
  where `B_U(x; w)` is the series of the same multigraph with parameters `w` (`withParams`).
* `neg_one_pow_mul_coeff_Bser_nonneg` (**sign claim**): if all `t_e ≥ 0`, then
  `(−1)^{k+1} [z^k] B_U(x) ≥ 0` for every `k`, i.e. `[z^k] B_U(x)` has sign `(−1)^{k−1}` for
  `k ≥ 1`.
* `coeffDom_Bser`: the series form of the envelope bound:
  `|[z^n] B_U(x; t)| ≤ [z^n] (−B_U(x; w)(−z))` for all `n`.

The key analytic-free steps are `CoeffDom.inv_one_add` (if `|[z^n] b| ≤ [z^n] P` with no constant
terms, then `|[z^n] (1 + b)⁻¹| ≤ [z^n] (1 − P)⁻¹`) and the closure of the coefficientwise
domination `CoeffDom` under `+`, `*`, `∑`, `X ·` and `C a ·` with `|a| ≤ b`.

## Deviations from the paper's wording

* This file does not use trees: it proves the coefficientwise statements that the tree
  expansion is used for (alternating signs of the coefficients for nonnegative parameters, and
  domination of the coefficients for signed parameters by those of the positive envelope) by
  induction on the residual.  The explicit ordered-tree expansion and the sign of each individual
  tree are in `CriticalCounting.Ising.Cycles.Trees`.
* "Positive envelope with edge weights `w`" is formalized for arbitrary weights `w` with
  `|t_e| ≤ w_e` (the paper's uniform envelope is a special case); the bound holds for every
  weighted multigraph and every induced residual, with no degree assumption.
-/

noncomputable section

open Finset PowerSeries

namespace CriticalCounting.Ising

/-! ### Coefficientwise domination of power series -/

/-- `CoeffDom f g`: `|[z^n] f| ≤ [z^n] g` for every `n` (so `g` has nonnegative coefficients). -/
def CoeffDom (f g : PowerSeries ℝ) : Prop := ∀ n, |coeff n f| ≤ coeff n g

namespace CoeffDom

variable {f g f' g' : PowerSeries ℝ}

lemma coeff_nonneg (h : CoeffDom f g) (n : ℕ) : 0 ≤ coeff n g := (abs_nonneg _).trans (h n)

lemma one : CoeffDom 1 1 := fun n => by
  rw [coeff_one]
  split_ifs <;> norm_num

lemma add (hf : CoeffDom f g) (hf' : CoeffDom f' g') : CoeffDom (f + f') (g + g') := fun n => by
  simp only [map_add]
  exact (abs_add_le _ _).trans (add_le_add (hf n) (hf' n))

lemma sum {ι : Type*} (s : Finset ι) {F G : ι → PowerSeries ℝ}
    (h : ∀ i ∈ s, CoeffDom (F i) (G i)) : CoeffDom (∑ i ∈ s, F i) (∑ i ∈ s, G i) := fun n => by
  simp only [map_sum]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi => h i hi n)

lemma mul (hf : CoeffDom f g) (hf' : CoeffDom f' g') : CoeffDom (f * f') (g * g') := fun n => by
  rw [coeff_mul, coeff_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun p _ => ?_)
  rw [abs_mul]
  exact mul_le_mul (hf _) (hf' _) (abs_nonneg _) (hf.coeff_nonneg _)

lemma C_mul {a b : ℝ} (hab : |a| ≤ b) (hf : CoeffDom f g) : CoeffDom (C a * f) (C b * g) :=
  fun n => by
  rw [coeff_C_mul, coeff_C_mul, abs_mul]
  exact mul_le_mul hab (hf n) (abs_nonneg _) ((abs_nonneg _).trans hab)

lemma X_mul (hf : CoeffDom f g) : CoeffDom (X * f) (X * g) := fun n => by
  cases n with
  | zero => simp
  | succ n =>
    rw [coeff_succ_X_mul, coeff_succ_X_mul]
    exact hf n

/-- **Inverting `1 + b`.** If `|[z^n] b| ≤ [z^n] P` and neither has a constant term, then
`|[z^n] (1 + b)⁻¹| ≤ [z^n] (1 − P)⁻¹` (term by term, `∑ (−b)^j` against `∑ P^j`). -/
lemma inv_one_add {b P : PowerSeries ℝ} (hb : CoeffDom b P) (hb0 : constantCoeff b = 0)
    (hP0 : constantCoeff P = 0) : CoeffDom (1 + b)⁻¹ (1 - P)⁻¹ := by
  have hq : (1 + b)⁻¹ = 1 - (1 + b)⁻¹ * b := by
    have : (1 + b)⁻¹ * (1 + b) = 1 := PowerSeries.inv_mul_cancel _ (by simp [hb0])
    linear_combination this
  have hQ : (1 - P)⁻¹ = 1 + (1 - P)⁻¹ * P := by
    have : (1 - P)⁻¹ * (1 - P) = 1 := PowerSeries.inv_mul_cancel _ (by simp [hP0])
    linear_combination this
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rw [hq, hQ, map_sub, map_add, coeff_mul, coeff_mul]
    have h1 : 0 ≤ coeff n (1 : PowerSeries ℝ) := by
      rw [coeff_one]
      split_ifs <;> norm_num
    calc |coeff n 1 - ∑ p ∈ antidiagonal n, coeff p.1 (1 + b)⁻¹ * coeff p.2 b|
        ≤ |coeff n (1 : PowerSeries ℝ)| +
            |∑ p ∈ antidiagonal n, coeff p.1 (1 + b)⁻¹ * coeff p.2 b| := by
          rw [sub_eq_add_neg, ← abs_neg (∑ p ∈ antidiagonal n, _)]
          exact abs_add_le _ _
      _ ≤ coeff n 1 + ∑ p ∈ antidiagonal n, coeff p.1 (1 - P)⁻¹ * coeff p.2 P := by
          rw [abs_of_nonneg h1]
          refine add_le_add le_rfl ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun p hp => ?_))
          rw [mem_antidiagonal] at hp
          rw [abs_mul]
          rcases Nat.eq_zero_or_pos p.2 with h | h
          · rw [h, coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply, hb0, hP0]
            simp
          · have := ih p.1 (by omega)
            exact mul_le_mul this (hb p.2) (abs_nonneg _) ((abs_nonneg _).trans this)

end CoeffDom

/-! ### Substituting `z ↦ −z` -/

lemma constantCoeff_rescale (a : ℝ) (f : PowerSeries ℝ) :
    constantCoeff (rescale a f) = constantCoeff f := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_rescale, pow_zero, one_mul,
    coeff_zero_eq_constantCoeff_apply]

lemma rescale_inv (a : ℝ) {f : PowerSeries ℝ} (hf : constantCoeff f ≠ 0) :
    rescale a f⁻¹ = (rescale a f)⁻¹ := by
  rw [PowerSeries.eq_inv_iff_mul_eq_one (by rwa [constantCoeff_rescale]), ← map_mul,
    PowerSeries.inv_mul_cancel _ hf, map_one]

lemma rescale_C (a r : ℝ) : rescale a (C r) = C r := by
  ext n
  rw [coeff_rescale, coeff_C]
  split_ifs with h
  · rw [h, pow_zero, one_mul]
  · rw [mul_zero]

lemma coeff_neg_rescale_neg_one (f : PowerSeries ℝ) (n : ℕ) :
    coeff n (-(rescale (-1) f)) = (-1) ^ (n + 1) * coeff n f := by
  rw [map_neg, coeff_rescale, pow_succ]
  ring

namespace WeightedMultigraph

variable {V E : Type*} (H : WeightedMultigraph V E)

/-- The same multigraph with the edge parameters replaced by `w`. -/
def withParams (w : E → ℝ) : WeightedMultigraph V E := ⟨H.fst, H.snd, w⟩

@[simp] lemma withParams_t (w : E → ℝ) : (H.withParams w).t = w := rfl

lemma withParams_self : H.withParams H.t = H := rfl

variable [Fintype V] [DecidableEq V] [Fintype E]

omit [Fintype V] [Fintype E] in
lemma support_withParams (w : E → ℝ) (C : Finset E) :
    (H.withParams w).support C = H.support C := rfl

lemma polymersThrough_withParams (w : E → ℝ) (x : V) (U : Finset V) :
    (H.withParams w).polymersThrough x U = H.polymersThrough x U := rfl

/-- The stack products are dominated by the sign-flipped envelope stack products, provided the
factors are. -/
lemma coeffDom_stackProd (w : E → ℝ) (W : Finset V) (l : List V)
    (h : ∀ W' ⊆ W, ∀ c, CoeffDom (H.Bser W' c) (-(rescale (-1) ((H.withParams w).Bser W' c)))) :
    CoeffDom (H.stackProd W l) (rescale (-1) ((H.withParams w).stackProd W l)) := by
  induction l generalizing W with
  | nil => simpa using CoeffDom.one
  | cons c cs ih =>
    rw [stackProd_cons, stackProd_cons, map_mul,
      rescale_inv _ ((H.withParams w).constantCoeff_one_add_Bser_ne_zero W c), map_add, map_one,
      show (1 : PowerSeries ℝ) + rescale (-1) ((H.withParams w).Bser W c) =
        1 - -(rescale (-1) ((H.withParams w).Bser W c)) by ring]
    refine CoeffDom.mul (CoeffDom.inv_one_add (h W subset_rfl c) ?_ ?_)
      (ih _ fun W' hW' c' => h W' (hW'.trans (erase_subset _ _)) c')
    · rw [← coeff_zero_eq_constantCoeff_apply, coeff_Bser_zero]
    · rw [map_neg, constantCoeff_rescale, ← coeff_zero_eq_constantCoeff_apply, coeff_Bser_zero,
        neg_zero]

/-- **Positive envelope, series form.** If `|t_e| ≤ w_e` for all edges, then for every residual
`U` and root `x`, `|[z^n] B_U(x; t)| ≤ [z^n] (−B_U(x; w)(−z))` for all `n`. -/
theorem coeffDom_Bser (w : E → ℝ) (hw : ∀ e, |H.t e| ≤ w e) (U : Finset V) (x : V) :
    CoeffDom (H.Bser U x) (-(rescale (-1) ((H.withParams w).Bser U x))) := by
  induction U using Finset.strongInduction generalizing x with
  | _ U ih =>
    have hord : ∀ C ∈ H.polymersThrough x U,
        ((H.support C).erase x).toList.toFinset = (H.support C).erase x :=
      fun C _ => toList_toFinset _
    rw [H.Bser_eq_sum_stackProd x U _ hord, (H.withParams w).Bser_eq_sum_stackProd x U _ hord,
      polymersThrough_withParams, map_mul, rescale_neg_one_X, neg_mul, neg_neg, map_sum]
    refine CoeffDom.X_mul (CoeffDom.sum _ fun C hC => ?_)
    rw [map_mul, rescale_C]
    refine CoeffDom.C_mul ?_ (H.coeffDom_stackProd w _ _ fun W' hW' c => ?_)
    · rw [abs_prod]
      exact prod_le_prod₀ (fun e _ => abs_nonneg _) (fun e _ => hw e)
    · have hCU := mem_polymersThrough.1 hC
      have hxU : x ∈ U := subset_inside_iff.1 hCU.1 hCU.2.2.1
      exact ih W' (Finset.ssubset_of_subset_of_ssubset hW' (erase_ssubset hxU)) c

/-- **Positive envelope.** If `|t_e| ≤ w_e` for all edges, then for every residual `U`, root `x`
and `k`: `|[z^k] B_U(x; t)| ≤ (−1)^{k+1} [z^k] B_U(x; w)`. -/
theorem abs_coeff_Bser_le (w : E → ℝ) (hw : ∀ e, |H.t e| ≤ w e) (U : Finset V) (x : V)
    (k : ℕ) :
    |coeff k (H.Bser U x)| ≤ (-1) ^ (k + 1) * coeff k ((H.withParams w).Bser U x) := by
  have := H.coeffDom_Bser w hw U x k
  rwa [coeff_neg_rescale_neg_one] at this

/-- **Sign claim.** For nonnegative parameters, `[z^k] B_U(x)` has sign `(−1)^{k−1}`:
`(−1)^{k+1} [z^k] B_U(x) ≥ 0` for every `k` (for `k = 0` the coefficient is `0`). -/
theorem neg_one_pow_mul_coeff_Bser_nonneg (ht : ∀ e, 0 ≤ H.t e) (U : Finset V) (x : V)
    (k : ℕ) : 0 ≤ (-1) ^ (k + 1) * coeff k (H.Bser U x) := by
  have := H.abs_coeff_Bser_le H.t (fun e => (abs_of_nonneg (ht e)).le) U x k
  rw [withParams_self] at this
  exact (abs_nonneg _).trans this

/-- For nonnegative parameters, the absolute values of the coefficients are given by the
alternating signs: `|[z^k] B_U(x)| = (−1)^{k+1} [z^k] B_U(x)`. -/
theorem abs_coeff_Bser_eq (ht : ∀ e, 0 ≤ H.t e) (U : Finset V) (x : V) (k : ℕ) :
    |coeff k (H.Bser U x)| = (-1) ^ (k + 1) * coeff k (H.Bser U x) := by
  have h := H.neg_one_pow_mul_coeff_Bser_nonneg ht U x k
  rcases neg_one_pow_eq_or ℝ (k + 1) with hs | hs
  · rw [hs, one_mul] at h ⊢
    exact abs_of_nonneg h
  · rw [hs, neg_one_mul] at h ⊢
    exact abs_of_nonpos (by linarith)

end WeightedMultigraph

end CriticalCounting.Ising
