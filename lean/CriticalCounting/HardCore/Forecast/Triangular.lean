import Mathlib.Logic.Function.DependsOn
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FieldSimp

/-!
# Hard-core Appendix E: exact triangular algebra

Activation sets are finite subsets of word types. The internal activation
coordinates share one draw, and `∂_Q` is only used with `Q` disjoint from `T` (it
vanishes otherwise). The paper's external word, a fresh independent draw even when
its type is already active, is not modelled here. Each plus row only uses inputs
from subsets; cardinality truncation has no boundary term (at the level of single
outputs, `plus_truncated`). Symbols are real-valued; part (II) of the paper needs
complex symbols. The result is finite algebra, not the minus (adjoint) lift, the
two-sign stack bound, the erasure-indicator bound, the order induction, the physical
column bound or the forecast theorem.

Contributed through the Dot helper handoff triangular-20261213; rechecked here.
-/

noncomputable section

namespace CriticalCounting.Triangular

open Finset

variable {ι X : Type*} [DecidableEq ι]

/-- The mixed activation difference, evaluated on a common draw. -/
def diff (f : Finset ι → X → ℝ) (Q T : Finset ι) (x : X) : ℝ :=
  ∑ I ∈ Q.powerset, (-1 : ℝ) ^ (Q.card - I.card) * f (T ∪ I) x

@[simp] theorem diff_empty (f : Finset ι → X → ℝ) (T : Finset ι) (x : X) :
    diff f ∅ T x = f T x := by simp [diff]

theorem diff_insert (f : Finset ι → X → ℝ) {a : ι} {Q : Finset ι}
    (ha : a ∉ Q) (T : Finset ι) (x : X) :
    diff f (insert a Q) T x = diff f Q (insert a T) x - diff f Q T x := by
  unfold diff
  rw [sum_powerset_insert ha, ← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun I hI => ?_
  have hsub := mem_powerset.mp hI
  have hi := notMem_mono hsub ha
  have hcard := card_le_card hsub
  have h : (insert a Q).card - I.card = Q.card - I.card + 1 := by
    rw [card_insert_of_notMem ha]; omega
  rw [h, pow_succ, card_insert_of_notMem ha, card_insert_of_notMem hi,
    Nat.add_sub_add_right, union_insert, insert_union]
  ring

/-- Boolean-lattice inversion with arbitrary prior T. -/
theorem sum_diff (f : Finset ι → X → ℝ) (A T : Finset ι) (x : X) :
    ∑ I ∈ A.powerset, diff f I T x = f (T ∪ A) x := by
  induction A using Finset.induction_on generalizing T with
  | empty => simp
  | @insert a A ha ih =>
    rw [sum_powerset_insert ha, ← sum_add_distrib, union_insert, ← insert_union, ← ih]
    refine sum_congr rfl fun I hI => ?_
    rw [diff_insert f (notMem_mono (mem_powerset.mp hI) ha)]
    ring

/-- Product rule: f is evaluated after retaining the input words I; g is
differenced at the original prior T. -/
theorem diff_mul (f g : Finset ι → X → ℝ) (A T : Finset ι) (x : X) :
    diff (f * g) A T x =
      ∑ I ∈ A.powerset, diff f (A \ I) (T ∪ I) x * diff g I T x := by
  induction A using Finset.induction_on generalizing T with
  | empty => simp
  | @insert a A ha ih =>
    rw [diff_insert _ ha, ih, ih, sum_powerset_insert ha,
      ← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun I hI => ?_
    have hi := notMem_mono (mem_powerset.mp hI) ha
    rw [insert_sdiff_of_notMem A hi, insert_sdiff_insert, sdiff_insert_of_notMem ha,
      diff_insert f (notMem_mono sdiff_subset ha), diff_insert g hi, union_insert, insert_union]
    ring

/-- The weighted forward transform of Appendix E. -/
def forward (c : ℕ → ℝ) (g : Finset ι → X → ℝ) (A : Finset ι) (x : X) : ℝ :=
  c A.card * diff g A ∅ x

/-- Its inverse on transformed entries. -/
def backward (c : ℕ → ℝ) (u : Finset ι → X → ℝ) (A : Finset ι) (x : X) : ℝ :=
  ∑ T ∈ A.powerset, u T x / c T.card

variable {c : ℕ → ℝ}

theorem backward_forward (hc : ∀ k, c k ≠ 0) (g : Finset ι → X → ℝ) :
    backward c (forward c g) = g := by
  funext A x
  unfold backward forward
  simp only [mul_div_cancel_left₀ _ (hc _)]
  simpa only [empty_union] using sum_diff g A ∅ x

theorem backward_injective (hc : ∀ k, c k ≠ 0) :
    Function.Injective (backward (ι := ι) (X := X) c) := by
  intro u v huv
  funext A x
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    have h := congrFun (congrFun huv A) x
    have hA : A ∈ A.powerset := mem_powerset.mpr (Subset.refl _)
    unfold backward at h
    rw [← add_sum_erase _ _ hA, ← add_sum_erase _ (fun T => v T x / c T.card) hA] at h
    have he : (∑ T ∈ A.powerset.erase A, u T x / c T.card) =
        ∑ T ∈ A.powerset.erase A, v T x / c T.card := by
      refine sum_congr rfl fun T hT => ?_
      obtain ⟨hne, hm⟩ := mem_erase.mp hT
      rw [ih T (Finset.ssubset_iff_subset_ne.mpr ⟨mem_powerset.mp hm, hne⟩)]
    rw [he] at h
    exact (div_left_inj' (hc _)).mp (add_right_cancel h)

theorem forward_backward (hc : ∀ k, c k ≠ 0) (u : Finset ι → X → ℝ) :
    forward c (backward c u) = u :=
  backward_injective hc (backward_forward hc (backward c u))

/-- Coefficient for the inclusion T ⊆ A; elsewhere there is no block. -/
def coeff (c : ℕ → ℝ) (f : Finset ι → X → ℝ) (A T : Finset ι) (x : X) : ℝ :=
  c A.card / c T.card * diff f (A \ T) T x

/-- Lifted plus operator. -/
def plus (c : ℕ → ℝ) (f u : Finset ι → X → ℝ) (A : Finset ι) (x : X) : ℝ :=
  ∑ T ∈ A.powerset, coeff c f A T x * u T x

theorem plus_forward (hc : ∀ k, c k ≠ 0) (f g : Finset ι → X → ℝ) :
    plus c f (forward c g) = forward c (f * g) := by
  funext A x
  unfold plus coeff forward
  rw [diff_mul, mul_sum]
  refine sum_congr rfl fun T _ => ?_
  rw [empty_union]
  have h := hc T.card
  field_simp

theorem plus_conjugate (hc : ∀ k, c k ≠ 0) (f u : Finset ι → X → ℝ) :
    plus c f u = forward c (f * backward c u) := by
  simpa only [forward_backward hc] using plus_forward hc f (backward c u)

theorem plus_mul (hc : ∀ k, c k ≠ 0) (f g u : Finset ι → X → ℝ) :
    plus c (f * g) u = plus c f (plus c g u) := by
  simp only [plus_conjugate hc, backward_forward hc, mul_assoc]

theorem coeff_diag (hc : ∀ k, c k ≠ 0) (f : Finset ι → X → ℝ) (A : Finset ι) (x : X) :
    coeff c f A A x = f A x := by
  simp [coeff, div_self (hc _)]

theorem plus_sub_diag (hc : ∀ k, c k ≠ 0) (f u : Finset ι → X → ℝ)
    (A : Finset ι) (x : X) :
    plus c f u A x - f A x * u A x =
      ∑ T ∈ A.powerset.erase A, coeff c f A T x * u T x := by
  unfold plus
  rw [← add_sum_erase _ _ (mem_powerset.mpr (Subset.refl A)), coeff_diag hc]
  ring

/-- Restriction to a cardinality cutoff changes no surviving output. -/
theorem plus_truncated {s : ℕ} (f : Finset ι → X → ℝ)
    {u v : Finset ι → X → ℝ} (huv : ∀ T : Finset ι, T.card ≤ s → u T = v T)
    {A : Finset ι} (hA : A.card ≤ s) : plus c f u A = plus c f v A := by
  funext x
  refine sum_congr rfl fun T hT => ?_
  rw [huv T ((card_le_card (mem_powerset.mp hT)).trans hA)]

section Words

variable {Ω : ι → Type*}

/-- A vector in the direct sum of word spaces, represented by cylinder functions. -/
def Scoped (u : Finset ι → (∀ i, Ω i) → ℝ) : Prop :=
  ∀ T, DependsOn (u T) (↑T : Set ι)

variable {f u : Finset ι → (∀ i, Ω i) → ℝ}

theorem Scoped.diff (hf : Scoped f) (Q T : Finset ι) :
    DependsOn (Triangular.diff f Q T) (↑(T ∪ Q) : Set ι) := by
  intro x y h
  refine sum_congr rfl fun I hI => ?_
  have hsub : T ∪ I ⊆ T ∪ Q := union_subset_union (Subset.refl T) (mem_powerset.mp hI)
  rw [hf (T ∪ I) (fun i hi => h i (hsub hi))]

theorem Scoped.forward (hf : Scoped f) : Scoped (Triangular.forward c f) := by
  intro A x y h
  unfold Triangular.forward
  rw [hf.diff A ∅ (fun i hi => h i (by simpa only [empty_union] using hi))]

omit [DecidableEq ι] in
theorem Scoped.backward (hu : Scoped u) : Scoped (Triangular.backward c u) := by
  intro A x y h
  refine sum_congr rfl fun T hT => ?_
  rw [hu T (fun i hi => h i (mem_powerset.mp hT hi))]

theorem Scoped.coeff (hf : Scoped f) {A T : Finset ι} (hT : T ⊆ A) :
    DependsOn (Triangular.coeff c f A T) (↑A : Set ι) := by
  intro x y h
  have hs : T ∪ (A \ T) ⊆ A := union_subset hT sdiff_subset
  unfold Triangular.coeff
  rw [hf.diff (A \ T) T (fun i hi => h i (hs hi))]

theorem Scoped.plus (hf : Scoped f) (hu : Scoped u) : Scoped (Triangular.plus c f u) := by
  intro A x y h
  refine sum_congr rfl fun T hT => ?_
  have hs := mem_powerset.mp hT
  rw [hf.coeff (c := c) hs h, hu T (fun i hi => h i (hs hi))]

end Words

/-- Appendix E normalization. -/
def weight (α : ℝ) (k : ℕ) : ℝ := α ^ k / Real.sqrt (Nat.factorial k : ℝ)

theorem weight_pos {α : ℝ} (hα : 0 < α) (k : ℕ) : 0 < weight α k := by
  unfold weight
  exact div_pos (pow_pos hα _) (Real.sqrt_pos.mpr (by exact_mod_cast Nat.factorial_pos k))

theorem weight_sq (α : ℝ) (k : ℕ) :
    weight α k ^ 2 = (α ^ k) ^ 2 / (Nat.factorial k : ℝ) := by
  rw [weight, div_pow, Real.sq_sqrt (Nat.cast_nonneg _)]

/-- Exactly cancels the number of inputs on the k-th off-diagonal. -/
theorem weight_ratio_sq {α : ℝ} (hα : 0 < α) (t k : ℕ) :
    (weight α (t+k) / weight α t) ^ 2 * ((t+k).choose k : ℝ) = weight α k ^ 2 := by
  have hfac : (((t+k).choose k : ℝ) * Nat.factorial t * Nat.factorial k) =
      (Nat.factorial (t+k) : ℝ) := by
    exact_mod_cast Nat.add_choose_mul_factorial_mul_factorial t k
  have hn : (α ^ t : ℝ) ≠ 0 := (pow_pos hα _).ne'
  have ht : (Nat.factorial t : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos t).ne'
  have hk : (Nat.factorial k : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos k).ne'
  have hb : ((t+k).choose k : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (Nat.le_add_left k t)).ne'
  rw [div_pow, weight_sq, weight_sq, weight_sq, pow_add, ← hfac]
  field_simp

theorem weight_ratio {α : ℝ} (hα : 0 < α) (t k : ℕ) :
    weight α (t+k) / weight α t =
      weight α k / Real.sqrt ((t+k).choose k : ℝ) := by
  have hb : 0 < ((t+k).choose k : ℝ) := by
    exact_mod_cast Nat.choose_pos (Nat.le_add_left k t)
  have hh : 0 ≤ weight α (t+k) / weight α t :=
    (div_pos (weight_pos hα _) (weight_pos hα _)).le
  rw [eq_div_iff (Real.sqrt_pos.mpr hb).ne']
  calc
    _ = Real.sqrt ((weight α (t+k) / weight α t)^2 * ((t+k).choose k : ℝ)) := by
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hh]
    _ = _ := by rw [weight_ratio_sq hα, Real.sqrt_sq (weight_pos hα _).le]

end CriticalCounting.Triangular

