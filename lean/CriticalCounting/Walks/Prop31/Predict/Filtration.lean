import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Logic.Equiv.Defs
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Finite filtered probability spaces (framework for §9.2 of the walks paper)

Paper (*Critical Ising and hard-core counting by compressing walks*, §9.2):

> In these estimates and the next paragraph, first work on the unconditioned raw walk for fixed `p`
> and word type, stopping at internal failure. Take unions over deterministic starting and ending
> times before paying the density `e^{2L²}`. In particular predictions never condition on future
> legality or the prescribed terminal dart.

Blueprint B4, "Probability space for B4.2.9–B4.2.11": `Ω_j := Word d ℓ_j` with the raw weight
`d^{−ℓ_j}` (uniform slots), filtration `ℱ_t` = slots `j_0..j_{t−1}`; all conditional expectations are
under the raw weight.

## Contents

* `FinFilt Ω`: a finite probability space with everywhere positive weights `p` and a filtration
  given by equivalence relations `same t` ("same information up to time `t`"), finer as `t` grows.
* `Meas t f`: `f` is `ℱ_t`-measurable (constant on the classes of `same t`), any codomain.
* `E f = Σ_ω p(ω) f(ω)`, `prob A`, Markov's inequality `markov`, union bound `prob_exists_le`.
* `condE t f`: the conditional expectation (average over the class of `ω`), with
  `E_mul_condE` (`E[g · E[f|ℱ_t]] = E[g f]` for `ℱ_t`-measurable `g`), measurability, monotonicity
  on classes, and `condE_mul_left` (pulling out an `ℱ_t`-measurable factor).
* `IsStop τ`: stopping times (`{τ ≤ t} ∈ ℱ_t`).
* **Khasminskii moment bound** `khas_moment`: if `c_t ≥ 0` is adapted and the predicted remaining
  sum `E[Σ_{t' ≥ t} c_{t'} | ℱ_t] ≤ M` for every `t` (stated with test functions), then
  `E[(Σ_t c_t)^k] ≤ k! M^k`; hence `khas_tail`: `P(Σ_t c_t > 2kM) ≤ 2^{−k}`. This is the
  "Markov restarts" of the paper (the restart argument with conditional probability `≤ 1/2` per
  round gives the same geometric tail).
* `wordFilt d T`: the raw word space `Fin T → Fin d` (`= Walks.HardCore.Word d T`) with uniform weight
  `d^{−T}` and the prefix filtration; `word_mart`: a centred slot functional
  `φ_{w_t}(w) − (1/d) Σ_j φ_j(w)` of `ℱ_t`-measurable `φ_j` is a martingale difference
  ("under the raw law `j_t` is uniform given `ℱ_t`, which is all that is used", B4.2.10).

## Deviations

* Conditional expectations are characterised by test functions rather than `MeasureTheory.condexp`;
  everything is a finite sum. Weights are assumed strictly positive (true for the raw word space), so
  conditional expectations are determined pointwise.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset

namespace CriticalCounting.Walks.Prop31.Predict

/-- A finite probability space (positive weights summing to one) with a filtration given by
equivalence relations `same t`, finer as `t` grows. -/
structure FinFilt (Ω : Type*) [Fintype Ω] where
  p : Ω → ℝ
  p_pos : ∀ ω, 0 < p ω
  sum_p : ∑ ω, p ω = 1
  same : ℕ → Ω → Ω → Prop
  same_refl : ∀ t ω, same t ω ω
  same_symm : ∀ t ω ω', same t ω ω' → same t ω' ω
  same_trans : ∀ t ω ω' ω'', same t ω ω' → same t ω' ω'' → same t ω ω''
  same_mono : ∀ s t ω ω', s ≤ t → same t ω ω' → same s ω ω'

namespace FinFilt

variable {Ω : Type*} [Fintype Ω] (F : FinFilt Ω)

/-! ### Measurability -/

/-- `f` is `ℱ_t`-measurable: constant on the classes of `same t`. -/
def Meas {β : Type*} (t : ℕ) (f : Ω → β) : Prop := ∀ ω ω', F.same t ω ω' → f ω = f ω'

variable {F}

lemma Meas.mono {β : Type*} {s t : ℕ} {f : Ω → β} (h : F.Meas s f) (hst : s ≤ t) :
    F.Meas t f :=
  fun ω ω' h' => h ω ω' (F.same_mono s t ω ω' hst h')

lemma meas_const {β : Type*} (t : ℕ) (b : β) : F.Meas t (fun _ => b) := fun _ _ _ => rfl

lemma Meas.comp {β γ : Type*} {t : ℕ} {f : Ω → β} (h : F.Meas t f) (φ : β → γ) :
    F.Meas t (fun ω => φ (f ω)) :=
  fun ω ω' h' => congrArg φ (h ω ω' h')

lemma Meas.comp₂ {β γ δ : Type*} {t : ℕ} {f : Ω → β} {g : Ω → γ} (hf : F.Meas t f)
    (hg : F.Meas t g) (φ : β → γ → δ) : F.Meas t (fun ω => φ (f ω) (g ω)) :=
  fun ω ω' h' => by simp only [hf ω ω' h', hg ω ω' h']

lemma Meas.mul {t : ℕ} {f g : Ω → ℝ} (hf : F.Meas t f) (hg : F.Meas t g) :
    F.Meas t (fun ω => f ω * g ω) := hf.comp₂ hg (· * ·)

lemma meas_sum {β ι : Type*} [AddCommMonoid β] {t : ℕ} (s : Finset ι) {f : ι → Ω → β}
    (h : ∀ i ∈ s, F.Meas t (f i)) : F.Meas t (fun ω => ∑ i ∈ s, f i ω) :=
  fun ω ω' h' => sum_congr rfl fun i hi => h i hi ω ω' h'

lemma meas_ite {β : Type*} {t : ℕ} {P : Ω → Prop} [DecidablePred P]
    (hP : ∀ ω ω', F.same t ω ω' → (P ω ↔ P ω')) {f g : Ω → β} (hf : F.Meas t f)
    (hg : F.Meas t g) : F.Meas t (fun ω => if P ω then f ω else g ω) := by
  intro ω ω' h'
  simp only
  by_cases hp : P ω
  · rw [if_pos hp, if_pos ((hP ω ω' h').1 hp), hf ω ω' h']
  · rw [if_neg hp, if_neg (fun h => hp ((hP ω ω' h').2 h)), hg ω ω' h']

variable (F)

/-! ### Expectations and probabilities -/

/-- The expectation `E f = Σ_ω p(ω) f(ω)`. -/
def E (f : Ω → ℝ) : ℝ := ∑ ω, F.p ω * f ω

open Classical in
/-- The probability of an event. -/
def prob (A : Ω → Prop) : ℝ := ∑ ω, if A ω then F.p ω else 0

variable {F}

lemma E_mono {f g : Ω → ℝ} (h : ∀ ω, f ω ≤ g ω) : F.E f ≤ F.E g :=
  sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (h ω) (F.p_pos ω).le

lemma E_nonneg {f : Ω → ℝ} (h : ∀ ω, 0 ≤ f ω) : 0 ≤ F.E f :=
  sum_nonneg fun ω _ => mul_nonneg (F.p_pos ω).le (h ω)

lemma E_add (f g : Ω → ℝ) : F.E (fun ω => f ω + g ω) = F.E f + F.E g := by
  unfold E; rw [← sum_add_distrib]; exact sum_congr rfl fun _ _ => by ring

lemma E_const_mul (c : ℝ) (f : Ω → ℝ) : F.E (fun ω => c * f ω) = c * F.E f := by
  unfold E; rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring

lemma E_sum {ι : Type*} (s : Finset ι) (f : ι → Ω → ℝ) :
    F.E (fun ω => ∑ i ∈ s, f i ω) = ∑ i ∈ s, F.E (f i) := by
  unfold E; simp_rw [mul_sum]; exact sum_comm

lemma E_one : F.E (fun _ => 1) = 1 := by simp [E, F.sum_p]

lemma E_const (c : ℝ) : F.E (fun _ => c) = c := by
  have := E_const_mul (F := F) c (fun _ => 1); simp only [mul_one] at this; rw [this, E_one, mul_one]

lemma eq_zero_of_E_nonpos {f : Ω → ℝ} (h0 : ∀ ω, 0 ≤ f ω) (h : F.E f ≤ 0) (ω : Ω) :
    f ω = 0 := by
  have hs : ∑ ω, F.p ω * f ω = 0 :=
    le_antisymm h (sum_nonneg fun ω _ => mul_nonneg (F.p_pos ω).le (h0 ω))
  have := (sum_eq_zero_iff_of_nonneg fun ω _ => mul_nonneg (F.p_pos ω).le (h0 ω)).1 hs ω
    (mem_univ _)
  exact (mul_eq_zero.1 this).resolve_left (F.p_pos ω).ne'

open Classical in
lemma prob_eq_E (A : Ω → Prop) : F.prob A = F.E (fun ω => if A ω then 1 else 0) := by
  unfold prob E
  exact sum_congr rfl fun ω _ => by by_cases h : A ω <;> simp [h]

lemma prob_nonneg (A : Ω → Prop) : 0 ≤ F.prob A := by
  classical
  rw [prob_eq_E]; exact E_nonneg fun ω => by split_ifs <;> norm_num

lemma prob_mono {A B : Ω → Prop} (h : ∀ ω, A ω → B ω) : F.prob A ≤ F.prob B := by
  classical
  rw [prob_eq_E, prob_eq_E]
  refine E_mono fun ω => ?_
  by_cases ha : A ω
  · rw [if_pos ha, if_pos (h ω ha)]
  · rw [if_neg ha]; split_ifs <;> norm_num

lemma prob_of_forall_not {A : Ω → Prop} (h : ∀ ω, ¬ A ω) : F.prob A = 0 := by
  classical
  unfold prob; exact sum_eq_zero fun ω _ => if_neg (h ω)

/-- Union bound over a finite family. -/
lemma prob_exists_le {ι : Type*} (s : Finset ι) (A : ι → Ω → Prop) :
    F.prob (fun ω => ∃ i ∈ s, A i ω) ≤ ∑ i ∈ s, F.prob (A i) := by
  classical
  simp_rw [prob_eq_E]
  rw [← E_sum]
  refine E_mono fun ω => ?_
  split_ifs with h
  · obtain ⟨i, hi, hA⟩ := h
    calc (1 : ℝ) = if A i ω then 1 else 0 := by rw [if_pos hA]
      _ ≤ ∑ j ∈ s, if A j ω then (1 : ℝ) else 0 :=
        single_le_sum (f := fun j => if A j ω then (1 : ℝ) else 0)
          (fun j _ => by split_ifs <;> norm_num) hi
  · exact sum_nonneg fun j _ => by split_ifs <;> norm_num

/-- Markov's inequality. -/
lemma markov {f : Ω → ℝ} (hf : ∀ ω, 0 ≤ f ω) {x : ℝ} (hx : 0 < x) :
    F.prob (fun ω => x < f ω) ≤ F.E f / x := by
  classical
  rw [prob_eq_E, le_div_iff₀ hx, mul_comm, ← E_const_mul]
  refine E_mono fun ω => ?_
  split_ifs with h
  · linarith
  · rw [mul_zero]; exact hf ω

/-! ### Conditional expectation -/

variable (F)

open Classical in
/-- The mass of the class of `ω` at time `t`. -/
def mass (t : ℕ) (ω : Ω) : ℝ := ∑ ω', if F.same t ω ω' then F.p ω' else 0

open Classical in
/-- The conditional expectation `E[f | ℱ_t](ω)`: the `p`-average of `f` over the class of `ω`. -/
def condE (t : ℕ) (f : Ω → ℝ) (ω : Ω) : ℝ :=
  (∑ ω', if F.same t ω ω' then F.p ω' * f ω' else 0) / F.mass t ω

variable {F}

lemma mass_pos (t : ℕ) (ω : Ω) : 0 < F.mass t ω := by
  classical
  unfold mass
  calc 0 < F.p ω := F.p_pos ω
    _ = if F.same t ω ω then F.p ω else 0 := by rw [if_pos (F.same_refl t ω)]
    _ ≤ _ := single_le_sum (f := fun ω' => if F.same t ω ω' then F.p ω' else 0)
        (fun ω' _ => by split_ifs <;> [exact (F.p_pos ω').le; exact le_rfl]) (mem_univ ω)

lemma same_iff_of_same {t : ℕ} {ω ω₁ : Ω} (h : F.same t ω ω₁) (ω' : Ω) :
    F.same t ω ω' ↔ F.same t ω₁ ω' :=
  ⟨fun h' => F.same_trans t _ _ _ (F.same_symm t _ _ h) h',
    fun h' => F.same_trans t _ _ _ h h'⟩

lemma condE_meas (t : ℕ) (f : Ω → ℝ) : F.Meas t (F.condE t f) := by
  classical
  intro ω ω₁ h
  unfold condE mass
  simp_rw [same_iff_of_same h]

lemma mass_congr {t : ℕ} {ω ω₁ : Ω} (h : F.same t ω ω₁) : F.mass t ω = F.mass t ω₁ := by
  classical
  unfold mass
  simp_rw [same_iff_of_same h]

/-- `E[g · E[f|ℱ_t]] = E[g · f]` for `ℱ_t`-measurable `g`. -/
theorem E_mul_condE {t : ℕ} {g : Ω → ℝ} (hg : F.Meas t g) (f : Ω → ℝ) :
    F.E (fun ω => g ω * F.condE t f ω) = F.E (fun ω => g ω * f ω) := by
  classical
  unfold E condE
  have key : ∀ ω, F.p ω * (g ω * ((∑ ω', if F.same t ω ω' then F.p ω' * f ω' else 0) /
      F.mass t ω)) = ∑ ω', if F.same t ω ω' then
        F.p ω * (F.p ω' * g ω' * f ω' / F.mass t ω') else 0 := by
    intro ω
    rw [div_eq_mul_inv, sum_mul, mul_sum, mul_sum]
    refine sum_congr rfl fun ω' _ => ?_
    split_ifs with h
    · rw [hg ω ω' h, mass_congr h]; ring
    · simp
  rw [sum_congr rfl fun ω _ => key ω, sum_comm]
  refine sum_congr rfl fun ω' _ => ?_
  have hm : (∑ ω, if F.same t ω ω' then F.p ω else 0) = F.mass t ω' := by
    unfold mass
    refine sum_congr rfl fun ω _ => ?_
    by_cases h : F.same t ω ω'
    · rw [if_pos h, if_pos (F.same_symm t _ _ h)]
    · rw [if_neg h, if_neg (fun h' => h (F.same_symm t _ _ h'))]
  have hX : (∑ ω, if F.same t ω ω' then F.p ω * (F.p ω' * g ω' * f ω' / F.mass t ω') else 0)
      = (∑ ω, if F.same t ω ω' then F.p ω else 0) * (F.p ω' * g ω' * f ω' / F.mass t ω') := by
    rw [sum_mul]
    exact sum_congr rfl fun ω _ => by split_ifs <;> simp
  rw [hX, hm]
  field_simp [(mass_pos t ω').ne']

lemma condE_le_of_fiber {t : ℕ} {ω : Ω} {f g : Ω → ℝ}
    (h : ∀ ω', F.same t ω ω' → f ω' ≤ g ω') : F.condE t f ω ≤ F.condE t g ω := by
  classical
  unfold condE
  refine div_le_div_of_nonneg_right (sum_le_sum fun ω' _ => ?_) (mass_pos t ω).le
  split_ifs with h'
  · exact mul_le_mul_of_nonneg_left (h ω' h') (F.p_pos ω').le
  · exact le_rfl

/-- Pulling out an `ℱ_t`-measurable factor. -/
lemma condE_mul_left {t : ℕ} {h : Ω → ℝ} (hh : F.Meas t h) (f : Ω → ℝ) (ω : Ω) :
    F.condE t (fun ω' => h ω' * f ω') ω = h ω * F.condE t f ω := by
  classical
  unfold condE
  rw [mul_div_assoc', mul_sum]
  congr 1
  refine sum_congr rfl fun ω' _ => ?_
  split_ifs with h'
  · rw [hh ω ω' h']; ring
  · simp

lemma condE_const (t : ℕ) (c : ℝ) (ω : Ω) : F.condE t (fun _ => c) ω = c := by
  classical
  unfold condE
  have : (∑ ω', if F.same t ω ω' then F.p ω' * c else 0) = c * F.mass t ω := by
    unfold mass; rw [mul_sum]
    exact sum_congr rfl fun ω' _ => by split_ifs <;> simp [mul_comm]
  rw [this, mul_div_assoc, div_self (mass_pos t ω).ne', mul_one]

lemma le_condE_of_fiber {t : ℕ} {ω : Ω} {f : Ω → ℝ} {c : ℝ}
    (h : ∀ ω', F.same t ω ω' → c ≤ f ω') : c ≤ F.condE t f ω := by
  have := condE_le_of_fiber (F := F) (f := fun _ => c) (g := f) h
  rwa [condE_const] at this

lemma condE_nonneg {t : ℕ} {f : Ω → ℝ} (h : ∀ ω, 0 ≤ f ω) (ω : Ω) : 0 ≤ F.condE t f ω :=
  le_condE_of_fiber fun ω' _ => h ω'

/-! ### Stopping times -/

variable (F) in
/-- A stopping time: `{τ ≤ t}` is `ℱ_t`-measurable for every `t`. -/
def IsStop (τ : Ω → ℕ) : Prop := ∀ t ω ω', F.same t ω ω' → (τ ω ≤ t ↔ τ ω' ≤ t)

lemma IsStop.lt_iff {τ : Ω → ℕ} (hτ : F.IsStop τ) {t : ℕ} {ω ω' : Ω} (h : F.same t ω ω') :
    t < τ ω ↔ t < τ ω' := by
  rw [← not_le, ← not_le, hτ t ω ω' h]

/-! ### Khasminskii's moment bound ("Markov restarts") -/

/-- `a^{k+1} − b^{k+1} ≤ (k+1)(a − b) a^k` for `0 ≤ b ≤ a`. -/
lemma pow_succ_sub_pow_succ_le {a b : ℝ} (hb : 0 ≤ b) (hab : b ≤ a) (k : ℕ) :
    a ^ (k + 1) - b ^ (k + 1) ≤ (k + 1) * (a - b) * a ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have ha : 0 ≤ a := hb.trans hab
    have h1 : b ^ (k + 1) ≤ a ^ (k + 1) := pow_le_pow_left₀ hb hab _
    have e : a ^ (k + 1 + 1) - b ^ (k + 1 + 1) =
        a * (a ^ (k + 1) - b ^ (k + 1)) + b ^ (k + 1) * (a - b) := by ring
    rw [e]
    calc a * (a ^ (k + 1) - b ^ (k + 1)) + b ^ (k + 1) * (a - b)
        ≤ a * ((k + 1) * (a - b) * a ^ k) + a ^ (k + 1) * (a - b) :=
          add_le_add (mul_le_mul_of_nonneg_left ih ha)
            (mul_le_mul_of_nonneg_right h1 (by linarith))
      _ = _ := by push_cast; ring

/-- The remaining sum `Σ_{t ≤ t' < T} c_{t'}`. -/
def rem (c : ℕ → Ω → ℝ) (T t : ℕ) (ω : Ω) : ℝ := ∑ t' ∈ Ico t T, c t' ω

lemma rem_nonneg {c : ℕ → Ω → ℝ} (hc : ∀ t ω, 0 ≤ c t ω) (T t : ℕ) (ω : Ω) :
    0 ≤ rem c T t ω := sum_nonneg fun t' _ => hc t' ω

lemma rem_meas {c : ℕ → Ω → ℝ} (hcm : ∀ t, F.Meas t (c t)) {T t : ℕ} (h : T ≤ t) :
    F.Meas t (rem c T 0) :=
  meas_sum _ fun t' ht' => (hcm t').mono (by have := (mem_Ico.1 ht').2; omega)

lemma rem_pow_le {c : ℕ → Ω → ℝ} (hc : ∀ t ω, 0 ≤ c t ω) (T k : ℕ) (ω : Ω) :
    ∀ t, rem c T t ω ^ (k + 1) ≤ (k + 1) * ∑ t' ∈ Ico t T, c t' ω * rem c T t' ω ^ k := by
  suffices h : ∀ m t, T - t = m →
      rem c T t ω ^ (k + 1) ≤ (k + 1) * ∑ t' ∈ Ico t T, c t' ω * rem c T t' ω ^ k from
    fun t => h _ t rfl
  intro m
  induction m with
  | zero =>
    intro t ht
    have : T ≤ t := by omega
    simp [rem, Ico_eq_empty_of_le this]
  | succ m ih =>
    intro t ht
    have htT : t < T := by omega
    have hr : rem c T t ω = c t ω + rem c T (t + 1) ω := sum_eq_sum_Ico_succ_bot htT _
    have h0 := rem_nonneg hc T (t + 1) ω
    have hstep := pow_succ_sub_pow_succ_le (a := rem c T t ω) h0 (by rw [hr]; linarith [hc t ω]) k
    rw [sum_eq_sum_Ico_succ_bot htT, mul_add]
    have := ih (t + 1) (by omega)
    rw [hr] at hstep ⊢
    have e : c t ω + rem c T (t + 1) ω - rem c T (t + 1) ω = c t ω := by ring
    rw [e] at hstep
    nlinarith

/-- **Khasminskii's moment bound.** If `c ≥ 0` is adapted and from every time the predicted
remaining sum is at most `M` (test-function form of `E[Σ_{t' ≥ t} c_{t'} | ℱ_t] ≤ M`), then
`E[g (Σ_{t' ≥ t} c_{t'})^k] ≤ k! M^k E[g]` for every `ℱ_t`-measurable `g ≥ 0`. -/
theorem khas_moment {c : ℕ → Ω → ℝ} {T : ℕ} (hc0 : ∀ t ω, 0 ≤ c t ω)
    (hcm : ∀ t, F.Meas t (c t)) {M : ℝ} (hM : 0 ≤ M)
    (hrem : ∀ t (g : Ω → ℝ), (∀ ω, 0 ≤ g ω) → F.Meas t g →
      F.E (fun ω => g ω * rem c T t ω) ≤ M * F.E g) (k : ℕ) :
    ∀ t (g : Ω → ℝ), (∀ ω, 0 ≤ g ω) → F.Meas t g →
      F.E (fun ω => g ω * rem c T t ω ^ k) ≤ k.factorial * M ^ k * F.E g := by
  induction k with
  | zero => intro t g _ _; simp
  | succ k ih =>
    intro t g hg hgm
    have hEg := E_nonneg (F := F) hg
    calc F.E (fun ω => g ω * rem c T t ω ^ (k + 1))
        ≤ F.E (fun ω => g ω * ((k + 1) * ∑ t' ∈ Ico t T, c t' ω * rem c T t' ω ^ k)) :=
          E_mono fun ω => mul_le_mul_of_nonneg_left (rem_pow_le hc0 T k ω t) (hg ω)
      _ = (k + 1) * ∑ t' ∈ Ico t T, F.E (fun ω => (g ω * c t' ω) * rem c T t' ω ^ k) := by
          rw [← E_sum, ← E_const_mul]
          congr 1; funext ω; rw [mul_sum, mul_sum, mul_sum]
          exact sum_congr rfl fun _ _ => by ring
      _ ≤ (k + 1) * ∑ t' ∈ Ico t T, k.factorial * M ^ k * F.E (fun ω => g ω * c t' ω) := by
          refine mul_le_mul_of_nonneg_left (sum_le_sum fun t' ht' => ?_) (by positivity)
          exact ih t' _ (fun ω => mul_nonneg (hg ω) (hc0 t' ω))
            ((hgm.mono (mem_Ico.1 ht').1).mul (hcm t'))
      _ = (k + 1) * k.factorial * M ^ k * F.E (fun ω => g ω * rem c T t ω) := by
          rw [← mul_sum, ← E_sum]
          simp only [rem, mul_sum]
          ring
      _ ≤ (k + 1) * k.factorial * M ^ k * (M * F.E g) :=
          mul_le_mul_of_nonneg_left (hrem t g hg hgm) (by positivity)
      _ = (k + 1).factorial * M ^ (k + 1) * F.E g := by
          rw [Nat.factorial_succ]; push_cast; ring

/-- **Geometric tail**: `P(Σ_{t' ≥ t₀} c_{t'} > 2kM) ≤ 2^{−k}` (`k ≥ 1`, `M > 0`). -/
theorem khas_tail {c : ℕ → Ω → ℝ} {T : ℕ} (hc0 : ∀ t ω, 0 ≤ c t ω)
    (hcm : ∀ t, F.Meas t (c t)) {M : ℝ} (hM : 0 < M)
    (hrem : ∀ t (g : Ω → ℝ), (∀ ω, 0 ≤ g ω) → F.Meas t g →
      F.E (fun ω => g ω * rem c T t ω) ≤ M * F.E g) {k : ℕ} (hk : 1 ≤ k) (t₀ : ℕ) :
    F.prob (fun ω => 2 * k * M < rem c T t₀ ω) ≤ (1 / 2 : ℝ) ^ k := by
  have hmom := khas_moment hc0 hcm hM.le hrem k t₀ (fun _ => 1) (fun _ => zero_le_one)
    (meas_const _ _)
  simp only [one_mul, E_one, mul_one] at hmom
  have hx : 0 < (2 * k * M : ℝ) := by
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    positivity
  have hsub : F.prob (fun ω => 2 * k * M < rem c T t₀ ω) ≤
      F.prob (fun ω => (2 * k * M) ^ k < rem c T t₀ ω ^ k) :=
    prob_mono fun ω h => pow_lt_pow_left₀ h hx.le (by omega)
  refine hsub.trans ((markov (fun ω => pow_nonneg (rem_nonneg hc0 T t₀ ω) k)
    (pow_pos hx k)).trans ?_)
  rw [div_le_iff₀ (pow_pos hx k)]
  refine hmom.trans ?_
  have hfac : (k.factorial : ℝ) ≤ (k : ℝ) ^ k := by exact_mod_cast Nat.factorial_le_pow k
  calc (k.factorial : ℝ) * M ^ k ≤ (k : ℝ) ^ k * M ^ k :=
        mul_le_mul_of_nonneg_right hfac (by positivity)
    _ = (1 / 2 : ℝ) ^ k * (2 * k * M) ^ k := by
        rw [← mul_pow, ← mul_pow]; congr 1; ring

end FinFilt

end CriticalCounting.Walks.Prop31.Predict
