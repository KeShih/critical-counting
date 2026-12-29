import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Option
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.Ring.Defs
import Mathlib.Algebra.Order.Monoid.Unbundled.Pow

/-!
# Disjoint word cylinders with forced steps

Section 1.2 of *Critical Ising and Hard-Core Counting: compact self-contained proof* ends the
proof of the coefficient tail (2) with:

> The next edge is forced to be the first departure of the popped cycle. Its older incoming
> predecessor is a different available nonbacktracking proposal, with probability at least `1/d`;
> it is rejected. The first outer-root return terminates. Therefore successive nonroot closures
> cost at most `(1 − 1/d)^{k−1}` in raw probability. Successful word cylinders are disjoint since
> they stop at the first outer-root return.

This file isolates the probabilistic content of these sentences, for an arbitrary substochastic
kernel on a finite alphabet (the darts) and an arbitrary deterministic automaton (the decoder)
reading the word.

## Setting

* `P : D → D → ℝ` is a kernel with `P ≥ 0` and row sums `∑_f P g f ≤ 1` (the proposal; the
  missing mass is killing), and `r : D → ℝ` a first-step law with `r ≥ 0`, `∑ r ≤ 1` (the loose-root
  law, or the row `P g` of an incoming dart `g`).
* `kProb P r w = r f₁ · P f₁ f₂ ⋯ P f_{n−1} f_n` is the probability of the cylinder of the word
  `w = [f₁, …, f_n]`.
* A `Machine D σ` is a deterministic automaton reading darts (`step`), whose states may carry a
  *pending forced dart* (`pend`): after a closure the decoder demands that the next dart be the
  first departure of the popped cycle.
* `ForcedOK M P q s r w`: whenever the state before a letter of `w` has a pending forced dart, the
  letter is that dart and its probability (under the current row) is at most `q`.
* `forcedCount M s w`: the number of letters of `w` read in a state with a pending forced dart.

## Main result

* `sum_kProb_le` (**forced closures in disjoint cylinders**): if `S` is a finite *prefix-free* set
  of words (disjoint cylinders), every word of `S` satisfies `ForcedOK` and has at least `j` forced
  letters, then `∑_{w ∈ S} kProb P r w ≤ q^j`.

The proof is the usual first-letter decomposition: at a free letter the rows sum to at most `1`,
at a forced letter only one continuation survives and it costs at most `q`.

## Deviations from the paper

The paper argues with "raw probability" of a stopped walk; here the statement is the purely
combinatorial inequality for a finite prefix-free set of words, which is what the argument uses.
The kernel, the automaton and the alphabet are abstract.
-/

noncomputable section

open Finset

namespace CriticalCounting.Ising.Tail

variable {D σ : Type*}

/-- The probability of the cylinder of the word `w` when the first letter is drawn from the row `r`
and each further letter from the kernel `P` given the previous one. -/
def kProb (P : D → D → ℝ) (r : D → ℝ) : List D → ℝ
  | [] => 1
  | f :: w => r f * kProb P (P f) w

@[simp] lemma kProb_nil (P : D → D → ℝ) (r : D → ℝ) : kProb P r [] = 1 := rfl

@[simp] lemma kProb_cons (P : D → D → ℝ) (r : D → ℝ) (f : D) (w : List D) :
    kProb P r (f :: w) = r f * kProb P (P f) w := rfl

lemma kProb_nonneg {P : D → D → ℝ} (hP : ∀ g f, 0 ≤ P g f) :
    ∀ (r : D → ℝ), (∀ f, 0 ≤ r f) → ∀ w, 0 ≤ kProb P r w
  | _, _, [] => zero_le_one
  | _, hr, f :: w => mul_nonneg (hr f) (kProb_nonneg hP (P f) (hP f) w)

/-- A deterministic automaton reading letters of `D`, whose states may carry a pending forced
letter. -/
structure Machine (D σ : Type*) where
  /-- The transition function. -/
  step : σ → D → σ
  /-- The pending forced letter of a state, if any. -/
  pend : σ → Option D

namespace Machine

variable (M : Machine D σ)

/-- Running the automaton on a word. -/
def run (s : σ) (w : List D) : σ := w.foldl M.step s

@[simp] lemma run_nil (s : σ) : M.run s [] = s := rfl

@[simp] lemma run_cons (s : σ) (f : D) (w : List D) : M.run s (f :: w) = M.run (M.step s f) w :=
  rfl

lemma run_append (s : σ) (w w' : List D) : M.run s (w ++ w') = M.run (M.run s w) w' := by
  simp [run, List.foldl_append]

/-- `ForcedOK M P q s r w`: reading `w` from the state `s` (the first letter drawn from the row
`r`), every letter read in a state with a pending forced letter is that letter, and its probability
under the current row is at most `q`. -/
def ForcedOK (P : D → D → ℝ) (q : ℝ) : σ → (D → ℝ) → List D → Prop
  | _, _, [] => True
  | s, r, f :: w => (∀ f₀, M.pend s = some f₀ → f = f₀ ∧ r f ≤ q) ∧
      ForcedOK P q (M.step s f) (P f) w

/-- The number of letters of `w` read in a state with a pending forced letter. -/
def forcedCount : σ → List D → ℕ
  | _, [] => 0
  | s, f :: w => (if (M.pend s).isSome then 1 else 0) + forcedCount (M.step s f) w

@[simp] lemma forcedCount_nil (s : σ) : M.forcedCount s [] = 0 := rfl

lemma forcedCount_cons (s : σ) (f : D) (w : List D) :
    M.forcedCount s (f :: w) =
      (if (M.pend s).isSome then 1 else 0) + M.forcedCount (M.step s f) w := rfl

lemma forcedCount_append (s : σ) (w w' : List D) :
    M.forcedCount s (w ++ w') = M.forcedCount s w + M.forcedCount (M.run s w) w' := by
  induction w generalizing s with
  | nil => simp
  | cons f w ih =>
    rw [List.cons_append, forcedCount_cons, forcedCount_cons, ih, run_cons]
    omega

lemma forcedOK_nil (P : D → D → ℝ) (q : ℝ) (s : σ) (r : D → ℝ) : M.ForcedOK P q s r [] :=
  trivial

lemma forcedOK_cons (P : D → D → ℝ) (q : ℝ) (s : σ) (r : D → ℝ) (f : D) (w : List D) :
    M.ForcedOK P q s r (f :: w) ↔ (∀ f₀, M.pend s = some f₀ → f = f₀ ∧ r f ≤ q) ∧
      M.ForcedOK P q (M.step s f) (P f) w := Iff.rfl

/-- The row in force after reading a nonempty word is that of its last letter. -/
def lastRow (P : D → D → ℝ) (r : D → ℝ) : List D → (D → ℝ)
  | [] => r
  | f :: w => lastRow P (P f) w

lemma forcedOK_append (P : D → D → ℝ) (q : ℝ) (s : σ) (r : D → ℝ) (w w' : List D) :
    M.ForcedOK P q s r (w ++ w') ↔
      M.ForcedOK P q s r w ∧ M.ForcedOK P q (M.run s w) (lastRow P r w) w' := by
  induction w generalizing s r with
  | nil => simp [ForcedOK, lastRow]
  | cons f w ih =>
    rw [List.cons_append, forcedOK_cons, forcedOK_cons, ih, run_cons, lastRow, and_assoc]

end Machine

open Machine

/-- **Forced closures in disjoint cylinders.** Let `P` be a substochastic kernel and `r` a
substochastic first-step row. If `S` is a finite prefix-free set of words, each of which is read
by the automaton `M` from the state `s` with all forced letters respected at cost at most `q`, and
with at least `j` forced letters, then the total probability of the cylinders of `S` is at most
`q^j`. -/
theorem sum_kProb_le [Fintype D] [DecidableEq D] (P : D → D → ℝ) (hP0 : ∀ g f, 0 ≤ P g f)
    (hP1 : ∀ g, ∑ f, P g f ≤ 1) (M : Machine D σ) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    ∀ (N : ℕ) (S : Finset (List D)) (s : σ) (r : D → ℝ) (j : ℕ),
      (∀ f, 0 ≤ r f) → ∑ f, r f ≤ 1 →
      (∀ w ∈ S, w.length ≤ N) →
      (∀ w ∈ S, ∀ w' ∈ S, w <+: w' → w = w') →
      (∀ w ∈ S, M.ForcedOK P q s r w) →
      (∀ w ∈ S, j ≤ M.forcedCount s w) →
      ∑ w ∈ S, kProb P r w ≤ q ^ j := by
  intro N
  induction N with
  | zero =>
    intro S s r j _ _ hlen hpf _ hcnt
    have hS : ∀ w ∈ S, w = [] := fun w hw => List.eq_nil_of_length_eq_zero (by
      have := hlen w hw; omega)
    by_cases h0 : ([] : List D) ∈ S
    · have : S = {[]} := eq_singleton_iff_unique_mem.2 ⟨h0, hS⟩
      subst this
      have := hcnt [] (mem_singleton_self _)
      simp only [forcedCount_nil, nonpos_iff_eq_zero] at this
      simp [this]
    · have : S = ∅ := eq_empty_of_forall_notMem fun w hw => h0 (hS w hw ▸ hw)
      subst this
      simpa using pow_nonneg hq0 j
  | succ N ih =>
    intro S s r j hr0 hr1 hlen hpf hok hcnt
    by_cases h0 : ([] : List D) ∈ S
    · have hS : ∀ w ∈ S, w = [] := fun w hw => (hpf [] h0 w hw List.nil_prefix).symm
      have : S = {[]} := eq_singleton_iff_unique_mem.2 ⟨h0, hS⟩
      subst this
      have := hcnt [] (mem_singleton_self _)
      simp only [forcedCount_nil, nonpos_iff_eq_zero] at this
      simp [this]
    -- first-letter decomposition
    let T : D → Finset (List D) := fun f => (S.filter fun w => w.head? = some f).image List.tail
    have hdecomp : ∑ w ∈ S, kProb P r w = ∑ f, r f * ∑ w ∈ T f, kProb P (P f) w := by
      rw [← sum_fiberwise_of_maps_to (g := List.head?) (t := univ) (fun _ _ => mem_univ _),
        Fintype.sum_option]
      have hnone : ∑ w ∈ S with w.head? = none, kProb P r w = 0 := by
        refine sum_eq_zero fun w hw => ?_
        rw [mem_filter, List.head?_eq_none_iff] at hw
        exact absurd (hw.2 ▸ hw.1) h0
      rw [hnone, zero_add]
      refine sum_congr rfl fun f _ => ?_
      rw [sum_image, mul_sum]
      · refine sum_congr rfl fun w hw => ?_
        rw [mem_filter] at hw
        obtain ⟨g, w', rfl⟩ : ∃ g w', w = g :: w' := by
          cases w with
          | nil => simp at hw
          | cons g w' => exact ⟨g, w', rfl⟩
        simp only [List.head?_cons, Option.some.injEq] at hw
        rw [hw.2, kProb_cons, List.tail_cons]
      · intro w₁ h₁ w₂ h₂ he
        rw [coe_filter, Set.mem_ofPred_eq] at h₁ h₂
        cases w₁ with
        | nil => simp at h₁
        | cons g₁ w₁ =>
          cases w₂ with
          | nil => simp at h₂
          | cons g₂ w₂ =>
            simp only [List.head?_cons, Option.some.injEq] at h₁ h₂
            simp only [List.tail_cons] at he
            rw [h₁.2, h₂.2, he]
    have hmemT : ∀ f w', w' ∈ T f ↔ f :: w' ∈ S := by
      intro f w'
      simp only [T, mem_image, mem_filter]
      constructor
      · rintro ⟨w, ⟨hw, hh⟩, rfl⟩
        cases w with
        | nil => simp at hh
        | cons g w => simp only [List.head?_cons, Option.some.injEq] at hh; rwa [hh] at hw
      · intro h
        exact ⟨f :: w', ⟨h, rfl⟩, rfl⟩
    have hTlen : ∀ f, ∀ w' ∈ T f, w'.length ≤ N := fun f w' hw' => by
      have := hlen _ ((hmemT f w').1 hw'); simp at this; omega
    have hTpf : ∀ f, ∀ w₁ ∈ T f, ∀ w₂ ∈ T f, w₁ <+: w₂ → w₁ = w₂ := fun f w₁ h₁ w₂ h₂ hp => by
      have := hpf _ ((hmemT f w₁).1 h₁) _ ((hmemT f w₂).1 h₂) (List.prefix_cons_inj f |>.2 hp)
      exact List.cons_injective this
    have hTok : ∀ f, ∀ w' ∈ T f, M.ForcedOK P q (M.step s f) (P f) w' := fun f w' hw' =>
      ((forcedOK_cons M P q s r f w').1 (hok _ ((hmemT f w').1 hw'))).2
    have hsum_nonneg : ∀ f, 0 ≤ ∑ w ∈ T f, kProb P (P f) w := fun f =>
      sum_nonneg fun w _ => kProb_nonneg hP0 _ (hP0 f) w
    rw [hdecomp]
    cases hp : M.pend s with
    | none =>
      have hT : ∀ f, ∑ w ∈ T f, kProb P (P f) w ≤ q ^ j := fun f =>
        ih (T f) (M.step s f) (P f) j (hP0 f) (hP1 f) (hTlen f) (hTpf f) (hTok f) fun w' hw' => by
          have := hcnt _ ((hmemT f w').1 hw')
          rw [forcedCount_cons, hp] at this
          simpa using this
      calc ∑ f, r f * ∑ w ∈ T f, kProb P (P f) w ≤ ∑ f, r f * q ^ j :=
            sum_le_sum fun f _ => mul_le_mul_of_nonneg_left (hT f) (hr0 f)
        _ = (∑ f, r f) * q ^ j := by rw [sum_mul]
        _ ≤ 1 * q ^ j := mul_le_mul_of_nonneg_right hr1 (pow_nonneg hq0 j)
        _ = q ^ j := one_mul _
    | some f₀ =>
      have hTe : ∀ f, f ≠ f₀ → T f = ∅ := fun f hf => eq_empty_of_forall_notMem fun w' hw' =>
        hf (((forcedOK_cons M P q s r f w').1 (hok _ ((hmemT f w').1 hw'))).1 f₀ hp).1
      rw [sum_eq_single f₀ (fun f _ hf => by rw [hTe f hf, sum_empty, mul_zero])
        (fun h => absurd (mem_univ f₀) h)]
      rcases (T f₀).eq_empty_or_nonempty with hE | ⟨w₀, hw₀⟩
      · rw [hE, sum_empty, mul_zero]; exact pow_nonneg hq0 j
      have hrq : r f₀ ≤ q :=
        (((forcedOK_cons M P q s r f₀ w₀).1 (hok _ ((hmemT f₀ w₀).1 hw₀))).1 f₀ hp).2
      have hT : ∑ w ∈ T f₀, kProb P (P f₀) w ≤ q ^ (j - 1) :=
        ih (T f₀) (M.step s f₀) (P f₀) (j - 1) (hP0 f₀) (hP1 f₀) (hTlen f₀) (hTpf f₀) (hTok f₀)
          fun w' hw' => by
            have := hcnt _ ((hmemT f₀ w').1 hw')
            rw [forcedCount_cons, hp] at this
            simp only [Option.isSome_some, if_true] at this
            omega
      calc r f₀ * ∑ w ∈ T f₀, kProb P (P f₀) w ≤ q * q ^ (j - 1) :=
            mul_le_mul hrq hT (hsum_nonneg f₀) hq0
        _ = q ^ (j - 1 + 1) := by rw [pow_succ, mul_comm]
        _ ≤ q ^ j := pow_le_pow_of_le_one hq0 hq1 (by omega)

end CriticalCounting.Ising.Tail
