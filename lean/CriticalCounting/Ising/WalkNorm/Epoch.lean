import Mathlib.Analysis.Complex.Exponential
import Mathlib.Data.Set.Finite.List
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Order.ConditionallyCompleteLattice.Indexed
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Killed walks up to their first repeat: the norm `M`, inherited prefixes, exponential moments

This file formalizes steps (i)–(iii) of the proof of the walk-norm estimate (3) in Section 1.3
("A walk norm replaces the rooted length estimate") of *Critical Ising and Hard-Core Counting:
compact self-contained proof*, for an arbitrary finite substochastic walk on darts:

> For a nonnegative vertex function `R`, let `M(R)` be the supremum, over loose starts and
> incoming darts, of the expected sum of `R` before the first repeated vertex or kill in the
> proposal above. [...] From an arbitrary inherited prefix the expected remaining `R`-sum is at
> most `M(R)`: drop older exclusions and keep the incoming dart. Expanding moments in
> chronological order gives an exponential moment at most `(1 − M(R))^{−1}` on one simple epoch.
> [...] In particular `M` also bounds the supremum norm, by counting the starting site.

The instance for the proposal of Section 1.1 is in `CriticalCounting.Ising.WalkNorm.Proposal`.

## Setting

A `Chain D W` is a walk on *darts* `D` (a finite type) with a head map `head : D → W` to vertices.
A *position* `p : W ⊕ D` is either a loose start `inl x` at a vertex `x` or an arrival through the
dart `inr e`; its vertex is `vert p` (`x`, resp. `head e`).  From a position `p` the next dart is
`f` with probability `law p f ≥ 0`, with `∑ f, law p f ≤ 1`; the remaining mass `kill p` kills the
walk.  The transition law depends only on the current position (Markov on darts).  `valid` marks
the admissible starting positions; every dart taken with positive probability is valid.

A *state* is a pair `(A, p)`: `A` is the set of vertices excluded by the inherited prefix (the
earlier visited vertices) and `p` the current position.  The *epoch* from `(A, p)` runs until the
first step whose head lies in `A` or was already visited during the epoch (a *repeat*), or until
the walk is killed.

* `occ n A p g`: the expected sum, over the times `t` of the epoch, of `g(history up to t)`, the
  history being the list of darts taken since the state `(A, p)`.  First-step recursion with
  fuel `n` (the fuel `Fintype.card W` is never exhausted from `A = ∅`, see `occ_eq_sum` and
  `length_lt_of_alive`).
* `endW n A p G`: the expected value of `G(history of the whole epoch, how it ended)`, where the
  end is `none` (killed) or `some f` (the repeating dart `f`).
* `val R n A p = occ … (R ∘ current vertex)`: the expected remaining `R`-sum (the current vertex
  included).
* `expM R n A p = endW … (exp (R-sum over the epoch))`: the exponential moment of the remaining
  `R`-sum on one simple epoch.
* `M R = ⨆_{valid p} val R N ∅ p` with `N = Fintype.card W`: the paper's `M(R)`.

## Main results

* `occ_eq_sum`, `endW_eq_sum`: the recursions are the finite sums over the *alive words*
  (histories with no repeated vertex) weighted by their probabilities `pathProb`; this is the
  literal meaning "expected sum before the first repeated vertex or kill".
* (ii) `val_le_M` / `val_inherited_le_M`: from an arbitrary inherited prefix (any exclusion set
  `A`, any valid current position) the expected remaining `R`-sum is at most `M(R)`; the proof
  drops the older exclusions (`val_antitone`) and keeps the incoming dart.
* (iii) `expM_le_inv`: if `M(R) < 1` then the exponential moment of one simple epoch from any
  inherited prefix is at most `(1 − M(R))⁻¹`.  The sharper invariant `expM_le_one_add_val`,
  `E e^{S} ≤ 1 + E S / (1 − M)`, is proved by first-step induction.
* `Chain.le_M_of_valid` (with `le_M_of_mem` in `Main.lean`): `M` bounds the supremum norm by counting the starting site,
  `R x ≤ M(R)` for every valid loose start `x`.

## Deviations from the paper

* Step (iii) is proved by a one-step induction with the invariant `E e^{S} ≤ 1 + E S/(1 − M)`
  (using `e^r (1 − r) ≤ 1`) instead of expanding moments in chronological order; the conclusion
  `≤ (1 − M)^{−1}` is the same.
* The walk is abstract (any substochastic dart walk); the paper's proposal is one instance.
* The supremum is over the positions marked `valid` (for the proposal: loose starts at residual
  ports and present darts).  For an empty index set the supremum is `0` (Lean's `iSup` in `ℝ`).
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset

namespace CriticalCounting.Ising.WalkNorm

/-! ### Finite sets of words -/

section Words

variable (D : Type*) [Fintype D] [DecidableEq D]

/-- All words (lists of darts) of length at most `n`. -/
def words (n : ℕ) : Finset (List D) := (List.finite_length_le D n).toFinset

variable {D}

@[simp] lemma mem_words {n : ℕ} {fs : List D} : fs ∈ words D n ↔ fs.length ≤ n := by
  simp [words]

lemma words_zero : words D 0 = {[]} := by
  ext fs
  simp [List.length_eq_zero_iff]

lemma words_succ (n : ℕ) :
    words D (n + 1) = insert [] ((univ ×ˢ words D n).image fun x => x.1 :: x.2) := by
  ext fs
  cases fs with
  | nil => simp
  | cons f fs => simp

/-- Summing over words of length `≤ n + 1`: the empty word plus all `f :: fs`. -/
lemma sum_words_succ (n : ℕ) (φ : List D → ℝ) :
    ∑ fs ∈ words D (n + 1), φ fs = φ [] + ∑ f, ∑ fs ∈ words D n, φ (f :: fs) := by
  rw [words_succ, sum_insert (by simp), sum_image (by
    rintro ⟨a, b⟩ - ⟨c, d⟩ - h
    simp only [List.cons.injEq] at h
    rw [h.1, h.2]), sum_product]

end Words

/-! ### Positions after a word -/

section EndPos

variable {D W : Type*}

/-- The position after following the word `fs` from the position `p` (`inl x`: loose start at
`x`; `inr e`: arrived through `e`). -/
def endPos : W ⊕ D → List D → W ⊕ D
  | p, [] => p
  | _, f :: fs => endPos (Sum.inr f) fs

@[simp] lemma endPos_nil (p : W ⊕ D) : endPos p [] = p := rfl

@[simp] lemma endPos_cons (p : W ⊕ D) (f : D) (fs : List D) :
    endPos p (f :: fs) = endPos (Sum.inr f) fs := rfl

lemma endPos_append (p : W ⊕ D) (fs gs : List D) :
    endPos p (fs ++ gs) = endPos (endPos p fs) gs := by
  induction fs generalizing p with
  | nil => rfl
  | cons f fs ih => exact ih _

lemma endPos_eq_inr_getLast (p : W ⊕ D) {fs : List D} (h : fs ≠ []) :
    endPos p fs = Sum.inr (fs.getLast h) := by
  induction fs generalizing p with
  | nil => exact absurd rfl h
  | cons f fs ih =>
    rcases fs with _ | ⟨g, gs⟩
    · rfl
    · rw [endPos_cons, ih _ (List.cons_ne_nil g gs), List.getLast_cons (List.cons_ne_nil g gs)]

end EndPos

/-! ### Chains -/

/-- A finite substochastic walk on darts `D` with heads in `W`, loose starts at vertices, and a
set of admissible (`valid`) starting positions closed under steps of positive probability. -/
structure Chain (D W : Type*) [Fintype D] where
  /-- The head (arrival vertex) of a dart. -/
  head : D → W
  /-- The law of the next dart from a position (`inl x`: loose start at `x`; `inr e`: arrived
  through the dart `e`). -/
  law : W ⊕ D → D → ℝ
  /-- Admissible starting positions. -/
  valid : W ⊕ D → Prop
  law_nonneg : ∀ p f, 0 ≤ law p f
  sum_law_le : ∀ p, ∑ f, law p f ≤ 1
  valid_step : ∀ p f, law p f ≠ 0 → valid (Sum.inr f)

namespace Chain

variable {D W : Type*} [Fintype D] [DecidableEq D] [DecidableEq W] (K : Chain D W)

/-- The current vertex of a position. -/
def vert : W ⊕ D → W := Sum.elim id K.head

@[simp] lemma vert_inl (x : W) : K.vert (Sum.inl x) = x := rfl

@[simp] lemma vert_inr (e : D) : K.vert (Sum.inr e) = K.head e := rfl

/-- The killing probability at a position. -/
def kill (p : W ⊕ D) : ℝ := 1 - ∑ f, K.law p f

lemma kill_nonneg (p : W ⊕ D) : 0 ≤ K.kill p := sub_nonneg.mpr (K.sum_law_le p)

/-! #### Words: probabilities, end positions, traces -/

/-- The probability that the walk from position `p` follows the word `fs`. -/
def pathProb : W ⊕ D → List D → ℝ
  | _, [] => 1
  | p, f :: fs => K.law p f * pathProb (Sum.inr f) fs

/-- The vertices visited along `fs` from `p`, the start included. -/
def trace (p : W ⊕ D) (fs : List D) : List W := K.vert p :: fs.map K.head

@[simp] lemma pathProb_nil (p : W ⊕ D) : K.pathProb p [] = 1 := rfl

@[simp] lemma pathProb_cons (p : W ⊕ D) (f : D) (fs : List D) :
    K.pathProb p (f :: fs) = K.law p f * K.pathProb (Sum.inr f) fs := rfl


lemma trace_cons (p : W ⊕ D) (f : D) (fs : List D) :
    K.trace p (f :: fs) = K.vert p :: K.trace (Sum.inr f) fs := rfl

lemma pathProb_nonneg (p : W ⊕ D) (fs : List D) : 0 ≤ K.pathProb p fs := by
  induction fs generalizing p with
  | nil => simp
  | cons f fs ih => exact mul_nonneg (K.law_nonneg p f) (ih _)

lemma pathProb_le_one (p : W ⊕ D) (fs : List D) : K.pathProb p fs ≤ 1 := by
  induction fs generalizing p with
  | nil => simp
  | cons f fs ih =>
    have h1 : K.law p f ≤ 1 :=
      le_trans (single_le_sum (fun g _ => K.law_nonneg p g) (mem_univ f)) (K.sum_law_le p)
    calc K.pathProb p (f :: fs) = K.law p f * K.pathProb (Sum.inr f) fs := rfl
      _ ≤ 1 * 1 := mul_le_mul h1 (ih _) (K.pathProb_nonneg _ _) zero_le_one
      _ = 1 := one_mul 1

lemma pathProb_append (p : W ⊕ D) (fs gs : List D) :
    K.pathProb p (fs ++ gs) = K.pathProb p fs * K.pathProb (endPos p fs) gs := by
  induction fs generalizing p with
  | nil => simp
  | cons f fs ih => simp [ih, mul_assoc]

lemma vert_endPos_eq_getLast (p : W ⊕ D) (fs : List D) :
    K.vert (endPos p fs) = (K.trace p fs).getLast (List.cons_ne_nil _ _) := by
  induction fs generalizing p with
  | nil => rfl
  | cons f fs ih =>
    rw [endPos_cons, ih]
    simp [trace]

/-- A word `fs` is *alive* from the state `(A, p)` if its trace has no repeated vertex and no
vertex reached along `fs` is excluded by `A`. -/
def Alive (A : Finset W) (p : W ⊕ D) (fs : List D) : Prop :=
  (K.trace p fs).Nodup ∧ ∀ v ∈ fs.map K.head, v ∉ A

instance (A : Finset W) (p : W ⊕ D) (fs : List D) : Decidable (K.Alive A p fs) := by
  unfold Alive; infer_instance

@[simp] lemma alive_nil (A : Finset W) (p : W ⊕ D) : K.Alive A p [] := by
  simp [Alive, trace]

lemma alive_cons (A : Finset W) (p : W ⊕ D) (f : D) (fs : List D) :
    K.Alive A p (f :: fs) ↔
      K.head f ∉ insert (K.vert p) A ∧ K.Alive (insert (K.vert p) A) (Sum.inr f) fs := by
  show ((K.vert p :: K.head f :: fs.map K.head).Nodup ∧ ∀ v ∈ K.head f :: fs.map K.head, v ∉ A) ↔
    K.head f ∉ insert (K.vert p) A ∧
      ((K.head f :: fs.map K.head).Nodup ∧ ∀ v ∈ fs.map K.head, v ∉ insert (K.vert p) A)
  constructor
  · rintro ⟨hnd, hA⟩
    rw [List.nodup_cons] at hnd
    refine ⟨?_, hnd.2, ?_⟩
    · rw [Finset.mem_insert]
      rintro (h | h)
      · exact hnd.1 (h ▸ List.mem_cons_self)
      · exact hA _ List.mem_cons_self h
    · intro v hv
      rw [Finset.mem_insert]
      rintro (h | h)
      · subst h; exact hnd.1 (List.mem_cons_of_mem _ hv)
      · exact hA v (List.mem_cons_of_mem _ hv) h
  · rintro ⟨hf, hnd, hA⟩
    refine ⟨List.nodup_cons.mpr ⟨?_, hnd⟩, ?_⟩
    · intro h
      rcases List.mem_cons.mp h with h | h
      · exact hf (Finset.mem_insert.mpr (Or.inl h.symm))
      · exact hA _ h (Finset.mem_insert_self _ _)
    · intro v hv
      rcases List.mem_cons.mp hv with h | h
      · subst h; exact fun h' => hf (Finset.mem_insert_of_mem h')
      · exact fun h' => hA v h (Finset.mem_insert_of_mem h')

/-- An alive word from `(A, p)` visits at most `|W \ A|` vertices. -/
lemma length_lt_of_alive [Fintype W] {A : Finset W} {p : W ⊕ D} {fs : List D}
    (h : K.Alive A p fs) : fs.length < Fintype.card W - #A + 1 := by
  have hnd := h.1
  have hsub : (K.trace p fs).tail.toFinset ⊆ univ \ A := by
    intro v hv
    simp only [trace, List.tail_cons, List.mem_toFinset] at hv
    simpa using h.2 v hv
  have hcard := card_le_card hsub
  rw [List.toFinset_card_of_nodup (List.nodup_cons.mp (by simpa [trace] using hnd)).2,
    card_sdiff_of_subset (subset_univ A), card_univ] at hcard
  simp only [trace, List.tail_cons, List.length_map] at hcard
  omega

/-! #### Expected sums over one epoch -/

/-- `occ n A p g`: the expected sum of `g (history)` over the times of the epoch started at the
state `(A, p)` (history = darts taken since then); first-step recursion with fuel `n`. -/
def occ : ℕ → Finset W → W ⊕ D → (List D → ℝ) → ℝ
  | 0, _, _, g => g []
  | n + 1, A, p, g => g [] + ∑ f, if K.head f ∈ insert (K.vert p) A then 0
      else K.law p f * occ n (insert (K.vert p) A) (Sum.inr f) (fun fs => g (f :: fs))

/-- **Explicit form of `occ`**: the sum over all alive words of length `≤ n` of their probability
times the integrand. -/
theorem occ_eq_sum (n : ℕ) (A : Finset W) (p : W ⊕ D) (g : List D → ℝ) :
    K.occ n A p g =
      ∑ fs ∈ words D n, if K.Alive A p fs then K.pathProb p fs * g fs else 0 := by
  induction n generalizing A p g with
  | zero => simp [occ, words_zero]
  | succ n ih =>
    rw [occ, sum_words_succ, if_pos (K.alive_nil A p), pathProb_nil, one_mul]
    congr 1
    refine sum_congr rfl fun f _ => ?_
    split_ifs with hf
    · refine (sum_eq_zero fun fs _ => ?_).symm
      rw [if_neg]
      rw [alive_cons]
      exact fun h => h.1 hf
    · rw [ih, mul_sum]
      refine sum_congr rfl fun fs _ => ?_
      simp only [alive_cons, hf, not_false_eq_true, true_and, pathProb_cons]
      split_ifs <;> ring

/-- `endW n A p G`: the expected value of `G (history of the epoch, its end)` for the epoch from
`(A, p)`, the end being `none` (killed) or `some f` (the repeating dart `f`). -/
def endW : ℕ → Finset W → W ⊕ D → (List D → Option D → ℝ) → ℝ
  | 0, A, p, G => K.kill p * G [] none +
      ∑ f, if K.head f ∈ insert (K.vert p) A then K.law p f * G [] (some f) else 0
  | n + 1, A, p, G => K.kill p * G [] none +
      ∑ f, if K.head f ∈ insert (K.vert p) A then K.law p f * G [] (some f)
        else K.law p f * endW n (insert (K.vert p) A) (Sum.inr f) (fun fs o => G (f :: fs) o)

/-- The vertices visited by the end of the word `fs` from `(A, p)`, exclusions included. -/
def vis (A : Finset W) (p : W ⊕ D) (fs : List D) : Finset W := A ∪ (K.trace p fs).toFinset

lemma vis_cons (A : Finset W) (p : W ⊕ D) (f : D) (fs : List D) :
    K.vis A p (f :: fs) = K.vis (insert (K.vert p) A) (Sum.inr f) fs := by
  ext v
  simp only [vis, trace_cons, mem_union, List.mem_toFinset, List.mem_cons, mem_insert]
  tauto

/-- The value of the end functional after the alive word `fs`: killed, or a repeat by `f`. -/
def endTerm (A : Finset W) (p : W ⊕ D) (fs : List D) (G : List D → Option D → ℝ) : ℝ :=
  K.kill (endPos p fs) * G fs none +
    ∑ f, if K.head f ∈ K.vis A p fs then K.law (endPos p fs) f * G fs (some f) else 0

/-- **Explicit form of `endW`**: the sum over alive words `fs` of length `≤ n` of their
probability times the end term (kill, or a repeating step). -/
theorem endW_eq_sum (n : ℕ) (A : Finset W) (p : W ⊕ D) (G : List D → Option D → ℝ) :
    K.endW n A p G =
      ∑ fs ∈ words D n, if K.Alive A p fs then K.pathProb p fs * K.endTerm A p fs G else 0 := by
  induction n generalizing A p G with
  | zero =>
    simp [endW, words_zero, endTerm, vis, trace]
  | succ n ih =>
    rw [endW, sum_words_succ, if_pos (K.alive_nil A p), pathProb_nil, one_mul, endTerm]
    simp only [endPos_nil]
    have hv : K.vis A p [] = insert (K.vert p) A := by
      ext v; simp [vis, trace, or_comm]
    rw [hv, add_assoc, ← sum_add_distrib]
    congr 1
    refine sum_congr rfl fun f _ => ?_
    split_ifs with hf
    · symm
      rw [add_eq_left]
      refine sum_eq_zero fun fs _ => ?_
      rw [if_neg]
      rw [alive_cons]
      exact fun h => h.1 hf
    · rw [zero_add, ih, mul_sum]
      refine sum_congr rfl fun fs _ => ?_
      simp only [alive_cons, hf, not_false_eq_true, true_and, pathProb_cons]
      split_ifs
      · simp only [endTerm, endPos_cons, vis_cons]
        ring
      · ring

/-! #### The expected `R`-sum and its exponential moment -/

/-- The expected remaining `R`-sum of the epoch from `(A, p)` (the current vertex included). -/
def val (R : W → ℝ) (n : ℕ) (A : Finset W) (p : W ⊕ D) : ℝ :=
  K.occ n A p (fun fs => R (K.vert (endPos p fs)))

/-- The exponential moment `E exp(S)` of the remaining `R`-sum `S` of the epoch from `(A, p)`. -/
def expM (R : W → ℝ) (n : ℕ) (A : Finset W) (p : W ⊕ D) : ℝ :=
  K.endW n A p (fun fs _ => Real.exp ((K.trace p fs).map R).sum)

lemma val_zero (R : W → ℝ) (A : Finset W) (p : W ⊕ D) : K.val R 0 A p = R (K.vert p) := rfl

lemma val_succ (R : W → ℝ) (n : ℕ) (A : Finset W) (p : W ⊕ D) :
    K.val R (n + 1) A p = R (K.vert p) + ∑ f, if K.head f ∈ insert (K.vert p) A then 0
      else K.law p f * K.val R n (insert (K.vert p) A) (Sum.inr f) := rfl

lemma val_nonneg {R : W → ℝ} (hR : ∀ v, 0 ≤ R v) (n : ℕ) (A : Finset W) (p : W ⊕ D) :
    0 ≤ K.val R n A p := by
  induction n generalizing A p with
  | zero => exact hR _
  | succ n ih =>
    rw [val_succ]
    refine add_nonneg (hR _) (sum_nonneg fun f _ => ?_)
    split_ifs
    · exact le_rfl
    · exact mul_nonneg (K.law_nonneg p f) (ih _ _)

/-- **Dropping exclusions** can only increase the expected remaining sum. -/
theorem val_antitone {R : W → ℝ} (hR : ∀ v, 0 ≤ R v) (n : ℕ) {A B : Finset W} (hBA : B ⊆ A)
    (p : W ⊕ D) : K.val R n A p ≤ K.val R n B p := by
  induction n generalizing A B p with
  | zero => exact le_rfl
  | succ n ih =>
    rw [val_succ, val_succ]
    refine add_le_add le_rfl (sum_le_sum fun f _ => ?_)
    have hsub : insert (K.vert p) B ⊆ insert (K.vert p) A := insert_subset_insert _ hBA
    split_ifs with h1 h2 h2
    · exact le_rfl
    · exact mul_nonneg (K.law_nonneg p f) (K.val_nonneg hR _ _ _)
    · exact absurd (hsub h2) h1
    · exact mul_le_mul_of_nonneg_left (ih hsub _) (K.law_nonneg p f)

/-- More fuel can only increase the truncated expected sum. -/
theorem val_mono_fuel {R : W → ℝ} (hR : ∀ v, 0 ≤ R v) {m n : ℕ} (hmn : m ≤ n) (A : Finset W)
    (p : W ⊕ D) : K.val R m A p ≤ K.val R n A p := by
  induction n generalizing m A p with
  | zero =>
    rw [Nat.le_zero.mp hmn]
  | succ n ih =>
    rcases m with _ | m
    · rw [val_zero, val_succ]
      refine le_add_of_nonneg_right (sum_nonneg fun f _ => ?_)
      split_ifs
      · exact le_rfl
      · exact mul_nonneg (K.law_nonneg p f) (K.val_nonneg hR _ _ _)
    · rw [val_succ, val_succ]
      refine add_le_add le_rfl (sum_le_sum fun f _ => ?_)
      split_ifs
      · exact le_rfl
      · exact mul_le_mul_of_nonneg_left (ih (by omega) _ _) (K.law_nonneg p f)

/-- The expected sum counts the starting site. -/
lemma le_val {R : W → ℝ} (hR : ∀ v, 0 ≤ R v) (n : ℕ) (A : Finset W) (p : W ⊕ D) :
    R (K.vert p) ≤ K.val R n A p :=
  (K.val_mono_fuel hR (Nat.zero_le n) A p).trans' le_rfl

/-- **Explicit form of the expected remaining `R`-sum**: the sum over alive words of their
probability times `R` at the current vertex. -/
theorem val_eq_sum (R : W → ℝ) (n : ℕ) (A : Finset W) (p : W ⊕ D) :
    K.val R n A p = ∑ fs ∈ words D n,
      if K.Alive A p fs then K.pathProb p fs * R (K.vert (endPos p fs)) else 0 :=
  K.occ_eq_sum n A p _

/-! #### The norm `M` -/

section Norm

variable [Fintype W]

/-- **The norm `M(R)`**: the supremum, over valid starting positions (loose starts and incoming
darts), of the expected sum of `R` before the first repeated vertex or kill.  The fuel
`Fintype.card W` is never exhausted (`length_lt_of_alive`).  Convention (the paper leaves it
open): from an incoming dart `e` the visited set starts as `{head e}`, so the tail of `e` is not
excluded ("drop older exclusions and keep the incoming dart"); excluding it as well would give a
smaller `M`. -/
def M (R : W → ℝ) : ℝ := ⨆ p : {p : W ⊕ D // K.valid p}, K.val R (Fintype.card W) ∅ p.1

lemma bddAbove_val (R : W → ℝ) :
    BddAbove (Set.range fun p : {p : W ⊕ D // K.valid p} => K.val R (Fintype.card W) ∅ p.1) :=
  (Set.finite_range _).bddAbove

lemma val_le_M (R : W → ℝ) {p : W ⊕ D} (hp : K.valid p) :
    K.val R (Fintype.card W) ∅ p ≤ K.M R :=
  le_ciSup (K.bddAbove_val R) ⟨p, hp⟩

lemma M_le {R : W → ℝ} {m : ℝ} (hm : 0 ≤ m)
    (h : ∀ p, K.valid p → K.val R (Fintype.card W) ∅ p ≤ m) : K.M R ≤ m := by
  rcases isEmpty_or_nonempty {p : W ⊕ D // K.valid p} with hE | hE
  · rw [M, Real.iSup_of_isEmpty]; exact hm
  · exact ciSup_le fun p => h p.1 p.2

lemma M_nonneg {R : W → ℝ} (hR : ∀ v, 0 ≤ R v) : 0 ≤ K.M R := by
  rcases isEmpty_or_nonempty {p : W ⊕ D // K.valid p} with hE | hE
  · rw [M, Real.iSup_of_isEmpty]
  · obtain ⟨p⟩ := hE
    exact (K.val_nonneg hR _ _ _).trans (K.val_le_M R p.2)

/-- **Step (ii): inherited prefixes.** From an arbitrary inherited prefix — any exclusion set `A`
and any valid current position (e.g. the incoming dart) — the expected remaining `R`-sum is at
most `M(R)`: drop the older exclusions and keep the incoming dart. -/
theorem val_inherited_le_M {R : W → ℝ} (hR : ∀ v, 0 ≤ R v) {n : ℕ} (hn : n ≤ Fintype.card W)
    (A : Finset W) {p : W ⊕ D} (hp : K.valid p) : K.val R n A p ≤ K.M R :=
  calc K.val R n A p ≤ K.val R n ∅ p := K.val_antitone hR n (empty_subset A) p
    _ ≤ K.val R (Fintype.card W) ∅ p := K.val_mono_fuel hR hn ∅ p
    _ ≤ K.M R := K.val_le_M R hp

/-- **`M` bounds the supremum norm, by counting the starting site.** -/
theorem le_M_of_valid {R : W → ℝ} (hR : ∀ v, 0 ≤ R v) {p : W ⊕ D} (hp : K.valid p) :
    R (K.vert p) ≤ K.M R :=
  (K.le_val hR _ ∅ p).trans (K.val_le_M R hp)

end Norm

/-! #### Step (iii): the exponential moment of one simple epoch -/

lemma endW_smul (c : ℝ) (n : ℕ) (A : Finset W) (p : W ⊕ D) (G : List D → Option D → ℝ) :
    K.endW n A p (fun fs o => c * G fs o) = c * K.endW n A p G := by
  induction n generalizing A p G with
  | zero =>
    simp only [endW, mul_add, mul_sum]
    congr 1
    · ring
    · refine sum_congr rfl fun f _ => ?_
      split_ifs <;> ring
  | succ n ih =>
    simp only [endW, mul_add, mul_sum]
    congr 1
    · ring
    · refine sum_congr rfl fun f _ => ?_
      split_ifs
      · ring
      · rw [ih]; ring

lemma expM_zero (R : W → ℝ) (A : Finset W) (p : W ⊕ D) :
    K.expM R 0 A p = Real.exp (R (K.vert p)) *
      (1 - ∑ f, if K.head f ∈ insert (K.vert p) A then 0 else K.law p f) := by
  simp only [expM, endW, trace, List.map_nil, List.map_cons, List.sum_cons, List.sum_nil,
    add_zero, kill]
  have : ∀ f, (if K.head f ∈ insert (K.vert p) A then K.law p f * Real.exp (R (K.vert p)) else 0)
      = Real.exp (R (K.vert p)) * (K.law p f -
        if K.head f ∈ insert (K.vert p) A then 0 else K.law p f) := by
    intro f; split_ifs <;> ring
  rw [sum_congr rfl fun f _ => this f, ← mul_sum, sum_sub_distrib]
  ring

lemma expM_succ (R : W → ℝ) (n : ℕ) (A : Finset W) (p : W ⊕ D) :
    K.expM R (n + 1) A p = Real.exp (R (K.vert p)) *
      ((1 - ∑ f, if K.head f ∈ insert (K.vert p) A then 0 else K.law p f) +
        ∑ f, if K.head f ∈ insert (K.vert p) A then 0
          else K.law p f * K.expM R n (insert (K.vert p) A) (Sum.inr f)) := by
  have hc : ∀ f, (fun (fs : List D) (_ : Option D) =>
      Real.exp ((K.trace p (f :: fs)).map R).sum) =
      fun fs o => Real.exp (R (K.vert p)) *
        (fun (fs : List D) (_ : Option D) => Real.exp ((K.trace (Sum.inr f) fs).map R).sum) fs o := by
    intro f
    funext fs o
    rw [trace_cons, List.map_cons, List.sum_cons, Real.exp_add]
  simp only [expM, endW]
  simp only [hc, endW_smul]
  simp only [trace, List.map_nil, List.map_cons, List.sum_cons, List.sum_nil, add_zero, kill]
  have : ∀ f, (if K.head f ∈ insert (K.vert p) A then K.law p f * Real.exp (R (K.vert p))
      else K.law p f * (Real.exp (R (K.vert p)) * K.endW n (insert (K.vert p) A) (Sum.inr f)
        (fun fs _ => Real.exp (R (K.head f) + (fs.map K.head |>.map R).sum)))) =
      Real.exp (R (K.vert p)) * ((K.law p f - if K.head f ∈ insert (K.vert p) A then 0
        else K.law p f) + if K.head f ∈ insert (K.vert p) A then 0
          else K.law p f * K.endW n (insert (K.vert p) A) (Sum.inr f)
            (fun fs _ => Real.exp (R (K.head f) + (fs.map K.head |>.map R).sum))) := by
    intro f; split_ifs <;> ring
  simp only [vert_inr] at this ⊢
  rw [sum_congr rfl fun f _ => this f, ← mul_sum, sum_add_distrib, sum_sub_distrib]
  ring

/-- The scalar inequality behind step (iii): for `r, V ≥ 0` with `r + V ≤ m < 1`,
`e^r (1 + V/(1 − m)) ≤ 1 + (r + V)/(1 − m)`. -/
lemma exp_step_ineq {r V m : ℝ} (hr : 0 ≤ r) (hV : 0 ≤ V) (hm : m < 1) (hrV : r + V ≤ m) :
    Real.exp r * (1 + V / (1 - m)) ≤ 1 + (r + V) / (1 - m) := by
  have ha : 0 < 1 - m := sub_pos.mpr hm
  have hr1 : 0 < 1 - r := by linarith
  -- `e^r (1 - r) ≤ 1`
  have hexp : Real.exp r * (1 - r) ≤ 1 := by
    have h := Real.add_one_le_exp (-r)
    have := Real.exp_pos r
    calc Real.exp r * (1 - r) = Real.exp r * (-r + 1) := by ring
      _ ≤ Real.exp r * Real.exp (-r) := mul_le_mul_of_nonneg_left h this.le
      _ = 1 := by rw [← Real.exp_add]; simp
  have he : Real.exp r ≤ 1 / (1 - r) := by
    rw [le_div_iff₀ hr1]; exact hexp
  have hlhs : Real.exp r * (1 + V / (1 - m)) = Real.exp r * ((1 - m + V) / (1 - m)) := by
    field_simp
  rw [hlhs]
  have hnum : 0 ≤ (1 - m + V) / (1 - m) := by positivity
  calc Real.exp r * ((1 - m + V) / (1 - m)) ≤ 1 / (1 - r) * ((1 - m + V) / (1 - m)) :=
        mul_le_mul_of_nonneg_right he hnum
    _ ≤ 1 + (r + V) / (1 - m) := by
        rw [div_mul_div_comm, one_mul, div_le_iff₀ (mul_pos hr1 ha)]
        have : (1 + (r + V) / (1 - m)) * ((1 - r) * (1 - m)) =
            (1 - r) * (1 - m + r + V) := by field_simp; ring
        rw [this]
        nlinarith

/-- **Step (iii), invariant form.** If every valid position at every fuel level `≤ n` has
expected remaining `R`-sum at most `m < 1` (whatever the exclusions), then the exponential moment
of one simple epoch satisfies `E e^{S} ≤ 1 + E S / (1 − m)`. -/
theorem expM_le_one_add_val {R : W → ℝ} (hR : ∀ v, 0 ≤ R v) {m : ℝ} (hm : m < 1) (n : ℕ)
    (hval : ∀ k ≤ n, ∀ (A : Finset W) (p : W ⊕ D), K.valid p → K.val R k A p ≤ m) :
    ∀ (A : Finset W) (p : W ⊕ D), K.valid p →
      K.expM R n A p ≤ 1 + K.val R n A p / (1 - m) := by
  have ha : 0 < 1 - m := sub_pos.mpr hm
  induction n with
  | zero =>
    intro A p hp
    rw [expM_zero, val_zero]
    have hq : 0 ≤ ∑ f, (if K.head f ∈ insert (K.vert p) A then 0 else K.law p f) :=
      sum_nonneg fun f _ => by split_ifs; exacts [le_rfl, K.law_nonneg p f]
    have h0 := exp_step_ineq (hR (K.vert p)) le_rfl hm
      (by have := hval 0 le_rfl A p hp; rw [val_zero] at this; linarith)
    rw [zero_div, add_zero, add_zero] at h0
    have := Real.exp_pos (R (K.vert p))
    nlinarith
  | succ n ih =>
    intro A p hp
    have ih' := ih (fun k hk => hval k (by omega))
    set x := K.vert p
    set A' := insert x A
    set V' := ∑ f, if K.head f ∈ A' then 0 else K.law p f * K.val R n A' (Sum.inr f) with hV'
    have hvalsucc : K.val R (n + 1) A p = R x + V' := K.val_succ R n A p
    rw [expM_succ, hvalsucc]
    have hV'0 : 0 ≤ V' := sum_nonneg fun f _ => by
      split_ifs
      · exact le_rfl
      · exact mul_nonneg (K.law_nonneg p f) (K.val_nonneg hR _ _ _)
    have hbound : (1 - ∑ f, if K.head f ∈ A' then 0 else K.law p f) +
        (∑ f, if K.head f ∈ A' then 0 else K.law p f * K.expM R n A' (Sum.inr f)) ≤
        1 + V' / (1 - m) := by
      have hterm : ∀ f, (if K.head f ∈ A' then 0 else K.law p f * K.expM R n A' (Sum.inr f)) ≤
          (if K.head f ∈ A' then 0 else K.law p f) +
            (if K.head f ∈ A' then 0 else K.law p f * K.val R n A' (Sum.inr f)) / (1 - m) := by
        intro f
        split_ifs
        · simp
        · by_cases hl : K.law p f = 0
          · simp [hl]
          · have := ih' A' (Sum.inr f) (K.valid_step p f hl)
            have hl0 := K.law_nonneg p f
            calc K.law p f * K.expM R n A' (Sum.inr f)
                ≤ K.law p f * (1 + K.val R n A' (Sum.inr f) / (1 - m)) :=
                  mul_le_mul_of_nonneg_left this hl0
              _ = K.law p f + K.law p f * K.val R n A' (Sum.inr f) / (1 - m) := by ring
      calc (1 - ∑ f, if K.head f ∈ A' then 0 else K.law p f) +
            (∑ f, if K.head f ∈ A' then 0 else K.law p f * K.expM R n A' (Sum.inr f))
          ≤ (1 - ∑ f, if K.head f ∈ A' then 0 else K.law p f) +
            ∑ f, ((if K.head f ∈ A' then 0 else K.law p f) +
              (if K.head f ∈ A' then 0 else K.law p f * K.val R n A' (Sum.inr f)) / (1 - m)) :=
            add_le_add le_rfl (sum_le_sum fun f _ => hterm f)
        _ = 1 + V' / (1 - m) := by rw [sum_add_distrib, ← sum_div]; ring
    have hle : R x + V' ≤ m := by
      have := hval (n + 1) le_rfl A p hp; rwa [hvalsucc] at this
    calc Real.exp (R x) * ((1 - ∑ f, if K.head f ∈ A' then 0 else K.law p f) +
          ∑ f, if K.head f ∈ A' then 0 else K.law p f * K.expM R n A' (Sum.inr f))
        ≤ Real.exp (R x) * (1 + V' / (1 - m)) :=
          mul_le_mul_of_nonneg_left hbound (Real.exp_pos _).le
      _ ≤ 1 + (R x + V') / (1 - m) := exp_step_ineq (hR x) hV'0 hm hle

/-- **Step (iii).** If `M(R) < 1`, then from any inherited prefix (any exclusions `A`, any valid
current position) the exponential moment of the remaining `R`-sum on one simple epoch is at most
`(1 − M(R))⁻¹`. -/
theorem expM_le_inv [Fintype W] {R : W → ℝ} (hR : ∀ v, 0 ≤ R v) (hM : K.M R < 1) {n : ℕ}
    (hn : n ≤ Fintype.card W) (A : Finset W) {p : W ⊕ D} (hp : K.valid p) :
    K.expM R n A p ≤ (1 - K.M R)⁻¹ := by
  have ha : 0 < 1 - K.M R := sub_pos.mpr hM
  have h := K.expM_le_one_add_val hR hM n
    (fun k hk A p hp => K.val_inherited_le_M hR (hk.trans hn) A hp) A p hp
  have hv := K.val_inherited_le_M hR hn A hp
  calc K.expM R n A p ≤ 1 + K.val R n A p / (1 - K.M R) := h
    _ ≤ 1 + K.M R / (1 - K.M R) := by gcongr
    _ = (1 - K.M R)⁻¹ := by field_simp; ring

end Chain

end CriticalCounting.Ising.WalkNorm
