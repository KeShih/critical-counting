import CriticalCounting.Integration.Tapes.GramBounds
import Mathlib.Data.Fintype.EquivFin

/-!
# Integer minimization on child-index tables

The choice itself is TapeInt's existing executable integer calculation. A
complete compressed row table gives a valid selection rule with the stated
comparison lengths, including ties. Constructing the table from local
message entries is distinct from the selection and error theorem.

Integration notes (review). See the scope note in `GramBounds.lean`. Review major: `integer_error` is stated for `intRule`, i.e. `intPick` composed with the fixed noncomputable row labelling `labels` (`Fintype.equivFinOfCardEq`); with ties, it therefore does not describe the output of a concrete integer program that enumerates blocks in another order. `Table.intPick_greedy` holds for every bijection, so parametrising `Book` by a labelling family would remove this restriction without changing the proof.

Contributed through the Dot helper handoff resumed-forecast-20261213/ising-integer-size (sha256 6be3b140...); rechecked here.
-/

namespace CriticalCounting.Integration.Tapes.Compact

/-- Given an integer row scale and integer arrays, this is executable. -/
def intPick {n : ℕ} (s : ℕ) (w : Fin (n+1) → ℤ) (G : Fin (n+1) → Fin (n+1) → ℤ)
    (j : ℕ) : Fin (n+1) :=
  TapeInt.choice s w G (TapeInt.zPrefix s w G j)

set_option linter.unusedSectionVars false
noncomputable section
open Finset

variable {N M K A B : ℕ} [NeZero M] {σ : Type*} [Fintype σ] [DecidableEq σ] [Nonempty σ]
    (T : MarkovForest N σ) (fs : Fin K → PairFactor N σ)

lemma positive_row (hA : 0 < A) (t : Fin N) : 0 < rowScale T t M A :=
  Nat.mul_pos hA (pow_pos (NeZero.pos M) _)

lemma positive_gram (hA : 0 < A) (hB : 0 < B) : 0 < tableScale N M K A B := by
  have hm := NeZero.pos M
  unfold tableScale
  positivity

namespace Table

variable {T : MarkovForest N σ} {fs : Fin K → PairFactor N σ} {t : Fin N}
    {R : Reps N σ M} {y : Option σ} {n : ℕ} {e : Fin (n+1) ≃ Block T t M}
    (Q : Table T fs A B t R y e)

def lawQ (i : Fin (n+1)) : ℚ := Q.w i / (rowScale T t M A : ℚ)

def gramQ (i j : Fin (n+1)) : ℚ := Q.G i j / (tableScale N M K A B : ℚ)

lemma cast_law (hA : 0 < A) (i : Fin (n+1)) :
    (Q.lawQ i : ℝ) = weight T t y (e i) := by
  have hp := positive_row T (M := M) hA t
  unfold lawQ
  push_cast
  exact (div_eq_iff (Nat.cast_ne_zero.mpr hp.ne')).mpr (Q.hw i).symm

lemma cast_gram (hA : 0 < A) (hB : 0 < B) (i j : Fin (n+1)) :
    (Q.gramQ i j : ℝ) = gramTable T fs t R y (e i) (e j) := by
  have hp := positive_gram (M := M) (N := N) (K := K) hA hB
  unfold gramQ
  push_cast
  exact (div_eq_iff (Nat.cast_ne_zero.mpr hp.ne')).mpr (Q.hg i j).symm

theorem zPrefix_eq (hA : 0 < A) (hB : 0 < B) (j : ℕ) :
    TapeInt.zPrefix (rowScale T t M A) Q.w Q.G j = qPrefix Q.gramQ Q.lawQ j := by
  have ha := positive_row T (M := M) hA t
  have hb := positive_gram (M := M) (N := N) (K := K) hA hB
  apply TapeInt.prefix_eq Q.gramQ Q.lawQ ha hb
  · intro i
    exact (div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr ha.ne')).symm
  · intro i k
    exact (div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hb.ne')).symm

lemma intPick_eq (hA : 0 < A) (hB : 0 < B) :
    intPick (rowScale T t M A) Q.w Q.G = qSeq Q.gramQ Q.lawQ := by
  funext j
  have h := Q.zPrefix_eq hA hB (j+1)
  rw [TapeInt.zPrefix, qPrefix] at h
  have h' := congrArg List.getLast? h
  rw [List.getLast?_concat, List.getLast?_concat] at h'
  exact Option.some.inj h'

/-- Exact greedy minimization for the original compact real table.
The bijection is arbitrary; ties do not interfere with the bound. -/
theorem intPick_greedy (hA : 0 < A) (hB : 0 < B) :
    IsGreedy (gramTable T fs t R y) (weight T t y)
      (fun j => e (intPick (rowScale T t M A) Q.w Q.G j)) := by
  rw [Q.intPick_eq hA hB]
  let c := qSeq Q.gramQ Q.lawQ
  have he (j : ℕ) (x : Fin (n+1)) :
      approxPhi (gramTable T fs t R y) (weight T t y) (fun i => e (c i)) j (e x) =
        approxPhi (fun a b => (Q.gramQ a b : ℝ)) (fun a => (Q.lawQ a : ℝ)) c j x := by
    have hw := Equiv.sum_comp e (fun b => weight T t y b * gramTable T fs t R y b (e x))
    simp only [approxPhi, Q.cast_law hA, Q.cast_gram hA hB, hw]
  intro j z
  obtain ⟨x,rfl⟩ := e.surjective z
  exact (he j (c j)).le.trans ((qSeq_isGreedy Q.gramQ Q.lawQ j x).trans (he j x).ge)

theorem picked_bits (hA : 0 < A) (hB : 0 < B) (j : ℕ) (x : Fin (n+1)) :
    (TapeInt.score (rowScale T t M A) Q.w Q.G (TapeInt.zPrefix (rowScale T t M A)
      Q.w Q.G j) x).natAbs.size ≤
      (4 * j + 3).size + rowBits T t M A + gramBits N M K A B := by
  have h := Q.compared_bits (TapeInt.zPrefix (rowScale T t M A) Q.w Q.G j) x
  have hl : (TapeInt.zPrefix (rowScale T t M A) Q.w Q.G j).length = j := by
    rw [Q.zPrefix_eq hA hB, qPrefix_eq, List.length_map, List.length_range]
  rwa [hl] at h

end Table

/-- Any full labelling of a row is sufficient. -/
def labels (t : Fin N) (m : ℕ) [NeZero m] :
    Fin (Fintype.card (Block T t m) - 1 + 1) ≃ Block T t m :=
  (Fintype.equivFinOfCardEq (show Fintype.card (Block T t m) =
      Fintype.card (Block T t m) - 1 + 1 from
    (Nat.sub_add_cancel (Fintype.card_pos (α := Block T t m))).symm)).symm

/-- A table provider queried at the already-constructed representative table.
This type does not require caching a table for every possible history. -/
abbrev Book (a b m : ℕ) [NeZero m] :=
  ∀ (t : Fin N) (R : Reps N σ m) (y : Option σ), Table T fs a b t R y (labels T t m)

/-- Existence only; a concrete provider may replace this noncomputable one. -/
def book (hA : ∀ t y s, Clears A (T.κ t y s))
    (hB : ∀ k a b, Clears B ((fs k).φ a b)) (m : ℕ) [NeZero m] : Book T fs A B m :=
  fun t R y => Classical.choice (table_exists T fs hA hB t R y (labels T t m))

def intRule (Q : Book T fs A B M) : Rule T M :=
  fun t R y j => labels T t M
    (intPick (rowScale T t M A) (Q t R y).w (Q t R y).G j)

theorem intRule_valid (hA : 0 < A) (hB : 0 < B) (Q : Book T fs A B M) :
    Valid T fs (intRule T fs Q) :=
  fun t R y => (Q t R y).intPick_greedy hA hB

theorem integer_error (hA : 0 < A) (hB : 0 < B) (Q : Book T fs A B M) :
    |rootAvg T (mkReps T (intRule T fs Q)) (prodFactors (fun k => (fs k).toFactor)) -
      T.integralFactors (fun k => (fs k).toFactor)| ≤ (N : ℝ) / Real.sqrt (M : ℝ) :=
  sweep_error T fs _ (mkReps_sweep T fs _ (intRule_valid T fs hA hB Q))

end
end CriticalCounting.Integration.Tapes.Compact
