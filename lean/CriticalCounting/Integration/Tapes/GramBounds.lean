import CriticalCounting.Integration.GreedyInt
import CriticalCounting.Integration.Tapes.CompactSupport

/-!
# Common integer scales for an actual binary sweep

The uniform law on non-read labels has already been eliminated by
CompactSupport. Here the real kernel table is assumed to be cleared by
a positive A and the real pair tables by a positive B. One common scale
suffices per compressed table, irrespective of how many terms contribute
to a message. This bounds integer comparison operands, not the running
time of a Lean implementation.

Integration notes (review). Scope and limitations (review). The integer scales tableScale = A^N·M^N·B^K·B^K and rowScale = A·M^{#children t} are denominator certificates, obtained from the semantic identity binOracle = gramTrue. They are not an evaluation procedure: binOracle is a noncomputable real-valued definition, and no integer message passing is formalised. The bits bounds (compared_bits, picked_bits, and G_abs_le / w_sum for the table entries) cover only the final compared TapeInt scores and the input arrays. They do not cover partial sums, unary messages or representative pointers, and nothing here counts operations. No running-time or polynomial-cost statement is made, and "executable" refers only to intPick, which is computable Lean code on supplied integer arrays and recomputes its prefix for each j. Table.intPick_greedy holds for any row labelling. But Book, intRule and integer_error are currently stated only for the Classical-choice labelling `labels`, so they do not yet describe the output of a concrete integer program when ties occur. The planned integer DP should target a version parametrised by an arbitrary labelling family. Table existence (table_exists, book) is noncomputable. compared_bits is the common-scale refinement of TapeInt.score_bits. integer_error is CompactSupport.compact_error with the integer rule in place of greedyRule. The predicate Clears duplicates Ising.PortEvents.Denominators.Clears definitionally. The kernel scale A must also clear dummy or zero-probability rows, and every statement here is informative only when A>0 and B>0. Table size is |σ|·M^{#children}; no branching or roots bound is assumed.

`Clears` here duplicates `Ising.PortEvents.Denominators.Clears` (definitionally equal, separate constants).

Contributed through the Dot helper handoff resumed-forecast-20261213/ising-integer-size (sha256 72194a0d...); rechecked here.
-/

set_option linter.unusedSectionVars false
noncomputable section
open Finset
namespace CriticalCounting.Integration.Tapes.Compact

open MarkovForest

/-- The real input has an exact integer representation with fixed scale D. -/
def Clears (D : ℕ) (x : ℝ) : Prop := ∃ a : ℤ, x * (D : ℝ) = (a : ℝ)

namespace Clears

variable {A B : ℕ} {x y : ℝ}

lemma zero (D : ℕ) : Clears D 0 := ⟨0, by simp⟩

lemma one (D : ℕ) : Clears D 1 := ⟨(D : ℤ), by simp⟩

lemma add (h : Clears A x) (k : Clears A y) : Clears A (x+y) := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨b,hb⟩ := k
  exact ⟨a+b, by rw [add_mul, ha, hb, Int.cast_add]⟩

lemma mul (h : Clears A x) (k : Clears B y) : Clears (A * B) (x*y) := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨b,hb⟩ := k
  refine ⟨a*b, ?_⟩
  rw [Nat.cast_mul, Int.cast_mul, ← ha, ← hb]
  ring

lemma sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) (h : ∀ i, Clears A (f i)) :
    Clears A (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using zero A
  | @insert a s ha ih => rw [sum_insert ha]; exact (h a).add ih

lemma prod {ι : Type*} (s : Finset ι) (f : ι → ℝ) (h : ∀ i, Clears A (f i)) :
    Clears (A^s.card) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [prod_empty]; exact one _
  | @insert a s ha ih =>
    rw [prod_insert ha, card_insert_of_notMem ha, pow_succ, mul_comm (f a)]
    exact ih.mul (h a)

lemma fullprod {k : ℕ} (f : Fin k → ℝ) (h : ∀ i, Clears A (f i)) :
    Clears (A^k) (∏ i, f i) := by
  simpa only [card_univ, Fintype.card_fin] using prod univ f h

lemma uniform (k m : ℕ) [NeZero m] : Clears (m^k) (uw k m) := by
  refine ⟨1, ?_⟩
  rw [uw, Nat.cast_pow, Int.cast_one, inv_mul_cancel₀ (pow_ne_zero _
    (Nat.cast_ne_zero.mpr (NeZero.ne m)))]

end Clears

variable {N M K : ℕ} [NeZero M] {σ : Type*} [Fintype σ] [DecidableEq σ] [Nonempty σ]
    (T : MarkovForest N σ) (fs : Fin K → PairFactor N σ) {A B : ℕ}

def tableScale (N M K A B : ℕ) : ℕ := (A^N * M^N) * B^K * B^K

def rowScale (t : Fin N) (m a : ℕ) : ℕ := a * m^(T.children t).card

lemma clears_row (hA : ∀ t y s, Clears A (T.κ t y s)) (t : Fin N) (y : Option σ)
    (z : Block T t M) : Clears (rowScale T t M A) (weight T t y z) :=
  (hA t y z.1).mul (Clears.uniform _ M)

lemma clears_touch (hB : ∀ k a b, Clears B ((fs k).φ a b)) (t : Fin N) (x : Fin N → σ) :
    Clears (B^K) (T.touchedProd (fun k => (fs k).toFactor) t x) := by
  rw [touchedProd, Finset.prod_filter]
  refine Clears.fullprod _ fun k => ?_
  split_ifs
  · exact hB k _ _
  · exact Clears.one _

lemma clears_joint (hA : ∀ t y s, Clears A (T.κ t y s)) (t : Fin N) (y : Option σ)
    (z : (Fin N → σ) × (Fin N → Fin M)) :
    Clears (A^N * M^N) (T.qW t y z) := by
  unfold qW
  refine Clears.mul ?_ (Clears.uniform N M)
  split_ifs
  · exact Clears.fullprod _ (fun i => hA i _ _)
  · exact Clears.zero _

/-- The proof uses the semantic equality to the true Gram sum to count
denominators. Evaluation is by binOracle's unary messages, not by that sum. -/
theorem clears_gram (hA : ∀ t y s, Clears A (T.κ t y s))
    (hB : ∀ k a b, Clears B ((fs k).φ a b)) (t : Fin N) (R : Reps N σ M)
    (y : Option σ) (z z' : Block T t M) :
    Clears (tableScale N M K A B) (gramTable T fs t R y z z') := by
  rw [gramTable, T.binOracle_eq_gramTrue, gramTrue]
  refine Clears.sum _ _ fun i => ?_
  exact ((clears_joint T hA t y i).mul (clears_touch T fs hB t _)).mul
    (clears_touch T fs hB t _)

theorem gram_abs_le (t : Fin N) (R : Reps N σ M) (y : Option σ) (z z' : Block T t M) :
    |gramTable T fs t R y z z'| ≤ 1 := by
  let F := fun k => (fs k).toFactor
  have hp (u : Option σ) : 0 ≤ T.condMass t u := by
    rw [← T.sum_qW (M := M)]
    exact sum_nonneg fun i _ => T.qW_nonneg t u i
  have hy : T.condMass t y ≤ 1 := by
    rw [← T.sum_condMass t]
    exact single_le_sum (fun u _ => hp u) (mem_univ y)
  rw [gramTable, T.binOracle_eq_gramTrue, gramTrue]
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ ((T.sum_qW (M := M) t y).le.trans hy))
  refine sum_le_sum fun i _ => ?_
  rw [abs_mul, abs_mul, abs_of_nonneg (T.qW_nonneg t y i)]
  exact (mul_le_of_le_one_right (mul_nonneg (T.qW_nonneg t y i) (abs_nonneg _))
    (T.abs_touchedProd_le F t _)).trans
    (mul_le_of_le_one_right (T.qW_nonneg t y i) (T.abs_touchedProd_le F t _))

lemma row_nonneg (t : Fin N) (y : Option σ) (z : Block T t M) :
    0 ≤ weight T t y z := mul_nonneg (T.κ_nonneg _ _ _) uw_nonneg

lemma row_sum (t : Fin N) (y : Option σ) : ∑ z : Block T t M, weight T t y z = 1 := by
  simpa only [mul_one, T.sum_blkLaw] using
    (sum_block T t y (M := M) (fun _ => 1)).symm

/-- A relabelling e can be chosen before any comparisons are made. The
same two integer scales work for all table entries in this row. -/
structure Table {n : ℕ} (a b : ℕ) (t : Fin N) (R : Reps N σ M) (y : Option σ)
    (e : Fin (n+1) ≃ Block T t M) where
  w : Fin (n+1) → ℤ
  G : Fin (n+1) → Fin (n+1) → ℤ
  hw : ∀ i, weight T t y (e i) * rowScale T t M a = (w i : ℝ)
  hg : ∀ i j, gramTable T fs t R y (e i) (e j) * tableScale N M K a b = (G i j : ℝ)

theorem table_exists (hA : ∀ t y s, Clears A (T.κ t y s))
    (hB : ∀ k a b, Clears B ((fs k).φ a b)) (t : Fin N) (R : Reps N σ M)
    (y : Option σ) {n : ℕ} (e : Fin (n+1) ≃ Block T t M) :
    Nonempty (Table T fs A B t R y e) := by
  have hw := fun i => clears_row T hA t y (e i)
  have hg := fun i j => clears_gram T fs hA hB t R y (e i) (e j)
  unfold Clears at hw hg
  choose w hw using hw
  choose G hg using hg
  exact ⟨⟨w,G,hw,hg⟩⟩

def gramBits (N M K A B : ℕ) : ℕ := A.size * N + M.size * N + B.size * K + B.size * K

def rowBits (t : Fin N) (m a : ℕ) : ℕ := a.size + m.size * (T.children t).card

lemma pow_cap (a k : ℕ) : a^k ≤ 2^(a.size * k) := by
  rw [pow_mul]
  exact Nat.pow_le_pow_left (Nat.lt_size_self a).le k

lemma gram_cap (n m k a b : ℕ) : tableScale n m k a b ≤ 2^gramBits n m k a b := by
  rw [gramBits, pow_add, pow_add, pow_add]
  exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (pow_cap a n) (pow_cap m n))
    (pow_cap b k)) (pow_cap b k)

lemma row_cap (t : Fin N) (m a : ℕ) : rowScale T t m a ≤ 2^rowBits T t m a := by
  rw [rowBits, pow_add]
  exact Nat.mul_le_mul (Nat.lt_size_self a).le (pow_cap m _)

namespace Table

variable {T : MarkovForest N σ} {fs : Fin K → PairFactor N σ} {t : Fin N}
    {R : Reps N σ M} {y : Option σ} {n : ℕ} {e : Fin (n+1) ≃ Block T t M}
    (Q : Table T fs A B t R y e)

theorem w_nonneg (i : Fin (n+1)) : 0 ≤ Q.w i := by
  have h : (0 : ℝ) ≤ Q.w i := by
    rw [← Q.hw]
    exact mul_nonneg (row_nonneg T t y (e i)) (Nat.cast_nonneg _)
  exact_mod_cast h

theorem w_sum : ∑ i, Q.w i = (rowScale T t M A : ℤ) := by
  apply Int.cast_injective (α := ℝ)
  rw [Int.cast_sum, Int.cast_natCast]
  simp_rw [← Q.hw]
  rw [← sum_mul, Equiv.sum_comp e (weight T t y), row_sum, one_mul]

theorem G_abs_le (i j : Fin (n+1)) : |Q.G i j| ≤ (tableScale N M K A B : ℤ) := by
  have h : |(Q.G i j : ℝ)| ≤ (tableScale N M K A B : ℝ) := by
    rw [← Q.hg, abs_mul, abs_of_nonneg
      (show 0 ≤ (tableScale N M K A B : ℝ) from Nat.cast_nonneg _)]
    exact mul_le_of_le_one_left (Nat.cast_nonneg _) (gram_abs_le T fs t R y (e i) (e j))
  exact_mod_cast h

/-- Binary magnitude bits of the actual TapeInt score. Add a sign bit.
This bound avoids even the product of the denominators of the Gram entries. -/
theorem compared_bits (L : List (Fin (n+1))) (x : Fin (n+1)) :
    (TapeInt.score (rowScale T t M A) Q.w Q.G L x).natAbs.size ≤
      (4 * L.length + 3).size + rowBits T t M A + gramBits N M K A B := by
  apply Nat.size_le.mpr
  refine lt_of_le_of_lt (TapeInt.score_bound Q.w_nonneg Q.w_sum Q.G_abs_le L x) ?_
  rw [pow_add, pow_add]
  have h := Nat.mul_le_mul (Nat.mul_le_mul_left (4 * L.length + 3) (row_cap T t M A))
    (gram_cap N M K A B)
  exact lt_of_le_of_lt h (Nat.mul_lt_mul_of_pos_right
    (Nat.mul_lt_mul_of_pos_right (Nat.lt_size_self _) (by positivity)) (by positivity))

end Table

end CriticalCounting.Integration.Tapes.Compact
end
