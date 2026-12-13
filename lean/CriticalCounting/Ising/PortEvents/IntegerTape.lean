import CriticalCounting.Integration.Tapes.IntegerRoot
import CriticalCounting.Ising.TapeBridge
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Rat.BigOperators

/-!
# Finite labels for binary atoms and additive pooling

For a Fin alphabet, the node state is followed by the base-M digits at
the children in increasing order. All parent states, including none,
are listed once. Each atom returns an exact rational approximation;
the values for different lengths are added, not tensored.

Integration notes (review). Scope. ordered and parents are computable. ordered is a Labelling for any MarkovForest over Fin (s+1): the node letter followed by the base-m digits of the children, taken in increasing order. parents is a duplicate-free complete list of the parent keys Option (Fin (s+1)). Together they close Provider.lean's open item 'no computable lab or dom' for Fin alphabets. run, value and pooled are compiled code, generic in an Atom a and a supplied integer table I : Input a.tree a.fs A B. weighted_error and pooled_error are the rational analogues of TapeBridge.Atom.err and estimate_error, with the same load/√m bound. Their left-hand sides are the exact rational readouts w·z_i/D_i of the integer evaluations, summed over the atoms. pooled_error requires every atom's real weight to equal one natural number w. pooled_slots and pooled_keys count root slots and distinct ordered Gram keys (y,i,j). They are not operation counts: they do not count the calls actually made by materialize/picker or the cost of each entry. No bit or time bound is proved beyond IntegerRoot.evaluate_size, and the project has no cost model. Running pooled requires an Atom value. Every Atom carries real-valued kernels and factors, and the Atoms of the port tape (FiniteTape.atom) are noncomputable, so nothing here is executed on an actual graph.

Contributed through the Dot helper handoff resumed-forecast-20261213/ising-integer-first (IntegerTape, sha256 53d55e1f...); rechecked here.
-/

set_option linter.unusedSectionVars false
open Finset
namespace CriticalCounting.Ising.PortEvents.IntegerTape
open CriticalCounting.Integration.Tapes
open CriticalCounting.Integration.Tapes.Compact
open CriticalCounting.Integration.Tapes.Compact.DP
open CriticalCounting.Ising.TapeBridge

variable {N M s L A B : ℕ} [NeZero M]

/-- Decode the labels by division and base-M digits, in child order. -/
def ordered (T : MarkovForest N (Fin (s+1))) (m : ℕ) [NeZero m] : Labelling T m :=
  fun t =>
    let S := T.children t
    let r : Slots S m ≃ Fin (m^S.card) :=
      (Equiv.arrowCongr (S.orderIsoOfFin rfl).toEquiv.symm (Equiv.refl (Fin m))).trans
        finFunctionFinEquiv
    let h : Fintype.card (Block T t m) - 1 + 1 = (s+1) * m^S.card := by
      rw [Nat.sub_add_cancel (Fintype.card_pos (α := Block T t m)), block_card, Fintype.card_fin]
    (finCongr h).trans (finProdFinEquiv.symm.trans (Equiv.prodCongr (Equiv.refl _) r.symm))

def parents (s : ℕ) : List (Option (Fin (s+1))) :=
  none :: (List.finRange (s+1)).map some

theorem parents_cover (s : ℕ) (y : Option (Fin (s+1))) : y ∈ parents s := by
  cases y with
  | none => exact List.mem_cons_self
  | some i => exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨i,List.mem_finRange i,rfl⟩)

theorem parents_nodup (s : ℕ) : (parents s).Nodup :=
  List.nodup_cons.mpr ⟨by simp, (List.nodup_finRange _).map (fun _ _ h => Option.some.inj h)⟩

theorem parents_length (s : ℕ) : (parents s).length = s+1+1 := by
  simp [parents]

abbrev Local (a : Atom) (c d : ℕ) := Input a.tree a.fs c d

/-- With supplied integer arrays and finite layout, no labelling oracle
or arbitrary parent-state enumeration is required. -/
def run (a : Atom) (I : Local a A B) (m : ℕ) [NeZero m] : ℤ × ℕ :=
  I.evaluate 0 (parents a.s) (parents_cover a.s) (ordered a.tree m)

def value (a : Atom) (I : Local a A B) (m : ℕ) [NeZero m] : ℚ :=
  let out := run a I m
  (out.1 : ℚ) / out.2

theorem weighted_error (a : Atom) (I : Local a A B) (ha : 0 < A) (hb : 0 < B)
    (m : ℕ) [NeZero m] :
    |a.wt * (value a I m : ℝ) - a.val| ≤ a.load / Real.sqrt (m : ℝ) := by
  have h := I.evaluate_error ha hb 0 (parents a.s) (parents_cover a.s) (ordered a.tree m)
  rw [Atom.val, Atom.load, ← mul_sub, abs_mul, mul_div_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  dsimp only [value]
  rw [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast]
  exact h

/-- One independent row plan per length; an integer common multiplier. -/
def pooled (a : Fin L → Atom) (I : ∀ i, Local (a i) A B) (w m : ℕ) [NeZero m] : ℚ :=
  ∑ i, (w : ℚ) * value (a i) (I i) m

theorem pooled_error (a : Fin L → Atom) (I : ∀ i, Local (a i) A B)
    (ha : 0 < A) (hb : 0 < B) (w : ℕ) (hw : ∀ i, (a i).wt = w)
    (m : ℕ) [NeZero m] :
    |(pooled a I w m : ℝ) - target (List.ofFn a)| ≤
      load (List.ofFn a) / Real.sqrt (m : ℝ) := by
  rw [pooled, Rat.cast_sum, target, load, List.map_ofFn, List.map_ofFn, Fin.sum_ofFn,
    Fin.sum_ofFn, ← sum_sub_distrib, Finset.sum_div]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  rw [Rat.cast_mul, Rat.cast_natCast, ← hw i]
  exact weighted_error (a i) (I i) ha hb m

/-- If there is at most one root per atom, a total of L·m slots suffices. -/
theorem pooled_slots (a : Fin L → Atom) (hr : ∀ i, ((a i).tree.front 0).card ≤ 1)
    (m : ℕ) [NeZero m] :
    (∑ i, Fintype.card (Slots ((a i).tree.front 0) m)) ≤ L * m := by
  refine (sum_le_sum (s := univ) (fun i _ => root_card_le (a i).tree (M := m)
    (hr i))).trans_eq ?_
  rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, pow_one]

theorem pooled_keys (a : Fin L → Atom) (hc : ∀ i t, ((a i).tree.children t).card ≤ 1)
    (hn : ∀ i, (a i).n ≤ L) (hs : ∀ i, (a i).s = s) (m : ℕ) [NeZero m] :
    (∑ i, ∑ t, nodeKeys (a i).tree m t) ≤ L * (L * ((s+1+1) * ((s+1)*m)^2)) := by
  calc
    _ ≤ ∑ _ : Fin L, L * ((s+1+1) * ((s+1)*m)^2) := by
          refine sum_le_sum (fun i _ => ?_)
          refine (sweepKeys_le (a i).tree (M := m) (hc i)).trans ?_
          rw [Fintype.card_fin, hs i, pow_one]
          exact Nat.mul_le_mul_right _ (hn i)
    _ = _ := by rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]

end CriticalCounting.Ising.PortEvents.IntegerTape
