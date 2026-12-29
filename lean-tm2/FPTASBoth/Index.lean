import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.List.OfFn
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div

/-! Unary indices for Kronecker products and varying-width direct sums.
The scans use the block widths in the original order, including empty blocks.
A product needs only the column count. All machine certificates work on
arbitrary unary inputs. The specifications use Mathlib's actual equivalences. -/

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

namespace FPTASBoth.Index

abbrev Coord := ℕ × ℕ
abbrev encCoord : Coord ↪ List Bool := encProd encUnary encUnary
abbrev encWidths : List ℕ ↪ List Bool := encList encUnary

def prodRank (n : ℕ) (p : Coord) : ℕ := p.2 + n * p.1
def prodUnrank (n k : ℕ) : Coord := (k / n, k % n)

def offset (w : List ℕ) (i : ℕ) := (w.take i).sum
def sigmaRank (w : List ℕ) (p : Coord) : ℕ := offset w p.1 + p.2

/-- The first end strictly beyond k. A zero-width row cannot be the first
such row. If k is outside the array the search returns the number of rows. -/
def block (w : List ℕ) (k : ℕ) : ℕ :=
  (List.range w.length).findIdx fun i => decide (k < offset w (i+1))

def sigmaUnrank (w : List ℕ) (k : ℕ) : Coord :=
  let i := block w k
  (i, k - offset w i)

section Correct
variable {m n : ℕ}

theorem prodRank_eq (p : Fin m × Fin n) :
    prodRank n (p.1.val,p.2.val) = (finProdFinEquiv p).val := rfl

theorem prodUnrank_eq (k : Fin (m*n)) :
    prodUnrank n k.val =
      ((finProdFinEquiv.symm k).1.val, (finProdFinEquiv.symm k).2.val) := rfl

theorem prodUnrank_rank (p : Fin m × Fin n) :
    prodUnrank n (prodRank n (p.1.val,p.2.val)) = (p.1.val,p.2.val) := by
  rw [prodRank_eq p, prodUnrank_eq, Equiv.symm_apply_apply]

theorem prodRank_unrank (n k : ℕ) : prodRank n (prodUnrank n k) = k :=
  Nat.mod_add_div k n

theorem offset_mono (w : List ℕ) {i j : ℕ} (h : i ≤ j) : offset w i ≤ offset w j := by
  have he := congrArg (fun l : List ℕ => l.sum) (List.take_append_drop i (w.take j))
  simp only [List.sum_append, List.take_take, Nat.min_eq_left h] at he
  exact (Nat.le_add_right _ _).trans he.le

theorem offset_ofFn (w : Fin m → ℕ) {k : ℕ} (h : k ≤ m) :
    offset (List.ofFn w) k = ∑ i : Fin k, w (Fin.castLE h i) := by
  have he : (List.ofFn w).take k = List.ofFn (fun i : Fin k => w (Fin.castLE h i)) := by
    apply List.ext_getElem
    · simp only [List.length_take, List.length_ofFn, Nat.min_eq_left h]
    · intro i hi hi'
      simp only [List.getElem_take, List.getElem_ofFn] <;> rfl
  rw [offset, he, Fin.sum_ofFn]

theorem sigmaRank_eq {w : Fin m → ℕ} (p : (i : Fin m) × Fin (w i)) :
    sigmaRank (List.ofFn w) (p.1.val,p.2.val) = (finSigmaFinEquiv p).val := by
  change offset (List.ofFn w) p.1.val + p.2.val = _
  rw [offset_ofFn w p.1.isLt.le, finSigmaFinEquiv_apply]

theorem block_rank (w : List ℕ) (i j : ℕ) (hi : i < w.length) (hj : j < w[i]) :
    block w (sigmaRank w (i,j)) = i := by
  unfold block
  apply (List.findIdx_eq (xs := List.range w.length) (i := i)
    (by simpa only [List.length_range] using hi)).2
  simp only [List.getElem_range, decide_eq_true_eq, decide_eq_false_iff_not, sigmaRank]
  constructor
  · simp only [offset, List.sum_take_succ w i hi]
    exact Nat.add_lt_add_left hj _
  · intro r hr
    exact not_lt.mpr ((offset_mono w (show r + 1 ≤ i from hr)).trans
      (Nat.le_add_right _ j))

theorem sigmaUnrank_rank (w : List ℕ) (i j : ℕ) (hi : i < w.length) (hj : j < w[i]) :
    sigmaUnrank w (sigmaRank w (i,j)) = (i,j) := by
  simp only [sigmaUnrank, block_rank w i j hi hj]
  change (i, offset w i + j - offset w i) = (i, j)
  rw [Nat.add_sub_cancel_left]

theorem sigmaUnrank_eq {w : Fin m → ℕ} (k : Fin (∑ i, w i)) :
    sigmaUnrank (List.ofFn w) k.val =
      (((finSigmaFinEquiv (n := w)).symm k).1.val,
        ((finSigmaFinEquiv (n := w)).symm k).2.val) := by
  let p := (finSigmaFinEquiv (n := w)).symm k
  have hp : sigmaRank (List.ofFn w) (p.1.val,p.2.val) = k.val :=
    (sigmaRank_eq p).trans (congrArg Fin.val ((finSigmaFinEquiv (n := w)).apply_symm_apply k))
  have hi : p.1.val < (List.ofFn w).length := by simpa only [List.length_ofFn] using p.1.isLt
  have hj : p.2.val < (List.ofFn w)[p.1.val] := by
    rw [List.getElem_ofFn]
    exact p.2.isLt
  exact (congrArg (sigmaUnrank (List.ofFn w)) hp.symm).trans
    (sigmaUnrank_rank _ _ _ hi hj)

theorem offset_block_le (w : List ℕ) (k : ℕ) : offset w (block w k) ≤ k := by
  cases he : block w k with
  | zero => simp [offset]
  | succ i =>
    have hi : i < block w k := by rw [he]; exact Nat.lt_succ_self _
    unfold block at hi
    have hf := List.not_of_lt_findIdx hi
    simpa only [List.getElem_range, decide_eq_false_iff_not, not_lt] using hf

theorem sigmaRank_unrank (w : List ℕ) (k : ℕ) : sigmaRank w (sigmaUnrank w k) = k :=
  Nat.add_sub_of_le (offset_block_le w k)

theorem sigmaUnrank_outside (w : List ℕ) (k : ℕ) (hk : w.sum ≤ k) :
    sigmaUnrank w k = (w.length, k - w.sum) := by
  have h : block w k = w.length := by
    unfold block
    refine (List.findIdx_eq_length_of_false ?_).trans List.length_range
    intro i _
    rw [decide_eq_false_iff_not, not_lt]
    have hi := congrArg (fun l : List ℕ => l.sum) (List.take_append_drop (i+1) w)
    simp only [List.sum_append] at hi
    exact ((Nat.le_add_right _ _).trans hi.le).trans hk
  simp only [sigmaUnrank, h, offset, List.take_length]

/-- The dependent cast on the column coordinate of a diagonal block
in the compression matrix preserves its tape index. -/
theorem cast_column {w : Fin m → ℕ} {i j : Fin m} (h : i = j) (y : Fin (w j)) :
    (cast (congrArg (fun b => Fin (w b)) h.symm) y).val = y.val := by
  subst j
  rfl

end Correct

section Machines
variable {X : Type} {e : X ↪ List Bool}
  {n i k : X → ℕ} {p : X → Coord} {w : X → List ℕ}

theorem prodRank_poly (hn : ComputableInPolyTime n e encUnary)
    (hp : ComputableInPolyTime p e encCoord) :
    ComputableInPolyTime (fun x => prodRank (n x) (p x)) e encUnary :=
  unary_add' hp.snd' (unary_mul' hn hp.fst')

theorem prodUnrank_poly (hn : ComputableInPolyTime n e encUnary)
    (hk : ComputableInPolyTime k e encUnary) :
    ComputableInPolyTime (fun x => prodUnrank (n x) (k x)) e encCoord :=
  unary_divMod.comp (hk.prod hn)

/-- Flatten unary runs of one fixed symbol. Their combined length is the sum. -/
theorem total_poly (hw : ComputableInPolyTime w e encWidths) :
    ComputableInPolyTime (fun x => (w x).sum) e encUnary := by
  have hr : ComputableInPolyTime (fun z : X × ℕ => List.replicate z.2 false)
      (encProd e encUnary) (encList encBool) :=
    ComputableInPolyTime.replicate (ComputableInPolyTime.snd e encUnary)
      (ComputableInPolyTime.const false)
  have ht := length_list' (flatMapWith hr id' hw)
  exact ht.of_enc_eq fun x => congrArg encUnary (by simp [List.length_flatMap])

theorem offset_poly (hw : ComputableInPolyTime w e encWidths)
    (hi : ComputableInPolyTime i e encUnary) :
    ComputableInPolyTime (fun x => offset (w x) (i x)) e encUnary :=
  total_poly (listTakeWithInput hw hi)

theorem sigmaRank_poly (hw : ComputableInPolyTime w e encWidths)
    (hp : ComputableInPolyTime p e encCoord) :
    ComputableInPolyTime (fun x => sigmaRank (w x) (p x)) e encUnary :=
  unary_add' (offset_poly hw hp.fst') hp.snd'

theorem block_poly (hw : ComputableInPolyTime w e encWidths)
    (hk : ComputableInPolyTime k e encUnary) :
    ComputableInPolyTime (fun x => block (w x) (k x)) e encUnary := by
  have hx := ComputableInPolyTime.fst e encUnary
  have hi := ComputableInPolyTime.snd e encUnary
  have hstop := unary_lt' (hk.comp hx)
    (offset_poly (hw.comp hx) (unary_add' hi (ComputableInPolyTime.const 1)))
  have hl := listTabulate (g := fun x i => decide (k x < offset (w x) (i+1)))
    (length_list' hw) hstop
  have h := idxOfWithInput hl (ComputableInPolyTime.const true)
  simpa [block, List.idxOf, List.findIdx_map, Function.comp_def] using h

theorem sigmaUnrank_poly (hw : ComputableInPolyTime w e encWidths)
    (hk : ComputableInPolyTime k e encUnary) :
    ComputableInPolyTime (fun x => sigmaUnrank (w x) (k x)) e encCoord := by
  have hi := block_poly hw hk
  exact hi.prod (unary_sub' hk (offset_poly hw hi))

end Machines

#print axioms prodRank_poly
#print axioms prodUnrank_poly
#print axioms sigmaRank_eq
#print axioms sigmaUnrank_eq
#print axioms sigmaRank_poly
#print axioms sigmaUnrank_poly
end FPTASBoth.Index

