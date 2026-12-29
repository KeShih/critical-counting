import FPTASBoth.IndexRealize
import FPTASBoth.HardMergeRead

/-! Direct sums of stored objectives. Each input entry is copied once into
a square of side equal to the sum of all widths. There is no iteration
on a growing encoded matrix. The offset is the sum of the preceding
widths, even when some blocks have no entries or zero width. -/

open CritFPTAS (ObjRepT)
namespace FPTASBoth.HardInput.Store.Block
open ObjMerge (Item Core read_matrix)

def cell (s w : ℕ) (A : Mat) (i j : ℕ) : ℚ :=
  if (s ≤ i ∧ i < s + w) ∧ (s ≤ j ∧ j < s + w)
  then LA.readM A (i - s) (j - s) else 0

/-- On a ragged input use zero for a missing cell and ignore cells
outside the stated width. -/
def pad (t s w : ℕ) (A : Mat) : Mat :=
  LA.tabMat t t (cell s w A)

def place (t s w : ℕ) (p : Item) : Item := (p.1, pad t s w p.2)

def embed (t s : ℕ) (a : Obj) : List Item := a.2.1.map (place t s a.1)

def bsum (a b : Obj) : Obj :=
  (a.1 + b.1, embed (a.1 + b.1) 0 a ++ embed (a.1 + b.1) a.1 b,
    a.2.2.1 ++ b.2.2.1, a.2.2.2 ++ b.2.2.2)

def widths (os : List Obj) : List ℕ := os.map Prod.fst
def total (os : List Obj) : ℕ := (widths os).sum

def entries (os : List Obj) : List Item :=
  os.zipIdx.flatMap fun p => embed (total os) (Index.offset (widths os) p.2) p.1

def sumObj (os : List Obj) : Obj :=
  (total os, entries os, os.flatMap (fun a => a.2.2.1), os.flatMap (fun a => a.2.2.2))

def scale (q : ℚ) (a : Obj) : Obj :=
  (a.1, a.2.1, a.2.2.1, LA.scaleVec q a.2.2.2)

variable {m n d : ℕ}

theorem pad_left (n : ℕ) (A : Core m) :
    pad (m+n) 0 m (matrix A) = matrix (ObjRepT.blk₁ (rb := n) A) := by
  rw [pad, LA.tabMat_eq]
  refine congrArg (LA.mat (m := m+n) (n := m+n)) ?_
  funext i j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;>
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;>
    simp only [cell, ObjRepT.blk₁, Fin.addCases_left, Fin.addCases_right,
      Fin.val_castAdd, Fin.val_natAdd, Nat.sub_zero, Nat.zero_add, read_matrix] <;>
    split_ifs <;> first | rfl | omega

theorem pad_right (m : ℕ) (A : Core n) :
    pad (m+n) m n (matrix A) = matrix (ObjRepT.blk₂ (ra := m) A) := by
  rw [pad, LA.tabMat_eq]
  refine congrArg (LA.mat (m := m+n) (n := m+n)) ?_
  funext i j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;>
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;>
    simp only [cell, ObjRepT.blk₂, Fin.addCases_left, Fin.addCases_right,
      Fin.val_castAdd, Fin.val_natAdd, Nat.add_sub_cancel_left, read_matrix] <;>
    split_ifs <;> first | rfl | omega

theorem read_pad {t i j : ℕ} (s w : ℕ) (A : Mat) (hi : i < t) (hj : j < t) :
    LA.readM (pad t s w A) i j = cell s w A i j := by
  rw [pad, LA.tabMat_eq]
  exact LA.readM_eq (m := t) (n := t)
    (fun u v => cell s w A u.val v.val) ⟨i,hi⟩ ⟨j,hj⟩

/-- Re-embedding the tail of a direct sum simply shifts every block.
The statement holds for arbitrary, possibly ragged raw input matrices. -/
theorem pad_shift (a t s w : ℕ) (A : Mat) (h : s+w ≤ t) :
    pad (a+t) a t (pad t s w A) = pad (a+t) (a+s) w A := by
  change LA.tabMat (a+t) (a+t) (cell a t (pad t s w A)) =
    LA.tabMat (a+t) (a+t) (cell (a+s) w A)
  simp only [LA.tabMat_eq]
  refine congrArg (LA.mat (m := a+t) (n := a+t)) ?_
  funext i j
  by_cases hb : (a ≤ i.val ∧ i.val < a+t) ∧ (a ≤ j.val ∧ j.val < a+t)
  · rw [cell, if_pos hb, read_pad (t := t) (i := i.val-a) (j := j.val-a) s w A (by omega) (by omega)]
    simp only [cell, Nat.sub_sub]
    split_ifs <;> first | rfl | omega
  · have hf : ¬ ((a+s ≤ i.val ∧ i.val < a+s+w) ∧ (a+s ≤ j.val ∧ j.val < a+s+w)) := by
      omega
    simp only [cell, if_neg hb, if_neg hf]

theorem bsum_eq (a b : ObjRepT (Fin n) d) :
    bsum (obj a) (obj b) = obj (ObjRepT.bsum a b) := by
  simp only [bsum, embed, place, obj, ObjRepT.bsum, List.map_append, List.map_map,
    Function.comp_def, pad_left, pad_right, List.ofFn_add, Fin.append_left', Fin.append_right]

theorem scale_eq (q : ℚ) (a : ObjRepT (Fin n) d) :
    scale q (obj a) = obj (ObjRepT.smulQ q a) := by
  change (a.r, (obj a).2.1, (obj a).2.2.1, LA.scaleVec q (LA.vec a.e)) = _
  rw [LA.scaleVec_eq] <;> rfl

theorem total_cons (a : Obj) (os : List Obj) :
    total (a :: os) = a.1 + total os := by
  simp only [total, widths, List.map_cons, List.sum_cons]

theorem offset_cons (a : Obj) (os : List Obj) (i : ℕ) :
    Index.offset (widths (a :: os)) (i+1) = a.1 + Index.offset (widths os) i := by
  simp only [Index.offset, widths, List.map_cons, List.take_succ_cons, List.sum_cons]

theorem offset_zero (os : List Obj) : Index.offset (widths os) 0 = 0 := by
  simp [Index.offset]

theorem fits {os : List Obj} {p : Obj × ℕ} (hp : p ∈ os.zipIdx) :
    Index.offset (widths os) p.2 + p.1.1 ≤ total os := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hp
  have hi' : i < (widths os).length := by simpa only [widths,
    List.length_map, List.length_zipIdx] using hi
  have h := Index.offset_mono (widths os) (show i+1 ≤ (widths os).length from hi')
  simp only [Index.offset, List.sum_take_succ (widths os) i hi', List.take_length] at h
  simpa only [List.getElem_zipIdx, Nat.zero_add, Index.offset, total, widths,
    List.getElem_map] using h

theorem entries_cons (a : Obj) (os : List Obj) :
    entries (a :: os) = embed (a.1 + total os) 0 a ++
      (entries os).map (place (a.1 + total os) a.1 (total os)) := by
  simp only [entries, List.zipIdx_cons, List.zipIdx_succ, List.flatMap_cons,
    List.flatMap_map, List.map_flatMap, total_cons, offset_zero]
  refine congrArg (List.append (embed (a.1 + total os) 0 a)) ?_
  apply List.flatMap_congr
  rintro ⟨b,i⟩ hb
  have h : Index.offset (widths os) i + b.1 ≤ total os := fits hb
  have hpad (A : Mat) := pad_shift a.1 (total os) (Index.offset (widths os) i) b.1 A h
  simp only [offset_cons, embed, List.map_map, Function.comp_def, place, hpad]
  rfl

theorem sumObj_cons (a : Obj) (os : List Obj) :
    sumObj (a :: os) = bsum a (sumObj os) := by
  simp only [sumObj, bsum, total_cons, entries_cons, List.flatMap_cons] <;> rfl

/-- Equality of full encodings. In particular repeated keys remain in
their original order, with no merging or sorting. -/
theorem sumObj_eq (os : List (ObjRepT (Fin n) d)) :
    sumObj (os.map obj) = obj (CritFPTAS.ContactAsm.objSumL os) := by
  induction os with
  | nil => simp [sumObj, total, widths, entries, obj, CritFPTAS.ContactAsm.objSumL, ObjRepT.zero]
  | cons a os ih =>
    rw [List.map_cons, sumObj_cons, ih, bsum_eq, CritFPTAS.ContactAsm.objSumL]

end FPTASBoth.HardInput.Store.Block
