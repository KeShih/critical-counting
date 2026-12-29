import FPTASBoth.Ising.Poly

/-!
# Reading one query from a signed mixture

For the singleton query only the first signed dart with the specified head
can contribute. Keep the flags for this head, the requested dart and the sign.
All computation of the flags and the weights remains charged to the producer.
-/

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
open CriticalCounting.Ising.Proposal
open CriticalCounting.Walks.Ising CriticalCounting.Walks.Ising.Final
open CriticalCounting.Walks.Ising.Lists CriticalCounting.Walks.Ising.Table

namespace FPTASBoth.Ising

abbrev Marker := Bool × Bool × Bool
abbrev MarkedRow := ℚ × List Marker
abbrev MarkedMix := List MarkedRow
abbrev encMarker : Marker ↪ List Bool := encProd encBool (encProd encBool encBool)
abbrev encMarkedRow : MarkedRow ↪ List Bool := encProd encRat (encList encMarker)
abbrev encMarkedMix : MarkedMix ↪ List Bool := encList encMarkedRow

def score (s : Marker) : ℚ := if s.2.1 then (if s.2.2 then 1 else -1) else 0

def readList (l : List Marker) : ℚ :=
  score ((l.filter Prod.fst).headD (false,false,false))

def readRow (p : MarkedRow) : ℚ := p.1 * readList p.2

def readMix (m : MarkedMix) : ℚ := (m.map readRow).sum

section Mark
variable {V D : Type} [DecidableEq V] [DecidableEq D]
    (N : TurnNet V D ℚ) (x : V) (a : D)

def markList (l : SList D) : List Marker :=
  l.map fun p => (decide (N.head p.1 = x), decide (a = p.1), p.2)

def markMix (m : Mix D) : MarkedMix :=
  m.map fun p => (p.1, markList N x a p.2)

theorem readList_markList (l : SList D) :
    readList (markList N x a l) = ansQ N l {x} a := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    obtain ⟨b,σ⟩ := p
    by_cases hx : N.head b = x
    · simp [readList, score, markList, ansQ, sgnK, hx]
    · simpa [readList, markList, ansQ, hx] using ih

theorem readMix_markMix (m : Mix D) :
    readMix (markMix N x a m) = mansQ N m {x} a := by
  simp only [readMix, markMix, List.map_map, Function.comp_def, readRow,
    readList_markList, mansQ]

end Mark

variable {n l Δ : ℕ}

theorem insertion_turn (G : QMultigraph (Fin n) (Fin l)) (ok : G.Fits Δ)
    (hd : 2 ≤ Δ) (k : Fin l) :
    (rawNet G ok k).Q (insArr k) (insDep G hd k) = 1 := by
  let N := rawNet G ok k
  let a : XDart (Fin n) (Fin l) Δ := insArr k
  let b := insDep G hd k
  have hn : b ≠ rev a := by simp [a, b, insArr, insDep, rev]
  have ht : N.tail b = N.head a :=
    (tail_insDep G ok hd k).trans (head_insArr G ok hd k).symm
  change (if N.tail b = N.head a ∧ b ≠ rev a then wQ b * hQ b / hQ a else 0) = 1
  rw [if_pos ⟨ht, hn⟩]
  have hne : ((Δ - 1 : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (show Δ - 1 ≠ 0 by omega)
  simp [b, a, insDep, insArr, wQ, hQ, hNum, hne]

/-- The exact target for a table implementation. A term at insertion k
contains its rational weight and one marker for each signed dart, in order. -/
def markedTable (hΔ : 3 ≤ Δ) (p : Query Δ) : MarkedMix :=
  if h : p.2 < p.1.val.2.1.length then
    let G := graph p.1
    let k : Fin p.1.val.2.1.length := ⟨p.2,h⟩
    let N := rawNet G (fits p.1) k
    let x := insPort G (show 2 ≤ Δ by omega) k
    let b := insDep G (show 2 ≤ Δ by omega) k
    markMix N x (insArr k) (tblF N x b (countM Δ p.1) (countJ Δ p.1)
      (dartList p.1.val.1 p.1.val.2.1.length Δ) 1 b)
  else []

theorem rawInsert_eq (hΔ : 3 ≤ Δ) (p : Query Δ) :
    rawInsert hΔ p =
      if p.2 < p.1.val.2.1.length then 1 + readMix (markedTable hΔ p) else 0 := by
  by_cases h : p.2 < p.1.val.2.1.length
  · rw [rawInsert, dif_pos h, if_pos h, insHat, insertion_turn, one_mul,
      fetch_tblStored _ _ _ _ _ (fun b => mem_dartList b)]
    simp only [markedTable, dif_pos h, readMix_markMix]
  · rw [rawInsert, dif_neg h, if_neg h]

theorem readList_poly :
    ComputableInPolyTime readList (encList encMarker) encRat := by
  have hhit : ComputableInPolyTime (fun p : Marker => p.1) encMarker encBool :=
    ComputableInPolyTime.fst _ _
  have hf := ComputableInPolyTime.filter hhit
  have hs : ComputableInPolyTime score encMarker encRat :=
    ComputableInPolyTime.of_finite _
  exact hs.comp (listHeadDWithInput hf (ComputableInPolyTime.const (false,false,false)))

theorem readMix_poly :
    ComputableInPolyTime readMix encMarkedMix encRat := by
  have hrow : ComputableInPolyTime readRow encMarkedRow encRat :=
    rat_mul' (ComputableInPolyTime.fst _ _) (readList_poly.comp (ComputableInPolyTime.snd _ _))
  exact rat_sum.comp (ComputableInPolyTime.map hrow)

theorem in_range_poly (Δ : ℕ) : ComputableInPolyTime
    (fun p : Query Δ => decide (p.2 < p.1.val.2.1.length)) (encQuery Δ) encBool := by
  have hx := ComputableInPolyTime.fst (encChecked Δ) encUnary
  have hl := length_list' (rows_poly.comp ((checked_val_poly Δ).comp hx))
  exact unary_lt' (ComputableInPolyTime.snd _ _) hl

theorem rawInsert_poly_of_markedTable (hΔ : 3 ≤ Δ)
    (ht : ComputableInPolyTime (markedTable hΔ) (encQuery Δ) encMarkedMix) :
    ComputableInPolyTime (rawInsert hΔ) (encQuery Δ) encRat := by
  have hq := rat_add' (ComputableInPolyTime.const 1) (readMix_poly.comp ht)
  have h := ite_decide (in_range_poly Δ) hq (ComputableInPolyTime.const 0)
  exact h.of_enc_eq fun p => congrArg encRat (rawInsert_eq hΔ p)

end FPTASBoth.Ising

