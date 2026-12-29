import FPTASBoth.HardBlockBasic

/-! Polynomial-time certificates on the entire raw domain. The list
length and unary widths come from the input. The two endpoint lists
are simply concatenated in order, so malformed endpoints also have
output length bounded by their combined length. -/

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
namespace FPTASBoth.HardInput.Store.Block
open ObjMerge (Item encItem)

variable {X : Type} {e : X ↪ List Bool}
  {s w i j t : X → ℕ} {A : X → Mat} {p : X → Item} {a b : X → Obj}
  {os : X → List Obj} {q : X → ℚ}

theorem cell_poly (hs : ComputableInPolyTime s e encUnary)
    (hw : ComputableInPolyTime w e encUnary) (hA : ComputableInPolyTime A e encM)
    (hi : ComputableInPolyTime i e encUnary) (hj : ComputableInPolyTime j e encUnary) :
    ComputableInPolyTime (fun x => cell (s x) (w x) (A x) (i x) (j x)) e encRat := by
  have ht := unary_add' hs hw
  have hrow := decide_and (unary_le' hs hi) (unary_lt' hi ht)
  have hcol := decide_and (unary_le' hs hj) (unary_lt' hj ht)
  exact ite_decide (decide_and hrow hcol)
    (LA.readM_poly hA (unary_sub' hi hs) (unary_sub' hj hs)) (ComputableInPolyTime.const 0)

theorem pad_poly (ht : ComputableInPolyTime t e encUnary)
    (hs : ComputableInPolyTime s e encUnary) (hw : ComputableInPolyTime w e encUnary)
    (hA : ComputableInPolyTime A e encM) :
    ComputableInPolyTime (fun x => pad (t x) (s x) (w x) (A x)) e encM := by
  have hx := ComputableInPolyTime.fst (encProd e encUnary) encUnary
  have hj := ComputableInPolyTime.snd (encProd e encUnary) encUnary
  exact LA.tabMat_poly (f := fun x => cell (s x) (w x) (A x)) ht ht
    (cell_poly (hs.comp hx.fst') (hw.comp hx.fst') (hA.comp hx.fst') hx.snd' hj)

theorem place_poly (ht : ComputableInPolyTime t e encUnary)
    (hs : ComputableInPolyTime s e encUnary) (hw : ComputableInPolyTime w e encUnary)
    (hp : ComputableInPolyTime p e encItem) :
    ComputableInPolyTime (fun x => place (t x) (s x) (w x) (p x)) e encItem :=
  hp.fst'.prod (pad_poly ht hs hw hp.snd')

theorem embed_poly (ht : ComputableInPolyTime t e encUnary)
    (hs : ComputableInPolyTime s e encUnary) (ha : ComputableInPolyTime a e encObj) :
    ComputableInPolyTime (fun x => embed (t x) (s x) (a x)) e (encList encItem) := by
  have hx := ComputableInPolyTime.fst e encItem
  have hp := ComputableInPolyTime.snd e encItem
  exact mapWithInput (f := fun x => place (t x) (s x) (a x).1) ha.snd'.fst'
    (place_poly (ht.comp hx) (hs.comp hx) (ha.fst'.comp hx) hp)

theorem bsum_poly (ha : ComputableInPolyTime a e encObj)
    (hb : ComputableInPolyTime b e encObj) :
    ComputableInPolyTime (fun x => bsum (a x) (b x)) e encObj := by
  have ht := unary_add' ha.fst' hb.fst'
  have he := listAppend' (embed_poly ht (ComputableInPolyTime.const 0) ha)
    (embed_poly ht ha.fst' hb)
  have hf := listAppend' ha.snd'.snd'.fst' hb.snd'.snd'.fst'
  have hu := listAppend' ha.snd'.snd'.snd' hb.snd'.snd'.snd'
  exact ht.prod (he.prod (hf.prod hu))

theorem scale_poly (hq : ComputableInPolyTime q e encRat)
    (ha : ComputableInPolyTime a e encObj) :
    ComputableInPolyTime (fun x => scale (q x) (a x)) e encObj :=
  ha.fst'.prod (ha.snd'.fst'.prod (ha.snd'.snd'.fst'.prod
    (LA.scaleVec_poly hq ha.snd'.snd'.snd')))

theorem widths_poly (ho : ComputableInPolyTime os e (encList encObj)) :
    ComputableInPolyTime (fun x => widths (os x)) e Index.encWidths := by
  have ha : ComputableInPolyTime (fun a : Obj => a) encObj encObj := ComputableInPolyTime.id'
  exact (ComputableInPolyTime.map ha.fst').comp ho

theorem total_poly (ho : ComputableInPolyTime os e (encList encObj)) :
    ComputableInPolyTime (fun x => total (os x)) e encUnary :=
  Index.total_poly (widths_poly ho)

theorem entries_poly (ho : ComputableInPolyTime os e (encList encObj)) :
    ComputableInPolyTime (fun x => entries (os x)) e (encList encItem) := by
  have hz := (ComputableInPolyTime.zipIdx encObj).comp ho
  have hx := ComputableInPolyTime.fst e (encProd encObj encUnary)
  have hp := ComputableInPolyTime.snd e (encProd encObj encUnary)
  have hs := Index.offset_poly ((widths_poly ho).comp hx) hp.snd'
  exact flatMapWithInput
    (f := fun x (p : Obj × ℕ) => embed (total (os x)) (Index.offset (widths (os x)) p.2) p.1)
    hz (embed_poly ((total_poly ho).comp hx) hs hp.fst')

theorem sumObj_poly (ho : ComputableInPolyTime os e (encList encObj)) :
    ComputableInPolyTime (fun x => sumObj (os x)) e encObj := by
  have ha := ComputableInPolyTime.snd e encObj
  have hf := flatMapWithInput (f := fun _ (a : Obj) => a.2.2.1) ho ha.snd'.snd'.fst'
  have hu := flatMapWithInput (f := fun _ (a : Obj) => a.2.2.2) ho ha.snd'.snd'.snd'
  exact (total_poly ho).prod ((entries_poly ho).prod (hf.prod hu))

theorem sumObj_machine : ComputableInPolyTime sumObj (encList encObj) encObj :=
  sumObj_poly ComputableInPolyTime.id'

theorem scale_machine : ComputableInPolyTime (fun p : ℚ × Obj => scale p.1 p.2)
    (encProd encRat encObj) encObj :=
  scale_poly (ComputableInPolyTime.fst encRat encObj) (ComputableInPolyTime.snd encRat encObj)

end FPTASBoth.HardInput.Store.Block
