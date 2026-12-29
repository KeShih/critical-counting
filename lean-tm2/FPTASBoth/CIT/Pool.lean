import FPTASBoth.CIT.PoolData

/-! Polynomial-time programs on arbitrary raw inputs, including the empty pool.
The final grouping stage inherits the key order and the order within each key
from the typed engine. -/
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
open CritFPTAS CritFPTAS.CITN
open CriticalCounting.Walks.HardCore.Sample (groupK)
namespace FPTASBoth.HardInput.CIT

variable {X : Type} {e : X ↪ List Bool} {m : X → Model} {M r i : X → ℕ}
  {s : X → State} {l : X → List Choice} {idx : X → List ℕ}

namespace Pool

theorem read_poly (hl : ComputableInPolyTime l e (encList encChoice))
    (hi : ComputableInPolyTime i e encUnary) :
    ComputableInPolyTime (fun x => read (l x) (i x)) e encChoice :=
  listGetDWithInput hl hi ([],0,0)

theorem total_poly (hl : ComputableInPolyTime l e (encList encChoice)) :
    ComputableInPolyTime (fun x => total (l x)) e encRat :=
  rat_sum.comp (mapWithInput (f := fun _ (a : Choice) => a.2.2) hl
    (ComputableInPolyTime.snd e encChoice).snd'.snd')

theorem gram_poly (d : ℕ) {a b : X → Choice}
    (hm : ComputableInPolyTime m e encModel)
    (hs : ComputableInPolyTime s e encState)
    (hr : ComputableInPolyTime r e encUnary)
    (ha : ComputableInPolyTime a e encChoice)
    (hb : ComputableInPolyTime b e encChoice) :
    ComputableInPolyTime (fun x => gram d (m x) (s x) (r x) (a x) (b x)) e encRat :=
  rat_mul' (rat_mul' ha.snd'.fst' hb.snd'.fst')
    (avoid_poly d hm hs (listAppend' ha.fst' hb.fst') hr)

theorem prepare_poly (d : ℕ)
    (hm : ComputableInPolyTime m e encModel)
    (hr : ComputableInPolyTime r e encUnary)
    (hs : ComputableInPolyTime s e encState)
    (hl : ComputableInPolyTime l e (encList encChoice)) :
    ComputableInPolyTime (fun x => prepare d (m x) (r x) (s x) (l x)) e Greedy.encInput := by
  have hx := ComputableInPolyTime.fst e encUnary
  have hi := ComputableInPolyTime.snd e encUnary
  have hn := length_list' hl
  have ha := read_poly (hl.comp hx) hi
  have hw := listTabulate (g := fun x j => (read (l x) j).2.2 / total (l x)) hn
    (rat_div' ha.snd'.snd' ((total_poly hl).comp hx))
  have hp := ComputableInPolyTime.fst (encProd e encUnary) encUnary
  have hj := ComputableInPolyTime.snd (encProd e encUnary) encUnary
  have hb := read_poly ((hl.comp hx).comp hp) hj
  have hk := gram_poly d ((hm.comp hx).comp hp) ((hs.comp hx).comp hp)
    ((hr.comp hx).comp hp) (ha.comp hp) hb
  have hrow := listTabulate (g := fun (p : X × ℕ) j =>
    gram d (m p.1) (s p.1) (r p.1) (read (l p.1) p.2) (read (l p.1) j)) (hn.comp hx) hk
  exact hn.prod (hw.prod (listTabulate (g := fun x j =>
    (List.range (l x).length).map fun k =>
      gram d (m x) (s x) (r x) (read (l x) j) (read (l x) k)) hn hrow))

theorem emit_poly (hM : ComputableInPolyTime M e encUnary)
    (hs : ComputableInPolyTime s e encState)
    (hl : ComputableInPolyTime l e (encList encChoice))
    (hidx : ComputableInPolyTime idx e (encList encUnary))
    (hi : ComputableInPolyTime i e encUnary) :
    ComputableInPolyTime (fun x => emit (M x) (s x) (l x) (idx x) (i x)) e encRecord := by
  have ha := read_poly hl hi
  have hc := rat_natCast.comp (unary_to_binary.comp (countWithInput hidx hi))
  have hd := rat_natCast.comp (unary_to_binary.comp hM)
  exact hs.prod (ha.fst'.prod (ha.snd'.fst'.prod (rat_div' (rat_mul' hc (total_poly hl)) hd)))

theorem collect_poly (hM : ComputableInPolyTime M e encUnary)
    (hs : ComputableInPolyTime s e encState)
    (hl : ComputableInPolyTime l e (encList encChoice))
    (hidx : ComputableInPolyTime idx e (encList encUnary)) :
    ComputableInPolyTime (fun x => collect (M x) (s x) (l x) (idx x)) e
      (encList encRecord) := by
  have hx := ComputableInPolyTime.fst e encUnary
  have hi := ComputableInPolyTime.snd e encUnary
  have hscan := filterWithInput (test := fun x j => decide (j ∈ idx x))
    (unary_range' (length_list' hl)) (decide_mem (hidx.comp hx) hi)
  exact mapWithInput (f := fun x => emit (M x) (s x) (l x) (idx x)) hscan
    (emit_poly (hM.comp hx) (hs.comp hx) (hl.comp hx) (hidx.comp hx) hi)
end Pool

theorem pool_poly (d : ℕ)
    (hm : ComputableInPolyTime m e encModel)
    (hM : ComputableInPolyTime M e encUnary)
    (hr : ComputableInPolyTime r e encUnary)
    (hs : ComputableInPolyTime s e encState)
    (hl : ComputableInPolyTime l e (encList encChoice)) :
    ComputableInPolyTime (fun x => pool d (m x) (M x) (r x) (s x) (l x)) e
      (encList encRecord) :=
  Pool.collect_poly hM hs hl (Greedy.solvePoly.comp ((Pool.prepare_poly d hm hr hs hl).prod hM))

def herdGroups (d : ℕ) (m : Model) (M r : ℕ) (l : List Record) : List Record :=
  (groupK l).flatMap fun z => pool d m M r z.1 z.2

theorem herdGroups_eq {d n : ℕ} (P : DirectedProblem (Fin n) d) (c : CSpec (Fin n) d)
    (k h : ℕ) (fin : CSt (Fin n) c.J k → ℚ) (M r : ℕ)
    (l : List (CSt (Fin n) c.J k × EngA.Cand (Fin n))) :
    herdGroups d (model P c k) M r (l.map fun p => (state p.1,choice p.2)) =
      ((groupK l).flatMap fun z => EngA.herdPool (cInst P c k h fin) M r z.1 z.2).map record := by
  rw [herdGroups,group_map state_injective choice l,List.flatMap_map,List.map_flatMap]
  simp only [pool_eq P c k h fin]

theorem herdGroups_poly (d : ℕ) {a : X → List Record}
    (hm : ComputableInPolyTime m e encModel)
    (hM : ComputableInPolyTime M e encUnary)
    (hr : ComputableInPolyTime r e encUnary)
    (ha : ComputableInPolyTime a e (encList encRecord)) :
    ComputableInPolyTime (fun x => herdGroups d (m x) (M x) (r x) (a x)) e
      (encList encRecord) := by
  have hx := ComputableInPolyTime.fst e (encProd encState (encList encChoice))
  have hz := ComputableInPolyTime.snd e (encProd encState (encList encChoice))
  exact flatMapWithInput (f := fun x (z : State × List Choice) => pool d (m x) (M x) (r x) z.1 z.2)
    (group_poly (v := encState) (y := encChoice) ha)
    (pool_poly d (hm.comp hx) (hM.comp hx) (hr.comp hx) hz.fst' hz.snd')

#print axioms pool_poly
#print axioms herdGroups_eq
#print axioms herdGroups_poly
end FPTASBoth.HardInput.CIT
