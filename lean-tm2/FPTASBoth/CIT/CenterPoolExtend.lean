import FPTASBoth.CIT.CenterData
import FPTASBoth.CIT.Transitions

/-! Live extensions of centres in the order of the original letter list.
Transition lookup uses the position in that list. The new visit stores
the canonical code of the letter at that position. -/
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
open CritFPTAS CritFPTAS.CITN
open CriticalCounting.Walks.HardCore.Sample (groupK)
namespace FPTASBoth.HardInput.CIT

variable {n d : ℕ} {X : Type} {e : X ↪ List Bool}
  {p : X → Problem.Raw} {c : X → Center} {l : X → List Center}

namespace CenterPool

def plain (p : Problem.Raw) : Model := (p,(0,[],[],[],none),0)

def seed (u : Dart) : State := (u,0,0,0)

def depart (u : Dart) (i : ℕ) : Visits :=
  u.elim [] fun z => [(z.2,z.1,i)]

def next (d : ℕ) (c : Center) (i : ℕ) (a : Arc) : List (Dart × Center) :=
  if a.2.2.2 = 0 then [] else
    if hit a.2.1 c.2.1 then [] else
      [(a.1.1,a.1.1,c.2.1 ++ a.2.2.1,c.2.2.1 ++ depart c.1 i,c.2.2.2 / (CritFPTAS.CITN.nL d : ℚ))]

theorem letters_eq (d : ℕ) :
    (List.finRange (CritFPTAS.CITN.nL d)).map (letQ (d := d)) = KEnum.lettersQ d :=
  List.map_get_finRange (KEnum.lettersQ d)

theorem transition_plain (P : DirectedProblem (Fin n) d) (u : WSt (Fin n)) (i : Fin (CritFPTAS.CITN.nL d)) :
    transition d (plain (Problem.pack P)) (seed (dart u)) i.val =
      arc (cStep P wSpec 0 (u,0,0,0) (letQ i)) :=
  transition_eq P wSpec 0 (u,0,0,0) i

theorem depart_eq (u : WSt (Fin n)) (a : Letter d) :
    depart (dart u) (Keys.packLetter a) = visits (hType u a) := by
  cases u <;> rfl

theorem visits_append (a b : List (Fin n × MoveType (Fin n) d)) :
    visits (a ++ b) = visits a ++ visits b := by
  rw [visits,List.map_append] <;> rfl

theorem depart_poly {u : X → Dart} (hu : ComputableInPolyTime u e encDart) (i : ℕ) :
    ComputableInPolyTime (fun x => depart (u x) i) e encVisits := by
  have hz := ComputableInPolyTime.snd e (encProd encOpt encUnary)
  exact optionElimWithInput (body := fun _ (z : Opt × ℕ) => [(z.2,z.1,i)]) hu (const [])
    (cons' (hz.snd'.prod (hz.fst'.prod (const i))) (const []))

theorem next_poly (d i : ℕ) {a : X → Arc}
    (hc : ComputableInPolyTime c e encCenter) (ha : ComputableInPolyTime a e encArc) :
    ComputableInPolyTime (fun x => next d (c x) i (a x)) e
      (encList (encProd encDart encCenter)) := by
  have hw := ha.snd'.snd'.snd'
  have hu := ha.fst'.fst'
  have hE := listAppend' hc.snd'.fst' ha.snd'.snd'.fst'
  have hD := listAppend' hc.snd'.snd'.fst' (depart_poly hc.fst' i)
  have hm := rat_div' hc.snd'.snd'.snd' (const (CritFPTAS.CITN.nL d : ℚ))
  exact ite_decide (hw.decide_eq' (const 0)) (const [])
    (ComputableInPolyTime.ite (hit_poly ha.snd'.fst' hc.snd'.fst') (const [])
      (cons' (hu.prod (hu.prod (hE.prod (hD.prod hm)))) (const [])))

end CenterPool

def centerExtend (d : ℕ) (p : Problem.Raw) (c : Center) : List (Dart × Center) :=
  (List.finRange (CritFPTAS.CITN.nL d)).flatMap fun i =>
    CenterPool.next d c (Keys.packLetter (letQ i))
      (transition d (CenterPool.plain p) (CenterPool.seed c.1) i.val)

theorem centerExtend_eq (P : DirectedProblem (Fin n) d) (c : HRec (Fin n) d) :
    centerExtend d (Problem.pack P) (center c) =
      (hExtend P c).map fun z => (dart z.1,center z.2) := by
  rw [centerExtend,hExtend,← CenterPool.letters_eq d,List.flatMap_map,List.map_flatMap]
  apply List.flatMap_congr
  intro i _
  simp only [center,CenterPool.transition_plain,CenterPool.next,arc,state,hit_eq,
    CenterPool.depart_eq]
  split
  · rfl
  · split
    · rfl
    · simp only [List.map_cons,List.map_nil,center,List.map_append,CenterPool.visits_append]

theorem centerExtend_poly (d : ℕ) (hp : ComputableInPolyTime p e Problem.encRaw)
    (hc : ComputableInPolyTime c e encCenter) :
    ComputableInPolyTime (fun x => centerExtend d (p x) (c x)) e
      (encList (encProd encDart encCenter)) := by
  have hm : ComputableInPolyTime (fun x => CenterPool.plain (p x)) e encModel :=
    hp.prod (const (((0,[],[],[],none) : Spec), (0 : ℕ)))
  have hs : ComputableInPolyTime (fun x => CenterPool.seed (c x).1) e encState :=
    hc.fst'.prod (const (0,0,0))
  exact flatMapConst (List.finRange (CritFPTAS.CITN.nL d)) (f := fun x i =>
      CenterPool.next d (c x) (Keys.packLetter (letQ i))
        (transition d (CenterPool.plain (p x)) (CenterPool.seed (c x).1) i.val))
    (fun i _ => CenterPool.next_poly d (Keys.packLetter (letQ i)) hc
      (transition_poly d hm hs (const i.val)))

def centerGroups (d : ℕ) (p : Problem.Raw) (l : List Center) : List (Dart × List Center) :=
  groupK (l.flatMap (centerExtend d p))

theorem centerGroups_eq (P : DirectedProblem (Fin n) d) (l : List (HRec (Fin n) d)) :
    centerGroups d (Problem.pack P) (l.map center) =
      (groupK (l.flatMap (hExtend P))).map fun z => (dart z.1,z.2.map center) := by
  rw [centerGroups,← group_map dart_injective center,List.flatMap_map,List.map_flatMap]
  apply congrArg groupK
  exact List.flatMap_congr (fun c _ => centerExtend_eq P c)

theorem centerGroups_poly (d : ℕ) (hp : ComputableInPolyTime p e Problem.encRaw)
    (hl : ComputableInPolyTime l e (encList encCenter)) :
    ComputableInPolyTime (fun x => centerGroups d (p x) (l x)) e
      (encList (encProd encDart (encList encCenter))) :=
  group_poly (flatMapWithInput (f := fun x => centerExtend d (p x)) hl
    (centerExtend_poly d (hp.comp (ComputableInPolyTime.fst e encCenter))
      (ComputableInPolyTime.snd e encCenter)))

#print axioms centerExtend_eq
#print axioms centerExtend_poly
#print axioms centerGroups_eq
#print axioms centerGroups_poly
end FPTASBoth.HardInput.CIT
