import FPTASBoth.CIT.Data
import FPTASBoth.HardMerge
import FPTASBoth.HardLocalReport
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Max
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat

/-! Single transitions of the capped walk and report tracker. Raw letter indices
are first translated to the canonical code of the corresponding letter. The
proof does not require an extra uniqueness property of the enumeration. -/

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
open CritFPTAS CritFPTAS.CITN
open CriticalCounting.Walks.HardCore.Sample (groupK)
namespace FPTASBoth.HardInput.CIT

variable {n d : ℕ}

def hit (a : Opt) (E : List ℕ) : Bool :=
  a.elim false fun x => decide (x ∈ E)

theorem hit_eq (a : Option (Fin n)) (E : List (Fin n)) :
    hit (a.map Fin.val) (E.map Fin.val) = EngA.hit a E := by
  cases a with
  | none => rfl
  | some y =>
    change decide (y.val ∈ E.map Fin.val) = decide (y ∈ E)
    rw [Bool.eq_iff_iff,decide_eq_true_eq,decide_eq_true_eq,Problem.mem_vals]

theorem hit_poly {X : Type} {e : X ↪ List Bool} {a : X → Opt} {E : X → List ℕ}
    (ha : ComputableInPolyTime a e encOpt) (hE : ComputableInPolyTime E e (encList encUnary)) :
    ComputableInPolyTime (fun x => hit (a x) (E x)) e encBool :=
  optionElimWithInput (body := fun x (y : ℕ) => decide (y ∈ E x)) ha (const false)
    (decide_mem (hE.comp (ComputableInPolyTime.fst e encUnary))
      (ComputableInPolyTime.snd e encUnary))

namespace Trans

def inc (j a : ℕ) (b : Bool) := if b then min (a+1) (j+1) else a

def track (k : ℕ) (req : List Keys.Reading) (v : ℕ) (m : Keys.Move) (count : ℕ) : Bool × ℕ :=
  let h := req.find? (fun x => decide (x.1 = v))
  if h.isSome then
    if (h.getD (0,none)).2 = some m then (true, inc k count true) else (false,count)
  else (true,count)

def code (d l : ℕ) : ℕ := Local.letterAt (Keys.packLetter (d := d)) 0 l

def slotIndex (d i : ℕ) : ℕ :=
  Local.letterAt (fun ℓ : Letter d => (ℓ.1 ℓ.2).val) 0 i

def dead (s : State) : Arc := ((none,s.2),none,[],0)

def arrival (d : ℕ) (m : Model) (s : State) (p : Opt) (v i y : ℕ) : Arc :=
  let c := m.2.1
  let a := inc c.1 s.2.1 (decide ((v,p,i) ∈ c.2.1))
  let b := inc c.1 s.2.2.1 (decide ((v,p,i) ∈ c.2.2.1))
  let er := v :: Local.earlier d m.1 p v i
  let tr := track m.2.2 c.2.2.2.1 v (p,i) s.2.2.2
  ((some (some v,y),a,b,tr.2),some y,er,if tr.1 && !hit c.2.2.2.2 er then 1 else 0)

theorem inc_eq {J : ℕ} (a : Fin (J + 2)) (b : Bool) :
    inc J a.val b = (capInc a b).val := by
  cases b <;> rfl

theorem track_eq (k : ℕ) (req : List (Fin n × Option (MoveType (Fin n) d))) (v : Fin n)
    (m : MoveType (Fin n) d) (t : Fin (k + 2)) :
    track k (req.map Keys.packReading) v.val (Keys.packMove m) t.val =
      ((trkStep req v m t).1,(trkStep req v m t).2.val) := by
  have hp : (fun a : Keys.Reading => decide (a.1 = v.val)) ∘ Keys.packReading =
      (fun a : Fin n × Option (MoveType (Fin n) d) => decide (a.1 = v)) := by
    funext a
    rw [Bool.eq_iff_iff]
    simp only [Function.comp_apply,Keys.packReading,decide_eq_true_eq,Fin.val_inj]
  simp only [track,List.find?_map,hp,trkStep]
  cases req.find? (fun a => decide (a.1 = v)) with
  | none => rfl
  | some a =>
    rcases a with ⟨w,_ | u⟩
    · simp [Keys.packReading]
    · by_cases h : u = m <;>
        simp [Keys.packReading,Keys.packMove_injective.eq_iff,h,inc_eq]

theorem code_eq (l : Fin (CritFPTAS.CITN.nL d)) : code d l.val = Keys.packLetter (letQ l) := by
  have h : l.val < ((KEnum.lettersQ d).map Keys.packLetter).length := by
    rw [List.length_map]
    exact l.isLt
  rw [code,Local.letterAt,List.getD_eq_getElem _ _ h,List.getElem_map] <;> rfl

theorem slotIndex_eq (ℓ : Letter d) :
    slotIndex d (Keys.packLetter ℓ) = (ℓ.1 ℓ.2).val :=
  Local.letterAt_eq (fun u : Letter d => (u.1 u.2).val) 0 ℓ

theorem visits_eq (a : List (Fin n × MoveType (Fin n) d)) (v : Fin n)
    (u : MoveType (Fin n) d) :
    decide ((v.val,Keys.packMove u) ∈ visits a) = decide ((v,u) ∈ a) := by
  rw [Bool.eq_iff_iff,decide_eq_true_eq,decide_eq_true_eq]
  simp only [visits,List.mem_map,Prod.mk.injEq,Keys.packMove_injective.eq_iff,Fin.val_inj]
  constructor
  · rintro ⟨p,hp,h1,h2⟩
    have he : p = (v,u) := Prod.ext h1 h2
    exact he ▸ hp
  · intro h
    exact ⟨(v,u),h,rfl,rfl⟩

theorem avoid_eq (a : Option (Fin n)) (E : List (Fin n)) :
    (!hit (a.map Fin.val) (E.map Fin.val)) =
      match a with
      | none => true
      | some y => !decide (y ∈ E) := by
  rw [hit_eq]
  cases a <;> rfl

end Trans

def transition (d : ℕ) (m : Model) (s : State) (l : ℕ) : Arc :=
  let i := Trans.code d l
  let z := s.1.getD (none,0)
  let u := Problem.slot m.1 z.2 (Local.arrival z.1) (Trans.slotIndex d i)
  if s.1.isSome && u.1 && Problem.member m.1 u.2 then
    Trans.arrival d m s z.1 z.2 i u.2
  else Trans.dead s

theorem transition_eq (P : DirectedProblem (Fin n) d) (c : CSpec (Fin n) d) (k : ℕ)
    (u : CSt (Fin n) c.J k) (l : Fin (CritFPTAS.CITN.nL d)) :
    transition d (model P c k) (state u) l.val = arc (cStep P c k u (letQ l)) := by
  obtain ⟨w,a,b,t⟩ := u
  cases w with
  | dead => rfl
  | dart p v =>
    simp only [transition,Trans.code_eq,Trans.slotIndex_eq,model,state,dart,WSt.toDart,
      Option.map_some,Option.getD_some,Option.isSome_some,Local.arrival_eq,Problem.slot_eq,cStep]
    cases P.slots v p ((letQ l).1 (letQ l).2) with
    | none => rfl
    | some y =>
      by_cases hy : y ∈ P.S
      · simp only [Problem.flag,Problem.member_eq,decide_eq_true hy,Bool.and_true,eq_self,if_true,
          if_pos hy,Trans.arrival,spec,Local.earlier_eq,arc,state,dart,WSt.toDart,
          Option.map_some,List.map_cons]
        have ha := Trans.visits_eq c.Da v (p,letQ l)
        have hb := Trans.visits_eq c.Db v (p,letQ l)
        have ht := Trans.track_eq k c.req v (p,letQ l) t
        have hx := Trans.avoid_eq c.xa (v :: earlierL P p v (letQ l))
        simp only [Keys.packMove] at ha hb ht
        rw [List.map_cons] at hx
        erw [ha,hb,Trans.inc_eq a,Trans.inc_eq b,ht,hx] <;> cases c.xa <;> rfl
      · simp only [Problem.flag,Problem.member_eq,decide_eq_false hy,Bool.and_false,
          Bool.false_eq_true,if_false,if_neg hy] <;> rfl

namespace Trans
variable {X : Type} {e : X ↪ List Bool}

theorem inc_poly {j a : X → ℕ} {b : X → Bool}
    (hj : ComputableInPolyTime j e encUnary) (ha : ComputableInPolyTime a e encUnary)
    (hb : ComputableInPolyTime b e encBool) :
    ComputableInPolyTime (fun x => inc (j x) (a x) (b x)) e encUnary :=
  ComputableInPolyTime.ite hb (unary_min' (unary_add' ha (const 1))
    (unary_add' hj (const 1))) ha

theorem track_poly {k v t : X → ℕ} {req : X → List Keys.Reading} {m : X → Keys.Move}
    (hk : ComputableInPolyTime k e encUnary)
    (hr : ComputableInPolyTime req e (encList Keys.encReading))
    (hv : ComputableInPolyTime v e encUnary)
    (hm : ComputableInPolyTime m e Keys.encMove)
    (ht : ComputableInPolyTime t e encUnary) :
    ComputableInPolyTime (fun x => track (k x) (req x) (v x) (m x) (t x)) e
      (encProd encBool encUnary) := by
  have h := findWithInput (test := fun x (a : Keys.Reading) => decide (a.1 = v x)) hr
    (decide_eq' (ComputableInPolyTime.snd e Keys.encReading).fst'
      (hv.comp (ComputableInPolyTime.fst e Keys.encReading)))
  have hu := (optionGetDWithInput h (const (0,none))).snd'
  have htest := hu.decide_eq' ((optionSome Keys.encMove).comp hm)
  exact ComputableInPolyTime.ite (optionIsSome h)
    (ite_decide htest ((const true).prod (inc_poly hk ht (const true)))
      ((const false).prod ht)) ((const true).prod ht)

theorem dead_poly {s : X → State} (hs : ComputableInPolyTime s e encState) :
    ComputableInPolyTime (fun x => dead (s x)) e encArc :=
  ((const (none : Dart)).prod hs.snd').prod
    ((const (none : Opt)).prod ((const ([] : List ℕ)).prod (const (0 : ℚ))))

theorem arrival_poly (d : ℕ) {m : X → Model} {s : X → State} {p : X → Opt}
    {v i y : X → ℕ} (hm : ComputableInPolyTime m e encModel)
    (hs : ComputableInPolyTime s e encState) (hp : ComputableInPolyTime p e encOpt)
    (hv : ComputableInPolyTime v e encUnary) (hi : ComputableInPolyTime i e encUnary)
    (hy : ComputableInPolyTime y e encUnary) :
    ComputableInPolyTime (fun x => arrival d (m x) (s x) (p x) (v x) (i x) (y x)) e encArc := by
  have hc := hm.snd'.fst'
  have hmove := hp.prod hi
  have hpair := hv.prod hmove
  have ha := inc_poly hc.fst' hs.snd'.fst' (decide_mem hc.snd'.fst' hpair)
  have hb := inc_poly hc.fst' hs.snd'.snd'.fst' (decide_mem hc.snd'.snd'.fst' hpair)
  have her := cons' hv (Local.earlierPoly d hm.fst' hp hv hi)
  have ht := track_poly hm.snd'.snd' hc.snd'.snd'.snd'.fst' hv hmove hs.snd'.snd'.snd'
  have hok := bool_and' ht.fst' (bool_not.comp (hit_poly hc.snd'.snd'.snd'.snd' her))
  have hw := (optionSome (encProd encOpt encUnary)).comp (((optionSome encUnary).comp hv).prod hy)
  exact (hw.prod (ha.prod (hb.prod ht.snd'))).prod
    (((optionSome encUnary).comp hy).prod (her.prod
      (ComputableInPolyTime.ite hok (const 1) (const 0))))

end Trans

theorem transition_poly (d : ℕ) {X : Type} {e : X ↪ List Bool}
    {m : X → Model} {s : X → State} {l : X → ℕ}
    (hm : ComputableInPolyTime m e encModel) (hs : ComputableInPolyTime s e encState)
    (hl : ComputableInPolyTime l e encUnary) :
    ComputableInPolyTime (fun x => transition d (m x) (s x) (l x)) e encArc := by
  have hi := Local.letterAtPoly (enc := encUnary) (Keys.packLetter (d := d)) 0 hl
  have hj := Local.letterAtPoly (enc := encUnary) (fun z : Letter d => (z.1 z.2).val) 0 hi
  have hz := optionGetDWithInput hs.fst' (const (none,0))
  have hu := Problem.slotPoly hm.fst' hz.snd' (Local.arrivalPoly hz.fst') hj
  have hb := bool_and' (bool_and' (optionIsSome hs.fst') hu.fst')
    (Problem.memberPoly hm.fst' hu.snd')
  exact ComputableInPolyTime.ite hb
    (Trans.arrival_poly d hm hs hz.fst' hz.snd' hi hu.snd') (Trans.dead_poly hs)

/-- Choices for one record, in letter order. The degree, hence the
number of letters, is a constant of the machine. The weight at this
transition of cInst is independent of both the cut and the final function. -/
def extend (d : ℕ) (m : Model) (c : Record) : List Record :=
  (List.range (CritFPTAS.CITN.nL d)).flatMap fun l =>
    let a := transition d m c.1 l
    if hit a.2.1 c.2.1 then [] else
      if c.2.2.1 * a.2.2.2 = 0 then [] else
        [(a.1,c.2.1 ++ a.2.2.1,c.2.2.1 * a.2.2.2,c.2.2.2 / (CritFPTAS.CITN.nL d : ℚ))]

theorem extend_eq (P : DirectedProblem (Fin n) d) (c : CSpec (Fin n) d)
    (k h : ℕ) (fin : CSt (Fin n) c.J k → ℚ) (j : ℕ)
    (u : EngA.Rec (CSt (Fin n) c.J k) (Fin n)) :
    extend d (model P c k) (record u) =
      (EngA.extend (cInst P c k h fin) j u).map fun a => (state a.1,choice a.2) := by
  rw [extend,← finRange_eq,List.flatMap_map,EngA.extend,List.map_flatMap]
  simp only [cInst]
  apply List.flatMap_congr
  intro l _
  simp only [record,transition_eq,arc,hit_eq]
  split_ifs with hh hw <;> simp [*,choice]

theorem extend_poly (d : ℕ) {X : Type} {e : X ↪ List Bool} {m : X → Model} {c : X → Record}
    (hm : ComputableInPolyTime m e encModel) (hc : ComputableInPolyTime c e encRecord) :
    ComputableInPolyTime (fun x => extend d (m x) (c x)) e (encList encRecord) := by
  unfold extend
  refine flatMapConst (List.range (CritFPTAS.CITN.nL d)) (f := fun x l =>
    let a := transition d (m x) (c x).1 l
    if hit a.2.1 (c x).2.1 then [] else
      if (c x).2.2.1 * a.2.2.2 = 0 then [] else
        [(a.1,(c x).2.1 ++ a.2.2.1,(c x).2.2.1 * a.2.2.2,(c x).2.2.2 / (CritFPTAS.CITN.nL d : ℚ))]) ?_
  intro l _
  have ha := transition_poly d hm hc.fst' (const l)
  have hcut := hit_poly ha.snd'.fst' hc.snd'.fst'
  have hw := rat_mul' hc.snd'.snd'.fst' ha.snd'.snd'.snd'
  have hE := listAppend' hc.snd'.fst' ha.snd'.snd'.fst'
  have hmass := rat_div' hc.snd'.snd'.snd' (const (CritFPTAS.CITN.nL d : ℚ))
  exact ComputableInPolyTime.ite hcut (const [])
    (ite_decide (hw.decide_eq' (const 0)) (const [])
      (cons' (ha.fst'.prod (hE.prod (hw.prod hmass))) (const [])))

/-- All pools, including the order and multiplicity of the choices at each state. -/
def pools (d : ℕ) (m : Model) (l : List Record) : List (State × List Choice) :=
  groupK (l.flatMap (extend d m))

theorem pools_eq (P : DirectedProblem (Fin n) d) (c : CSpec (Fin n) d)
    (k h : ℕ) (fin : CSt (Fin n) c.J k → ℚ) (j : ℕ)
    (l : List (EngA.Rec (CSt (Fin n) c.J k) (Fin n))) :
    pools d (model P c k) (l.map record) =
      (groupK (l.flatMap (EngA.extend (cInst P c k h fin) j))).map
        fun a => (state a.1,a.2.map choice) := by
  rw [pools,← group_map (state_injective (n := n) (J := c.J) (K := k)) (choice (n := n)),
    List.flatMap_map,List.map_flatMap]
  apply congrArg groupK
  apply List.flatMap_congr
  intro u _
  exact extend_eq P c k h fin j u

theorem pools_poly (d : ℕ) {X : Type} {e : X ↪ List Bool}
    {m : X → Model} {l : X → List Record}
    (hm : ComputableInPolyTime m e encModel) (hl : ComputableInPolyTime l e (encList encRecord)) :
    ComputableInPolyTime (fun x => pools d (m x) (l x)) e
      (encList (encProd encState (encList encChoice))) :=
  group_poly (flatMapWithInput (f := fun x => extend d (m x)) hl
    (extend_poly d (hm.comp (ComputableInPolyTime.fst e encRecord))
      (ComputableInPolyTime.snd e encRecord)))

#print axioms hit_eq
#print axioms hit_poly
#print axioms transition_eq
#print axioms transition_poly
#print axioms extend_eq
#print axioms extend_poly
#print axioms pools_eq
#print axioms pools_poly

end FPTASBoth.HardInput.CIT
