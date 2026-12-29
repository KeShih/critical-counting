import FPTASBoth.HardProblemRead
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.EraseDupsBy

/-! The actual port order and one breadth-first step for either directed
darts or contact balls. Ports use reverse first. Ball expansion puts reverse
last. A step retains the last occurrence of a repeated dart. -/

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
open CritFPTAS (DirectedProblem)
open CritFPTAS.KEnum (dartSucc dartStep)
open CritFPTAS.ContactAsm (dartRev ballStep)
open CritFPTAS.MSATab (portsC revPort slotPorts)
namespace FPTASBoth.HardInput.Problem

abbrev Dart := Flag × ℕ
abbrev encDart := encProd encFlag encUnary
abbrev encDarts := encList encDart
abbrev Context (n : ℕ) := Option (Fin n) × Fin n

def dart {n : ℕ} (x : Context n) : Dart := (flag x.1,x.2.val)

def forwardRow (r : Raw) (x : Dart) : List ℕ :=
  (slots r x.2 x.1).flatMap fun u => if u.1 && member r u.2 then [u.2] else []

def backRow (r : Raw) (x : Dart) : List ℕ :=
  if x.1.1 && (member r x.1.2 && adj r x.2 x.1.2) then [x.1.2] else []

def ports (r : Raw) (x : Dart) : List ℕ :=
  if member r x.2 then backRow r x ++ forwardRow r x else []

def fresh (x : Dart) (u : ℕ) : Dart := ((true,x.2),u)

def expandDart (rev : Bool) (r : Raw) (x : Dart) : List Dart :=
  x :: ((forwardRow r x).map (fresh x) ++
    (if rev then (backRow r x).map (fresh x) else []))

def step (rev : Bool) (r : Raw) (l : List Dart) : List Dart :=
  (l.flatMap (expandDart rev r)).dedup

section Spec
variable {d n : ℕ} (P : DirectedProblem (Fin n) d)

theorem flag_injective : Function.Injective (flag (n := n)) := by
  rintro (_ | i) (_ | j) h <;> simp_all [flag,Fin.val_inj]

theorem dart_injective : Function.Injective (dart (n := n)) := by
  intro x y h
  exact Prod.ext (flag_injective (congrArg Prod.fst h)) (Fin.ext (congrArg Prod.snd h))

theorem forward_eq (x : Context n) :
    (forwardRow (pack P) (dart x)).map (fresh (dart x)) = (dartSucc P x).map dart := by
  simp only [forwardRow, dart, slots_eq, vector, tab, List.flatMap_map, List.map_flatMap, dartSucc]
  apply List.flatMap_congr
  intro j _
  cases P.slots x.2 x.1 j with
  | none => rfl
  | some u => by_cases hu : u ∈ P.S <;> simp [flag,member_eq,hu,fresh,dart]

theorem back_eq (x : Context n) :
    (backRow (pack P) (dart x)).map (fresh (dart x)) = (dartRev P x).map dart := by
  rcases x with ⟨_ | y,v⟩
  · rfl
  · by_cases h : y ∈ P.S ∧ P.G.Adj v y <;>
      simp [backRow,dart,dartRev,flag,member_eq,adj_eq,h,fresh]

theorem ports_eq (x : Context n) :
    ports (pack P) (dart x) = (portsC P x.1 x.2).map Fin.val := by
  rcases x with ⟨p,v⟩
  change (if member (pack P) v.val then backRow (pack P) (dart (p,v)) ++
    forwardRow (pack P) (dart (p,v)) else []) = (portsC P p v).map Fin.val
  rw [portsC,List.map_append,member_eq]
  by_cases hv : v ∈ P.S
  · rw [if_pos (decide_eq_true hv),slotPorts,if_pos hv]
    refine congrArg₂ List.append ?_ ?_
    · cases p with
      | none => rfl
      | some y =>
        by_cases h : y ∈ P.S ∧ P.G.Adj v y <;>
          simp [backRow,dart,revPort,flag,member_eq,adj_eq,h,hv]
    · simp only [forwardRow,dart,slots_eq,vector,tab,List.flatMap_map,List.map_flatMap]
      apply List.flatMap_congr
      intro j _
      cases P.slots v p j with
      | none => rfl
      | some u => by_cases hu : u ∈ P.S <;> simp [flag,member_eq,hu]
  · cases p <;> simp [revPort,slotPorts,hv]

theorem portAt_eq (x : Context n) (j : ℕ) :
    atIndex (ports (pack P) (dart x)) j = flag ((portsC P x.1 x.2)[j]?) := by
  rw [ports_eq,atIndex_eq]

theorem step_eq (rev : Bool) (l : List (Context n)) :
    step rev (pack P) (l.map dart) =
      (if rev then ballStep P l else dartStep P l).map dart := by
  cases rev
  · simp only [step,Bool.false_eq_true,if_false,dartStep,List.flatMap_map,
      ← List.dedup_map_of_injective dart_injective,List.map_flatMap]
    apply congrArg List.dedup
    apply List.flatMap_congr
    intro x _
    simp only [expandDart,Bool.false_eq_true,if_false,List.append_nil,forward_eq,List.map_cons]
  · simp only [step,↓reduceIte,ballStep,List.flatMap_map,
      ← List.dedup_map_of_injective dart_injective,List.map_flatMap]
    apply congrArg List.dedup
    apply List.flatMap_congr
    intro x _
    simp only [expandDart,↓reduceIte,forward_eq,back_eq,List.map_cons,List.map_append]

end Spec

section Poly
variable {A : Type} {e : A ↪ List Bool} {r : A → Raw} {x : A → Dart} {l : A → List Dart}

theorem forwardPoly (hr : ComputableInPolyTime r e encRaw)
    (hx : ComputableInPolyTime x e encDart) :
    ComputableInPolyTime (fun a => forwardRow (r a) (x a)) e encVertices := by
  have hs := slotsPoly hr hx.snd' hx.fst'
  have ha := ComputableInPolyTime.fst e encFlag
  have hu := ComputableInPolyTime.snd e encFlag
  exact flatMapWithInput
    (f := fun a (u : Flag) => if u.1 && member (r a) u.2 then [u.2] else []) hs
    (ComputableInPolyTime.ite (bool_and' hu.fst' (memberPoly (hr.comp ha) hu.snd'))
      (cons' hu.snd' (const [])) (const []))

theorem backPoly (hr : ComputableInPolyTime r e encRaw)
    (hx : ComputableInPolyTime x e encDart) :
    ComputableInPolyTime (fun a => backRow (r a) (x a)) e encVertices :=
  ComputableInPolyTime.ite (bool_and' hx.fst'.fst' (bool_and' (memberPoly hr hx.fst'.snd')
    (adjPoly hr hx.snd' hx.fst'.snd'))) (cons' hx.fst'.snd' (const [])) (const [])

theorem portsPoly (hr : ComputableInPolyTime r e encRaw)
    (hx : ComputableInPolyTime x e encDart) :
    ComputableInPolyTime (fun a => ports (r a) (x a)) e encVertices :=
  ComputableInPolyTime.ite (memberPoly hr hx.snd')
    (listAppend' (backPoly hr hx) (forwardPoly hr hx)) (const [])

theorem freshPoly :
    ComputableInPolyTime (fun z : Dart × ℕ => fresh z.1 z.2)
      (encProd encDart encUnary) encDart := by
  have ht : ComputableInPolyTime (fun _ : Dart × ℕ => true) (encProd encDart encUnary) encBool :=
    const true
  exact (ht.prod (ComputableInPolyTime.fst encDart encUnary).snd').prod
    (ComputableInPolyTime.snd encDart encUnary)

theorem expandPoly (rev : Bool) (hr : ComputableInPolyTime r e encRaw)
    (hx : ComputableInPolyTime x e encDart) :
    ComputableInPolyTime (fun a => expandDart rev (r a) (x a)) e encDarts :=
  cons' hx (listAppend' (mapWith freshPoly hx (forwardPoly hr hx))
    (ComputableInPolyTime.ite (encC := encBool) (const rev)
      (mapWith freshPoly hx (backPoly hr hx)) (const [])))

theorem stepPoly (rev : Bool) (hr : ComputableInPolyTime r e encRaw)
    (hl : ComputableInPolyTime l e encDarts) :
    ComputableInPolyTime (fun a => step rev (r a) (l a)) e encDarts :=
  ComputableInPolyTime.dedup
    (flatMapWithInput (f := fun a => expandDart rev (r a)) hl
      (expandPoly rev (hr.comp (ComputableInPolyTime.fst e encDart))
        (ComputableInPolyTime.snd e encDart)))

end Poly

#print axioms ports_eq
#print axioms portAt_eq
#print axioms portsPoly
#print axioms step_eq
#print axioms stepPoly
end FPTASBoth.HardInput.Problem
