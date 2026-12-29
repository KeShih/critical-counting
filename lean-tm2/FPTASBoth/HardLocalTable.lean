import FPTASBoth.HardKeysEncoding
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Pi
import Mathlib.Data.List.GetD

/-! The special coefficients used in the hard-core contact schedule.
Only the view and the letters range over finite alphabets. The input key
contains three arbitrary lists. Each query to them keeps the first-match
semantics of lookD even for repeated indices and mismatched lengths. -/

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
open CritFPTAS (SlotSeen SlotPath BallView Letter LocalTable)
open CritFPTAS.KEnum (lettersQ mem_lettersQ)
open CritFPTAS.MSARun (KeyL SpecSel lookD keyOfL spathsL spairsL specOf locC)

namespace FPTASBoth.HardInput.Local
open Keys (packLetter)

set_option synthInstance.maxSize 1024

variable {d r : ℕ}

def tagCode : SlotSeen → ℕ
  | .blocked => 0
  | .missing => 1
  | .absent => 2
  | .present => 3

def encTag : SlotSeen ↪ List Bool :=
  (⟨tagCode, by intro x y h; cases x <;> cases y <;> simp_all [tagCode]⟩ :
    SlotSeen ↪ ℕ).trans encUnary

def encLetter (d : ℕ) : Letter d ↪ List Bool :=
  (⟨packLetter, fun x y h => (List.idxOf_inj (y := y) (mem_lettersQ d x)).mp h⟩ :
    Letter d ↪ ℕ).trans encUnary

abbrev Lists := List SlotSeen × List Bool × List Bool
abbrev encLists : Lists ↪ List Bool :=
  encProd (encList encTag) (encProd (encList encBool) (encList encBool))

abbrev View (d r : ℕ) := BallView d r × (Letter d → Bool)

noncomputable def encView (d r : ℕ) : View d r ↪ List Bool :=
  encProd (encProd (encPi encTag) (encPi (encPi encBool))) (encPi encBool)

/-- Read any fixed array indexed in the same order as the key letters. -/
def letterAt {B : Type} (f : Letter d → B) (b : B) (i : ℕ) : B :=
  ((lettersQ d).map f).getD i b

theorem letterAt_eq {B : Type} (f : Letter d → B) (b : B) (ℓ : Letter d) :
    letterAt f b (packLetter ℓ) = f ℓ := by
  have hi := List.idxOf_lt_length_of_mem (mem_lettersQ d ℓ)
  have hi' : (lettersQ d).idxOf ℓ < ((lettersQ d).map f).length := by
    rw [List.length_map]
    exact hi
  rw [letterAt,packLetter,List.getD_eq_getElem _ _ hi',List.getElem_map,List.getElem_idxOf hi]

variable {X : Type} {e : X ↪ List Bool}

theorem letterAtPoly {B : Type} {enc : B ↪ List Bool} {i : X → ℕ}
    (f : Letter d → B) (b : B) (hi : ComputableInPolyTime i e encUnary) :
    ComputableInPolyTime (fun x => letterAt f b (i x)) e enc :=
  listGetDWithInput (const ((lettersQ d).map f)) hi b

/-- No finiteness restriction on the value list, or even on its element type. -/
theorem lookDPoly {I B : Type} [DecidableEq I] {enc : B ↪ List Bool}
    (xs : List I) (i : I) (b : B) {vs : X → List B}
    (h : ComputableInPolyTime vs e (encList enc)) :
    ComputableInPolyTime (fun x => lookD xs (vs x) i b) e enc := by
  induction xs generalizing vs with
  | nil =>
    simpa [lookD] using (const b : ComputableInPolyTime (fun _ : X => b) e enc)
  | cons a xs ih =>
    by_cases ha : a = i
    · refine (listGetDWithInput h (const 0) b).of_enc_eq ?_
      intro x
      apply congrArg enc
      cases vs x <;> simp [lookD,List.find?_cons,ha,List.getD_eq_getElem?_getD]
    · refine (ih (vs := fun x => (vs x).tail) ((listTail enc).comp h)).of_enc_eq ?_
      intro x
      apply congrArg enc
      cases vs x <;> simp [lookD,List.find?_cons,ha]

/-- Convert the three lists to a finite view before the table is consulted. -/
theorem keyOfLPoly (d r : ℕ) :
    ComputableInPolyTime (keyOfL (d := d) r) encLists (encView d r) := by
  have h : ComputableInPolyTime (fun l : Lists => l) encLists encLists := id'
  have hs := ComputableInPolyTime.pi
    (values := fun l : Lists => fun s : SlotPath d r =>
      lookD (spathsL d r) l.1 s SlotSeen.blocked)
    (fun s => lookDPoly (spathsL d r) s SlotSeen.blocked h.fst')
  have hp := ComputableInPolyTime.pi
    (values := fun l : Lists => fun s t : SlotPath d r =>
      lookD (spairsL d r) l.2.1 (s,t) false)
    (fun s => ComputableInPolyTime.pi
      (values := fun l : Lists => fun t : SlotPath d r =>
        lookD (spairsL d r) l.2.1 (s,t) false)
      (fun t => lookDPoly (spairsL d r) (s,t) false h.snd'.fst'))
  have hl := ComputableInPolyTime.pi
    (values := fun l : Lists => fun ℓ : Letter d => lookD (lettersQ d) l.2.2 ℓ false)
    (fun ℓ => lookDPoly (lettersQ d) ℓ false h.snd'.snd')
  exact (hs.prod hp).prod hl

/-- The mode, the optional selected letter's position and the component flag.
Even these three parameters may be computed from the input. -/
abbrev Selector := ℕ × ℕ × Bool
abbrev encSelector : Selector ↪ List Bool := encProd encUnary (encProd encUnary encBool)

def select : SpecSel d → Selector
  | .zero => (0,0,false)
  | .a1 c => (1,0,c)
  | .a2 ℓ c => (2,packLetter ℓ,c)
  | .b0 c => (3,0,c)
  | .b1 ℓ c => (4,packLetter ℓ,c)

abbrev TableArg (d r : ℕ) := Bool × Bool × View d r × Option (Letter d) × Option (Letter d)

noncomputable def encTableArg (d r : ℕ) : TableArg d r ↪ List Bool :=
  encProd encBool (encProd encBool (encProd (encView d r)
    (encProd (encSilentOption (encLetter d)) (encSilentOption (encLetter d)))))

/-- A row has one coefficient per constructor. Invalid letters yield zero
in precisely the cells requiring them. This also works at d = 0. -/
def coefficients (tab : LocalTable d r) (x : TableArg d r) : List ℚ :=
  let cmp := x.1
  let c := x.2.1
  let k := x.2.2.1
  let arg := x.2.2.2.1
  match x.2.2.2.2 with
  | none => []
  | some ℓ =>
    let sp := fun sel => specOf tab cmp sel k ℓ
    [0, sp (.a1 c), (arg.map fun a => sp (.a2 a c)).getD 0,
      sp (.b0 c), (arg.map fun a => sp (.b1 a c)).getD 0]

def spec (tab : LocalTable d r) (cmp : Bool) (s : Selector) (k : Lists) (i : ℕ) : ℚ :=
  (coefficients tab (cmp, s.2.2, keyOfL (d := d) r k,
    letterAt (d := d) some none s.2.1, letterAt (d := d) some none i)).getD s.1 0

theorem spec_eq (tab : LocalTable d r) (cmp : Bool) (s : SpecSel d)
    (k : KeyL d r) (ℓ : Letter d) :
    spec tab cmp (select s) k (packLetter ℓ) = (locC tab).spec cmp s k ℓ := by
  cases s <;> simp only [spec,select,letterAt_eq] <;> rfl

theorem specPoly (tab : LocalTable d r) {cmp : X → Bool} {s : X → Selector}
    {k : X → Lists} {i : X → ℕ} (hc : ComputableInPolyTime cmp e encBool)
    (hs : ComputableInPolyTime s e encSelector) (hk : ComputableInPolyTime k e encLists)
    (hi : ComputableInPolyTime i e encUnary) :
    ComputableInPolyTime (fun x => spec tab (cmp x) (s x) (k x) (i x)) e encRat := by
  have ht : ComputableInPolyTime (coefficients tab) (encTableArg d r) (encList encRat) :=
    of_finite _
  have ha := letterAtPoly (enc := encSilentOption (encLetter d))
    (d := d) some none hs.snd'.fst'
  have hb := letterAtPoly (enc := encSilentOption (encLetter d)) (d := d) some none hi
  have hview := (keyOfLPoly d r).comp hk
  exact listGetDWithInput
    (ht.comp (hc.prod (hs.snd'.snd'.prod (hview.prod (ha.prod hb))))) hs.fst' 0

theorem q0Poly (tab : LocalTable d r) :
    ComputableInPolyTime (fun x : Bool × Bool => (locC tab).q0 x.1 x.2)
      (encProd encBool encBool) encRat :=
  of_finite _

theorem kmaxPoly (tab : LocalTable d r) (e : X ↪ List Bool) :
    ComputableInPolyTime (fun _ : X => (locC tab).kmax) e encRat :=
  const _

#print axioms lookDPoly
#print axioms keyOfLPoly
#print axioms spec_eq
#print axioms specPoly
#print axioms q0Poly
#print axioms kmaxPoly
end FPTASBoth.HardInput.Local
