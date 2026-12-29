import DegreeFree.Machine.Keys

/-! Read the cyclically shifted list of incident edges, including padding.
A forward lookup moves one place. A restart reads all possible rotations
of the next arrival slot. -/

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
open CriticalCounting.Threshold.Spin CriticalCounting.Threshold.Spin.Slot
open CriticalCounting.Walks.Ising.Lists

namespace FPTASBoth.Ising.Uniform

def owner (x : Input) (a : Port) := DP.owner x.2.1 a.2 a.1

def incident (x : Input) (a : Port) :=
  (ports x).filter fun b => decide (b ≠ a ∧ owner x b = owner x a)

def scan (x : Input) (k : Addr) : Option Port :=
  (incident x k.1)[((block x - k.2.1) + k.2.2) % block x]?

def nextPort (x : Input) (k : Addr) := (scan x k).elim k.1 opp

def beginAt (a : Port) (i : ℕ) : Addr := (a,i,0)

def ahead {B : Type} (z : B) (x : Input) (t : Tab B) (k : Addr) :=
  if k.2.2 + 1 < block x then fetch z t (k.1,k.2.1,k.2.2+1) else z

def group {B : Type} (z : B) (x : Input) (t : Tab B) (a : Port) :=
  (List.range (block x)).map fun i => fetch z t (beginAt a i)

theorem owner_eq (x : Input) (a : Point x) : owner x (port a) = loc x a := by
  simp only [owner,DP.owner,DP.atRow,port,List.getD_eq_getElem _ _ a.1.isLt,loc]

theorem incident_eq (x : Input) (a : Point x) :
    incident x (port a) = (roster (loc x) a).map port := by
  rw [incident,ports,List.filter_map]
  simp only [Function.comp_def,ne_eq,port_eq,owner_eq,roster]

theorem scan_eq (x : Input) (k : Cell x) :
    scan x (addr k) = ((layout x).slot k).map port := by
  rw [scan,addr,incident_eq,List.getElem?_map]
  rfl

theorem nextPort_eq (x : Input) (k : Cell x) :
    nextPort x (addr k) = port ((layout x).nextArrival k) := by
  rw [nextPort,scan_eq,Layout.nextArrival]
  cases (layout x).slot k <;> rfl

theorem beginAt_eq (x : Input) (a : Point x) (i : Fin (block x)) :
    beginAt (port a) i.val = addr (start a i) := rfl

theorem ahead_eq {A B : Type} (f : A → B) (z : A) (x : Input) (v : Cell x → A) (k : Cell x) :
    ahead (f z) x (dump x (f ∘ v)) (addr k) = f (forward z v k) := by
  rw [ahead,addr,forward]
  by_cases h : k.2.2.val+1 < block x
  · rw [ite_eq_left h,dite_eq_left h]
    exact lookup_dump _ _ _ (k.1,k.2.1,⟨_,h⟩)
  · rw [ite_eq_right h,dite_eq_right h]

theorem group_eq {A B : Type} (f : A → B) (z : B) (x : Input) (v : Cell x → A) (a : Point x) :
    group z x (dump x (f ∘ v)) (port a) =
      (List.finRange (block x)).map fun i => f (v (start a i)) := by
  symm
  refine map_range_fin _ _ _ fun i => ?_
  rw [beginAt_eq x,lookup_dump]
  rfl

section Poly
variable {A : Type} {e : A ↪ List Bool} {x : A → Input} {a : A → Port} {k : A → Addr}

theorem owner_poly (hx : ComputableInPolyTime x e encInput)
    (ha : ComputableInPolyTime a e encPort) :
    ComputableInPolyTime (fun p => owner (x p) (a p)) e encNat :=
  DP.owner_poly (rows_poly.comp hx) ha.snd' ha.fst'

theorem incident_poly (hx : ComputableInPolyTime x e encInput)
    (ha : ComputableInPolyTime a e encPort) :
    ComputableInPolyTime (fun p => incident (x p) (a p)) e (encList encPort) := by
  have hp := ComputableInPolyTime.fst e encPort
  have hb := ComputableInPolyTime.snd e encPort
  have ht := decide_and (decide_ne hb (ha.comp hp))
    ((owner_poly (hx.comp hp) hb).decide_eq' ((owner_poly hx ha).comp hp))
  exact filterWith ht id' (ports_poly.comp hx)

theorem scan_poly (hx : ComputableInPolyTime x e encInput)
    (hk : ComputableInPolyTime k e encAddr) :
    ComputableInPolyTime (fun p => scan (x p) (k p)) e (encSilentOption encPort) := by
  have hd := block_poly.comp hx
  exact ComputableInPolyTime.getElem? (incident_poly hx hk.fst')
    (unary_mod' (unary_add' (unary_sub' hd hk.snd'.fst') hk.snd'.snd') hd)

theorem opp_poly (ha : ComputableInPolyTime a e encPort) :
    ComputableInPolyTime (fun p => opp (a p)) e encPort :=
  ha.fst'.prod (bool_not.comp ha.snd')

theorem nextPort_poly (hx : ComputableInPolyTime x e encInput)
    (hk : ComputableInPolyTime k e encAddr) :
    ComputableInPolyTime (fun p => nextPort (x p) (k p)) e encPort :=
  optionElimWithInput (body := fun _ => opp) (scan_poly hx hk) hk.fst'
    (opp_poly (ComputableInPolyTime.snd _ _))

variable {B : Type} {eb : B ↪ List Bool} {t : A → Tab B}

theorem ahead_poly (z : B) (hx : ComputableInPolyTime x e encInput)
    (ht : ComputableInPolyTime t e (encTab eb)) (hk : ComputableInPolyTime k e encAddr) :
    ComputableInPolyTime (fun p => ahead z (x p) (t p) (k p)) e eb := by
  have hn := unary_add' hk.snd'.snd' (const 1)
  have ha := hk.fst'.prod (hk.snd'.fst'.prod hn)
  exact ite_decide (unary_lt' hn (block_poly.comp hx)) ((lookup_poly z eb).comp (ha.prod ht)) (const z)

theorem group_poly (z : B) (hx : ComputableInPolyTime x e encInput)
    (ht : ComputableInPolyTime t e (encTab eb)) (ha : ComputableInPolyTime a e encPort) :
    ComputableInPolyTime (fun p => group z (x p) (t p) (a p)) e (encList eb) := by
  have hp := ComputableInPolyTime.fst e encUnary
  have hi := ComputableInPolyTime.snd e encUnary
  have hk := (ha.comp hp).prod (hi.prod (const (encOut := encUnary) 0))
  exact mapWith ((lookup_poly z eb).comp (hk.prod (ht.comp hp))) id'
    (ComputableInPolyTime.range.comp (block_poly.comp hx))

end Poly

#print axioms scan_poly
#print axioms group_poly
end FPTASBoth.Ising.Uniform
