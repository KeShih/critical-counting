import FPTASBoth.HardLocalReport

/-! Each path through the slot graph is compiled by structural recursion.
Only d and the path itself are fixed here. The problem, report, predecessor
and vertex all vary. Vertex identifiers survive until the coincidence test. -/

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
open CritFPTAS (DirectedProblem TrialReport Letter SlotSeen Seen)
open CritFPTAS.MSARun (inRM seenM sameM)
open CritFPTAS.EngA (slotM slotM_val)
open CriticalCounting.Ising.Cost (TimeM)
open CriticalCounting.Ising.Cost.TimeM (val_bind val_pure)

namespace FPTASBoth.HardInput.Local
open Keys (packReport)
open Problem (Raw encRaw Flag encFlag pack flag slot slot_eq slotPoly)

variable {d n : ℕ}

abbrev Endpoint := SlotSeen × ℕ
abbrev encEndpoint := encProd encTag encUnary

def endpoint : Seen (Fin n) → Endpoint
  | .blocked => (.blocked,0)
  | .missing => (.missing,0)
  | .absent => (.absent,0)
  | .present v => (.present,v.val)

def walk (g : Raw) (o : Report) : ℕ → Flag → List (Fin d) → Endpoint
  | v, _, [] => (.present,v)
  | v, p, j :: js =>
    let u := slot g v p j.val
    if u.1 then
      if residual d g o u.2 then walk g o u.2 (true,v) js
      else if js = [] then (.absent,0) else (.blocked,0)
    else if js = [] then (.missing,0) else (.blocked,0)

def same (a b : Endpoint) : Bool :=
  decide (a.1 = SlotSeen.present) && decide (b.1 = SlotSeen.present) && decide (a.2 = b.2)

def live (g : Raw) (o : Report) (v : ℕ) (p : Flag) (ℓ : Letter d) : Bool :=
  let u := slot g v p (ℓ.1 ℓ.2).val
  u.1 && residual d g o u.2

section Spec
variable (P : DirectedProblem (Fin n) d) (o : TrialReport (Fin n) d)
  (v : Fin n) (p : Option (Fin n))

theorem walk_eq (js : List (Fin d)) :
    walk (Problem.pack P) (packReport o) v.val (flag p) js =
      endpoint (P.seen (P.decodeR o) v p js) := by
  induction js generalizing v p with
  | nil => rfl
  | cons j js ih =>
    simp only [walk,slot_eq,DirectedProblem.seen]
    cases P.slots v p j with
    | none => cases js <;> rfl
    | some u =>
      simp only [flag,if_true,residual_eq,decide_eq_true_eq]
      split
      · exact ih u (some v)
      · cases js <;> rfl

theorem walkM_eq (js : List (Fin d)) :
    walk (Problem.pack P) (packReport o) v.val (flag p) js =
      endpoint (seenM P o v p js).val := by
  induction js generalizing v p with
  | nil => rfl
  | cons j js ih =>
    simp only [walk,slot_eq,seenM,val_bind,slotM_val]
    cases P.slots v p j with
    | none => cases js <;> rfl
    | some u =>
      simp only [flag,if_true,val_bind,residualM_eq]
      split
      · exact ih u (some v)
      · cases js <;> rfl

theorem forget_eq (a : Seen (Fin n)) : (endpoint a).1 = a.forget := by
  cases a <;> rfl

theorem same_eq (a b : Seen (Fin n)) : same (endpoint a) (endpoint b) = a.same b := by
  cases a <;> cases b <;> simp [endpoint,same,Seen.same,Fin.val_inj]

theorem sameM_eq (d : ℕ) (a b : Seen (Fin n)) :
    same (endpoint a) (endpoint b) = (sameM d a b).val := by
  rw [same_eq]
  cases a <;> cases b <;> rfl

theorem liveM_eq (ℓ : Letter d) :
    live (Problem.pack P) (packReport o) v.val (flag p) ℓ =
      (do
        let s ← slotM P v p (ℓ.1 ℓ.2)
        match s with
        | none => pure false
        | some u => inRM P o u : TimeM Bool).val := by
  simp only [live,slot_eq,val_bind,slotM_val]
  cases P.slots v p (ℓ.1 ℓ.2) with
  | none => rfl
  | some u => simpa only [flag,Bool.true_and] using residualM_eq P o u

end Spec

section Poly
variable {X : Type} {e : X ↪ List Bool} {g : X → Raw} {o : X → Report}
    {p : X → Flag} {v : X → ℕ}

theorem walkPoly (js : List (Fin d)) (hg : ComputableInPolyTime g e encRaw)
    (ho : ComputableInPolyTime o e encReport) (hv : ComputableInPolyTime v e encUnary)
    (hp : ComputableInPolyTime p e encFlag) :
    ComputableInPolyTime (fun x => walk (g x) (o x) (v x) (p x) js) e encEndpoint := by
  induction js generalizing v p with
  | nil => exact (ComputableInPolyTime.const SlotSeen.present).prod hv
  | cons j js ih =>
    have hu := slotPoly hg hv hp (const j.val)
    have hprev : ComputableInPolyTime (fun x => (true,v x)) e encFlag :=
      (ComputableInPolyTime.const true).prod hv
    let hm : Endpoint := if js = [] then (.missing,0) else (.blocked,0)
    let ha : Endpoint := if js = [] then (.absent,0) else (.blocked,0)
    have hnext := ih (v := fun x => (slot (g x) (v x) (p x) j.val).2)
      (p := fun x => (true,v x)) hu.snd' hprev
    exact ComputableInPolyTime.ite hu.fst'
      (ComputableInPolyTime.ite (residualPoly d hg ho hu.snd') hnext
        (const ha)) (const hm)

theorem samePoly : ComputableInPolyTime (fun a : Endpoint × Endpoint => same a.1 a.2)
    (encProd encEndpoint encEndpoint) encBool := by
  have ha := ComputableInPolyTime.fst encEndpoint encEndpoint
  have hb := ComputableInPolyTime.snd encEndpoint encEndpoint
  exact bool_and' (bool_and' (ha.fst'.decide_eq' (const SlotSeen.present))
    (hb.fst'.decide_eq' (const SlotSeen.present))) (ha.snd'.decide_eq' hb.snd')

theorem livePoly (ℓ : Letter d) (hg : ComputableInPolyTime g e encRaw)
    (ho : ComputableInPolyTime o e encReport) (hv : ComputableInPolyTime v e encUnary)
    (hp : ComputableInPolyTime p e encFlag) :
    ComputableInPolyTime (fun x => live (g x) (o x) (v x) (p x) ℓ) e encBool := by
  have hu := slotPoly hg hv hp (const (ℓ.1 ℓ.2).val)
  exact bool_and' hu.fst' (residualPoly d hg ho hu.snd')

end Poly

#print axioms walk_eq
#print axioms walkM_eq
#print axioms walkPoly
#print axioms sameM_eq
#print axioms samePoly
#print axioms liveM_eq
#print axioms livePoly
end FPTASBoth.HardInput.Local
