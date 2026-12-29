import FPTASBoth.HardProblemRead
import FPTASBoth.HardRun
import FPTASBoth.HardParams
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option

/-! Bridge the directed graph data to the key encoding and the charged graph
primitives. The graph store and the six run parameters are both computed from
the input query before the remaining runCoreM implementation is invoked. -/

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
open CritFPTAS (DirectedProblem)
open CritFPTAS.MSA (MSAConsts BoundsK)

namespace FPTASBoth.HardInput.Problem

abbrev encPred := encSilentOption encUnary

def ofPred (p : Option ℕ) : Flag := (p.isSome,p.getD 0)
def toPred (p : Flag) : Option ℕ := if p.1 then some p.2 else none

theorem ofPredPoly : ComputableInPolyTime ofPred encPred encFlag := by
  have h : ComputableInPolyTime (fun p : Option ℕ => p) encPred encPred :=
    ComputableInPolyTime.id'
  exact (optionIsSome h).prod (optionGetDWithInput h (const 0))

theorem toPredPoly : ComputableInPolyTime toPred encFlag encPred :=
  ComputableInPolyTime.ite (ComputableInPolyTime.fst encBool encUnary)
    ((optionSome encUnary).comp (ComputableInPolyTime.snd encBool encUnary)) (const none)

theorem ofPred_eq {n : ℕ} (p : Option (Fin n)) :
    ofPred (p.map Fin.val) = flag p := by
  cases p <;> rfl

theorem toPred_eq {n : ℕ} (p : Option (Fin n)) :
    toPred (flag p) = p.map Fin.val := by
  cases p <;> rfl

section Reads

variable {A E : Type} {e : A ↪ List Bool} {ρ : E → A} {n : E → ℕ} {d : ℕ}
    {P : ∀ x, DirectedProblem (Fin (n x)) d} {v w : ∀ x, Fin (n x)}
    {p : ∀ x, Option (Fin (n x))} {j : E → Fin d}

theorem readFlag (h : Realize e ρ encPred (fun x => (p x).map Fin.val)) :
    Realize e ρ encFlag (fun x => flag (p x)) := by
  simpa only [ofPred_eq] using h.post ofPredPoly

theorem readOption (h : Realize e ρ encFlag (fun x => flag (p x))) :
    Realize e ρ encPred (fun x => (p x).map Fin.val) := by
  simpa only [toPred_eq] using h.post toPredPoly

theorem readSlotOption (hr : Realize e ρ encRaw (fun x => pack (P x)))
    (hv : Realize e ρ encUnary (fun x => (v x).val))
    (hp : Realize e ρ encPred (fun x => (p x).map Fin.val))
    (hj : Realize e ρ encUnary (fun x => (j x).val)) :
    Realize e ρ encPred (fun x => ((P x).slots (v x) (p x) (j x)).map Fin.val) :=
  readOption (p := fun x => (P x).slots (v x) (p x) (j x))
    (readSlot (P := P) (v := v) (p := p) (j := j) hr hv (readFlag (p := p) hp) hj)

theorem runSlot (hr : Realize e ρ encRaw (fun x => pack (P x)))
    (hv : Realize e ρ encUnary (fun x => (v x).val))
    (hp : Realize e ρ encPred (fun x => (p x).map Fin.val))
    (hj : Realize e ρ encUnary (fun x => (j x).val)) :
    Run (α := fun x => Option (Fin (n x))) e ρ encPred (fun _ y => y.map Fin.val)
      (fun x => CritFPTAS.EngA.slotM (P x) (v x) (p x) (j x)) :=
  Run.of_value (readSlotOption (P := P) (v := v) (p := p) (j := j) hr hv hp hj)

theorem runMember (hr : Realize e ρ encRaw (fun x => pack (P x)))
    (hv : Realize e ρ encUnary (fun x => (v x).val)) :
    Run (α := fun _ : E => Bool) e ρ encBool (fun _ => id)
      (fun x => CritFPTAS.EngA.memSM (P x) (v x)) :=
  Run.of_value (readMember (P := P) (v := v) hr hv)

theorem runAdj (hr : Realize e ρ encRaw (fun x => pack (P x)))
    (hv : Realize e ρ encUnary (fun x => (v x).val))
    (hw : Realize e ρ encUnary (fun x => (w x).val)) :
    Run (α := fun _ : E => Bool) e ρ encBool (fun _ => id)
      (fun x => CritFPTAS.EngA.adjGM (P x) (v x) (w x)) :=
  Run.of_value (readAdj (P := P) (v := v) (w := w) hr hv hw)

end Reads

variable {d : ℕ}

/-- The rows with no predecessor coincide with the ones read by rootSlotsM.
The quantification includes vertices other than the actual root. -/
theorem rootSlots_eq (a : Visit d) (v : Fin a.x.n) :
    full (initial (address a)) v.val (false,0) =
      ((CritFPTAS.MSARun.rootSlotsM a.x (CritFPTAS.MSA.graphSpec a.x)
        (ordered (alive a.x a.u a.v))).val v).map Fin.val := by
  rw [CritFPTAS.MSARun.rootSlotsM_val, ordered_set]
  exact full_visit a v none

theorem nonrootSlots_eq (a : Visit d) (v w : Fin a.x.n) :
    full (initial (address a)) v.val (true,w.val) =
      (((CritFPTAS.MSA.graphSpec a.x).val.2 v w).2).map Fin.val :=
  full_visit a v (some w)

abbrev Prepared := (Query × Params.Args) × Raw
abbrev encPrepared : Prepared ↪ List Bool := encProd (encProd encQuery Params.encArgs) encRaw

def prepared (K : MSAConsts d) (a : Visit d) : Prepared :=
  ((address a,Params.actual K a),pack (problem a))

theorem preparedRealize (K : MSAConsts d) (hk : BoundsK CritFPTAS.MSATab.tabQ K) :
    Realize encQuery address encPrepared (prepared K) :=
  ((Realize.raw (address (d := d)) encQuery).pair (Params.actualRealize K hk)).pair (problemRealize d)

theorem preparedSize (K : MSAConsts d) (hk : BoundsK CritFPTAS.MSATab.tabQ K) :
    ∃ P : Polynomial ℕ, ∀ a : Visit d,
      (encPrepared (prepared K a)).length ≤ P.eval (encQuery (address a)).length := by
  obtain ⟨f,hf,h⟩ := preparedRealize K hk
  obtain ⟨P,hP⟩ := hf.polyBounded_length.exists_polynomial
  refine ⟨P,fun a => ?_⟩
  rw [← h a]
  exact hP (address a)

/-- Reduction at the actual encoded inputs of runCoreM. -/
theorem estimate_of_prepared (K : MSAConsts d) (hk : BoundsK CritFPTAS.MSATab.tabQ K)
    (hr : Realize encPrepared (prepared K) encRat
      (fun a => Params.afterParams K a (Params.actual K a))) :
    Realize encQuery address encRat (estimate K) := by
  obtain ⟨p,hp,he⟩ := preparedRealize K hk
  obtain ⟨f,hf,he'⟩ := hr
  refine ⟨_,hf.comp hp,fun a => ?_⟩
  change f (p (address a)) = estimate K a
  rw [he,he',Params.estimate_eq_afterParams]

#print axioms runSlot
#print axioms runMember
#print axioms runAdj
#print axioms rootSlots_eq
#print axioms nonrootSlots_eq
#print axioms preparedRealize
#print axioms preparedSize
end FPTASBoth.HardInput.Problem
