import FPTASBoth.CIT.CenterData
import FPTASBoth.CIT.Engine
import FPTASBoth.CIT.Transitions

/-! The core integrand as a polynomial-time operation on packed data.
The public table contributes a single rational. Its arguments use the
layer passed to the routine, independently of the time field of the key. -/

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
open CritFPTAS
open CritFPTAS.CITN (CSt HRec WSt colF cInst cStart nL gamT)
namespace FPTASBoth.HardInput.CIT

variable {d n : ℕ}

def lawProd (T : PublicTable (Fin n) d) (t : ℕ) (κ : TKey (Fin n) d) : ℚ :=
  ∏ i : Fin T.k, T.law i t κ.2.1 κ.2.2.1 κ.2.2.2.1
    ((κ.2.2.2.2.getD i.val []).map Prod.fst)

namespace Gamma

def compatible (x y : Keys.Reading) : Bool :=
  !(decide (x.1 = y.1)) || decide (x = y)

/-- Deduplicate the entire reading before testing for two distinct
requirements at the same address. -/
def mkReq (l : List Keys.Reading) : Option (List Keys.Reading) :=
  let R := l.dedup
  if R.all (fun x => R.all (compatible x)) then some R else none

def nReq (R : List Keys.Reading) : ℕ :=
  (R.filter fun x => x.2.isSome).length

def slot (d : ℕ) (p : Problem.Raw) (κ : Keys.Key) : Problem.Flag :=
  Problem.slot p κ.2.2.1 (Local.arrival κ.2.1) (Trans.slotIndex d κ.2.2.2.1)

def gamFin (θ B : ℚ) (J : ℕ) (last : Bool) (κ : Keys.Key) (a b : Center)
    (y r : ℕ) (u : State) : ℚ :=
  let pred := κ.2.1
  let cur := κ.2.2.1
  if u.1 = some (pred,cur) ∧ u.2.2.2 = r then
    (if last then 1 / B else
      if a.1 = some (some cur,y) then
        colF θ B J (u.2.1 + if (cur,pred,κ.2.2.2.1) ∈ a.2.2.1 then 1 else 0)
      else 0) *
    (if b.1 = some (pred,cur) then colF θ B J u.2.2.1 else 0)
  else 0

noncomputable def evaluate (d : ℕ) (p : Problem.Raw) (θ B : ℚ) (J MA t : ℕ)
    (last : Bool) (κ : Keys.Key) (a b : Center) (mass : ℚ) (y : ℕ)
    (R : List Keys.Reading) : ℚ :=
  (1 / (CritFPTAS.CITN.nL d : ℚ)) * mass * B ^ 2 *
    engine d (p,(J,a.2.2.1,b.2.2.1,R,some y),R.length) t MA
      (gamFin θ B J last κ a b y (nReq R))

section Spec

theorem compatible_eq (x y : Fin n × Option (MoveType (Fin n) d)) :
    compatible (Keys.packReading x) (Keys.packReading y) =
      (!(decide (x.1 = y.1)) || decide (x = y)) := by
  have ha : decide ((Keys.packReading x).1 = (Keys.packReading y).1) =
      decide (x.1 = y.1) := by
    rw [Bool.eq_iff_iff,decide_eq_true_eq,decide_eq_true_eq]
    exact Fin.val_inj
  have hb : decide (Keys.packReading x = Keys.packReading y) = decide (x = y) := by
    rw [Bool.eq_iff_iff,decide_eq_true_eq,decide_eq_true_eq,Keys.packReading_injective.eq_iff]
  rw [compatible,ha,hb]

theorem mkReq_eq (l : TrialReport (Fin n) d) :
    mkReq (l.map Keys.packReading) = (CITN.mkReq l).map (List.map Keys.packReading) := by
  simp only [mkReq,CITN.mkReq,List.dedup_map_of_injective Keys.packReading_injective,
    List.all_map,Function.comp_def,compatible_eq]
  split <;> rfl

theorem nReq_eq (R : TrialReport (Fin n) d) :
    nReq (R.map Keys.packReading) = CITN.nReq R := by
  simp only [nReq,CITN.nReq,List.filter_map,Function.comp_def,Keys.packReading,
    Option.isSome_map,List.length_map]

theorem flatten_eq (κ : TKey (Fin n) d) :
    (Keys.packKey κ).2.2.2.2.flatten = κ.2.2.2.2.flatten.map Keys.packReading := by
  rw [List.map_flatten] <;> rfl

theorem slot_eq (P : DirectedProblem (Fin n) d) (κ : TKey (Fin n) d) :
    slot d (Problem.pack P) (Keys.packKey κ) =
      Problem.flag (P.slots κ.2.2.1 κ.2.1 (κ.2.2.2.1.1 κ.2.2.2.1.2)) := by
  simp only [slot,Keys.packKey,Trans.slotIndex_eq,Local.arrival_eq,Problem.slot_eq]

theorem dart_test (w : WSt (Fin n)) (p : Option (Fin n)) (v : Fin n) :
    dart w = some (p.map Fin.val,v.val) ↔ w = .dart p v :=
  show dart w = dart (CITN.WSt.dart p v) ↔ w = CITN.WSt.dart p v from dart_injective.eq_iff

theorem toDart_test (w : WSt (Fin n)) (p : Option (Fin n)) (v : Fin n) :
    w.toDart = some (p,v) ↔ w = .dart p v := by
  cases w <;> simp [CITN.WSt.toDart]

theorem gamFin_eq (θ B : ℚ) (J K : ℕ) (last : Bool) (κ : TKey (Fin n) d)
    (a b : HRec (Fin n) d) (y : Fin n) (r : ℕ) (u : CSt (Fin n) J K) :
    gamFin θ B J last (Keys.packKey κ) (center a) (center b) y.val r (state u) =
      CITN.gamFin θ B J K κ.2.1 κ.2.2.1 y κ.2.2.2.1 last a.u.toDart a.D b.u.toDart r u := by
  obtain ⟨w,i,j,k⟩ := u
  have ha := dart_test a.u (some κ.2.2.1) y
  simp only [Option.map_some] at ha
  have hv := Trans.visits_eq a.D κ.2.2.1 (κ.2.1,κ.2.2.2.1)
  rw [Bool.eq_iff_iff,decide_eq_true_eq,decide_eq_true_eq] at hv
  simp only [Keys.packMove] at hv
  simp only [gamFin,CITN.gamFin,state,center,Keys.packKey,ha,dart_test,toDart_test,hv]

theorem evaluate_eq (hd : 1 ≤ d) (P : DirectedProblem (Fin n) d) (θ B : ℚ)
    (J MA t : ℕ) (hm : 0 < MA) (last : Bool) (κ : TKey (Fin n) d)
    (a b : HRec (Fin n) d) (mass : ℚ) (y : Fin n) (R : TrialReport (Fin n) d) :
    evaluate d (Problem.pack P) θ B J MA t last (Keys.packKey κ) (center a) (center b)
      mass y.val (R.map Keys.packReading) =
    (1 / (CritFPTAS.CITN.nL d : ℚ)) * mass * B ^ 2 *
      EngA.engA (cInst P ⟨J,a.D,b.D,R,some y⟩ R.length t
        (CITN.gamFin θ B J R.length κ.2.1 κ.2.2.1 y κ.2.2.2.1 last a.u.toDart a.D
          b.u.toDart (CITN.nReq R))) MA [cStart P J R.length] := by
  rw [evaluate,nReq_eq,List.length_map]
  exact congrArg (fun z : ℚ => (1 / (CritFPTAS.CITN.nL d : ℚ)) * mass * B ^ 2 * z)
    (engine_eq hd P ⟨J,a.D,b.D,R,some y⟩ R.length t MA hm
      (CITN.gamFin θ B J R.length κ.2.1 κ.2.2.1 y κ.2.2.2.1 last a.u.toDart a.D b.u.toDart
        (CITN.nReq R))
      (gamFin θ B J last (Keys.packKey κ) (center a) (center b) y.val (CITN.nReq R))
      (gamFin_eq θ B J R.length last κ a b y (CITN.nReq R)))

end Spec

section Poly
variable {X : Type} {e : X ↪ List Bool} {p : X → Problem.Raw}
    {θ B mass : X → ℚ} {J MA t y r : X → ℕ} {last : X → Bool}
    {κ : X → Keys.Key} {a b : X → Center} {R : X → List Keys.Reading}

theorem compatible_poly :
    ComputableInPolyTime (fun z : Keys.Reading × Keys.Reading => compatible z.1 z.2)
      (encProd Keys.encReading Keys.encReading) encBool := by
  have hx := ComputableInPolyTime.fst Keys.encReading Keys.encReading
  have hy := ComputableInPolyTime.snd Keys.encReading Keys.encReading
  exact bool_or' (bool_not.comp (hx.fst'.decide_eq' hy.fst')) (hx.decide_eq' hy)

theorem mkReq_poly (hR : ComputableInPolyTime R e (encList Keys.encReading)) :
    ComputableInPolyTime (fun x => mkReq (R x)) e
      (encSilentOption (encList Keys.encReading)) := by
  have hr := dedup hR
  have hrow := allWith compatible_poly (ComputableInPolyTime.snd e Keys.encReading)
    (hr.comp (ComputableInPolyTime.fst e Keys.encReading))
  have hall := allWithInput (test := fun x u => (R x).dedup.all (compatible u)) hr hrow
  exact ComputableInPolyTime.ite hall ((optionSome (encList Keys.encReading)).comp hr) (const none)

theorem nReq_poly (hR : ComputableInPolyTime R e (encList Keys.encReading)) :
    ComputableInPolyTime (fun x => nReq (R x)) e encUnary := by
  have hr := ComputableInPolyTime.snd encUnary (encSilentOption Keys.encMove)
  exact length_list' ((ComputableInPolyTime.filter (optionIsSome hr)).comp hR)

theorem slot_poly (d : ℕ) (hp : ComputableInPolyTime p e Problem.encRaw)
    (hκ : ComputableInPolyTime κ e Keys.encKey) :
    ComputableInPolyTime (fun x => slot d (p x) (κ x)) e Problem.encFlag :=
  Problem.slotPoly hp hκ.snd'.snd'.fst' (Local.arrivalPoly hκ.snd'.fst')
    (Local.letterAtPoly (fun z : Letter d => (z.1 z.2).val) 0 hκ.snd'.snd'.snd'.fst')

theorem colF_poly (hθ : ComputableInPolyTime θ e encRat) (hB : ComputableInPolyTime B e encRat)
    (hJ : ComputableInPolyTime J e encUnary) (hr : ComputableInPolyTime r e encUnary) :
    ComputableInPolyTime (fun x => colF (θ x) (B x) (J x) (r x)) e encRat :=
  ite_decide (unary_le' hr hJ)
    (rat_div' (rat_pow' (rat_add' (const 1) hθ) hr) hB) (const 0)

theorem gamFin_poly {u : X → State}
    (hθ : ComputableInPolyTime θ e encRat) (hB : ComputableInPolyTime B e encRat)
    (hJ : ComputableInPolyTime J e encUnary) (hlast : ComputableInPolyTime last e encBool)
    (hκ : ComputableInPolyTime κ e Keys.encKey)
    (ha : ComputableInPolyTime a e encCenter) (hb : ComputableInPolyTime b e encCenter)
    (hy : ComputableInPolyTime y e encUnary) (hr : ComputableInPolyTime r e encUnary)
    (hu : ComputableInPolyTime u e encState) :
    ComputableInPolyTime (fun x => gamFin (θ x) (B x) (J x) (last x) (κ x)
      (a x) (b x) (y x) (r x) (u x)) e encRat := by
  have hpre := hκ.snd'.fst'
  have hcur := hκ.snd'.snd'.fst'
  have hδ := (optionSome (encProd encOpt encUnary)).comp (hpre.prod hcur)
  have hnext := (optionSome (encProd encOpt encUnary)).comp
    (((optionSome encUnary).comp hcur).prod hy)
  have hok := decide_and (hu.fst'.decide_eq' hδ) (hu.snd'.snd'.snd'.decide_eq' hr)
  have hv := decide_mem ha.snd'.snd'.fst'
    (hcur.prod (hpre.prod hκ.snd'.snd'.snd'.fst'))
  have hi := unary_add' hu.snd'.fst' (ite_decide hv (const 1) (const 0))
  have hrow := ComputableInPolyTime.ite hlast (rat_div' (const 1) hB)
    (ite_decide (ha.fst'.decide_eq' hnext) (colF_poly hθ hB hJ hi) (const 0))
  have hcol := ite_decide (hb.fst'.decide_eq' hδ)
    (colF_poly hθ hB hJ hu.snd'.snd'.fst') (const 0)
  exact ite_decide hok (rat_mul' hrow hcol) (const 0)

theorem evaluate_poly (d : ℕ)
    (hp : ComputableInPolyTime p e Problem.encRaw)
    (hθ : ComputableInPolyTime θ e encRat) (hB : ComputableInPolyTime B e encRat)
    (hJ : ComputableInPolyTime J e encUnary) (hMA : ComputableInPolyTime MA e encUnary)
    (ht : ComputableInPolyTime t e encUnary) (hlast : ComputableInPolyTime last e encBool)
    (hκ : ComputableInPolyTime κ e Keys.encKey)
    (ha : ComputableInPolyTime a e encCenter) (hb : ComputableInPolyTime b e encCenter)
    (hmass : ComputableInPolyTime mass e encRat) (hy : ComputableInPolyTime y e encUnary)
    (hR : ComputableInPolyTime R e (encList Keys.encReading)) :
    ComputableInPolyTime (fun x => evaluate d (p x) (θ x) (B x) (J x) (MA x) (t x)
      (last x) (κ x) (a x) (b x) (mass x) (y x) (R x)) e encRat := by
  have hspec := hJ.prod (ha.snd'.snd'.fst'.prod
    (hb.snd'.snd'.fst'.prod (hR.prod ((optionSome encUnary).comp hy))))
  have hm := hp.prod (hspec.prod (length_list' hR))
  have hx := ComputableInPolyTime.fst e encState
  have he := engine_poly d
    (f := fun x => gamFin (θ x) (B x) (J x) (last x) (κ x) (a x) (b x) (y x) (nReq (R x)))
    hm ht hMA (gamFin_poly (hθ.comp hx) (hB.comp hx) (hJ.comp hx) (hlast.comp hx) (hκ.comp hx)
      (ha.comp hx) (hb.comp hx) (hy.comp hx) ((nReq_poly hR).comp hx)
      (ComputableInPolyTime.snd e encState))
  exact rat_mul' (rat_mul' (rat_mul' (const (1 / (CritFPTAS.CITN.nL d : ℚ))) hmass) (rat_pow' hB (const 2))) he

end Poly
end Gamma

/-- The zero branches account for an absent slot, a vertex outside the
remaining set and inconsistent requirements. No test on the mass is needed. -/
noncomputable def gamma (d : ℕ) (p : Problem.Raw) (θ B : ℚ) (J MA t : ℕ)
    (last : Bool) (κ : Keys.Key) (a b : Center) (mass : ℚ) : ℚ :=
  let u := Gamma.slot d p κ
  let r := Gamma.mkReq κ.2.2.2.2.flatten
  if u.1 && Problem.member p u.2 && r.isSome then
    Gamma.evaluate d p θ B J MA t last κ a b mass u.2 (r.getD [])
  else 0

theorem gamma_eq (hd : 1 ≤ d) (P : DirectedProblem (Fin n) d) (T : PublicTable (Fin n) d)
    (θ B : ℚ) (J MA t : ℕ) (hm : 0 < MA) (last : Bool) (κ : TKey (Fin n) d)
    (a b : HRec (Fin n) d) :
    gamma d (Problem.pack P) θ B J MA t last (Keys.packKey κ) (center a) (center b)
      (lawProd T t κ) = gamT P T θ B J MA t last κ a b := by
  simp only [gamma,Gamma.slot_eq,Gamma.flatten_eq,Gamma.mkReq_eq,gamT]
  cases P.slots κ.2.2.1 κ.2.1 (κ.2.2.2.1.1 κ.2.2.2.1.2) with
  | none => rfl
  | some y =>
    by_cases hy : y ∈ P.S
    · simp only [Problem.flag,Problem.member_eq,decide_eq_true hy,if_pos hy]
      cases CITN.mkReq κ.2.2.2.2.flatten with
      | none => rfl
      | some R => exact Gamma.evaluate_eq hd P θ B J MA t hm last κ a b (lawProd T t κ) y R
    · simp only [Problem.flag,Problem.member_eq,decide_eq_false hy,if_neg hy] <;> rfl

theorem gamma_poly (d : ℕ) {X : Type} {e : X ↪ List Bool} {p : X → Problem.Raw}
    {θ B mass : X → ℚ} {J MA t : X → ℕ} {last : X → Bool}
    {κ : X → Keys.Key} {a b : X → Center}
    (hp : ComputableInPolyTime p e Problem.encRaw)
    (hθ : ComputableInPolyTime θ e encRat) (hB : ComputableInPolyTime B e encRat)
    (hJ : ComputableInPolyTime J e encUnary) (hMA : ComputableInPolyTime MA e encUnary)
    (ht : ComputableInPolyTime t e encUnary) (hlast : ComputableInPolyTime last e encBool)
    (hκ : ComputableInPolyTime κ e Keys.encKey)
    (ha : ComputableInPolyTime a e encCenter) (hb : ComputableInPolyTime b e encCenter)
    (hmass : ComputableInPolyTime mass e encRat) :
    ComputableInPolyTime (fun x => gamma d (p x) (θ x) (B x) (J x) (MA x) (t x)
      (last x) (κ x) (a x) (b x) (mass x)) e encRat := by
  have hu := Gamma.slot_poly d hp hκ
  have hR := Gamma.mkReq_poly
    ((ComputableInPolyTime.flatten Keys.encReading).comp hκ.snd'.snd'.snd'.snd')
  have hok := bool_and' (bool_and' hu.fst' (Problem.memberPoly hp hu.snd')) (optionIsSome hR)
  exact ComputableInPolyTime.ite hok
    (Gamma.evaluate_poly d hp hθ hB hJ hMA ht hlast hκ ha hb hmass hu.snd'
      (optionGetDWithInput hR (const []))) (const 0)

#print axioms Gamma.mkReq_eq
#print axioms Gamma.mkReq_poly
#print axioms Gamma.gamFin_eq
#print axioms Gamma.gamFin_poly
#print axioms gamma_eq
#print axioms gamma_poly

end FPTASBoth.HardInput.CIT
