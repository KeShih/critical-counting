import FPTASBoth.HardKronBasic
import FPTASBoth.HardBlock

/-! Assemble the full known factor of one contact objective. Both trial
counts may vary. For tabsR they are the same fixed function of d. -/

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
open CritFPTAS (ObjRepT DirectedProblem LocalTable TKey PublicTable Prec)
open CritFPTAS.MSARun (TSpec specOf)
open CritFPTAS.KEnum (SuppEnum)
open CritFPTAS.ContactAsm (JTermE kTermE jtermQ)

namespace FPTASBoth.HardInput.Store.Kron
open Keys (Key encKey packKey packLetter)
open Local (Selector encSelector select schedule schedule_eq schedulePoly)
open Problem (Raw encRaw pack)

variable {n d r : ℕ}

/-- Data of a term, in the order tK, h, cp, s₀, ℓs, useStep, sel, σ. -/
abbrev Spec := (ℕ × ℕ) × Comp × (ℕ × ℕ × Bool) × Selector × ℚ
abbrev encSpec : Spec ↪ List Bool :=
  encProd (encProd encUnary encUnary) (encProd encComp
    (encProd (encProd encUnary (encProd encUnary encBool)) (encProd encSelector encRat)))

def spec (s : TSpec (Fin n) d) : Spec :=
  ((s.tK,s.h),comp s.cp,(s.s₀,packLetter s.ℓs,s.useStep),select s.sel,s.σ)

abbrev Request := ((Raw × Bool) × ℕ × ℕ × ℕ) × Spec
abbrev encRequest : Request ↪ List Bool :=
  encProd (encProd (encProd encRaw encBool) (encProd encUnary (encProd encUnary encUnary)))
    encSpec

def request (g : Raw) (cmp : Bool) (kU kK t : ℕ) (s : Spec) : Request :=
  (((g,cmp),kU,kK,t),s)

def actual (P : DirectedProblem (Fin n) d) (tabs : ℕ → PublicTable (Fin n) d)
    (t : ℕ) (cmp : Bool) (s : TSpec (Fin n) d) : Request :=
  request (Problem.pack P) cmp (tabs t).k (tabs s.tK).k t (spec s)

/-- Drop the unknown prefix before looking up the local schedule. -/
def known (tab : LocalTable d r) (a : Request) (q : Key) : Mat :=
  schedule tab a.1.1.2 a.2.2.2.2.1 a.1.1.1 a.1.2.2.1 a.2.2.1
    a.2.2.2.1.1 a.2.2.2.1.2.1 a.2.2.2.1.2.2 (rightKey a.1.2.1 q)

def prepare (tab : LocalTable d r) (a : Request) (o : Obj) : Obj :=
  let c := a.2.2.1
  combine a.1.2.1 c.1 c.2.2.1 c.2.2.2 (known tab a) o

def material (tab : LocalTable d r) (a : Request) (o : Obj) : Block.Term :=
  (prepare tab a o, a.1.2.2.2, a.2.1.2, a.2.2.2.2.2)

def finish (tab : LocalTable d r) (a : Request) (o : Obj) : Obj :=
  Block.finishTerm (prepare tab a o) a.1.2.2.2 a.2.1.2 a.2.2.2.2.2

section Correct
variable (tab : LocalTable d r) (P : DirectedProblem (Fin n) d)
  (tabs : ℕ → PublicTable (Fin n) d) (sEs : (t : ℕ) → SuppEnum (tabs t))
  (t : ℕ) (cmp : Bool) (s : TSpec (Fin n) d)

def source : JTermE (Fin n) d :=
  kTermE tab P tabs sEs t (tabs s.tK) (sEs s.tK) s.h s.cp s.s₀ s.ℓs
    s.useStep (specOf tab cmp s.sel) s.σ

theorem known_eq (q : TKey (Fin n) d) :
    known tab (actual P tabs t cmp s) (packKey q) =
      matrix ((source tab P tabs sEs t cmp s).τ.A q) := by
  change schedule tab cmp (select s.sel) (Problem.pack P) (tabs s.tK).k (comp s.cp)
    s.s₀ (packLetter s.ℓs) s.useStep (rightKey (tabs t).k (packKey q)) = _
  rw [rightKey_eq, schedule_eq] <;> rfl

theorem prepare_eq (o : ObjRepT (Fin n) d) :
    prepare tab (actual P tabs t cmp s) (obj o) =
      obj (CritFPTAS.I4.kronObj (source tab P tabs sEs t cmp s).τ o) :=
  combine_eq (source tab P tabs sEs t cmp s).τ (known tab (actual P tabs t cmp s))
    (known_eq tab P tabs sEs t cmp s) o

def core (p : Prec) (δ : ℚ) : ObjRepT (Fin n) d :=
  let z := source tab P tabs sEs t cmp s
  CritFPTAS.CITN.citN p (Fin n) P z.τ.tab z.sE z.τ.h δ

/-- The previously separate input to Block.finishAll is now computed
from the stored CIT objective, the graph and the term specification. -/
theorem material_eq (p : Prec) (δ : ℚ) :
    material tab (actual P tabs t cmp s) (obj (core tab P tabs sEs t cmp s p δ)) =
      Block.termData p P δ (source tab P tabs sEs t cmp s) := by
  rw [material, prepare_eq tab P tabs sEs t cmp s] <;> rfl

theorem finish_eq (p : Prec) (δ : ℚ) :
    finish tab (actual P tabs t cmp s) (obj (core tab P tabs sEs t cmp s p δ)) =
      obj (jtermQ p P (source tab P tabs sEs t cmp s) δ) := by
  rw [finish, prepare_eq tab P tabs sEs t cmp s]
  exact Block.finishTerm_eq (source tab P tabs sEs t cmp s).τ
    (core tab P tabs sEs t cmp s p δ)

end Correct

theorem actual_tabsR (K : CritFPTAS.MSA.MSAConsts d) (P : DirectedProblem (Fin n) d)
    (N : ℕ) (ε : ℚ) (t : ℕ) (cmp : Bool) (s : TSpec (Fin n) d) :
    actual P (CritFPTAS.MSARun.tabsR K (Fin n) P N ε) t cmp s =
      request (Problem.pack P) cmp (Keys.trials d) (Keys.trials d) t (spec s) := by
  simp only [actual, Keys.trial_count]

section Poly
variable {X : Type} {e : X ↪ List Bool} {g : X → Raw} {cmp : X → Bool}
  {kU kK t : X → ℕ} {s : X → Spec} {a : X → Request} {o : X → Obj} {q : X → Key}

theorem request_poly (hg : ComputableInPolyTime g e encRaw)
    (hb : ComputableInPolyTime cmp e encBool) (hu : ComputableInPolyTime kU e encUnary)
    (hk : ComputableInPolyTime kK e encUnary) (ht : ComputableInPolyTime t e encUnary)
    (hs : ComputableInPolyTime s e encSpec) :
    ComputableInPolyTime (fun x => request (g x) (cmp x) (kU x) (kK x) (t x) (s x))
      e encRequest :=
  ((hg.prod hb).prod (hu.prod (hk.prod ht))).prod hs

theorem known_poly (tab : LocalTable d r) (ha : ComputableInPolyTime a e encRequest)
    (hq : ComputableInPolyTime q e encKey) :
    ComputableInPolyTime (fun x => known tab (a x) (q x)) e encM := by
  have hb := ha.fst'.fst'
  have hk := ha.fst'.snd'
  have ht := ha.snd'.snd'.snd'
  exact schedulePoly tab hb.snd' ht.snd'.fst' hb.fst' hk.snd'.fst' ha.snd'.snd'.fst'
    ht.fst'.fst' ht.fst'.snd'.fst' ht.fst'.snd'.snd' (rightKey_poly hk.fst' hq)

theorem prepare_poly (tab : LocalTable d r) (ha : ComputableInPolyTime a e encRequest)
    (ho : ComputableInPolyTime o e encObj) :
    ComputableInPolyTime (fun x => prepare tab (a x) (o x)) e encObj := by
  have hc := ha.snd'.snd'.fst'
  have hA := known_poly tab (ha.comp (ComputableInPolyTime.fst e encKey))
    (ComputableInPolyTime.snd e encKey)
  exact combine_poly (f := fun x => known tab (a x)) ha.fst'.snd'.fst' hc.fst'
    hc.snd'.snd'.fst' hc.snd'.snd'.snd' hA ho

theorem material_poly (tab : LocalTable d r) (ha : ComputableInPolyTime a e encRequest)
    (ho : ComputableInPolyTime o e encObj) :
    ComputableInPolyTime (fun x => material tab (a x) (o x)) e Block.encTerm :=
  (prepare_poly tab ha ho).prod (ha.fst'.snd'.snd'.snd'.prod
    (ha.snd'.fst'.snd'.prod ha.snd'.snd'.snd'.snd'.snd'))

theorem finish_poly (tab : LocalTable d r) (ha : ComputableInPolyTime a e encRequest)
    (ho : ComputableInPolyTime o e encObj) :
    ComputableInPolyTime (fun x => finish tab (a x) (o x)) e encObj :=
  Block.finishTerm_poly (prepare_poly tab ha ho) ha.fst'.snd'.snd'.snd'
    ha.snd'.fst'.snd' ha.snd'.snd'.snd'.snd'.snd'

end Poly

theorem finish_machine (tab : LocalTable d r) :
    ComputableInPolyTime (fun p : Request × Obj => finish tab p.1 p.2)
      (encProd encRequest encObj) encObj :=
  finish_poly tab (ComputableInPolyTime.fst encRequest encObj)
    (ComputableInPolyTime.snd encRequest encObj)

#print axioms known_eq
#print axioms prepare_eq
#print axioms material_eq
#print axioms finish_eq
#print axioms finish_machine
end FPTASBoth.HardInput.Store.Kron
