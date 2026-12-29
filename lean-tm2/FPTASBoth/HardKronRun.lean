import FPTASBoth.HardKronPrepare

/-! Split jtermQM immediately after citNM. The known-factor machine is
uniform over the graph, term and objective. The stored ball table is
allowed to be any TabE and is used only in the first call. -/

open Turing.MultiTapeTM
open CritFPTAS (ObjRepT DirectedProblem PublicTable LocalTable Prec Letter)
open CritFPTAS.KEnum (SuppEnum)
open CritFPTAS.MSARun
open CriticalCounting.Ising.Cost
open CriticalCounting.Ising.Cost.TimeM
open CriticalCounting.Walks.Cost (val_bind' pure_v mulQ_v)
open CriticalCounting.Walks.Solve (tabM_val readM_val readV_val)

namespace FPTASBoth.HardInput.Store.Kron

/-- Semantic arguments shared by the terms of one component. The raw
postprocessing machine receives only a Request and a stored objective. -/
structure Context (n d : ℕ) where
  p : Prec
  count : ℕ
  ceK : ℕ
  P : DirectedProblem (Fin n) d
  tabs : ℕ → PublicTable (Fin n) d
  sEs : ∀ t, SuppEnum (tabs t)
  law : ℕ → Option (Fin n) → Fin n → Letter d → List (Fin n) → TimeM ℚ
  balls : CritFPTAS.MSA.TabE (Fin n) d

variable {n d r : ℕ}

/-- Exactly the first bind of jtermQM, including the double append,
the substitution, and the callback on the joint trial index. -/
def citCall (r : ℕ) (c : Context n d) (t : ℕ) (s : TSpec (Fin n) d) (δ : ℚ) :
    TimeM (ObjRepT (Fin n) d) :=
  CritFPTAS.CITNM.citNM c.p c.count c.ceK c.P
    ((c.tabs t).append ((CritFPTAS.I4.substTab (c.tabs s.tK) s.s₀ s.ℓs).append c.balls.tab))
    (CritFPTAS.ContactAsm.seAppend (c.sEs t)
      (CritFPTAS.ContactAsm.seAppend (CritFPTAS.ContactAsm.seSubst (c.sEs s.tK) s.s₀ s.ℓs)
        c.balls.enum))
    (fun i j q v ℓ T => jLawM c.P c.law (c.tabs t).k (r+2) s.s₀ s.ℓs i.val j q v ℓ T)
    s.h δ

def prepareM (tab : LocalTable d r) (c : Context n d) (t : ℕ) (cmp : Bool)
    (s : TSpec (Fin n) d) (o : ObjRepT (Fin n) d) : TimeM (ObjRepT (Fin n) d) :=
  kronObjM (fun κ => do
    let rest ← dropM (c.tabs t).k κ.2.2.2.2
    schedM c.ceK c.P r (c.tabs s.tK).k s.cp s.s₀ s.ℓs s.useStep ((locC tab).spec cmp s.sel)
      κ.1 κ.2.1 κ.2.2.1 κ.2.2.2.1 rest)
    (c.tabs t).k s.cp.u s.cp.v o

def stageM (tab : LocalTable d r) (c : Context n d) (t : ℕ) (cmp : Bool)
    (s : TSpec (Fin n) d) (o : ObjRepT (Fin n) d) : TimeM (ObjRepT (Fin n) d) := do
  let ok ← prepareM tab c t cmp s o
  Block.finishM ok t s.h s.σ

def call (tab : LocalTable d r) (c : Context n d) (t : ℕ) (cmp : Bool)
    (s : TSpec (Fin n) d) (δ : ℚ) : TimeM (ObjRepT (Fin n) d) :=
  jtermQM c.p c.count c.ceK c.P r c.tabs c.sEs c.law t s.tK s.h s.cp s.s₀ s.ℓs s.useStep
    ((locC tab).spec cmp s.sel) s.σ δ c.balls (locC tab).paths

section Correct
variable (tab : LocalTable d r) (c : Context n d) (t : ℕ) (cmp : Bool)
    (s : TSpec (Fin n) d)

theorem call_split (δ : ℚ) :
    call tab c t cmp s δ = (citCall r c t s δ >>= stageM tab c t cmp s) := rfl

/-- The budget for one joint term suffices for that term's CIT call. -/
theorem cit_le (δ : ℚ) : (citCall r c t s δ).time ≤ (call tab c t cmp s δ).time := by
  rw [call_split, time_bind]
  exact Nat.le_add_right _ _

theorem prepareM_val (o : ObjRepT (Fin n) d) :
    (prepareM tab c t cmp s o).val =
      CritFPTAS.I4.kronObj (source tab c.P c.tabs c.sEs t cmp s).τ o := by
  have hmat {m b : ℕ} (A : Matrix (Fin m) (Fin m) ℚ) (B : Matrix (Fin b) (Fin b) ℚ) :
      (kronQM A B).val = CritFPTAS.I4.kronQ A B := by
    funext i j
    simp only [kronQM, tabM_val, val_bind', readM_val, mulQ_v, CritFPTAS.I4.kronQ]
  simp only [prepareM, kronObjM, val_bind', mapL_val, pure_v, takeM_val, dropM_val, locC,
    schedM_val_proof (decKeyM_val_proof (V := Fin n) (d := d)), hmat, kronVM,
    tabM_val, readV_val, mulQ_v] <;> rfl

theorem prepareM_eq (o : ObjRepT (Fin n) d) :
    prepare tab (actual c.P c.tabs t cmp s) (obj o) = obj (prepareM tab c t cmp s o).val := by
  rw [prepareM_val, prepare_eq tab c.P c.tabs c.sEs t cmp s]

theorem stageM_eq (o : ObjRepT (Fin n) d) :
    finish tab (actual c.P c.tabs t cmp s) (obj o) = obj (stageM tab c t cmp s o).val := by
  rw [stageM, val_bind', finish, prepareM_eq tab c t cmp s]
  exact Block.finishM_eq (prepareM tab c t cmp s o).val t s.h s.σ

theorem call_eq (δ : ℚ) :
    finish tab (actual c.P c.tabs t cmp s) (obj (citCall r c t s δ).val) =
      obj (call tab c t cmp s δ).val := by
  rw [call_split, val_bind', stageM_eq tab c t cmp s]

end Correct

section Realizations
variable {E X : Type} {e : X ↪ List Bool} {ρ : E → X} {size : E → ℕ}
  {c : ∀ x, Context (size x) d} {t : E → ℕ} {cmp : E → Bool}
  {s : ∀ x, TSpec (Fin (size x)) d} {δ : E → ℚ} {o : ∀ x, ObjRepT (Fin (size x)) d}

theorem prepareRun (tab : LocalTable d r)
    (hq : Realize e ρ encRequest (fun x => actual (c x).P (c x).tabs (t x) (cmp x) (s x)))
    (ho : Realize e ρ encObj (fun x => obj (o x))) :
    Run (α := fun x => ObjRepT (Fin (size x)) d) e ρ encObj (fun _ => obj)
      (fun x => prepareM tab (c x) (t x) (cmp x) (s x) (o x)) := by
  apply Run.of_value
  obtain ⟨_,hq,eq⟩ := hq
  obtain ⟨_,ho,eo⟩ := ho
  refine ⟨_,prepare_poly tab hq ho,fun x => ?_⟩
  rw [eq x, eo x, prepareM_eq tab (c x) (t x) (cmp x) (s x)]

theorem stageRun (tab : LocalTable d r)
    (hq : Realize e ρ encRequest (fun x => actual (c x).P (c x).tabs (t x) (cmp x) (s x)))
    (ho : Realize e ρ encObj (fun x => obj (o x))) :
    Run (α := fun x => ObjRepT (Fin (size x)) d) e ρ encObj (fun _ => obj)
      (fun x => stageM tab (c x) (t x) (cmp x) (s x) (o x)) := by
  apply Run.of_value
  obtain ⟨_,hq,eq⟩ := hq
  obtain ⟨_,ho,eo⟩ := ho
  refine ⟨_,finish_poly tab hq ho,fun x => ?_⟩
  rw [eq x, eo x, stageM_eq tab (c x) (t x) (cmp x) (s x)]

/-- Composition rule for the full jtermQM. The missing program is
specified at the actual first bind, including its charged callback. -/
theorem jtermRun (tab : LocalTable d r)
    (hq : Realize e ρ encRequest (fun x => actual (c x).P (c x).tabs (t x) (cmp x) (s x)))
    (hcit : Run (α := fun x => ObjRepT (Fin (size x)) d) e ρ encObj (fun _ => obj)
      (fun x => citCall r (c x) (t x) (s x) (δ x))) :
    Run (α := fun x => ObjRepT (Fin (size x)) d) e ρ encObj (fun _ => obj)
      (fun x => call tab (c x) (t x) (cmp x) (s x) (δ x)) := by
  obtain ⟨q,hq,eq⟩ := hq
  obtain ⟨k,hk,ek⟩ := hcit
  refine ⟨_,finish_poly tab (hq.comp (ComputableInPolyTime.fst e encUnary)) hk,?_⟩
  intro x b hb
  change finish tab (q (ρ x)) (k (ρ x,b)) = _
  rw [eq x, ek x b ((cit_le tab (c x) (t x) (cmp x) (s x) (δ x)).trans hb)]
  exact call_eq tab (c x) (t x) (cmp x) (s x) (δ x)

end Realizations
#print axioms cit_le
#print axioms prepareM_eq
#print axioms stageM_eq
#print axioms call_eq
#print axioms prepareRun
#print axioms stageRun
#print axioms jtermRun
end FPTASBoth.HardInput.Store.Kron
