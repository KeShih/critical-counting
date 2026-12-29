import FPTASBoth.HardTerm
import FPTASBoth.HardTermBudget

/-! Reduce the contact computation to a budgeted program for one
joint CIT call. This is a value reduction, so we may use the original
mathematical table enumerations. The key price only changes the supplied
unary budget. An implementation of the CIT machine is still required. -/

open Turing.MultiTapeTM
open CritFPTAS (epsN ObjRepT)
open CritFPTAS.MSA (MSAConsts BoundsK)
open CritFPTAS.MSARun (tabsR sEsR jLawM jLawM_val contactQEM locC compQM)
open CritFPTAS.MilestoneAAsm (u_tabLawM_val u_citNM_val)
open CriticalCounting.Ising.Cost CriticalCounting.Ising.Cost.TimeM
namespace FPTASBoth.HardInput.Store.Terms

variable {d : ℕ} (K : MSAConsts d)

def context (price : ℕ) (z : Row K) : Kron.Context (visit K z).x.n d :=
  let a := visit K z
  let n := a.x.n
  let ε := epsN a.x.m
  let P := problem a
  { p := K.p
    count := n
    ceK := price
    P := P
    tabs := tabsR K (Fin n) P n ε
    sEs := sEsR K (Fin n) P n ε
    law := CritFPTAS.MSATab.tabLawM K.tp P n (K.c.s d n ε)
    balls := ⟨CritFPTAS.ContactAsm.ballReadQ P (K.r+2),CritFPTAS.ContactAsm.seBall P (K.r+2)⟩ }

variable (b : Bool)

def cit (price : ℕ) (w : Member K b) : TimeM (ObjRepT (Fin (visit K w.1).x.n) d) :=
  Kron.citCall K.r (context K price w.1) w.1.2.val w.2.val (precision K b w.1)

set_option maxHeartbeats 1000000 in
theorem cit_val (price : ℕ) (w : Member K b) :
    (cit K b price w).val = core K b w.1 w.2.val := by
  let z := w.1
  let a := visit K z
  let n := a.x.n
  let P := problem a
  let c := context K price z
  let t := z.2.val
  let s := w.2.val
  let e := Kron.source K.tab P c.tabs c.sEs t b s
  have hlaw : ∀ t' (i : Fin (c.tabs t').k) j p v ℓ T,
      (c.law i.val p v ℓ T).val = (c.tabs t').law i j p v ℓ T :=
    fun _ i j p v ℓ T => u_tabLawM_val K.tp (Fin n) P (fun _ => 0)
      n (K.c.s d n (epsN a.x.m)) j i p v ℓ T
  have h := u_citNM_val K.p price P e.τ.tab e.sE
    (fun i j q v ℓ T => jLawM P c.law (c.tabs t).k (K.r+2) s.s₀ s.ℓs i.val j q v ℓ T)
    (jLawM_val P c.tabs c.law hlaw (fun _ _ => rfl) t s.tK (K.r+2) s.s₀ s.ℓs)
    s.h (precision K b z)
  rw [Fintype.card_fin] at h
  exact h

theorem component_le (price : ℕ) (z : Row K) :
    let c := context K price z
    let a := visit K z
    (compQM K.p a.x.n price (locC K.tab) K.hd c.P.S.card c.P c.tabs c.sEs c.law
      (scaled K z) z.2.val (eta K z) b c.balls).time ≤
    (charged K (Fin a.x.n) (problem a) a.x.n a.x.m (iteration K z) z.2.val price).time := by
  simp only [charged,contactQEM,time_bind]
  cases b
  · exact (Nat.le_add_right _ _).trans (Nat.le_add_left _ _)
  · exact Nat.le_add_right _ _

theorem cit_le_charged (price : ℕ) (w : Member K b) :
    let a := visit K w.1
    (cit K b price w).time ≤
      (charged K (Fin a.x.n) (problem a) a.x.n a.x.m (iteration K w.1) w.1.2.val price).time :=
  (Kron.compQM_cit_budget K.tab (context K price w.1) w.1.2.val b K.hd
    (problem (visit K w.1)).S.card (scaled K w.1) (eta K w.1)
    (s := w.2.val) w.2.property).trans (component_le K b price w.1)

theorem cit_bound (hB : BoundsK CritFPTAS.MSATab.tabQ K) :
    ∃ C : ℕ, ∀ (price : ℕ) (w : Member K b),
      let a := visit K w.1
      (cit K b price w).time ≤ (price + 1) * (a.x.n + a.x.m + 2) ^ C := by
  obtain ⟨C,hC⟩ := charged_bound K hB
  refine ⟨C,fun price w => ?_⟩
  let a := visit K w.1
  exact (cit_le_charged K b price w).trans (hC (Fin a.x.n) (problem a) a.x.n a.x.m
    (iteration K w.1) w.1.2.val price (Fintype.card_fin _).symm a.precision w.1.2.isLt)

theorem core_of_run (hB : BoundsK CritFPTAS.MSATab.tabQ K) (price : ℕ)
    (hcit : Run (α := fun w : Member K b => ObjRepT (Fin (visit K w.1).x.n) d)
      encMember (memberInput K b) encObj (fun _ => obj) (cit K b price)) :
    Realize encMember (memberInput K b) encObj (fun w => obj (core K b w.1 w.2.val)) := by
  obtain ⟨C,hC⟩ := cit_bound K b hB
  have hz := (ComputableInPolyTime.fst encRow encArg).fst'.fst'
  have hb : Realize encMember (memberInput K b) encUnary
      (fun w => (price + 1) * ((visit K w.1).x.n + (visit K w.1).x.m + 2) ^ C) :=
    ⟨_,ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const (price+1))
      ((Params.budgetPoly C).comp hz),fun _ => rfl⟩
  simpa only [cit_val] using hcit.realize hb (hC price)

theorem contact_of_run (hB : BoundsK CritFPTAS.MSATab.tabQ K) (price : ℕ)
    (hcit : Run (α := fun w : Member K b => ObjRepT (Fin (visit K w.1).x.n) d)
      encMember (memberInput K b) encObj (fun _ => obj) (cit K b price)) :
    Realize encRow (rowInput K) encObj (fun z => obj (contact K b z)) :=
  contact_realize K b (core_of_run K b hB price hcit)

#print axioms cit_val
#print axioms cit_le_charged
#print axioms cit_bound
#print axioms core_of_run
#print axioms contact_of_run
end FPTASBoth.HardInput.Store.Terms
