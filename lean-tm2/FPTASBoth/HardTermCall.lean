import FPTASBoth.CIT.Instance
import FPTASBoth.HardTermRun

/-! One joint CIT call per actual contact term. The trial order is
the current table, the substituted table and finally the ball read. -/

open Turing.MultiTapeTM
open CritFPTAS (epsN)
open CritFPTAS.MSA (MSAConsts)
open CritFPTAS.MSARun (tabsR sEsR)
open CritFPTAS.ContactAsm (ballReadQ seAppend seSubst seBall)
namespace FPTASBoth.HardInput.Store.Terms

variable {d : ℕ} (K : MSAConsts d) (b : Bool)

def call (w : Member K b) : CIT.Call d :=
  let a := visit K w.1
  let n := a.x.n
  let P := problem a
  let tabs := tabsR K (Fin n) P n (epsN a.x.m)
  let sEs := sEsR K (Fin n) P n (epsN a.x.m)
  let t := w.1.2.val
  let s := w.2.val
  { n := n
    P := P
    T := (tabs t).append ((CritFPTAS.I4.substTab (tabs s.tK) s.s₀ s.ℓs).append
      (ballReadQ P (K.r + 2)))
    S := seAppend (sEs t) (seAppend (seSubst (sEs s.tK) s.s₀ s.ℓs) (seBall P (K.r + 2)))
    h := s.h
    η := precision K b w.1 }

theorem call_answer (w : Member K b) :
    CIT.Call.answer K.p (call K b w) = obj (core K b w.1 w.2.val) := rfl

theorem graph_realize :
    Realize encMember (memberInput K b) Problem.encRaw
      (fun w => Problem.pack (call K b w).P) :=
  ⟨_,(ComputableInPolyTime.snd encRow encArg).fst'.fst'.fst'.fst',fun _ => rfl⟩

theorem horizon_realize :
    Realize encMember (memberInput K b) encUnary (fun w => (call K b w).h) :=
  ⟨_,(ComputableInPolyTime.snd encRow encArg).fst'.snd'.fst'.snd',fun _ => rfl⟩

theorem order_realize :
    Realize encMember (memberInput K b) encUnary (fun w => (call K b w).n) :=
  ⟨_,Params.nPoly.comp (ComputableInPolyTime.fst encRow encArg).fst'.fst',fun _ => rfl⟩

theorem accuracy_realize :
    Realize encMember (memberInput K b) encRat (fun w => (call K b w).η) :=
  ⟨_,(ComputableInPolyTime.snd encRow encArg).snd',fun _ => rfl⟩

#print axioms call_answer
#print axioms graph_realize
#print axioms horizon_realize
#print axioms order_realize
#print axioms accuracy_realize
end FPTASBoth.HardInput.Store.Terms
