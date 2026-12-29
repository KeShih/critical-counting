import FPTASBoth.Comp.CovCallKeys
import FPTASBoth.Comp.CovCallLaw
import FPTASBoth.CIT.Instance
import FPTASBoth.CIT.ParamsBinary

/-! A call uses the problem from the query and both copies of its actual
public table. The table height belongs to the row. Neither the depth
passed to CIT nor the layer used for a law query is substituted for it. -/

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
open CritFPTAS.MSA (MSAConsts BoundsK)
namespace FPTASBoth.HardInput.Store.CompAlg.MixRow.Cov

variable {d : ℕ} (K : MSAConsts d)

def callAt (z : Row K) (s : ℕ) (η : ℚ) : CIT.Call d where
  n := (visit K z).x.n
  P := problem (visit K z)
  T := (rowTable K z).append (rowTable K z)
  S := CritFPTAS.CompC.suppAppend (rowSupp K z) (rowSupp K z)
  h := s
  η := η

def sourceAt (z : Row K) (s : ℕ) (η : ℚ) : CitInput :=
  ((address (visit K z),z.2.val),s,η,⌈η⁻¹⌉₊)

theorem programsAt {E : Type} (hk : BoundsK CritFPTAS.MSATab.tabQ K)
    (z : E → Row K) (s : E → ℕ) (η : E → ℚ) :
    CIT.Call.Programs encCitInput (fun x => sourceAt K (z x) (s x) (η x))
      (fun x => callAt K (z x) (s x) (η x)) := by
  let y (x : E) := callAt K (z x) (s x) (η x)
  let σ (x : E) := sourceAt K (z x) (s x) (η x)
  have h : ComputableInPolyTime (fun x : CitInput => x) encCitInput encCitInput := id'
  have hq := h.fst'.fst'
  have hv : Realize encCitInput σ encQuery (fun x => address (visit K (z x))) :=
    ⟨_,hq,fun _ => rfl⟩
  have hn : Realize encCitInput σ encUnary (fun x => (visit K (z x)).x.n) :=
    ⟨_,Params.nPoly.comp hq,fun _ => rfl⟩
  have hs : Realize encCitInput σ encUnary s := ⟨_,h.snd'.fst',fun _ => rfl⟩
  have hi : Realize encCitInput σ encUnary (fun x => ⌈(η x)⁻¹⌉₊) :=
    ⟨_,h.snd'.snd'.snd',fun _ => rfl⟩
  refine ⟨Problem.readProblem (a := fun x => visit K (z x)) hv,hs,
    CIT.Xb_realize (η := η) hn hs hi,?_,?_⟩
  · have hl := ComputableInPolyTime.fst encCitInput encUnary
    exact readDoubleKeys K hk (E := CIT.Call.Layer y) (e := encProd encCitInput encUnary)
      (ρ := CIT.Call.atLayer σ y) (fun u => visit K (z u.1.1)) (fun u => (z u.1.1).2.val)
      (fun u => u.1.2) ⟨_,hq.comp hl,fun _ => rfl⟩
      ⟨_,ComputableInPolyTime.snd encCitInput encUnary,fun _ => rfl⟩
  · have hl := ComputableInPolyTime.fst (encProd encCitInput encUnary) Keys.encKey
    exact readDoubleLawProd K hk (E := CIT.Call.Entry y)
      (e := encProd (encProd encCitInput encUnary) Keys.encKey) (ρ := CIT.Call.atEntry σ y)
      (fun w => z w.1.1.1) (fun w => w.1.1.2) (fun w => w.2.1)
      ⟨_,hq.comp hl.fst',fun _ => rfl⟩
      ⟨_,ComputableInPolyTime.snd (encProd encCitInput encUnary) Keys.encKey,fun _ => rfl⟩

variable (b : Bool)

def call (p : Stage K) := callAt K p.val.1 (p.val.2+1) (eta K b p.val.1)

theorem programs (hk : BoundsK CritFPTAS.MSATab.tabQ K) :
    CIT.Call.Programs encCitInput (citCall K b) (call K b) :=
  programsAt K hk (fun p : Stage K => p.val.1) (fun p => p.val.2+1)
    (fun p => eta K b p.val.1)

#print axioms programsAt
#print axioms programs
end FPTASBoth.HardInput.Store.CompAlg.MixRow.Cov
