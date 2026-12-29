import FPTASBoth.HardTermCall
import FPTASBoth.HardTermLawJoint

/-! The law field of CIT.Call.Programs at a real contact member.
The encoded key supplies its own reports. The substitution data come
from the term specification and the layer comes from the caller. -/
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
open CritFPTAS.MSA (MSAConsts BoundsK)
namespace FPTASBoth.HardInput.Store.Terms
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

variable {d : ℕ}

theorem law_realize (K : MSAConsts d) (b : Bool) (hk : BoundsK CritFPTAS.MSATab.tabQ K) :
    Realize (encProd (encProd encMember encUnary) Keys.encKey)
      (CIT.Call.atEntry (memberInput K b) (call K b)) encRat
      (fun w => CIT.lawProd (call K b w.1.1.1).T w.1.1.2 w.2.1) := by
  let E := CIT.Call.Entry (call K b)
  let ρ := CIT.Call.atEntry (memberInput K b) (call K b)
  let e := encProd (encProd encMember encUnary) Keys.encKey
  let m : E → Member K b := fun w => w.1.1.1
  let v (w : E) := visit K (m w).1
  let s (w : E) := (m w).2.val
  have h : ComputableInPolyTime id e e := ComputableInPolyTime.id'
  have hm := h.fst'.fst'
  have hspec := hm.snd'.fst'.snd'
  have hsub := hspec.snd'.snd'.fst'
  have hv : Realize e ρ encQuery (fun w => address (v w)) :=
    ⟨_,hm.fst'.fst'.fst',fun _ => rfl⟩
  have hs : Realize e ρ encUnary (fun w => (s w).s₀) :=
    ⟨_,hsub.fst',fun _ => rfl⟩
  have hl : Realize e ρ encUnary (fun w => Keys.packLetter (s w).ℓs) :=
    ⟨_,hsub.snd'.fst',fun _ => rfl⟩
  have hj : Realize e ρ encUnary (fun w => w.1.1.2) :=
    ⟨_,h.fst'.snd',fun _ => rfl⟩
  have hq : Realize e ρ Keys.encKey (fun w => Keys.packKey w.2.1) :=
    ⟨_,h.snd',fun _ => rfl⟩
  have hp := Joint.readProduct K hk (v := v) (s := fun w => (s w).s₀)
    (l := fun w => (s w).ℓs) (κ := fun w => w.2.1) hv hs hl hj hq
  refine TabLaw.rewriteOutput hp (fun w => ?_)
  exact Joint.product_eq K (v w) (m w).1.2.val (s w).tK (s w).s₀ (s w).ℓs
    w.1.1.2 w.2.1

#print axioms law_realize
end FPTASBoth.HardInput.Store.Terms
