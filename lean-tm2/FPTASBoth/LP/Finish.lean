import FPTASBoth.LA.Inverse
import FPTASBoth.LP.ExtractProduct

/-! A single raw algorithm for the linear optimization subroutine. -/
open CritFPTAS CritFPTAS.MSA Turing.MultiTapeTM
namespace FPTASBoth.HardInput.Store

variable {d : ℕ}

theorem linear_realize (K : MSAConsts d) (hk : BoundsK MSATab.tabQ K) (b : Bool) :
    Realize (encProd encRow encObj) (fun z => (rowInput K z,obj (contact K b z))) encMix
      (fun z => mix (linear K b z)) :=
  LP.Extract.linear_realize K hk b

theorem turn_of_contact_compression (K : MSAConsts d) (hk : BoundsK MSATab.tabQ K)
    (hc : ∀ b, Realize encRow (rowInput K) encObj (fun z => obj (contact K b z)))
    (hs : ∀ b, Realize (encProd encRow encMix)
      (fun z => (rowInput K z,mix (merged K b z))) encMix (fun z => mix (shrink K z (merged K b z)))) :
    Realize encTurn (current K) encState (nextTape K) :=
  turn_of_three K hk hc (linear_realize K hk) hs

#print axioms linear_realize
#print axioms turn_of_contact_compression
end FPTASBoth.HardInput.Store
