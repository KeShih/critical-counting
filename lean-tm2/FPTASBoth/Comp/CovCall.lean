import FPTASBoth.Comp.CovCallPrograms
import FPTASBoth.Comp.Cov
import FPTASBoth.CIT.Finish

/-! Compression of both actual rows by uniform polynomial-time machines. -/
open Turing.MultiTapeTM
open CritFPTAS.MSA (MSAConsts BoundsK)

namespace FPTASBoth.HardInput.Store.CompAlg.MixRow

variable {d : ℕ} (K : MSAConsts d) (b : Bool) (hk : BoundsK CritFPTAS.MSATab.tabQ K)
include hk

theorem Cov.citAnswer_realize :
    Realize Cov.encCitInput (Cov.citCall K b) encObj (Cov.citAnswer K b) :=
  CIT.Call.realize (le_trans (by decide : 1 ≤ 2) K.hd) K.p (Cov.programs K b hk)

theorem covariance_realize :
    Realize encCovariance (request K b) encM (fun p => LA.mat (covariance K b p)) :=
  covariance_of_cit K b hk (Cov.citAnswer_realize K b hk)

theorem shrink_realize :
    Realize encInput (input K b) encMix (fun z => mix (shrink K z (merged K b z))) :=
  shrink_of_covariance K b hk (covariance_realize K b hk) (outKeys_realize K hk b)

#print axioms Cov.citAnswer_realize
#print axioms covariance_realize
#print axioms shrink_realize
end FPTASBoth.HardInput.Store.CompAlg.MixRow
