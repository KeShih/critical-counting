import FPTASBoth.HardTermCallMagnitude
import FPTASBoth.HardTermKeys
import FPTASBoth.HardTermLaw
import FPTASBoth.CIT.Finish

/-! Instantiate the generic CIT machine on the actual current,
substituted and ball trials. Its output suffices to compute both
components of the contact objective. -/

open CritFPTAS.MSA (MSAConsts BoundsK)
namespace FPTASBoth.HardInput.Store.Terms

variable {d : ℕ} (K : MSAConsts d) (b : Bool) (hk : BoundsK CritFPTAS.MSATab.tabQ K)
include hk

theorem programs : CIT.Call.Programs encMember (memberInput K b) (call K b) where
  graph := graph_realize K b
  horizon := horizon_realize K b
  magnitude := magnitude_realize K b hk
  support := support_realize K b hk
  law := law_realize K b hk

theorem realized :
    Realize encMember (memberInput K b) encObj
      (fun w => obj (core K b w.1 w.2.val)) := by
  have hd : 1 ≤ d := (show 1 ≤ 2 by decide).trans K.hd
  simpa only [call_answer] using CIT.Call.realize hd K.p (programs K b hk)

theorem contactRealized :
    Realize encRow (rowInput K) encObj (fun z => obj (contact K b z)) :=
  contact_realize K b (realized K b hk)

#print axioms programs
#print axioms realized
#print axioms contactRealized
end FPTASBoth.HardInput.Store.Terms
