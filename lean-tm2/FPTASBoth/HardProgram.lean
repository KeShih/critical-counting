import FPTASBoth.HardPrecision
import CritFPTAS.MilestoneAProgram
import FPTASBoth.HardBridge
import FPTASBoth.LP.Finish
import FPTASBoth.HardTermCallFinish
import FPTASBoth.Comp.CovCall

/-! One finite-alphabet TM2 per degree bound, fixed before the graph and precision. -/
open CritFPTAS CritFPTAS.MSA CritFPTAS.MSA.FPTASInputQ CritFPTAS.MilestoneAAsm
open Turing Turing.MultiTapeTM
namespace FPTASBoth.HardInput
open Store

theorem iteration {d : ℕ} (K : MSAConsts d) (hk : BoundsK MSATab.tabQ K) :
    Realize encTurn (Store.current K) Store.encState (nextTape K) :=
  turn_of_contact_compression K hk (fun b => Terms.contactRealized K b hk)
    (fun b => CompAlg.MixRow.shrink_realize K b hk)

theorem program (Δ : ℕ) (K : κA Δ) (hk : BoundsK MSATab.tabQ K) :
    Realize encData data encRat (pureFixed Δ K) := by
  refine checked (d := Δ-1) (core_of_query K (estimate_of_turn K hk (iteration K hk))) ?_
  intro x hx
  have hn : ¬(DegOK (Δ-1) x ∧ 1 ≤ x.m) := fun he => hx ((good_iff _ _).mpr he)
  unfold pureFixed coreOf
  rw [dite_eq_right hn]

/-- The program for every valid set of fixed parameters runs on every input. -/
theorem machine_of_constants (Δ : ℕ) (K : κA Δ) (hk : BoundsK MSATab.tabQ K) :
    ∃ M : TM2ComputableInPolyTime inputEnc outputEnc (pureFixed Δ K),
      ∀ k, Finite (M.tm.Γ k) :=
  toMachine (program Δ K hk)

#print axioms iteration
#print axioms program
#print axioms machine_of_constants
end FPTASBoth.HardInput
