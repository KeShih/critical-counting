import FPTASBoth.HardTarget
import FPTASBoth.HardTurn
import FPTASBoth.HardLength
import FPTASBoth.HardProblemRun

/-! Accuracy and time are instantiated with the same preselected constants.
Only this last step needs the analytic estimates imported by HardTarget. -/
open CritFPTAS CritFPTAS.MSA CritFPTAS.MSA.FPTASInputQ CritFPTAS.MilestoneAAsm
open CriticalCounting.Ising.Cost Turing.MultiTapeTM
namespace FPTASBoth.HardInput


theorem target_of_query
    (h : ∀ d : ℕ, 2 ≤ d → ∀ K : MSAConsts d, BoundsK MSATab.tabQ K →
      Realize encQuery address encRat (estimate K)) :
    CritFPTAS.UltimateTarget := by
  refine target_of_valid (fun Δ hΔ K hK => ?_)
  exact core_of_query K (h (Δ-1) (by omega) K hK)

#print axioms target_of_query



/-- The very same constants give the graph guarantee and all-input output bound. -/
theorem selected_with_length (Δ : ℕ) (hΔ : 3 ≤ Δ) :
    ∃ K : κA Δ, BoundsK MSATab.tabQ K ∧
      PolyBounded (fun x : FPTASInput => (inputEnc x).length)
        (fun x => (outputEnc (pureFixed Δ K x)).length) ∧
      ∀ x : FPTASInput, x.Admissible Δ → 1 ≤ x.m →
        |((pureFixed Δ K x : ℚ) : ℝ) / Z x.graph (lamc (Δ-1)) Finset.univ - 1|
          ≤ 1 / (x.m : ℝ) := by
  obtain ⟨K,hb,ha⟩ := selected Δ hΔ
  exact ⟨K,hb,(fixed_output_length Δ K hb).1,ha⟩

#print axioms selected_with_length



theorem target_of_run
    (h : ∀ d : ℕ, 2 ≤ d → ∀ K : MSAConsts d, BoundsK MSATab.tabQ K →
      Run (α := fun _ : Visit d => ℚ) encQuery address encRat (fun _ => id) (execution K)) :
    CritFPTAS.UltimateTarget :=
  target_of_query fun d hd K hk => query_of_run K hk (h d hd K hk)

#print axioms target_of_run


namespace Store
theorem target_of_turn
    (h : ∀ d : ℕ, 2 ≤ d → ∀ K : MSAConsts d, BoundsK MSATab.tabQ K →
      Realize encTurn (current K) encState (nextTape K)) :
    CritFPTAS.UltimateTarget :=
  target_of_query fun d hd K hk => estimate_of_turn K hk (h d hd K hk)

#print axioms target_of_turn
end Store

namespace Problem
theorem target_of_prepared
    (h : ∀ d : ℕ, 2 ≤ d → ∀ K : MSAConsts d, BoundsK CritFPTAS.MSATab.tabQ K →
      Realize encPrepared (prepared K) encRat
        (fun a => Params.afterParams K a (Params.actual K a))) :
    CritFPTAS.UltimateTarget :=
  target_of_query fun d hd K hk => estimate_of_prepared K hk (h d hd K hk)

#print axioms target_of_prepared
end Problem
end FPTASBoth.HardInput
