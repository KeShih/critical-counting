import FPTASBoth.HardAssembly
import FPTASBoth.HardProgram

/-! One finite-alphabet TM2 per degree bound, fixed before the graph and precision. -/
open CritFPTAS CritFPTAS.MSA CritFPTAS.MSA.FPTASInputQ CritFPTAS.MilestoneAAsm
open Turing Turing.MultiTapeTM
namespace FPTASBoth.HardInput
open Store

theorem finite_machine (Δ : ℕ) (hΔ : 3 ≤ Δ) :
    ∃ K : κA Δ, BoundsK MSATab.tabQ K ∧
      (∃ M : TM2ComputableInPolyTime inputEnc outputEnc (pureFixed Δ K),
        ∀ k, Finite (M.tm.Γ k)) ∧
      ∀ x : FPTASInput, x.Admissible Δ → 1 ≤ x.m →
        |(pureFixed Δ K x : ℝ) / Z x.graph (lamc (Δ-1)) Finset.univ - 1|
          ≤ 1 / (x.m : ℝ) := by
  obtain ⟨K,hk,ha⟩ := selected Δ hΔ
  exact ⟨K,hk,machine_of_constants Δ K hk,ha⟩

theorem relative_error (Δ : ℕ) (hΔ : 3 ≤ Δ) :
    ∃ K : κA Δ, ∃ M : TM2ComputableInPolyTime inputEnc outputEnc (pureFixed Δ K),
      (∀ k, Finite (M.tm.Γ k)) ∧
      ∀ {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        (∀ v, (Finset.univ.filter (G.Adj v)).card ≤ Δ) →
        ∀ ε : ℝ, 0 < ε →
          0 < Z G (lamc (Δ-1)) Finset.univ ∧
          |(pureFixed Δ K (FPTASInput.ofGraph n G ⌈1 / ε⌉₊) : ℝ) /
            Z G (lamc (Δ-1)) Finset.univ - 1| ≤ ε ∧
          (M.outputsFun (FPTASInput.ofGraph n G ⌈1 / ε⌉₊)).steps ≤
            M.time.eval (n + ⌈1 / ε⌉₊ + 2 + n ^ 2 * (2 * n + 3)) := by
  obtain ⟨K,_,⟨M,hM⟩,ha⟩ := finite_machine Δ hΔ
  refine ⟨K, M, hM, ?_⟩
  intro n G inst hd ε hε
  exact graph_guarantee hΔ M ha G hd ε hε

theorem machine : CritFPTAS.UltimateTarget := by
  intro Δ hΔ
  obtain ⟨K,_,⟨M,_⟩,ha⟩ := finite_machine Δ hΔ
  exact ⟨pureFixed Δ K,⟨M⟩,ha⟩

#print axioms iteration
#print axioms finite_machine
#print axioms relative_error
#print axioms machine
end FPTASBoth.HardInput
