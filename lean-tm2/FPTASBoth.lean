import FPTASBoth.Ising.RelativeError
import FPTASBoth.HardMachine
import FPTASBoth.Dispatch

/-! Two partition functions with polynomial-time TM2 witnesses. -/
open CritFPTAS Turing Turing.MultiTapeTM
open CriticalCounting.Walks.Ising CriticalCounting.Walks.Ising.Final
namespace FPTASBoth

theorem both : Ising.UltimateTarget ∧ CritFPTAS.UltimateTarget :=
  ⟨Ising.machine,HardInput.machine⟩

/-- One machine for both models, including a common time polynomial. -/
theorem tagged_machine (Δ : ℕ) (hΔ : 3 ≤ Δ) :
    ∃ f : TaggedInput → ℚ, ∃ M : TM2ComputableInPolyTime encTagged encRat f,
      (∀ k, Finite (M.tm.Γ k)) ∧
      (∀ {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
        (β : Sym2 (Fin n) → ℚ) (m : ℕ), G.maxDegree ≤ Δ →
        (∀ e ∈ G.edgeSet, ((Δ : ℚ) - 2) / Δ ≤ β e ∧ β e ≤ (Δ : ℚ) / (Δ - 2)) →
        1 ≤ m → 0 < Paper.partition G β ∧
          |(f (.inl (Ising.ofGraph G β m)) : ℝ) / Paper.partition G β - 1| ≤ 1 / (m : ℝ)) ∧
      ∀ x : FPTASInput, x.Admissible Δ → 1 ≤ x.m →
        |(f (.inr x) : ℝ) / Z x.graph (lamc (Δ-1)) Finset.univ - 1| ≤ 1 / (x.m : ℝ) := by
  obtain ⟨K,hk,ha⟩ := HardInput.selected Δ hΔ
  exact dispatch_of_programs hΔ (Ising.program Δ hΔ) (HardInput.program Δ K hk) ha

#print axioms tagged_machine
#print axioms Ising.machine
#print axioms HardInput.finite_machine
#print axioms HardInput.machine
#print axioms both
end FPTASBoth
