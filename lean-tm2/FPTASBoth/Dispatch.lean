import FPTASBoth.Ising.Correct
import FPTASBoth.HardBridge
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum

/-! Both graph formats on one binary input tape with a single model tag.
The hard-core branch reads the three-bit packing of the original symbols.
Both branches return the same binary rational format. -/

open CritFPTAS Turing Turing.MultiTapeTM
open CriticalCounting.Walks.Ising CriticalCounting.Walks.Ising.Final
namespace FPTASBoth

abbrev TaggedInput := Ising.Input ⊕ FPTASInput

def encTagged : TaggedInput ↪ List Bool :=
  encSum Ising.encInput (packed inputEnc inputEnc_injective)

theorem dispatch_of_programs {Δ : ℕ} (hΔ : 3 ≤ Δ)
    (hi : ComputableInPolyTime (Ising.algorithm Δ) Ising.encInput encRat)
    {g : FPTASInput → ℚ} (hg : Realize HardInput.encData HardInput.data encRat g)
    (ha : ∀ x : FPTASInput, x.Admissible Δ → 1 ≤ x.m →
      |(g x : ℝ) / Z x.graph (lamc (Δ-1)) Finset.univ - 1| ≤ 1 / (x.m : ℝ)) :
    ∃ f : TaggedInput → ℚ, ∃ M : TM2ComputableInPolyTime encTagged encRat f,
      (∀ k, Finite (M.tm.Γ k)) ∧
      (∀ {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
        (β : Sym2 (Fin n) → ℚ) (m : ℕ), G.maxDegree ≤ Δ →
        (∀ e ∈ G.edgeSet, ((Δ : ℚ) - 2) / Δ ≤ β e ∧ β e ≤ (Δ : ℚ) / (Δ - 2)) →
        1 ≤ m → 0 < Paper.partition G β ∧
          |(f (.inl (Ising.ofGraph G β m)) : ℝ) / Paper.partition G β - 1| ≤ 1 / (m : ℝ)) ∧
      ∀ x : FPTASInput, x.Admissible Δ → 1 ≤ x.m →
        |(f (.inr x) : ℝ) / Z x.graph (lamc (Δ-1)) Finset.univ - 1| ≤ 1 / (x.m : ℝ) := by
  obtain ⟨p,hp,he⟩ := hg
  have h : ComputableInPolyTime g (packed inputEnc inputEnc_injective) encRat :=
    (hp.comp HardInput.parsePoly).of_enc_eq fun x => congrArg encRat (he x).symm
  obtain ⟨M,hM⟩ := (ComputableInPolyTime.sumElim hi h).exists_tm2ComputableInPolyTime
  refine ⟨Sum.elim (Ising.algorithm Δ) g,M,hM,?_,ha⟩
  intro n G _ β m hd hb hm
  exact Ising.algorithm_correct G β m hΔ hd hb hm

#print axioms dispatch_of_programs
end FPTASBoth
