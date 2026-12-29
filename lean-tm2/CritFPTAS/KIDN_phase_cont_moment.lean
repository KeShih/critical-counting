import CritFPTAS.KIDDefs

/-!
# Node proof `phase_cont_moment` (`KIDN_phase_cont_moment`)

Proves `KIDNodes.phase_cont_moment` verbatim (`projection.md:167`): Fubini over the product law
(`integral_fintype_prod_eq_prod`) and the root single-phase moments `phaseLaw1_moments`.
-/

noncomputable section

namespace CritFPTAS.SC.KID

open Finset MeasureTheory
open CritFPTAS.SC.Phi

/-- Continuous product phase law: unit linear moments, vanishing higher moments (`projection.md:167`, `d6phi2Final.lean:146`). -/
theorem phase_cont_moment_proof : PhaseContMomStmt := by
  intro Q _ _ m
  have : IsProbabilityMeasure Hid2.phaseLaw1 := N2.phaseLaw1_prob
  rw [integral_fintype_prod_eq_prod (fun (_ : Q) φ => Hid2.phaseVal φ ^ m _)]
  have hmom : ∀ q : Q, (∫ φ, Hid2.phaseVal φ ^ m q ∂Hid2.phaseLaw1) =
      if m q ≤ 1 then (1 : ℂ) else 0 := by
    intro q
    obtain ⟨h1, h2⟩ := phaseLaw1_moments
    rcases Nat.lt_or_ge (m q) 2 with h | h
    · rcases Nat.lt_succ_iff.mp h |>.lt_or_eq with h' | h'
      · have h0 : m q = 0 := by omega
        rw [h0, if_pos (by omega)]
        simp
      · rw [h', if_pos le_rfl]; simp only [pow_one]; exact h1
    · rw [h2 (m q) h, if_neg (by omega)]
  rw [Finset.prod_congr rfl fun q _ => hmom q, Finset.prod_boole]
  simp

end CritFPTAS.SC.KID
