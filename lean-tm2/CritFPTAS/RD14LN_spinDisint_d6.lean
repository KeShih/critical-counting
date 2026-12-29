import CritFPTAS.RD14LDefs

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.RD14L.N

open Finset Real MeasureTheory
open CritFPTAS.AH CritFPTAS.RD14L

/-- Node proof for `spinDisint_d6` (SC-B26 node 7; `d6phi3Final.lean:45`). -/
theorem spinDisint_d6_proof {d : ℕ} (hd : 2 ≤ d) (hD : SCB26.MuPhi2DisintStmt d) :
    SpinDisintD6Stmt d := by
  refine ⟨fun V _ _ K hK P X hX => ⟨?_, fun g Bd hB hg hm hs => hD.1 V K hK P X hX g Bd hB hg hm hs,
    fun g Bd hB hg hm hs => hD.2.1 V K hK P X hX g Bd hB hg hm hs⟩, ?_⟩
  · refine ⟨fun _ σ => ?_, fun _ => ?_⟩
    · show 0 ≤ SC.Phi.Hid2.spinLaw P σ
      unfold SC.Phi.Hid2.spinLaw; split_ifs
      · exact (SC.Phi.N2.gibbsW_pos P hd σ).le
      · exact le_rfl
    · show ∑ σ, SC.Phi.Hid2.spinLaw P σ = 1
      unfold SC.Phi.Hid2.spinLaw
      rw [Finset.sum_ite_mem, Finset.univ_inter]
      exact AH.sum_gibbsW P hd
  · intro H A Sp St _ _ _ _ _ μ wA σf τf μs hw0 hw1 hμs hS
    refine ⟨⟨fun τ σ => hμs.1 τ.1 σ, fun τ => hμs.2 τ.1⟩, ?_⟩
    intro g Bd hB hg hm hs
    refine hD.2.2 H A μ wA (fun p => g (σf p.1) (τf p.1, p.2)) Bd hB hw0 hw1 (fun η a => hg _ _) ?_
    intro a
    have hma : Measurable (fun η : H => (η, a)) := measurable_id.prodMk measurable_const
    exact hS (fun σ τ => g σ (τ, a)) Bd hB (fun σ τ => hg _ _) (hm.comp hma) (fun τ => hs (τ, a))

end CritFPTAS.RD14L.N
