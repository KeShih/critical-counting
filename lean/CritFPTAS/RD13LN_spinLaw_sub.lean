import CritFPTAS.RD13LDefs

/-!
# RD13 node proof: `spinLaw_sub` (`SCPhi2Hid.lean:64`; `AHPivotData.lean:231`)
-/

noncomputable section

namespace CritFPTAS.RD13L.N

open Finset CritFPTAS.RD13L

/-- The D6 spin law is a sub-probability law (`SCPhi2Hid.lean:64`; `AHPivotData.lean:231`). -/
theorem spinLaw_sub_proof {d : ℕ} (hd : 2 ≤ d) : SpinLawSubStmt d := by
  intro V _ _ P
  refine ⟨fun σ => by
    unfold SC.Phi.Hid2.spinLaw; split_ifs
    · exact (SC.Phi.N2.gibbsW_pos P hd σ).le
    · exact le_rfl, ?_⟩
  have h1 : ∑ σ : Finset V, SC.Phi.Hid2.spinLaw P σ = 1 := by
    unfold SC.Phi.Hid2.spinLaw
    rw [Finset.sum_ite_mem, Finset.univ_inter]
    exact AH.sum_gibbsW P hd
  exact h1.le

end CritFPTAS.RD13L.N
