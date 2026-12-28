import CritFPTAS.ConcreteADefs

/-! # ConcreteA node N-BDD (proof; design log `reports/CONCRETEA-design.md` §4) -/

namespace CritFPTAS.ConcreteA

open CritFPTAS.SC.Phi

/-- N-BDD: `‖u‖ ≤ 1` and multiplicities `≤ M20` by the gates and clips (`shortening.md:152`, `cover.md:43`). -/
theorem nvalsBdd_proof : NValsBdd := by
  classical
  intro V _ _ d m t Tag C M20 P X Vl
  refine ⟨fun p η a j => ?_, fun p I τ => ⟨M20, fun η => ⟨?_, ?_⟩⟩⟩
  · simp only [nfVl, nfVals2, Vals3.Vals.toVals2]
    split_ifs with h
    · exact h.2 η
    · simp
  · simp only [nfVl, nfVals2, Vals3.Vals.toVals2]
    split_ifs
    · exact min_le_right _ _
    · exact Nat.zero_le _
  · simp only [nfVl, nfVals2, Vals3.Vals.toVals2]
    split_ifs
    · exact min_le_right _ _
    · exact Nat.zero_le _

end CritFPTAS.ConcreteA
