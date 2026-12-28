import CritFPTAS.ConcreteA4Defs

/-! # ConcreteA v4 node N4-DEGLOC (proof; design log `reports/CONCRETEA4-design.md`) -/

namespace CritFPTAS.ConcreteA4

open CritFPTAS.SC.Phi CritFPTAS.ConcreteA

/-- N4-DEGLOC: `DegLocW4` by the filter `LocRec4` (`t ≥ 1`) and `udeg W₀ = 0` (`t = 0`). -/
theorem ndegLocW4_proof : NDegLocW4 := by
  intro K d hd0 Gn t I hI
  by_cases ht : t = 0
  · subst ht
    rw [nfGn4_zero] at hI
    have hI' := eq_wallRun_of_mem_univ4 hI
    subst hI'
    simp [wallRun_udeg]
  · rw [nfGn4_pos hd0 K ht] at hI
    exact (mem_nfUnivW (K := K) hI).1.1.2

end CritFPTAS.ConcreteA4
