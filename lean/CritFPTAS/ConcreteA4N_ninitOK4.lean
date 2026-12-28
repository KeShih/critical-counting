import CritFPTAS.ConcreteA4Defs

/-! # ConcreteA v4 node N4-INIT (proof; design log `reports/CONCRETEA4-design.md`) -/

namespace CritFPTAS.ConcreteA4

open CritFPTAS.SC.Phi CritFPTAS.ConcreteA

/-- N4-INIT: originals are `InitOK` (filter at `t ≥ 1`; the single obstacle `[.ob 0 0 []]` at `t = 0`). -/
theorem ninitOK4_proof : NInitOK4 := by
  intro K d hd0 t Gn src hsrc
  by_cases ht : t = 0
  · subst ht
    rw [nfGn4_zero] at hsrc
    simp only [GnRun, Finset.mem_singleton] at hsrc
    subst hsrc
    refine ⟨⟨0, 0, rfl⟩, ⟨0, 0, rfl⟩, trivial, fun it hit => ?_⟩
    simp only [srcRun, List.mem_singleton] at hit
    subst hit
    exact ⟨le_rfl, rfl⟩
  · rw [nfGn4_pos hd0 K ht] at hsrc
    simp only [nfGnW, initGn, Finset.mem_filter] at hsrc
    exact hsrc.2

end CritFPTAS.ConcreteA4
