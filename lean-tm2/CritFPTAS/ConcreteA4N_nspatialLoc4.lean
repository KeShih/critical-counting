import CritFPTAS.ConcreteA4Defs

/-! # ConcreteA v4 node N4-SPATIAL (proof; design log `reports/CONCRETEA4-design.md`) -/

namespace CritFPTAS.ConcreteA4

open CritFPTAS.SC.Phi CritFPTAS.ConcreteA

/-- N4-SPATIAL: `SpatialLoc4` by `LocRec`/`Compat` (`t ≥ 1`) and the sentinel wall (`t = 0`) (`cover.md:8`). -/
theorem nspatialLoc4_proof : NSpatialLoc4 := by
  intro K d hd0 Gn t
  by_cases ht : t = 0
  · subst ht
    rw [nfGn4_zero]
    refine ⟨fun I hI x hx => ?_, fun I hI J hJ hdis => ?_, fun I hI q hq r' _ => ?_⟩
    · have hI' := eq_wallRun_of_mem_univ4 hI
      subst hI'
      simp only [IRec.marks, wallRun, List.toFinset_nil, insert_empty_eq, Finset.mem_singleton] at hx
      subst hx
      rw [pad_wallRun]
      exact Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le _⟩
    · have hI' := eq_wallRun_of_mem_univ4 hI
      have hJ' := eq_wallRun_of_mem_univ4 hJ
      subst hI' hJ'
      exfalso
      rw [pad_wallRun, Finset.disjoint_self_iff_empty] at hdis
      have : (0 : ℕ) ∈ Finset.Icc 0 (0 + K.g - 1) := Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le _⟩
      rw [hdis] at this
      exact Finset.notMem_empty _ this
    · have hI' := eq_wallRun_of_mem_univ4 hI
      subst hI'
      simp [wallRun] at hq
  · rw [nfGn4_pos hd0 K ht]
    refine ⟨fun I hI => (mem_nfUnivW hI).1.1.1.2.1, fun I hI J hJ hdis => ?_,
      fun I hI => (mem_nfUnivW hI).1.1.1.2.2.1⟩
    exact (mem_nfUnivW hI).1.2 J (mem_nfUnivW hJ).2 hdis

end CritFPTAS.ConcreteA4
