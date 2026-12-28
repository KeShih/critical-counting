import CritFPTAS.ConcreteA4Defs

/-! # ConcreteA v4 node N4-UNIVLOCAL (proof; design log `reports/CONCRETEA4-design.md`) -/

namespace CritFPTAS.ConcreteA4

open CritFPTAS.SC.Phi CritFPTAS.ReadoutAsm CritFPTAS.ConcreteA

/-- N4-UNIVLOCAL: `UnivLocal` over `univ4` by `LocRec`/`Compat` (`t ≥ 1`) and the sentinel wall (`t = 0`). -/
theorem nunivLocal4_proof : NUnivLocal4 := by
  intro K d hd0 Gn H t
  by_cases ht : t = 0
  · subst ht
    rw [nfGn4_zero]
    refine ⟨fun I hI x hx => ?_, fun I hI J hJ hdis => ?_⟩
    · have hI' := eq_wallRun_of_mem_univ4 hI
      subst hI'
      simp only [IRec.marks, wallRun, List.toFinset_nil, insert_empty_eq, Finset.mem_singleton] at hx
      subst hx
      simp [IRec.first, IRec.last, wallRun, recRun, ell0]
    · have hI' := eq_wallRun_of_mem_univ4 hI
      have hJ' := eq_wallRun_of_mem_univ4 hJ
      subst hI' hJ'
      exfalso
      rw [pad_wallRun, Finset.disjoint_self_iff_empty] at hdis
      have : (0 : ℕ) ∈ Finset.Icc 0 (0 + (withHc K H).g - 1) := Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le _⟩
      rw [hdis] at this
      exact Finset.notMem_empty _ this
  · rw [nfGn4_pos hd0 K ht]
    refine ⟨fun I hI x hx => (mem_nfUnivW (K := K) hI).1.1.1.1 x hx, fun I hI J hJ hdis => ?_⟩
    exact ((mem_nfUnivW (K := K) hI).1.2 J (mem_nfUnivW (K := K) hJ).2 hdis).1

end CritFPTAS.ConcreteA4
