import CritFPTAS.ConcreteA4Defs

/-! # ConcreteA v4 node N4-SPLIT (proof; design log `reports/CONCRETEA4-design.md`; v3 `ConcreteAN_nsplitUniv`
on `pieceSet4`, `univ4`) -/

namespace CritFPTAS.ConcreteA4

open CritFPTAS.SC.Phi CritFPTAS.ReadoutAsm CritFPTAS.ConcreteA

/-- N4-SPLIT: `SplitUnivOK` by `LocRec`, `Compat` and the implicit self-test of `nfVals2` (`placement.md:49`). -/
theorem nsplitUniv4_proof : NSplitUniv4 := by
  classical
  intro V _ _ d m t Tag _ _ K C M20 H P X Gn Vl Pi w ρ η
  have hmem : ∀ I ∈ (mkIn4Pi (withHc K H) P (nfX X) (nfGnW K t Gn) (nfVl C M20 X Vl) Pi).pieceSet4
      (withHc K H) t, (LocRec4 K I ∧ ∀ J ∈ univ4 K (initGn K Gn) t, Compat K I J) ∧
        I ∈ univ4 K (initGn K Gn) t := by
    intro I hI
    unfold PhiIn4.pieceSet4 at hI
    rw [Finset.mem_filter] at hI
    exact mem_nfUnivW (K := K) hI.1
  refine ⟨fun I hI => ⟨(hmem I hI).1.1.1.2.2.2.1, (hmem I hI).1.1.1.2.2.2.2.1⟩,
    fun I hI J hJ _ hdis => ((hmem I hI).1.2 J (hmem J hJ).2 hdis).1, fun J hJ himp => ?_⟩
  obtain ⟨hnd, hrcv⟩ := (hmem J hJ).1.1.1.2.2.2.2.2 himp
  exact ⟨hnd, Or.inl ⟨rfl, himp⟩, hrcv⟩

end CritFPTAS.ConcreteA4
