import CritFPTAS.ConcreteA4Defs

/-! # ConcreteA v4 node N4-RECHOM (proof; design log `reports/CONCRETEA4-design.md`; v3 `ConcreteAN_nrecHom` on
`nameRecR4`, `univ4`) -/

namespace CritFPTAS.ConcreteA4

open CritFPTAS.SC.Phi CritFPTAS.ConcreteA

/-- N4-RECHOM: the records of a name have the name's `u`-degree (provenance `FromFinal`) and no auxiliary power
(implicit shape), for every bundle (`readout.md:7, 33`; `ReadoutAsm4Defs.lean:111`). -/
theorem nrecHom4_proof : NRecHom4 := by
  classical
  intro V _ _ d m P t Tag _ _ K X Gn Vl n I hI
  rw [Finset.mem_filter] at hI
  obtain ⟨hIR, hkey⟩ := hI
  unfold PhiIn4.nameRecR4 PhiIn4.nameSet4 PhiIn4.pieceSet4 at hIR
  simp only [Finset.mem_filter] at hIR
  obtain ⟨⟨⟨hU, -⟩, himp⟩, -⟩ := hIR
  obtain ⟨src, -, f, -, hff⟩ := (mem_univ4 (K := K) (Gn := Gn) (t := t) hU).1
  refine ⟨?_, ?_⟩
  · rw [hff.1, ← hkey]
    rfl
  · unfold IRec.implicitShape at himp
    simp only [Bool.and_eq_true, decide_eq_true_eq] at himp
    exact himp.2

end CritFPTAS.ConcreteA4
