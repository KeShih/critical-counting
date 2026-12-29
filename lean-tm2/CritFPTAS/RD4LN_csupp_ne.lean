import CritFPTAS.RD4LDefs

/-!
# Proof of node `csupp_ne` (`RD4LN_csupp_ne`, sorry-free)

Source: `SCPhi2Place.lean:539`, `SCPhiRead.lean:77`, `SCPhi2Read.lean:46, 73`.
-/

namespace CritFPTAS.RD4L

open Finset CritFPTAS.SC.Phi CritFPTAS.AH

section Inst

variable {V : Type} [Fintype V] [DecidableEq V] {d m t : ℕ} {Tag : Type} [Fintype Tag]
  [DecidableEq Tag] (K : PhiConst2) (P : DirectedProblem V d) (X : Hid3.HidIdx3 V d)
  (Gn : UnivGen d) (Vl : Vals3.Vals d m t (Hid2.Hid0 X.toV2) Tag V)

/-- A2: name (correction) supports are nonempty (`SCPhi2Place.lean:539`, `SCPhiRead.lean:77`). -/
theorem csupp_ne_proof : NCsuppNe K P X Gn Vl := by
  classical
  intro n
  obtain ⟨I, hI, hIk⟩ := Finset.mem_image.mp n.2
  have hName : I ∈ (In4 K P X Gn Vl).toIn2.nameSet K t := (Finset.mem_filter.mp hI).1
  have hU : I ∈ univ2 K Gn t := (Finset.mem_filter.mp (Finset.mem_filter.mp hName).1).1
  obtain ⟨-, hf, hfl, -⟩ := (mem_univ2 hU).2
  rw [← hIk]
  refine Finset.Nonempty.image (Finset.nonempty_Ico.mpr ?_) _
  simp only [IRec2.key, IRec.padLen, IRec.padStart, ell0] at hf ⊢
  omega

end Inst

end CritFPTAS.RD4L
