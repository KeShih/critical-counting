import CritFPTAS.RD4LDefs

/-!
# Proof of node `valid_empty` (`RD4LN_valid_empty`, sorry-free)

Source: `SCPhi3Valid.lean:187, 380`; `d6phi3Defs.lean:39` (`convRows_of_noOut`).
-/

namespace CritFPTAS.RD4L

open Finset CritFPTAS.SC.Phi CritFPTAS.AH

section Inst

variable {V : Type} [Fintype V] [DecidableEq V] {d m t : ℕ} {Tag : Type} [Fintype Tag]
  [DecidableEq Tag] (K : PhiConst2) (P : DirectedProblem V d) (X : Hid3.HidIdx3 V d)
  (Gn : UnivGen d) (Vl : Vals3.Vals d m t (Hid2.Hid0 X.toV2) Tag V)

/-- A4 (L2): the empty recorded configuration is valid (`SCPhi3Valid.lean:218`). -/
theorem valid_empty_proof : NValidEmpty K P X Gn Vl := by
  intro w ρ η
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩ <;>
    try (intro i hi; exact absurd hi (Finset.notMem_empty i))
  change ConvRows (rowsOf _ ∅)
  simpa [rowsOf] using convRows_of_noOut (d := d) (rs := []) (by simp)

end Inst

end CritFPTAS.RD4L
