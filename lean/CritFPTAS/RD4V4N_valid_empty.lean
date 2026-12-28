import CritFPTAS.RD4V4Lib

/-!
# Proof of node `valid_empty`, v4 (`RD4V4N_valid_empty`; port of the v3 proof `RD4LN_valid_empty`, sorry-free)

Source: `SCPhi3Valid.lean:187, 380`; `d6phi3Defs.lean:39` (`convRows_of_noOut`).
-/

namespace CritFPTAS.RD4V4

open CritFPTAS.RD4L (piC PiCountIface GraphBallCardIface toNKind ImpCoef foreFac z12Rec ReqDatum
  qbReq ReqDatumOK D7Rest HdT ValsBdd ValsMeas4 ReadCodeOK ImpAgree Ccode FieldRd4 FieldPhidef
  FieldNames FieldXsplit FieldReqexp FieldLocl45 NForeFacD NWithA20Int NTaylorInt NReqExpand NWLaw
  NReqWitness NReadCodeWitness P1v X1v)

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

end CritFPTAS.RD4V4
