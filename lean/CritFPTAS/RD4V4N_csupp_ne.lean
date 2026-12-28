import CritFPTAS.RD4V4Lib

/-!
# Proof of node `csupp_ne`, v4 (`RD4V4N_csupp_ne`; port of the v3 proof `RD4LN_csupp_ne`, sorry-free)

Source: `SCPhi2Place.lean:539`, `SCPhiRead.lean:77`, `SCPhi2Read.lean:46, 73`.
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

/-- A2: name (correction) supports are nonempty (`SCPhi2Place.lean:539`, `SCPhiRead.lean:77`). -/
theorem csupp_ne_proof : NCsuppNe K P X Gn Vl := by
  classical
  intro n
  obtain ⟨I, hI, hIk⟩ := Finset.mem_image.mp n.2
  have hName : I ∈ (In4 K P X Gn Vl).nameSet4 K t := (Finset.mem_filter.mp hI).1
  have hU : I ∈ univ4 K Gn t := (Finset.mem_filter.mp (Finset.mem_filter.mp hName).1).1
  obtain ⟨-, hf, hfl, -⟩ := (name_facts hName).2.2.2.1
  rw [← hIk]
  refine Finset.Nonempty.image (Finset.nonempty_Ico.mpr ?_) _
  simp only [IRec2.key, IRec.padLen, IRec.padStart, ell0] at hf ⊢
  omega

end Inst

end CritFPTAS.RD4V4
