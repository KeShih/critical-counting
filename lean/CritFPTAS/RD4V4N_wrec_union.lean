import CritFPTAS.RD4V4Lib
import CritFPTAS.d6phi2N_valid_z12_disjoint

/-!
# Proof of node `wrec_union`, v4 (`RD4V4N_wrec_union`; port of the v3 proof `RD4LN_wrec_union`, sorry-free)

Source: `packets.md:46`, W-D §2.3 (`SCPhi3Valid.lean:382`, `SCPhi2Place.lean:396`,
`d6phi2N_valid_z12_disjoint.lean:31`).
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

/-- A3 (L1): the record weight factorizes over support-disjoint parts (`packets.md:46`). -/
theorem wrec_union_proof : NWrecUnion K P X Gn Vl := by
  intro w ρ η R₁ R₂ hdisj
  have hd : Disjoint R₁ R₂ := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    have hxU : x.1.1 ∈ univ4 K Gn t := (piece_wf4 x).2
    obtain ⟨i, hi⟩ := pad_nonempty4 (K := K) (mem_univ4 hxU).2.2.2.1
    have hsi : toSite t i ∈ (pd4 P t K X Gn Vl w ρ η).supp x :=
      Finset.mem_image_of_mem (toSite t)
        (Finset.mem_union_left _ (Finset.mem_union_left _ hi))
    exact Finset.disjoint_left.mp (hdisj x hx1 x hx2) hsi hsi
  exact Finset.prod_union hd

end Inst

end CritFPTAS.RD4V4
