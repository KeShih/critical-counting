import CritFPTAS.RD4V4Lib

/-!
# Proof of node `z12_record`, v4 (`RD4V4N_z12_record`; port of the v3 proof `RD4LN_z12_record`, sorry-free)

Source: `shortening.md:159`; `SCZ12.lean:586` (`SC.Z12.z12_bound`); `packets.md:44`.
-/

noncomputable section

namespace CritFPTAS.RD4V4

open CritFPTAS.RD4L (piC PiCountIface GraphBallCardIface toNKind ImpCoef foreFac z12Rec ReqDatum
  qbReq ReqDatumOK D7Rest HdT ValsBdd ValsMeas4 ReadCodeOK ImpAgree Ccode FieldRd4 FieldPhidef
  FieldNames FieldXsplit FieldReqexp FieldLocl45 NForeFacD NWithA20Int NTaylorInt NReqExpand NWLaw
  NReqWitness NReadCodeWitness P1v X1v)

open Finset MeasureTheory CritFPTAS.SC.Phi CritFPTAS.AH

section Inst

variable {V : Type} [Fintype V] [DecidableEq V] {d m t : ℕ} {Tag : Type} [Fintype Tag]
  [DecidableEq Tag] (K : PhiConst2) (P : DirectedProblem V d) (X : Hid3.HidIdx3 V d)
  (Gn : UnivGen d) (Vl : Vals3.Vals d m t (Hid2.Hid0 X.toV2) Tag V)

/-- F4 (`shortening.md:159`; `SCZ12.lean:586`). -/
theorem z12_record_proof (C0 : ℝ) (hK : K.Ok) (hJ : Vals2.HJ2 K X.toV2) (hc : Vals2.HCount2 K X.toV2)
    (hB : ValsBdd P X Vl) (hC0 : 0 ≤ C0)
    (hR : Vals2.ReadCharge2 K X.toV2 (Vl.toVals2 P.G) C0 (univ4 K Gn t)) :
    NZ12Record K P X Gn Vl C0 := by
  intro p I hI η0 ω
  have hε : 0 < K.epsZ12 := hK.2.2.2.2.1
  have hC : 0 ≤ K.CZ12 := hK.2.2.2.2.2.1
  have hCe : 0 ≤ SC.Z12.z12Ceps K.epsZ12 K.CZ12 := by
    have h4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    have hB4 : Real.log 4 ≤ SC.Z12.z12B K.epsZ12 K.CZ12 := SC.Z12.z12B_ge_log4 hε hC
    unfold SC.Z12.z12Ceps
    linarith
  have hbd : ‖Vals2.z12Fac K X.toV2 ((Vl.toVals2 P.G).uZ p η0) ((Vl.toVals2 P.G).rdCode p I)
      ((Vl.toVals2 P.G).emCode p I) ω‖ ≤
      Real.exp (K.epsZ12 * ((Vl.toVals2 P.G).emCode p I).card +
        SC.Z12.z12Ceps K.epsZ12 K.CZ12 *
          ∑ a ∈ Vals2.readsA X.toV2 ((Vl.toVals2 P.G).rdCode p I), (Hid2.ℓA X.toV2 a : ℝ)) :=
    SC.Z12.z12_bound hε hC (Hid2.JA X.toV2) (Hid2.ℓA X.toV2) (fun a => (hJ a).1)
      (fun a => (hJ a).2) hc (fun a j => (Vl.toVals2 P.G).uZ p η0 a.1 j)
      (fun a j => hB.1 p η0 a.1 j) ((Vl.toVals2 P.G).emCode p I)
      (Vals2.readsA X.toV2 ((Vl.toVals2 P.G).rdCode p I)) ω
  exact hbd.trans (Real.exp_le_exp.2 (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hR p I hI) hCe)))

end Inst

end CritFPTAS.RD4V4
