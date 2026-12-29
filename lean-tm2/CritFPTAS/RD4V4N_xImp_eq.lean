import CritFPTAS.RD4V4Lib

/-!
# Proof of node `xImp_eq`, v4 (`RD4V4N_xImp_eq`; port of the v3 proof `RD4LN_xImp_eq`, sorry-free)

Source: `readout.md:33`; `SCPhi2Read.lean:77, 86` (`wRet`, `xImpKey`); `SCPhiRead.lean:244` (`tcoef`).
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

/-- C1: `xImp = C(terminal forecast factor) · coef4` (`readout.md:33`; `SCPhi2Read.lean:86`). -/
theorem xImp_eq_proof (Ci : ImpCoef d m (Hid2.Hid0 X.toV2)) (hS : ImpSplitOK K P X Gn Vl Ci) :
    NXImpEq K P X Gn Vl Ci := by
  classical
  intro w ρ η n
  change (In4 K P X Gn Vl).xImpKey4 K t (w, ρ) η.1 η.2 n.1 =
    MvPolynomial.C (foreFac P X Vl w (Hid2.drop K X.toV2 η.1) n.1) *
      coef4 K P X Gn Vl Ci w ρ η n
  unfold PhiIn4.xImpKey4 coef4
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun I hI => ?_
  obtain ⟨hImem, hIkey⟩ := Finset.mem_filter.mp hI
  unfold PhiIn2.wRet impMono PhiIn.tcoef
  rw [iteratedDeriv_zero, Nat.factorial_zero, Nat.cast_one, inv_one, one_mul]
  change MvPolynomial.C (PhiIn.sgnC I.base.sgn *
        (Vals2.val0 X.toV2 (Vl.toVals2 P.G) (w, ρ) I (Hid2.drop K X.toV2 η.1) 0 *
          z12Rec K P X Vl (w, ρ) I η.1) *
        (In4 K P X Gn Vl).toIn2.a20Fac K (w, ρ) I η.1 η.2) *
      PhiIn.monoU I.base.udeg * MvPolynomial.X 3 ^ I.base.cost K.toV1 * MvPolynomial.X 4 ^ 0 *
      MvPolynomial.X 5 ^ I.base.aux = _
  rw [hS w ρ I hImem (Hid2.drop K X.toV2 η.1), hIkey]
  simp only [MvPolynomial.C_mul]
  ring

end Inst

end CritFPTAS.RD4V4
