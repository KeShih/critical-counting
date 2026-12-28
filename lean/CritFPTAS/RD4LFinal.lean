import CritFPTAS.RD4LDefs
import CritFPTAS.RD4LN_coef4_locl
import CritFPTAS.RD4LN_cost_cut
import CritFPTAS.RD4LN_csupp_ne
import CritFPTAS.RD4LN_forbids_meets
import CritFPTAS.RD4LN_foreFac_D
import CritFPTAS.RD4LN_names_none
import CritFPTAS.RD4LN_names_some
import CritFPTAS.RD4LN_nperm_le
import CritFPTAS.RD4LN_phi_reg
import CritFPTAS.RD4LN_phidef_core
import CritFPTAS.RD4LN_pvalid_iff
import CritFPTAS.RD4LN_read_charge
import CritFPTAS.RD4LN_readcode_witness
import CritFPTAS.RD4LN_regroup
import CritFPTAS.RD4LN_req_expand
import CritFPTAS.RD4LN_req_witness
import CritFPTAS.RD4LN_supp_ne
import CritFPTAS.RD4LN_taylor_int
import CritFPTAS.RD4LN_taylor_poly
import CritFPTAS.RD4LN_univ_witness
import CritFPTAS.RD4LN_valid_empty
import CritFPTAS.RD4LN_valid_union
import CritFPTAS.RD4LN_vals_witness
import CritFPTAS.RD4LN_w_law
import CritFPTAS.RD4LN_withA20_int
import CritFPTAS.RD4LN_wrec_union
import CritFPTAS.RD4LN_wt_aux
import CritFPTAS.RD4LN_xImp_eq
import CritFPTAS.RD4LN_z12_hcount
import CritFPTAS.RD4LN_z12_hj
import CritFPTAS.RD4LN_z12_record

/-!
# RD4 (PD-INST): assembled frozen nodes and targets (`RD4LFinal`)

Frozen statements: `RD4LNodes.lean` and `RD4L.lean`; design log `reports/RD4-design.md` §§3–5. Every node is
proved from `<node>_proof` (`RD4LN_*.lean`); the targets are copied with their proofs from `RD4L.lean`.
-/

noncomputable section


namespace CritFPTAS.RD4L

open Finset MeasureTheory CritFPTAS.SC.Phi CritFPTAS.AH

section Inst

variable {V : Type} [Fintype V] [DecidableEq V] {d m t : ℕ} {Tag : Type} [Fintype Tag]
  [DecidableEq Tag] (K : PhiConst2) (P : DirectedProblem V d) (X : Hid3.HidIdx3 V d)
  (Gn : UnivGen d) (Vl : Vals3.Vals d m t (Hid2.Hid0 X.toV2) Tag V)

/-! ### A. Placement laws -/

/-- A1 (`SCPhiPlace.lean:286`, `SCPhi2Place.lean:396`). -/
theorem supp_ne : NSuppNe K P X Gn Vl := supp_ne_proof K P X Gn Vl

/-- A2 (`SCPhi2Place.lean:539`, `SCPhiRead.lean:77`). -/
theorem csupp_ne : NCsuppNe K P X Gn Vl := csupp_ne_proof K P X Gn Vl

/-- A3 (L1) (`packets.md:46`, W-D §2.3). -/
theorem wrec_union : NWrecUnion K P X Gn Vl := wrec_union_proof K P X Gn Vl

/-- A4 (L2) (`SCPhi3Valid.lean:218`). -/
theorem valid_empty : NValidEmpty K P X Gn Vl := valid_empty_proof K P X Gn Vl

/-- A5 (L2) locality of validity (`packets.md:35`; W-D §3.2; `K.Ok` gives `g ≥ 1`, so marks lie in pads). -/
theorem valid_union (hK : K.Ok) (hU : UnivLocal K Gn t) : NValidUnion K P X Gn Vl := valid_union_proof K P X Gn Vl hK hU

/-- A6 (L2) placement validity (`packets.md:110`). -/
theorem pvalid_iff : NPValidIff K P X Gn Vl := pvalid_iff_proof K P X Gn Vl

/-- A7 (L4) (`packets.md:121`; false at `g = 0`, review 2026-12-25). -/
theorem forbids_meets (hK : K.Ok) (hU : UnivLocal K Gn t) : NForbidsMeets K P X Gn Vl := forbids_meets_proof K P X Gn Vl hK hU

/-! ### B. Names -/

/-- B1 (`readout.md:11`; `SCPhi2Place.lean:545`). -/
theorem names_some (H : ℕ) (hK : K.Ok) (hU : UnivLocal K Gn t) : NNamesSome K P X Gn Vl H := names_some_proof K P X Gn Vl H hK hU

/-- B2 (`readout.md:7`; false at `g = 0`, review 2026-12-25). -/
theorem names_none (H : ℕ) (hK : K.Ok) (hU : UnivLocal K Gn t) : NNamesNone K P X Gn Vl H := names_none_proof K P X Gn Vl H hK hU

/-! ### C. Implicit weight split -/

/-- C1 (`readout.md:33`; `SCPhi2Read.lean:86`). -/
theorem xImp_eq (Ci : ImpCoef d m (Hid2.Hid0 X.toV2)) (hS : ImpSplitOK K P X Gn Vl Ci) :
    NXImpEq K P X Gn Vl Ci := xImp_eq_proof K P X Gn Vl Ci hS

/-- C3 (`readout.md:57, 72`; `AHRDv2Model.lean:248`): `locl` clauses 4–5 for `coef4`. -/
theorem coef4_locl (H : ℕ) (Ci : ImpCoef d m (Hid2.Hid0 X.toV2)) (hF : ImpFacLocal K P X Gn Vl) :
    NCoef4Locl K P X Gn Vl H Ci := coef4_locl_proof K P X Gn Vl H Ci hF

/-- C2 (`readout.md:100`; `AHRDModel.lean:149`). -/
theorem foreFac_D (H : ℕ) : NForeFacD P X Vl H := foreFac_D_proof P X Vl H

/-! ### D. Φ in placement form -/

/-- D3 (`packets.md:83`; Leibniz rule). -/
theorem taylor_poly (r M : ℝ) (hV : ValsHol K P X Gn Vl r M) : NTaylorPoly K P X Gn Vl := taylor_poly_proof K P X Gn Vl r M hV

/-- D4 (`packets.md:83`; `readout.md:7`). -/
theorem cost_cut (H : ℕ) (hH : H ≤ K.Hc) (hS : ImpStatic K P X Gn Vl) :
    NCostCut K P X Gn Vl H := cost_cut_proof K P X Gn Vl H hH hS

/-- D5 (`packets.md:108`; `SCPhi2Read.lean:86`). -/
theorem regroup : NRegroup K P X Gn Vl := regroup_proof K P X Gn Vl

/-- D6 (`shortening.md:46`; `SCPhi2Vals.lean:338`). -/
theorem phi_reg (r M : ℝ) (hV : ValsHol K P X Gn Vl r M) (hB : ValsBdd P X Vl)
    (hM : ValsMeas4 P X Vl) : NPhiReg K P X Gn Vl r := phi_reg_proof K P X Gn Vl r M hV hB hM

/-! ### E. Request expansion -/

/-- E2 (`packets.md:27, 110`; `AHRDModel.lean:394`). -/
theorem wt_aux : NWtAux K P X Gn Vl := wt_aux_proof K P X Gn Vl

/-! ### F. (Z12) -/

/-- F3 (FIX-1; `packets.md:98`; `SCPhi2Vals.lean:300`). -/
theorem read_charge (C0 : ℝ) (hC0 : 0 ≤ C0) (hR : ReadChargeCode K P X Gn Vl C0) :
    Vals2.ReadCharge2 K X.toV2 (Vl.toVals2 P.G) C0 (univ2 K Gn t) := read_charge_proof K P X Gn Vl C0 hC0 hR

/-- F4 (`shortening.md:159`; `SCZ12.lean:586`). -/
theorem z12_record (C0 : ℝ) (hK : K.Ok) (hJ : Vals2.HJ2 K X.toV2) (hc : Vals2.HCount2 K X.toV2)
    (hB : ValsBdd P X Vl) (hC0 : 0 ≤ C0)
    (hR : Vals2.ReadCharge2 K X.toV2 (Vl.toVals2 P.G) C0 (univ2 K Gn t)) :
    NZ12Record K P X Gn Vl C0 := z12_record_proof K P X Gn Vl C0 hK hJ hc hB hC0 hR

/-! ### H. Non-vacuity -/

/-- H3 (`readout.md:33`; `SCPhi3Vals.lean:137`). -/
theorem vals_witness (hd : 2 ≤ d) : NValsWitness (m := m) (t := t) (Tag := Tag) K P X Gn := vals_witness_proof K P X Gn hd

end Inst

/-- A8 (L6) (`packets.md:46`; `AHPacket.lean:237`). -/
theorem w_law : NWLaw := w_law_proof

/-- D1 (`SCPhi2Hid.lean:198`). -/
theorem withA20_int : NWithA20Int := withA20_int_proof

/-- D2 (`AHRDModel.lean:94`; Cauchy estimates). -/
theorem taylor_int : NTaylorInt := taylor_int_proof

/-- E1 (`packets.md:15–29`). -/
theorem req_expand : NReqExpand := req_expand_proof

/-- H1 (`packets.md:15`). -/
theorem req_witness : NReqWitness := req_witness_proof

/-- H2 (`shortening.md:145`). -/
theorem readcode_witness : NReadCodeWitness := readcode_witness_proof

/-- H4 (`SCPhi2Place.lean:463`; ConvP.2 `cover.md:8`). -/
theorem univ_witness : NUnivWitness := univ_witness_proof

/-- F1 (`shortening.md:147`, "`J_a` consists of at most `e^{Cl_a}` possible emitting labels"). -/
theorem z12_hj (d A R0 ρ0 : ℕ) (hball : GraphBallCardIface d) {V : Type} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (hdeg : ∀ u, G.degree u ≤ d + 2)
    (X : Hid3.HidIdx3 V d) (K : PhiConst2) (hX : ReadCodeOK X G A R0 ρ0)
    (hC : Ccode d A R0 ρ0 ≤ K.CZ12) : Vals2.HJ2 K X.toV2 := z12_hj_proof d A R0 ρ0 hball G hdeg X K hX hC

/-- F2 (`shortening.md:148`, "at most `e^{Cl}` read identifiers of charge `l` through one emitting label"). -/
theorem z12_hcount (d A R0 ρ0 : ℕ) (hball : GraphBallCardIface d) {V : Type} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (hdeg : ∀ u, G.degree u ≤ d + 2)
    (X : Hid3.HidIdx3 V d) (K : PhiConst2) (hX : ReadCodeOK X G A R0 ρ0)
    (hC : Ccode d A R0 ρ0 ≤ K.CZ12) : Vals2.HCount2 K X.toV2 := z12_hcount_proof d A R0 ρ0 hball G hdeg X K hX hC

/-- G1 (`packets.md:94`; `d6phi3Defs.lean:101`; PI-COUNT `SCB25.lean:52`). -/
theorem nperm_le (hpi : PiCountIface) {V : Type} [Fintype V] [DecidableEq V] {d t : ℕ}
    (hd : 1 ≤ d) (g : ℕ) (P : DirectedProblem V d) (w : Word d t)
    (hw : (P.bareRun w).isSome = true) :
    (obsOf g (SCB25.permBare P w)).card ≤ (g + 1) * (2 + piC d * SCB25.Robs P w) := nperm_le_proof hpi hd g P w hw

/-- D7 (`combination.md:9`): `phidef` from D1–D6 (the analytic and measure glue). -/
theorem phidef_core {V : Type} [Fintype V] [DecidableEq V] {d m : ℕ} (P : DirectedProblem V d)
    (Qd : Quadrature d m) (t H Qlen r₁ : ℕ) (κ c : ℚ) (B : ℕ) {Tag : Type} [Fintype Tag]
    [DecidableEq Tag] (K : PhiConst2) (X : Hid3.HidIdx3 V d) (Gn : UnivGen d)
    (Vl : Vals3.Vals d m t (Hid2.Hid0 X.toV2) Tag V) [IsProbabilityMeasure (muH4 K P X Gn Vl)]
    (ext : Word d t → ℝ) (certEv : Word d t × (Fin t → Fin m) → Hid2.Hid K X.toV2 → ℕ → ℕ → Prop)
    (Ci : ImpCoef d m (Hid2.Hid0 X.toV2)) (cap : ℕ)
    (rq : Word d t → (Fin t → Fin m) → HdT K X (Tag := Tag) →
      ReqDatum (Finset (PcT K P X Gn Vl) × Finset (NmT K P X Gn Vl)) t Qlen d)
    (R7 : D7Rest m P t H Qlen r₁ κ c B (Hid2.Hid0 X.toV2) (HdT K X (Tag := Tag))
      (NmT K P X Gn Vl) (wK (N4 K P X Gn Vl)))
    (Dp : V → ℝ) (rb bexp n : ℕ) (T r : ℝ)
    (hK : K.Ok) (hd : 2 ≤ d) (hℓ : ∀ a, 1 ≤ Hid2.ℓA X.toV2 a) (hH : H ≤ K.Hc) (hr : 0 < r)
    (hext : ∀ w, ext w = maskV P n T t w * cstar d * P.dampU Dp rb bexp t w)
    (h1 : NWithA20Int) (h2 : NTaylorInt) (h3 : NTaylorPoly K P X Gn Vl)
    (h4 : NCostCut K P X Gn Vl H) (h5 : NRegroup K P X Gn Vl) (h6 : NPhiReg K P X Gn Vl r) :
    FieldPhidef (model4 P Qd t H Qlen r₁ κ c B K X Gn Vl ext certEv Ci cap rq R7) Dp rb bexp n T := phidef_core_proof P Qd t H Qlen r₁ κ c B K X Gn Vl ext certEv Ci cap rq R7 Dp rb bexp n T r hK hd hℓ hH hr hext h1 h2 h3 h4 h5 h6



/-- `toNKind` reflects the class-D kind (**proved**). -/
theorem toNKind_eq_D {d : ℕ} {k : NK d} {x : Fin d} (h : toNKind k = NKind.D x) : k = NK.D x := by
  cases k with
  | O => cases h
  | P => cases h
  | D y => cases h; rfl

/-- At an `O`/`P` key the forecast factor is the terminal forecast (**proved**). -/
theorem foreFac_OP {V : Type} [Fintype V] [DecidableEq V] {d m t : ℕ} {Tag : Type}
    (P : DirectedProblem V d) (X : Hid3.HidIdx3 V d) (Vl : Vals3.Vals d m t (Hid2.Hid0 X.toV2) Tag V)
    (w : Word d t) (η0 : Hid2.Hid0 X.toV2) (n : NameKey d)
    (h : toNKind n.kind = NKind.O ∨ toNKind n.kind = NKind.P) :
    foreFac P X Vl w η0 n = (Vl.toVals2 P.G).fore w η0 n := by
  unfold foreFac
  rcases n with ⟨site, st, len, off, marks, kind, k, l, G⟩
  cases kind with
  | O => rfl
  | P => rfl
  | D x => simp [toNKind] at h

/-- **T-RD4**: `RDHyps2.rd4` for `model4` (W-D (L1)–(L4), (L6); `packets.md:35, 46, 110, 121`). -/
theorem rd4_pdlaws : TgtPDLaws := by
  intro V _ _ d m P Qd t H Qlen r₁ κ c B Tag _ _ K X Gn Vl _ ext certEv Ci cap rq R7 ξ hK hU w ρ
    (η : HdT K X (Tag := Tag))
  have hW := w_law (N4 K P X Gn Vl)
  have h0 : (pd4 P t K X Gn Vl w ρ η).wrec ∅ = 1 := by
    show ∏ x ∈ (∅ : Finset (PcT K P X Gn Vl)),
      (In4 K P X Gn Vl).toIn2.wRet K (w, ρ) x.1.1 x.1.2 η.1 η.2 = 1
    exact Finset.prod_empty
  exact
    { supp_nonempty := fun r => supp_ne K P X Gn Vl r
      csupp_nonempty := fun a => csupp_ne K P X Gn Vl a
      wrec_empty := by
        show AH.setE1 ((pd4 P t K X Gn Vl w ρ η).wrec ∅) = 1
        rw [h0, map_one]
      wrec_union := fun R₁ R₂ h => by
        show AH.setE1 ((pd4 P t K X Gn Vl w ρ η).wrec (R₁ ∪ R₂)) =
          AH.setE1 ((pd4 P t K X Gn Vl w ρ η).wrec R₁) * AH.setE1 ((pd4 P t K X Gn Vl w ρ η).wrec R₂)
        rw [wrec_union K P X Gn Vl w ρ η R₁ R₂ h, map_mul]
      wPl_split := fun (𝔭 : Finset (PcT K P X Gn Vl) × Finset (NmT K P X Gn Vl)) => by
        show AH.setE1 ((∏ x ∈ 𝔭.1, (In4 K P X Gn Vl).toIn2.wRet K (w, ρ) x.1.1 x.1.2 η.1 η.2) *
            ∏ n ∈ 𝔭.2, (In4 K P X Gn Vl).toIn2.xImpKey K t (w, ρ) η.1 η.2 n.1) =
          AH.setE1 (∏ x ∈ 𝔭.1, (In4 K P X Gn Vl).toIn2.wRet K (w, ρ) x.1.1 x.1.2 η.1 η.2) *
            ∏ a ∈ 𝔭.2, AH.setE1 ((In4 K P X Gn Vl).toIn2.xImpKey K t (w, ρ) η.1 η.2 a.1)
        rw [map_mul, map_prod, map_prod]
      valid_empty := valid_empty K P X Gn Vl w ρ η
      valid_union := valid_union K P X Gn Vl hK hU w ρ η
      pvalid_iff := pvalid_iff K P X Gn Vl w ρ η
      split_bijective := Function.bijective_id
      forbids_meets := forbids_meets K P X Gn Vl hK hU w ρ η
      m_ge := le_refl 2
      Wp_nonneg := hW.1
      Wp_sum := hW.2.1
      W_mean := hW.2.2.1
      W_mom := hW.2.2.2 }

/-- **T-NAMES**: `RDHyps2.names` for `model4` (`readout.md:11, 108`; `packets.md:110`). -/
theorem rd4_names : TgtNames := by
  intro V _ _ d m P Qd t H Qlen r₁ κ c B Tag _ _ K X Gn Vl _ ext certEv Ci cap rq R7 hK hU n
  exact ⟨fun a ha => names_some K P X Gn Vl H hK hU n a ha,
    fun h => names_none K P X Gn Vl H hK hU n h⟩

/-- **T-XSPLIT**: `RDHyps2.xsplit` for `model4` (`readout.md:33, 72, 100`). -/
theorem rd4_xsplit : TgtXsplit := by
  intro V _ _ d m P Qd t H Qlen r₁ κ c B Tag _ _ K X Gn Vl _ ext certEv Ci cap rq R7 hS w ρ
    (η : HdT K X (Tag := Tag)) n
  have hx := xImp_eq K P X Gn Vl Ci hS w ρ η n
  refine ⟨fun x hxk a ha => ?_, fun hOP => ?_⟩
  · have hk : n.1.kind = NK.D x := toNKind_eq_D hxk
    show (pd4 P t K X Gn Vl w ρ η).xImp n = _
    rw [hx, foreFac_D P X Vl H w _ n.1 x a hk ha]
    rfl
  · show (pd4 P t K X Gn Vl w ρ η).xImp n = _
    rw [hx, foreFac_OP P X Vl w _ n.1 hOP]
    rfl

/-- **T-PHIDEF**: `RDHyps2.phidef` for `model4` (`combination.md:9`; `packets.md:83`). -/
theorem rd4_phidef : TgtPhidef := by
  intro V _ _ d m P Qd t H Qlen r₁ κ c B Tag _ _ K X Gn Vl _ ext certEv Ci cap rq R7 Dp rb bexp n T
    r M hK hd hℓ hH hext hS hV hB hM
  exact phidef_core P Qd t H Qlen r₁ κ c B K X Gn Vl ext certEv Ci cap rq R7 Dp rb bexp n T r
    hK hd hℓ hH hV.1 hext withA20_int taylor_int (taylor_poly K P X Gn Vl r M hV)
    (cost_cut K P X Gn Vl H hH hS) (regroup K P X Gn Vl) (phi_reg K P X Gn Vl r M hV hB hM)

/-- **T-REQEXP**: `RDHyps2.reqexp` for `model4` (`packets.md:15–29`). -/
theorem rd4_reqexp : TgtReqexp := by
  intro V _ _ d m P Qd t H Qlen r₁ κ c B Tag _ _ K X Gn Vl _ ext certEv Ci cap rq R7 ξ Ccap n s
    hB hcap hR w _ ρ (η : HdT K X (Tag := Tag)) h
  classical
  obtain ⟨h1, h2, h3⟩ := hR w ρ η
  refine ⟨?_, Finset.filter_subset _ _⟩
  rw [← hcap]
  exact req_expand cap B (iss4 P t K X Gn Vl certEv w ρ η)
    (wtCl P t K X Gn Vl w ρ η (fun s => wV (N4 K P X Gn Vl) (h.2.1 s))
      (fun n => unitRoot 2 (h.2.2.1 n))) (rq w ρ η) hB h1 h2
    (fun j i S hSub hne hnone μ hμ => by
      rw [wt_aux K P X Gn Vl w ρ η _ _ S μ hμ]
      exact h3 j i S hSub hne hnone)

/-- **T-Z12C**: the (Z12) counts `hJ`, `hcount` with `Z12.C ≥ Ccode` (`shortening.md:145–149`). -/
theorem rd4_z12_counts : TgtZ12Counts := by
  intro d A R0 ρ0 hb V _ _ G _ hdeg X K hX hC
  exact ⟨z12_hj d A R0 ρ0 hb G hdeg X K hX hC, z12_hcount d A R0 ρ0 hb G hdeg X K hX hC⟩

/-- **T-CHARGE**: read charges per record (FIX-1; `packets.md:98`). -/
theorem rd4_read_charge : TgtReadCharge := by
  intro C0 hC0 V _ _ d m t Tag _ _ K P X Gn Vl hR
  exact read_charge K P X Gn Vl C0 hC0 hR

/-- **T-Z12REC**: the per-record (Z12) modulus (FIX-1; `shortening.md:159`). -/
theorem rd4_z12_record : TgtZ12Record := by
  intro d A R0 ρ0 C0 hC0 hb V _ _ m t Tag _ _ K P X Gn Vl hK hdeg hX hC hR hB
  exact z12_record K P X Gn Vl C0 hK (z12_hj d A R0 ρ0 hb P.G hdeg X K hX hC)
    (z12_hcount d A R0 ρ0 hb P.G hdeg X K hX hC) hB hC0 (read_charge K P X Gn Vl C0 hC0 hR)

/-- **T-NPERM**: `|obs| ≤ (g+1)(2 + C_d R^obs)` from PI-COUNT (PR3 §4.3 RD4; `packets.md:94`). -/
theorem rd4_nperm : TgtNperm := by
  intro hpi V _ _ d t hd g P w hw
  exact nperm_le hpi hd g P w hw

/-- **T-LOCL45**: `RDHyps2.locl` clauses 4–5 for `model4` (`readout.md:57, 72`). -/
theorem rd4_coef_locl : TgtCoefLocl := by
  intro V _ _ d m P Qd t H Qlen r₁ κ c B Tag _ _ K X Gn Vl _ ext certEv Ci cap rq R7 hF w w' ρ ρ'
    (η : HdT K X (Tag := Tag))
  have h := coef4_locl K P X Gn Vl H Ci hF w w' ρ ρ' η
  exact ⟨fun n a ha hc hs hw => (h n a ha).1 hc hs hw, fun n a ha hc hw => (h n a ha).2 hc hw⟩

/-- **T-JOINT** (P16 rule 5): the joint witness, from `univ_witness`, `vals_witness` and the root laws
`muPhi2_isProb`, `a20Law_prob`, `withA20_isProb` (`d6phi2Final.lean:49`, `d6phi2Defs.lean:224, 238`). -/
theorem rd4_joint_witness : TgtJointWitness := by
  obtain ⟨d, t, K, Gn, hK, hd, hU, hne⟩ := univ_witness
  have hℓ : ∀ a, 1 ≤ Hid2.ℓA (X1v d).toV2 a := fun a =>
    absurd a.2 (by simp [X1v, Hid3.HidIdx3.toV2])
  refine ⟨d, t, K, Gn, hK, hd, hℓ, hU, hne, fun m => ?_⟩
  obtain ⟨Vl, Ci, M, h1, h2, h3, h4, h5, h6⟩ :=
    vals_witness (m := m) (t := t) (Tag := Empty) K (P1v d) (X1v d) Gn hd
  refine ⟨Vl, Ci, M, h1, h2, h3, h4, h5, h6, ?_⟩
  have : IsProbabilityMeasure ((X1v d).muPhi3 K (P1v d)) :=
    muPhi2_isProb K hK (P1v d) hd (X1v d).toV2 hℓ
  obtain ⟨h0, hs⟩ := a20Law_prob K hK (In4 K (P1v d) (X1v d) Gn Vl).toIn2
  exact withA20_isProb _ _ h0 hs

end CritFPTAS.RD4L
