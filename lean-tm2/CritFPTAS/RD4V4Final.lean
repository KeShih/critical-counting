import CritFPTAS.RD4V4Lib
import CritFPTAS.RD4LFinal
import CritFPTAS.d6phi4N_run_phiCoef4
import CritFPTAS.RD4V4N_supp_ne
import CritFPTAS.RD4V4N_csupp_ne
import CritFPTAS.RD4V4N_wrec_union
import CritFPTAS.RD4V4N_valid_empty
import CritFPTAS.RD4V4N_valid_union
import CritFPTAS.RD4V4N_pvalid_iff
import CritFPTAS.RD4V4N_forbids_meets
import CritFPTAS.RD4V4N_names_some
import CritFPTAS.RD4V4N_names_none
import CritFPTAS.RD4V4N_xImp_eq
import CritFPTAS.RD4V4N_coef4_locl
import CritFPTAS.RD4V4N_taylor_poly
import CritFPTAS.RD4V4N_cost_cut
import CritFPTAS.RD4V4N_regroup
import CritFPTAS.RD4V4N_phi_reg
import CritFPTAS.RD4V4N_wt_aux
import CritFPTAS.RD4V4N_read_charge
import CritFPTAS.RD4V4N_z12_record
import CritFPTAS.RD4V4N_vals_witness
import CritFPTAS.RD4V4N_univ_witness
import CritFPTAS.RD4V4N_phidef_core

/-!
# RD4 on D6 v4: the targets, assembled from the node proofs (`RD4V4Final`, sorry-free)

Obligation `rd44`; design log `formalization/reports/RD4V4-design.md` §3–4.  The target section of
the frozen skeleton `RD4V4Nodes.lean` (sha256 in the design log) with every node `<n>` replaced by its
proof `<n>_proof` (`RD4V4N_<n>.lean`; frozen match checked by `type_of%` in
`scratch/rd44/NodeCheck.lean`).  Imports `RD4V4Lib`, the 21 node proofs, the root `RD4LFinal`
(generic v3 nodes) and the sorry-free D6 v4 node `d6phi4N_run_phiCoef4`; never the skeleton.
-/

noncomputable section

namespace CritFPTAS.RD4V4

open Finset MeasureTheory CritFPTAS.SC.Phi CritFPTAS.AH
open CritFPTAS.RD4L (piC PiCountIface GraphBallCardIface toNKind ImpCoef foreFac z12Rec ReqDatum
  qbReq ReqDatumOK D7Rest HdT ValsBdd ValsMeas4 ReadCodeOK ImpAgree Ccode FieldRd4 FieldPhidef
  FieldNames FieldXsplit FieldReqexp FieldLocl45 NForeFacD NWithA20Int NTaylorInt NReqExpand NWLaw
  NReqWitness NReadCodeWitness P1v X1v)

/-! ## Targets (assembled from the nodes; the v3 assembly `RD4L.lean`, re-pointed) -/

/-- **T-RD4 v4**: `RDHyps2.rd4` for `model4` v4 (W-D (L1)–(L4), (L6)). -/
theorem rd4_pdlaws : TgtPDLaws := by
  intro V _ _ d m P Qd t H Qlen r₁ κ c B Tag _ _ K X Gn Vl _ ext certEv Ci cap rq R7 ξ hK hU w ρ
    (η : HdT K X (Tag := Tag))
  have hW := RD4L.w_law (N4 K P X Gn Vl)
  have h0 : (pd4 P t K X Gn Vl w ρ η).wrec ∅ = 1 := by
    show ∏ x ∈ (∅ : Finset (PcT K P X Gn Vl)),
      (In4 K P X Gn Vl).toIn2.wRet K (w, ρ) x.1.1 x.1.2 η.1 η.2 = 1
    exact Finset.prod_empty
  exact
    { supp_nonempty := fun r => supp_ne_proof K P X Gn Vl r
      csupp_nonempty := fun a => csupp_ne_proof K P X Gn Vl a
      wrec_empty := by
        show AH.setE1 ((pd4 P t K X Gn Vl w ρ η).wrec ∅) = 1
        rw [h0, map_one]
      wrec_union := fun R₁ R₂ h => by
        show AH.setE1 ((pd4 P t K X Gn Vl w ρ η).wrec (R₁ ∪ R₂)) =
          AH.setE1 ((pd4 P t K X Gn Vl w ρ η).wrec R₁) * AH.setE1 ((pd4 P t K X Gn Vl w ρ η).wrec R₂)
        rw [wrec_union_proof K P X Gn Vl w ρ η R₁ R₂ h, map_mul]
      wPl_split := fun (𝔭 : Finset (PcT K P X Gn Vl) × Finset (NmT K P X Gn Vl)) => by
        show AH.setE1 ((∏ x ∈ 𝔭.1, (In4 K P X Gn Vl).toIn2.wRet K (w, ρ) x.1.1 x.1.2 η.1 η.2) *
            ∏ n ∈ 𝔭.2, (In4 K P X Gn Vl).xImpKey4 K t (w, ρ) η.1 η.2 n.1) =
          AH.setE1 (∏ x ∈ 𝔭.1, (In4 K P X Gn Vl).toIn2.wRet K (w, ρ) x.1.1 x.1.2 η.1 η.2) *
            ∏ a ∈ 𝔭.2, AH.setE1 ((In4 K P X Gn Vl).xImpKey4 K t (w, ρ) η.1 η.2 a.1)
        rw [map_mul, map_prod, map_prod]
      valid_empty := valid_empty_proof K P X Gn Vl w ρ η
      valid_union := valid_union_proof K P X Gn Vl hK hU w ρ η
      pvalid_iff := pvalid_iff_proof K P X Gn Vl w ρ η
      split_bijective := Function.bijective_id
      forbids_meets := forbids_meets_proof K P X Gn Vl hK hU w ρ η
      m_ge := le_refl 2
      Wp_nonneg := hW.1
      Wp_sum := hW.2.1
      W_mean := hW.2.2.1
      W_mom := hW.2.2.2 }

/-- **T-NAMES v4**: `RDHyps2.names` for `model4` v4. -/
theorem rd4_names : TgtNames := by
  intro V _ _ d m P Qd t H Qlen r₁ κ c B Tag _ _ K X Gn Vl _ ext certEv Ci cap rq R7 hK hU n
  exact ⟨fun a ha => names_some_proof K P X Gn Vl H hK hU n a ha,
    fun h => names_none_proof K P X Gn Vl H hK hU n h⟩

/-- **T-XSPLIT v4**: `RDHyps2.xsplit` for `model4` v4. -/
theorem rd4_xsplit : TgtXsplit := by
  intro V _ _ d m P Qd t H Qlen r₁ κ c B Tag _ _ K X Gn Vl _ ext certEv Ci cap rq R7 hS w ρ
    (η : HdT K X (Tag := Tag)) n
  have hx := xImp_eq_proof K P X Gn Vl Ci hS w ρ η n
  refine ⟨fun x hxk a ha => ?_, fun hOP => ?_⟩
  · have hk : n.1.kind = NK.D x := RD4L.toNKind_eq_D hxk
    show (pd4 P t K X Gn Vl w ρ η).xImp n = _
    rw [hx, RD4L.foreFac_D P X Vl H w _ n.1 x a hk ha]
    rfl
  · show (pd4 P t K X Gn Vl w ρ η).xImp n = _
    rw [hx, RD4L.foreFac_OP P X Vl w _ n.1 hOP]
    rfl

/-- **T-PHIDEF v4**: `RDHyps2.phidef` for `model4` v4. -/
theorem rd4_phidef : TgtPhidef := by
  intro V _ _ d m P Qd t H Qlen r₁ κ c B Tag _ _ K X Gn Vl _ ext certEv Ci cap rq R7 Dp rb bexp n T
    r M hK hd hℓ hH hext hS hV hB hM
  exact phidef_core_proof P Qd t H Qlen r₁ κ c B K X Gn Vl ext certEv Ci cap rq R7 Dp rb bexp n T r
    hK hd hℓ hH hV.1 hext RD4L.withA20_int RD4L.taylor_int (taylor_poly_proof K P X Gn Vl r M hV)
    (cost_cut_proof K P X Gn Vl H hH hS) (regroup_proof K P X Gn Vl) (phi_reg_proof K P X Gn Vl r M hV hB hM)

/-- **T-REQEXP v4**: `RDHyps2.reqexp` for `model4` v4. -/
theorem rd4_reqexp : TgtReqexp := by
  intro V _ _ d m P Qd t H Qlen r₁ κ c B Tag _ _ K X Gn Vl _ ext certEv Ci cap rq R7 ξ Ccap n s
    hB hcap hR w _ ρ (η : HdT K X (Tag := Tag)) h
  classical
  obtain ⟨h1, h2, h3⟩ := hR w ρ η
  refine ⟨?_, Finset.filter_subset _ _⟩
  rw [← hcap]
  exact RD4L.req_expand cap B (iss4 P t K X Gn Vl certEv w ρ η)
    (wtCl P t K X Gn Vl w ρ η (fun s => wV (N4 K P X Gn Vl) (h.2.1 s))
      (fun n => unitRoot 2 (h.2.2.1 n))) (rq w ρ η) hB h1 h2
    (fun j i S hSub hne hnone μ hμ => by
      rw [wt_aux_proof K P X Gn Vl w ρ η _ _ S μ hμ]
      exact h3 j i S hSub hne hnone)

/-- **T-CHARGE v4**: read charges per record on `univ4` (FIX-1). -/
theorem rd4_read_charge : TgtReadCharge := by
  intro C0 hC0 V _ _ d m t Tag _ _ K P X Gn Vl hR
  exact read_charge_proof K P X Gn Vl C0 hC0 hR

/-- **T-Z12REC v4**: the per-record (Z12) modulus on `univ4`. -/
theorem rd4_z12_record : TgtZ12Record := by
  intro d A R0 ρ0 C0 hC0 hb V _ _ m t Tag _ _ K P X Gn Vl hK hdeg hX hC hR hB
  exact z12_record_proof K P X Gn Vl C0 hK (RD4L.z12_hj d A R0 ρ0 hb P.G hdeg X K hX hC)
    (RD4L.z12_hcount d A R0 ρ0 hb P.G hdeg X K hX hC) hB hC0 (read_charge_proof K P X Gn Vl C0 hC0 hR)

/-- **T-LOCL45 v4**: `RDHyps2.locl` clauses 4–5 for `model4` v4. -/
theorem rd4_coef_locl : TgtCoefLocl := by
  intro V _ _ d m P Qd t H Qlen r₁ κ c B Tag _ _ K X Gn Vl _ ext certEv Ci cap rq R7 hF w w' ρ ρ'
    (η : HdT K X (Tag := Tag))
  have h := coef4_locl_proof K P X Gn Vl H Ci hF w w' ρ ρ' η
  exact ⟨fun n a ha hc hs hw => (h n a ha).1 hc hs hw, fun n a ha hc hw => (h n a ha).2 hc hw⟩

/-- **T-JOINT v4** (P16 rule 5): from `univ_witness_proof`, `vals_witness_proof` and the root laws. -/
theorem rd4_joint_witness : TgtJointWitness := by
  obtain ⟨d, t, K, Gn, hK, hd, hU, hne, hv4⟩ := univ_witness_proof
  have hℓ : ∀ a, 1 ≤ Hid2.ℓA (X1v d).toV2 a := fun a =>
    absurd a.2 (by simp [X1v, Hid3.HidIdx3.toV2])
  refine ⟨d, t, K, Gn, hK, hd, hℓ, hU, hne, hv4, fun m => ?_⟩
  obtain ⟨Vl, Ci, M, h1, h2, h3, h4, h5, h6⟩ :=
    vals_witness_proof (m := m) (t := t) (Tag := Empty) K (P1v d) (X1v d) Gn hd
  refine ⟨Vl, Ci, M, h1, h2, h3, h4, h5, h6, ?_⟩
  have : IsProbabilityMeasure ((X1v d).muPhi3 K (P1v d)) :=
    muPhi2_isProb K hK (P1v d) hd (X1v d).toV2 hℓ
  obtain ⟨h0, hs⟩ := a20Law_prob K hK (In4 K (P1v d) (X1v d) Gn Vl).toIn2
  exact withA20_isProb _ _ h0 hs

/-- **T-END v4** (new, COMP-T14 §4 regression check at the model): from the D6 v4 node
`SC.Phi.N4.run_phiCoef4` (proved) at `Π = SCB25.permBare`. -/
theorem rd4_end_regression : TgtEndRegression := by
  intro V _ _ d m hd P Qd t H Qlen r₁ κ c B Tag _ _ K X δ _ ext certEv Ci cap rq R7 hd2 hK hℓ w ρ v
  exact SC.Phi.N4.run_phiCoef4 hd2 hd K hK P X hℓ δ (fun w => SCB25.permBare P w)
    (fun w => ⟨(SCB25.mem_permBare_ends P w).1, permBare_subset_range P w⟩) (ext w) (w, ρ) v

end CritFPTAS.RD4V4
