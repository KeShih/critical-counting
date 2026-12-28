import CritFPTAS.RD4V4Lib
import CritFPTAS.ahm2bN_rd5_identity

/-!
# Proof of node `cost_cut`, v4 (`RD4V4N_cost_cut`; port of the v3 proof `RD4LN_cost_cut`, sorry-free)

Source: `packets.md:83`; `readout.md:7`; `SCPhi2Read.lean:69, 77`; `ahm2bN_rd5_identity.lean:78`.
-/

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

/-- D4 (`packets.md:83`; `readout.md:7`). -/
theorem cost_cut_proof (H : ℕ) (hH : H ≤ K.Hc) (hS : ImpStatic K P X Gn Vl) :
    NCostCut K P X Gn Vl H := by
  classical
  intro p η a α k β hk
  have hk' : k ≤ K.Hc := hk.trans hH
  have hw_mem : ∀ (I : IRec2 d) (b : ℕ), K.Hc < I.base.cost K.toV1 →
      (In4 K P X Gn Vl).toIn2.wRet K p I b η a ∈ AH.N.rd5i_I K.Hc := by
    intro I b hcost
    unfold PhiIn2.wRet
    have hX : (MvPolynomial.X (3 : Fin 6) : RPol) ^ I.base.cost K.toV1 ∈ AH.N.rd5i_I K.Hc := by
      have hsplit : I.base.cost K.toV1 = (K.Hc + 1) + (I.base.cost K.toV1 - (K.Hc + 1)) := by omega
      rw [hsplit, pow_add]
      refine Ideal.mul_mem_right _ _ ?_
      rw [MvPolynomial.X_pow_eq_monomial]
      exact Ideal.subset_span ⟨_, rfl, rfl⟩
    exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ hX))
  have hprod_mem : ∀ (S : Finset (IRec2 d)), (∃ I ∈ S, K.Hc < I.base.cost K.toV1) →
      (∏ I ∈ S, ∑ b ∈ range (K.Hc + 1), (In4 K P X Gn Vl).toIn2.wRet K p I b η a) ∈
        AH.N.rd5i_I K.Hc := by
    rintro S ⟨I₀, hI₀, hcost⟩
    rw [← Finset.mul_prod_erase S _ hI₀]
    exact Ideal.mul_mem_right _ _ (Submodule.sum_mem _ fun b _ => hw_mem I₀ b hcost)
  have hw_zero : ∀ J ∈ (In4 K P X Gn Vl).nameRecR4 K t,
      ∑ b ∈ range (K.Hc + 1), (In4 K P X Gn Vl).toIn2.wRet K p J b η a =
        (In4 K P X Gn Vl).toIn2.wRet K p J 0 η a := by
    intro J hJ
    refine Finset.sum_eq_single 0 (fun b _ hb => ?_)
      (fun h0 => absurd (Finset.mem_range.mpr (Nat.succ_pos _)) h0)
    unfold PhiIn2.wRet PhiIn.tcoef
    have hconst : (In4 K P X Gn Vl).toIn2.val p J η =
        fun _ => (In4 K P X Gn Vl).toIn2.val p J η 0 := by
      funext v
      change Vals2.val0 X.toV2 (Vl.toVals2 P.G) p J (Hid2.drop K X.toV2 η) v * _ =
        Vals2.val0 X.toV2 (Vl.toVals2 P.G) p J (Hid2.drop K X.toV2 η) 0 * _
      rw [hS p J hJ (Hid2.drop K X.toV2 η) v]
    rw [hconst, iteratedDeriv_const, if_neg hb]
    simp
  have hsubR : (((In4 K P X Gn Vl).pieceSet4 K t).filter
      fun I => I.base.cost K.toV1 ≤ K.Hc).powerset ⊆
      ((In4 K P X Gn Vl).pieceSet4 K t).powerset :=
    Finset.powerset_mono.mpr (Finset.filter_subset _ _)
  have hsubD : ((In4 K P X Gn Vl).nameRecR4 K t).powerset ⊆
      ((In4 K P X Gn Vl).nameSet4 K t).powerset := by
    unfold PhiIn4.nameRecR4
    exact Finset.powerset_mono.mpr (Finset.filter_subset _ _)
  rw [AH.N.rd5i_coefRet_eq, AH.N.rd5i_coefRet_eq]
  unfold phiPolyT phiPolyR
  simp only [map_sum]
  rw [← Finset.sum_subset hsubR]
  · refine Finset.sum_congr rfl fun R _ => ?_
    rw [← Finset.sum_subset hsubD]
    · refine Finset.sum_congr rfl fun D hD => ?_
      have hDsub := Finset.mem_powerset.mp hD
      congr 1
      split_ifs
      · congr 1
        exact Finset.prod_congr rfl fun J hJ => hw_zero J (hDsub hJ)
      · rfl
    · intro D hD hD'
      rw [Finset.mem_powerset] at hD hD'
      rw [Finset.subset_iff] at hD hD'
      push Not at hD'
      obtain ⟨J₀, hJ₀D, hJ₀not⟩ := hD'
      have hcost : K.Hc < J₀.base.cost K.toV1 := by
        have hmem := hD hJ₀D
        unfold PhiIn4.nameRecR4 at hJ₀not
        simp only [Finset.mem_filter, hmem, true_and, not_le] at hJ₀not
        exact hJ₀not
      split_ifs
      · exact AH.N.rd5i_coefRet_of_mem_I
          (Ideal.mul_mem_left _ _ (hprod_mem D ⟨J₀, hJ₀D, hcost⟩)) α hk' β
      · exact map_zero _
  · intro R hR hR'
    rw [Finset.mem_powerset] at hR hR'
    rw [Finset.subset_iff] at hR hR'
    push Not at hR'
    obtain ⟨I₀, hI₀R, hI₀not⟩ := hR'
    have hcost : K.Hc < I₀.base.cost K.toV1 := by
      have hmem := hR hI₀R
      simp only [Finset.mem_filter, hmem, true_and, not_le] at hI₀not
      exact hI₀not
    refine Finset.sum_eq_zero fun D _ => ?_
    split_ifs
    · exact AH.N.rd5i_coefRet_of_mem_I
        (Ideal.mul_mem_right _ _ (hprod_mem R ⟨I₀, hI₀R, hcost⟩)) α hk' β
    · exact map_zero _

end Inst

end CritFPTAS.RD4V4
