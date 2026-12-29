import CritFPTAS.ConcreteADefs
import CritFPTAS.RD4LFinal

/-! # ConcreteA node N-DEG3 (proof; design log `reports/CONCRETEA-design.md` §4) -/

namespace CritFPTAS.ConcreteA

open Finset MeasureTheory CritFPTAS.SC.Phi

theorem udeg_le_cost {d : ℕ} (K : PhiConst) (I : IRec d) :
    I.udeg.1 ≤ I.cost K ∧ I.udeg.2.1 ≤ I.cost K ∧ I.udeg.2.2 ≤ I.cost K := by
  unfold IRec.cost
  refine ⟨by omega, by omega, by omega⟩

/-- N-DEG3: degree box and disc integrability of Φ's coefficients, any regular bundle (`readout.md:116`). -/
theorem nphi3Deg_proof : NPhi3Deg := by
  classical
  intro V _ _ d m t Tag _ _ K hK hd P X hℓ Gn Vl r M hV hB hM degU degZ hU hZ q v hv
  have hprob := muPhi2_isProb K hK P hd X.toV2 hℓ
  have hsubP : (RD4L.In4 K P X Gn Vl).toIn2.pieceSet K t ⊆ univ2 K Gn t := by
    unfold PhiIn2.pieceSet; exact Finset.filter_subset _ _
  have hsubN : (RD4L.In4 K P X Gn Vl).toIn2.nameSet K t ⊆ univ2 K Gn t := by
    unfold PhiIn2.nameSet; exact (Finset.filter_subset _ _).trans hsubP
  have key : ∀ (S : Finset (IRec2 d)), S ⊆ univ2 K Gn t → ∀ f : IRec2 d → ℕ,
      (∀ I, f I ≤ I.base.cost K.toV1) → ∑ I ∈ S, f I ≤ ∑ I ∈ univ2 K Gn t, I.base.cost K.toV1 := by
    intro S hS f hf
    exact (Finset.sum_le_sum fun I _ => hf I).trans (Finset.sum_le_sum_of_subset hS)
  refine ⟨fun η R D hR hD _ => ?_, fun α _ k _ => ?_⟩
  · have hR' := hR.trans hsubP
    have hD' := hD.trans hsubN
    have h1 := key R hR' (fun I => I.base.udeg.1) fun I => (udeg_le_cost _ I.base).1
    have h2 := key D hD' (fun I => I.base.udeg.1) fun I => (udeg_le_cost _ I.base).1
    have h3 := key R hR' (fun I => I.base.udeg.2.1) fun I => (udeg_le_cost _ I.base).2.1
    have h4 := key D hD' (fun I => I.base.udeg.2.1) fun I => (udeg_le_cost _ I.base).2.1
    have h5 := key R hR' (fun I => I.base.udeg.2.2) fun I => (udeg_le_cost _ I.base).2.2
    have h6 := key D hD' (fun I => I.base.udeg.2.2) fun I => (udeg_le_cost _ I.base).2.2
    have h7 := key R hR' (fun I => I.base.cost K.toV1) fun _ => le_rfl
    have h8 := key D hD' (fun I => I.base.cost K.toV1) fun _ => le_rfl
    unfold degUA at hU hZ
    refine ⟨by omega, by omega, by omega, by omega⟩
  · have hreg := RD4L.phi_reg K P X Gn Vl r M hV hB hM
    refine integrable_finsetSum _ fun a _ => ?_
    obtain ⟨hmeas, ⟨M', hM'⟩, -⟩ := hreg q a α k
    have hfin : IsFiniteMeasure ((RD4L.In4 K P X Gn Vl).toIn2.μH) := by
      change IsFiniteMeasure (Hid2.muPhi2 K P X.toV2)
      infer_instance
    exact (Integrable.of_bound (μ := (RD4L.In4 K P X Gn Vl).toIn2.μH) (hmeas v hv) M'
      (Filter.Eventually.of_forall fun η => hM' η v hv)).const_mul _

end CritFPTAS.ConcreteA
