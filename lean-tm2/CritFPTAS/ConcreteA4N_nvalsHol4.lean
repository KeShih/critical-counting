import CritFPTAS.ConcreteA4Defs

/-! # ConcreteA v4 node N4-HOL (proof; design log `reports/CONCRETEA4-design.md`; adapted from the v3 proof
`ConcreteAN_nvalsHol.lean`: the bound runs over `pieceSet4`) -/

noncomputable section

namespace CritFPTAS.ConcreteA4

open Finset CritFPTAS.SC.Phi CritFPTAS.ConcreteA

open Classical in
private def gateCBd (r : ℝ) (g : ℂ → ℂ) : ℝ :=
  if h : CGate r g then max (Classical.choose h.2) 0 else 0

private lemma gateCBd_nonneg (r : ℝ) (g : ℂ → ℂ) : 0 ≤ gateCBd r g := by
  unfold gateCBd
  split_ifs
  · exact le_max_right _ _
  · exact le_rfl

private lemma gateC_diff (r : ℝ) (g : ℂ → ℂ) : DifferentiableOn ℂ (gateC r g) (Metric.ball 0 r) := by
  classical
  unfold gateC
  split_ifs with h
  · exact h.1
  · exact differentiableOn_const 0

private lemma norm_gateC_le (r : ℝ) (g : ℂ → ℂ) {v : ℂ} (hv : v ∈ Metric.ball (0 : ℂ) r) :
    ‖gateC r g v‖ ≤ gateCBd r g := by
  classical
  unfold gateC gateCBd
  split_ifs with h
  · exact (Classical.choose_spec h.2 v hv).trans (le_max_left _ _)
  · simp

open Classical in
private def gateVBd {Hd : Type} [MeasurableSpace Hd] (r : ℝ) (f : Hd → ℂ → ℂ) : ℝ :=
  if h : ValGate r f then max (Classical.choose h.2.1) 0 else 0

private lemma gateVBd_nonneg {Hd : Type} [MeasurableSpace Hd] (r : ℝ) (f : Hd → ℂ → ℂ) :
    0 ≤ gateVBd r f := by
  unfold gateVBd
  split_ifs
  · exact le_max_right _ _
  · exact le_rfl

private lemma gateV_diff {Hd : Type} [MeasurableSpace Hd] (r : ℝ) (f : Hd → ℂ → ℂ) (η : Hd) :
    DifferentiableOn ℂ (gateV r f η) (Metric.ball 0 r) := by
  classical
  unfold gateV
  split_ifs with h
  · exact h.1 η
  · exact differentiableOn_const 0

private lemma norm_gateV_le {Hd : Type} [MeasurableSpace Hd] (r : ℝ) (f : Hd → ℂ → ℂ) (η : Hd)
    {v : ℂ} (hv : v ∈ Metric.ball (0 : ℂ) r) : ‖gateV r f η v‖ ≤ gateVBd r f := by
  classical
  unfold gateV gateVBd
  split_ifs with h
  · exact (Classical.choose_spec h.2.1 η v hv).trans (le_max_left _ _)
  · simp

/-- N4-HOL: values holomorphic and bounded on the disc by the gates (`shortening.md:46` (Z5); `RD4LDefs.lean:361`). -/
theorem nvalsHol4_proof : NValsHol4 := by
  classical
  intro V _ _ d m t Tag _ _ C M20 K P X Gn Vl
  let runBd (p : Word d t × (Fin t → Fin m)) (I : IRec2 d) : ℝ :=
    ∑ σ : Finset V, ‖Vals3.runPart d P.G (Vl.runs p I) σ‖
  let pIBd (p : Word d t × (Fin t → Fin m)) (I : IRec2 d) : ℝ :=
    ∑ β : Vl.base.Beta,
      ‖(Vl.base.βLaw β : ℂ)‖ *
        ((gateCBd C.rHolN (pin I (Vl.coefW β p I)) *
          gateVBd C.rHolN (fun η' => pin I (Vl.multW β p η' I)) *
          runBd p I) *
         ∏ i ∈ range I.base.rows.length,
          gateVBd C.rHolN (fun η' => pin I (Vl.base.rowVal β p η' I i)))
  let M : ℝ :=
    ∑ p : Word d t × (Fin t → Fin m),
      ∑ I ∈ (RD4V4.In4 K P (nfX X) Gn (nfVl C M20 X Vl)).pieceSet4 K t, pIBd p I
  have hrun_nn : ∀ p I, 0 ≤ runBd p I := fun p I =>
    Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hpI_nn : ∀ p I, 0 ≤ pIBd p I := fun p I =>
    Finset.sum_nonneg fun β _ =>
      mul_nonneg (norm_nonneg _)
        (mul_nonneg
          (mul_nonneg (mul_nonneg (gateCBd_nonneg _ _) (gateVBd_nonneg _ _)) (hrun_nn p I))
          (Finset.prod_nonneg fun _ _ => gateVBd_nonneg _ _))
  refine ⟨M, ?_, fun p I hI η0 => ⟨?_, fun v hv => ?_⟩⟩
  · unfold RawConst.rHolN
    split_ifs <;> linarith
  · show DifferentiableOn ℂ (fun v =>
      ∑ β : Vl.base.Beta,
        (Vl.base.βLaw β : ℂ) *
          ((gateC C.rHolN (pin I (Vl.coefW β p I)) v *
            gateV C.rHolN (fun η' => pin I (Vl.multW β p η' I)) η0 v *
            Vals3.runPart d P.G (Vl.runs p I) η0.1) *
           ∏ i ∈ range I.base.rows.length,
            gateV C.rHolN (fun η' => pin I (Vl.base.rowVal β p η' I i)) η0 v))
      (Metric.ball 0 C.rHolN)
    refine DifferentiableOn.fun_sum fun β _ => ?_
    refine (differentiableOn_const _).mul ?_
    refine (((gateC_diff _ _).mul (gateV_diff _ _ _)).mul (differentiableOn_const _)).mul ?_
    exact DifferentiableOn.fun_finsetProd fun i _ => gateV_diff _ _ _
  · have hval :
        ‖Vals2.val0 (nfX X).toV2 ((nfVl C M20 X Vl).toVals2 P.G) p I η0 v‖ ≤ pIBd p I := by
      simp only [Vals2.val0, Vals3.Vals.toVals2, nfVl, nfVals2]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun β _ => ?_)
      rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_prod]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      have hc := norm_gateC_le C.rHolN (pin I (Vl.coefW β p I)) hv
      have hm := norm_gateV_le C.rHolN (fun η' => pin I (Vl.multW β p η' I)) η0 hv
      have hr : ‖Vals3.runPart d P.G (Vl.runs p I) η0.1‖ ≤ runBd p I :=
        Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ η0.1)
      have hrow :
          ∏ i ∈ range I.base.rows.length,
            ‖gateV C.rHolN (fun η' => pin I (Vl.base.rowVal β p η' I i)) η0 v‖ ≤
          ∏ i ∈ range I.base.rows.length,
            gateVBd C.rHolN (fun η' => pin I (Vl.base.rowVal β p η' I i)) :=
        Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ =>
          norm_gateV_le C.rHolN (fun η' => pin I (Vl.base.rowVal β p η' I i)) η0 hv
      have h1 :
          ‖gateC C.rHolN (pin I (Vl.coefW β p I)) v‖ *
            ‖gateV C.rHolN (fun η' => pin I (Vl.multW β p η' I)) η0 v‖ ≤
          gateCBd C.rHolN (pin I (Vl.coefW β p I)) *
            gateVBd C.rHolN (fun η' => pin I (Vl.multW β p η' I)) :=
        mul_le_mul hc hm (norm_nonneg _) (gateCBd_nonneg _ _)
      have h2 :
          ‖gateC C.rHolN (pin I (Vl.coefW β p I)) v‖ *
            ‖gateV C.rHolN (fun η' => pin I (Vl.multW β p η' I)) η0 v‖ *
            ‖Vals3.runPart d P.G (Vl.runs p I) η0.1‖ ≤
          gateCBd C.rHolN (pin I (Vl.coefW β p I)) *
            gateVBd C.rHolN (fun η' => pin I (Vl.multW β p η' I)) *
            runBd p I :=
        mul_le_mul h1 hr (norm_nonneg _)
          (mul_nonneg (gateCBd_nonneg _ _) (gateVBd_nonneg _ _))
      exact mul_le_mul h2 hrow (Finset.prod_nonneg fun _ _ => norm_nonneg _)
        (mul_nonneg (mul_nonneg (gateCBd_nonneg _ _) (gateVBd_nonneg _ _)) (hrun_nn p I))
    have hI_le :
        pIBd p I ≤ ∑ I' ∈ (RD4V4.In4 K P (nfX X) Gn (nfVl C M20 X Vl)).pieceSet4 K t, pIBd p I' :=
      Finset.single_le_sum (fun I' _ => hpI_nn p I') hI
    have hp_le :
        (∑ I' ∈ (RD4V4.In4 K P (nfX X) Gn (nfVl C M20 X Vl)).pieceSet4 K t, pIBd p I') ≤ M :=
      Finset.single_le_sum (fun p' _ => Finset.sum_nonneg fun I' _ => hpI_nn p' I') (Finset.mem_univ p)
    exact hval.trans (hI_le.trans hp_le)

end CritFPTAS.ConcreteA4
