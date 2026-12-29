import CritFPTAS.SCB26Defs

/-!
# SC-B26 shared helpers (obligation `scb26`; LOCAL_WORKFLOW §4e.4)

The four `muPhi2` integration helpers that were private and duplicated in
`SCB26N_muPhi2_disint.lean` (agy, v0) and `SCB26V1N_muPhi2_disint_joint.lean` (v1); review P5 of
2026-12-25, `formalization/reports/SCB26-design.md` §9. Proof module with complete proofs, not part of the
frozen skeleton.
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace CritFPTAS.SCB26.Lib

open Finset Real MeasureTheory
open CritFPTAS.SC.Phi

/-- A nonnegative measurable `G` with `∫⁻ ofReal G ≤ ofReal B` is integrable with `∫ G ≤ B` (`levels.md:3`; was `SCB26N_muPhi2_disint.lean:19`). -/
theorem int_of_lintegral_le {α : Type*} [MeasurableSpace α] (μ : Measure α) (G : α → ℝ)
    (hGm : Measurable G) (hG0 : ∀ x, 0 ≤ G x) {B : ℝ} (hB : 0 ≤ B)
    (hL : ∫⁻ x, ENNReal.ofReal (G x) ∂μ ≤ ENNReal.ofReal B) :
    Integrable G μ ∧ ∫ x, G x ∂μ ≤ B := by
  have hlt : ∫⁻ x, ENNReal.ofReal (G x) ∂μ < ⊤ := hL.trans_lt ENNReal.ofReal_lt_top
  have hfin : HasFiniteIntegral G μ :=
    (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall hG0)).2 hlt
  have hint : Integrable G μ := ⟨hGm.aestronglyMeasurable, hfin⟩
  refine ⟨hint, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hG0) hGm.aestronglyMeasurable]
  exact ((ENNReal.toReal_le_toReal hlt.ne ENNReal.ofReal_ne_top).2 hL).trans_eq
    (ENNReal.toReal_ofReal hB)

/-- The D6 v2 density `N2.dens` is measurable in the continuous coordinates (`SCPhi2Hid.lean:189`). -/
theorem dens_measurable {d : ℕ} {V : Type} [Fintype V] [DecidableEq V]
    (K : PhiConst2) (hK : K.Ok) (P : DirectedProblem V d) (X : Hid2.HidIdx V d)
    (σ σ' : Finset V) (s : X.St → Bool) :
    Measurable (N2.dens K P X σ σ' s) := by
  have hhm : Measurable K.hProm := (hK.2.2.2.2.2.2.1 0).continuous.measurable
  refine Measurable.ennreal_ofReal (Measurable.mul ?_ ?_)
  · change Measurable (fun x : Hid2.Cont V X.St =>
      ∏ i, if s i then K.hProm (x.1 (X.stDart i)) else 1 - K.hProm (x.1 (X.stDart i)))
    refine Finset.measurable_prod _ fun i _ => ?_
    by_cases hs : s i
    · simp only [hs, if_true]
      exact hhm.comp ((measurable_pi_apply _).comp measurable_fst)
    · simp only [hs, Bool.false_eq_true, if_false]
      exact measurable_const.sub (hhm.comp ((measurable_pi_apply _).comp measurable_fst))
  · exact (measurable_of_finite (fun A : Finset V => Hid2.redrawK P A σ σ')).comp
      ((N2.act_measurable P hhm).comp measurable_fst)

/-- The continuous-coordinate law `Hid2.contLaw` is a probability measure (`SCPhi2Hid.lean:189`, `d6phi2N_muPhi2_isProb.lean`). -/
theorem contLaw_isProb {V : Type} [Fintype V] [DecidableEq V]
    (K : PhiConst2) (hK : K.Ok) (St : Type) [Fintype St] :
    IsProbabilityMeasure (Hid2.contLaw (V := V) K St) := by
  have := N2.unitLaw_prob
  have := N2.phaseLaw1_prob
  have := N2.thLaw1_prob K hK
  unfold Hid2.contLaw Hid2.cubeLaw Hid2.phaseLaw Hid2.thLaw
  infer_instance

/-- `lintegral` against `muPhi2` as a finite sum of density integrals (`SCPhi2Hid.lean:189`, `N2.muPhi2_eq`). -/
theorem lintegral_muPhi2 {d : ℕ} {V : Type} [Fintype V] [DecidableEq V]
    (K : PhiConst2) (hK : K.Ok) (P : DirectedProblem V d) (X : Hid2.HidIdx V d)
    (G : Hid2.Hid K X → ℝ) (hGm : Measurable G) :
    ∫⁻ η, ENNReal.ofReal (G η) ∂(Hid2.muPhi2 K P X) =
      ∑ σ : Finset V, ∑ σ' : Finset V, ∑ s : X.St → Bool, ∑ ω : Hid2.Z12Om K X,
        ENNReal.ofReal (Hid2.spinLaw P σ * Hid2.z12Law K X ω) *
          ∫⁻ c, N2.dens K P X σ σ' s c * ENNReal.ofReal (G (σ, σ', s, ω, c))
            ∂(Hid2.contLaw (V := V) K X.St) := by
  rw [N2.muPhi2_eq]
  simp_rw [lintegral_finsetSum_measure, lintegral_smul_measure, smul_eq_mul]
  refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun σ' _ =>
    Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun ω _ => ?_
  have hemb : Measurable fun c : Hid2.Cont V X.St => ((σ, σ', s, ω, c) : Hid2.Hid K X) :=
    measurable_const.prodMk (measurable_const.prodMk (measurable_const.prodMk
      (measurable_const.prodMk measurable_id)))
  rw [lintegral_map hGm.ennreal_ofReal hemb]
  congr 1
  exact lintegral_withDensity_eq_lintegral_mul _ (dens_measurable K hK P X σ σ' s)
    (hGm.ennreal_ofReal.comp hemb)

end CritFPTAS.SCB26.Lib
