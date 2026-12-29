import CritFPTAS.KIDDefs
import CritFPTAS.d6phi2N_phi2_z12_integrated

/-!
# K-ID node proof: `unmatched_vanish`
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.SC.KID

open Finset MeasureTheory
open CritFPTAS.SC.Phi

/-- Fubini along one coordinate of a finite product measure (`projection.md:167`). -/
theorem integral_pi_update_eq_zero {Q : Type*} [Fintype Q] [DecidableEq Q]
    (μ : Measure ℝ) [SigmaFinite μ] (q : Q) (F : (Q → ℝ) → ℂ)
    (hF : Integrable F (Measure.pi fun _ : Q => μ))
    (hzero : ∀ w : Q → ℝ, ∫ x, F (Function.update w q x) ∂μ = 0) :
    ∫ w, F w ∂(Measure.pi fun _ : Q => μ) = 0 := by
  letI : Unique {i : Q // ¬ i ≠ q} := SCCube.N_cube_ibp.uniqueFiber q
  letI : Fintype {i : Q // ¬ i ≠ q} := Subtype.fintype (fun i : Q => ¬ i ≠ q)
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Q => ℝ) (fun i : Q => i ≠ q)
  have hmp := measurePreserving_piEquivPiSubtypeProd (fun _ : Q => μ) (fun i : Q => i ≠ q)
  have hmps := MeasurePreserving.symm e hmp
  have h1 := hmps.integral_comp' F
  have hint : Integrable (fun z => F (e.symm z))
      ((Measure.pi fun _ : {i : Q // i ≠ q} => μ).prod
        (Measure.pi fun _ : {i : Q // ¬ i ≠ q} => μ)) :=
    (hmps.integrable_comp_emb e.symm.measurableEmbedding).2 hF
  have hinner : ∀ x : {i : Q // i ≠ q} → ℝ,
      ∫ y, F (e.symm (x, y)) ∂(Measure.pi fun _ : {i : Q // ¬ i ≠ q} => μ) = 0 := by
    intro x
    have hmp1 := measurePreserving_funUnique μ {i : Q // ¬ i ≠ q}
    have hfi : (Unique.fintype : Fintype {i : Q // ¬ i ≠ q}) =
        (inferInstance : Fintype {i : Q // ¬ i ≠ q}) := Subsingleton.elim _ _
    rw [hfi] at hmp1
    have h2 := hmp1.integral_comp' (fun t => F (e.symm
      (x, (MeasurableEquiv.funUnique {i : Q // ¬ i ≠ q} ℝ).symm t)))
    simp only [MeasurableEquiv.symm_apply_apply] at h2
    have h3 : (∫ y, F (e.symm (x, y))
        ∂(Measure.pi fun _ : {i : Q // ¬ i ≠ q} => μ)) =
        ∫ t : ℝ, F (e.symm
          (x, (MeasurableEquiv.funUnique {i : Q // ¬ i ≠ q} ℝ).symm t)) ∂μ := by
      exact h2
    rw [h3]
    simp only [e, SCCube.N_cube_ibp.symm_split_point]
    exact hzero _
  rw [← h1, integral_prod _ hint]
  simp only [hinner, integral_zero]

/-- The D6 density is measurable in its continuous coordinates (`d6phi2N_muPhi2_isProb.lean:159`). -/
theorem unmatched_dens_measurable {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}
    (K : PhiConst2) (hK : K.Ok) (P : DirectedProblem V d) (X : Hid2.HidIdx V d)
    (σ σ' : Finset V) (s : X.St → Bool) : Measurable (Phi.N2.dens K P X σ σ' s) := by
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
      ((Phi.N2.act_measurable P hhm).comp measurable_fst)

/-- The physical centred Gibbs sum vanishes when the coefficient omits the tested spin (`projection.md:175`). -/
theorem unmatched_spin_sum_zero {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}
    (hPV : SC.Cover.ProjVanishStmt) (hd : 2 ≤ d) (P : DirectedProblem V d)
    (z : V) (hz : z ∈ P.S) (A : Finset V) (C : Finset V → ℂ)
    (hC0 : z ∉ A → ∀ J, C J = 0)
    (hCt : ∀ J, C (insert z J) = C (J.erase z)) :
    ∑ σ : Finset V, (Hid2.spinLaw P σ : ℂ) *
      (SCAn.Poisson.hcD P.G (fun _ => lamc d) z σ : ℂ) * C σ = 0 := by
  classical
  by_cases hzA : z ∈ A
  · have hv := hPV.1 P.G (fun v _ => lamc_pos hd) hz C hCt
    calc
      ∑ σ : Finset V, (Hid2.spinLaw P σ : ℂ) *
          (SCAn.Poisson.hcD P.G (fun _ => lamc d) z σ : ℂ) * C σ =
          ∑ σ ∈ indepSets P.G P.S, (Hid2.spinLaw P σ : ℂ) *
            (SCAn.Poisson.hcD P.G (fun _ => lamc d) z σ : ℂ) * C σ := by
        symm
        apply Finset.sum_subset (Finset.subset_univ _)
        intro σ _ hσ
        simp [Hid2.spinLaw, hσ]
      _ = ∑ I : SCAn.Poisson.hcΩ P.G P.S, (Hid2.spinLaw P I.1 : ℂ) *
          (SCAn.Poisson.hcD P.G (fun _ => lamc d) z I.1 : ℂ) * C I.1 :=
        Finset.sum_subtype _ (by simp) _
      _ = ((Z P.G (lamc d) P.S : ℝ) : ℂ)⁻¹ *
          ∑ I : SCAn.Poisson.hcΩ P.G P.S,
            (SCAn.Poisson.hcWt P.G P.S (fun _ => lamc d) I : ℂ) *
              (SCAn.Poisson.hcD P.G (fun _ => lamc d) z I.1 : ℂ) * C I.1 := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro I _
        simp [Hid2.spinLaw, I.2, AH.gibbsW, SCAn.Poisson.hcWt, Finset.prod_const]
        ring
      _ = 0 := by rw [hv]; simp
  · apply Finset.sum_eq_zero
    intro σ _
    rw [hC0 hzA σ]
    ring

/-- A bounded physical centred factor preserves integrability (`projection.md:175`). -/
theorem unmatched_physical_integrable {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}
    (K : PhiConst2) (P : DirectedProblem V d) (X : Hid2.HidIdx V d) (z : V)
    (C : Hid2.Hid K X → ℂ) (hCint : Integrable C (Hid2.muPhi2 K P X)) :
    Integrable (fun η => (SCAn.Poisson.hcD P.G (fun _ => lamc d) z (Hid2.spin K X η) : ℂ) * C η)
      (Hid2.muPhi2 K P X) := by
  let D : Hid2.Hid K X → ℂ := fun η =>
    (SCAn.Poisson.hcD P.G (fun _ => lamc d) z (Hid2.spin K X η) : ℂ)
  have hDm : AEStronglyMeasurable D (Hid2.muPhi2 K P X) := by
    exact (measurable_of_finite (fun σ : Finset V =>
      (SCAn.Poisson.hcD P.G (fun _ => lamc d) z σ : ℂ))).comp measurable_fst |>.aestronglyMeasurable
  obtain ⟨B, hB⟩ := Finite.exists_le (fun σ : Finset V =>
    ‖(SCAn.Poisson.hcD P.G (fun _ => lamc d) z σ : ℂ)‖)
  exact hCint.bdd_mul hDm (Filter.Eventually.of_forall fun η => hB η.1)

/-- The physical part of the centred remainder has zero integral (`projection.md:175–176`). -/
theorem unmatched_physical_integral_zero {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}
    (hPV : SC.Cover.ProjVanishStmt) (hd : 2 ≤ d) (K : PhiConst2) (hK : K.Ok)
    (P : DirectedProblem V d) (X : Hid2.HidIdx V d)
    (hℓ : ∀ a, 1 ≤ Hid2.ℓA X a) (z : V) (hz : z ∈ P.S)
    (C : Hid2.Hid K X → ℂ) (hCint : Integrable C (Hid2.muPhi2 K P X))
    (hC0 : ∀ η, C η ≠ 0 → z ∈ Hid2.act P K.hProm (Hid2.cube K X η))
    (hCt : ∀ (η : Hid2.Hid K X) (J : Finset V),
      C (insert z J, η.2) = C (J.erase z, η.2)) :
    ∫ η, (SCAn.Poisson.hcD P.G (fun _ => lamc d) z (Hid2.spin K X η) : ℂ) * C η
      ∂(Hid2.muPhi2 K P X) = 0 := by
  classical
  obtain ⟨hz0, _, -⟩ := SC.Z12.z12_law hK.2.2.2.2.1 hK.2.2.2.2.2.1
    (Hid2.JA X) (Hid2.ℓA X) hℓ
  have hsp0 : ∀ σ : Finset V, 0 ≤ Hid2.spinLaw P σ := fun σ => by
    unfold Hid2.spinLaw
    split_ifs
    · exact (Phi.N2.gibbsW_pos P hd σ).le
    · exact le_rfl
  let D : Hid2.Hid K X → ℂ := fun η =>
    (SCAn.Poisson.hcD P.G (fun _ => lamc d) z (Hid2.spin K X η) : ℂ)
  have hInt : Integrable (fun η => D η * C η) (Hid2.muPhi2 K P X) :=
    unmatched_physical_integrable K P X z C hCint
  change ∫ η, D η * C η ∂(Hid2.muPhi2 K P X) = 0
  rw [Phi.N2.integral_decomp hInt, Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro σ' _
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro s _
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro ω _
  conv_lhs => arg 2; ext σ; rw [Phi.N2.cw_eq σ ω (hz0 ω), ENNReal.toReal_ofReal (hsp0 σ)]
  by_cases hzw : Hid2.z12Law K X ω = 0
  · simp [hzw]
  · have hsumint : ∀ σ : Finset V, Integrable (fun c : Hid2.Cont V X.St =>
        ((Hid2.spinLaw P σ * (Phi.N2.dens K P X σ σ' s c).toReal : ℝ) : ℂ) *
          (D (Phi.N2.mkH K X σ σ' s ω c) * C (Phi.N2.mkH K X σ σ' s ω c)))
        (Hid2.contLaw K X.St) := by
      intro σ
      by_cases hsp : Hid2.spinLaw P σ = 0
      · simp only [hsp, zero_mul, Complex.ofReal_zero, zero_mul]
        exact integrable_zero _ _ _
      · have hs : ENNReal.ofReal (Hid2.spinLaw P σ) ≠ 0 := by
          simpa using lt_of_le_of_ne (hsp0 σ) (Ne.symm hsp)
        have hc0 : ENNReal.ofReal (Phi.N2.wt K P X σ ω) ≠ 0 := by
          unfold Phi.N2.wt
          exact (ENNReal.ofReal_pos.mpr (mul_pos
            (lt_of_le_of_ne (hsp0 σ) (Ne.symm hsp))
            (lt_of_le_of_ne (hz0 ω) (Ne.symm hzw)))).ne'
        have hb := Phi.N2.integrable_comp_of hInt σ σ' s ω hc0
        rw [integrable_withDensity_iff_integrable_smul'
          (unmatched_dens_measurable K hK P X σ σ' s)
          (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)] at hb
        simpa only [Function.comp_apply, Complex.real_smul, Complex.ofReal_mul, mul_assoc] using
          hb.const_mul ((Hid2.spinLaw P σ : ℝ) : ℂ)
    have hpoint : ∀ c : Hid2.Cont V X.St,
        ∑ σ : Finset V, ((Hid2.spinLaw P σ *
          (Phi.N2.dens K P X σ σ' s c).toReal : ℝ) : ℂ) *
            (D (Phi.N2.mkH K X σ σ' s ω c) * C (Phi.N2.mkH K X σ σ' s ω c)) = 0 := by
      intro c
      have hred : ∀ σ : Finset V, (Phi.N2.dens K P X σ σ' s c).toReal =
          Hid2.statusLaw K.hProm X.stDart c.1 s *
            Hid2.redrawK P (Hid2.act P K.hProm c.1) σ σ' := by
        intro σ
        unfold Phi.N2.dens
        rw [ENNReal.toReal_ofReal]
        exact mul_nonneg (Phi.N2.statusLaw_nonneg hK.2.2.2.2.2.2.2.1 X.stDart c.1 s)
          (Phi.N2.redrawK_nonneg P hd _ _ _)
      have hsum : (∑ σ : Finset V, ((Hid2.spinLaw P σ *
          (Phi.N2.dens K P X σ σ' s c).toReal : ℝ) : ℂ) *
            (D (Phi.N2.mkH K X σ σ' s ω c) * C (Phi.N2.mkH K X σ σ' s ω c))) =
          ∑ σ : Finset V, (Hid2.spinLaw P σ : ℂ) *
            (SCAn.Poisson.hcD P.G (fun _ => lamc d) z σ : ℂ) *
              ((Hid2.statusLaw K.hProm X.stDart c.1 s : ℂ) *
                ((Hid2.redrawK P (Hid2.act P K.hProm c.1) σ σ' : ℂ) *
                  C (Phi.N2.mkH K X σ σ' s ω c))) := by
        apply Finset.sum_congr rfl
        intro σ _
        rw [hred σ]
        simp only [D, Phi.N2.mkH, Hid2.spin, Complex.ofReal_mul]
        ring
      have hfact : ∀ σ : Finset V, (Hid2.spinLaw P σ : ℂ) *
          (SCAn.Poisson.hcD P.G (fun _ => lamc d) z σ : ℂ) *
            ((Hid2.statusLaw K.hProm X.stDart c.1 s : ℂ) *
              ((Hid2.redrawK P (Hid2.act P K.hProm c.1) σ σ' : ℂ) *
                C (Phi.N2.mkH K X σ σ' s ω c))) =
          (Hid2.statusLaw K.hProm X.stDart c.1 s : ℂ) *
            ((Hid2.spinLaw P σ : ℂ) *
              (SCAn.Poisson.hcD P.G (fun _ => lamc d) z σ : ℂ) *
                ((Hid2.redrawK P (Hid2.act P K.hProm c.1) σ σ' : ℂ) *
                  C (Phi.N2.mkH K X σ σ' s ω c))) := by
        intro σ
        ring
      rw [hsum]
      simp_rw [hfact]
      rw [← Finset.mul_sum]
      suffices ∑ σ : Finset V, (Hid2.spinLaw P σ : ℂ) *
          (SCAn.Poisson.hcD P.G (fun _ => lamc d) z σ : ℂ) *
            ((Hid2.redrawK P (Hid2.act P K.hProm c.1) σ σ' : ℂ) *
              C (Phi.N2.mkH K X σ σ' s ω c)) = 0 by rw [this]; ring
      apply unmatched_spin_sum_zero hPV hd P z hz (Hid2.act P K.hProm c.1)
        (fun J => (Hid2.redrawK P (Hid2.act P K.hProm c.1) J σ' : ℂ) *
          C (J, σ', s, ω, c))
      · intro hzA J
        have hCz : C (J, σ', s, ω, c) = 0 := by
          by_contra hn
          exact hzA (hC0 (J, σ', s, ω, c) hn)
        rw [hCz]
        ring
      · intro J
        by_cases hzA : z ∈ Hid2.act P K.hProm c.1
        · have hsets : insert z J \ Hid2.act P K.hProm c.1 =
              J.erase z \ Hid2.act P K.hProm c.1 := by
            ext x
            simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
            constructor
            · rintro ⟨(rfl | hx), hxA⟩
              · exact False.elim (hxA hzA)
              · by_cases hxz : x = z
                · subst x
                  exact False.elim (hxA hzA)
                · exact ⟨⟨hxz, hx⟩, hxA⟩
            · rintro ⟨hx, hxA⟩
              exact ⟨Or.inr hx.2, hxA⟩
          have hr : Hid2.redrawK P (Hid2.act P K.hProm c.1) (insert z J) σ' =
              Hid2.redrawK P (Hid2.act P K.hProm c.1) (J.erase z) σ' := by
            unfold Hid2.redrawK
            rw [hsets]
          rw [hr]
          exact congrArg ((Hid2.redrawK P (Hid2.act P K.hProm c.1) (J.erase z) σ' : ℂ) * ·)
            (hCt (J, σ', s, ω, c) J)
        · have hCz : C (insert z J, σ', s, ω, c) = 0 := by
            by_contra hn
            exact hzA (hC0 (insert z J, σ', s, ω, c) hn)
          have hCz' : C (J.erase z, σ', s, ω, c) = 0 := by
            by_contra hn
            exact hzA (hC0 (J.erase z, σ', s, ω, c) hn)
          rw [hCz, hCz']
          ring
    calc
      ∑ σ : Finset V,
          (((Hid2.spinLaw P σ * Hid2.z12Law K X ω : ℝ) : ℂ) *
            ∫ c, D (Phi.N2.mkH K X σ σ' s ω c) * C (Phi.N2.mkH K X σ σ' s ω c)
              ∂(Phi.N2.nuD K P X σ σ' s)) =
          (Hid2.z12Law K X ω : ℂ) * ∑ σ : Finset V,
            ∫ c, ((Hid2.spinLaw P σ * (Phi.N2.dens K P X σ σ' s c).toReal : ℝ) : ℂ) *
              (D (Phi.N2.mkH K X σ σ' s ω c) * C (Phi.N2.mkH K X σ σ' s ω c))
                ∂(Hid2.contLaw K X.St) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro σ _
        unfold Phi.N2.nuD
        rw [integral_withDensity_eq_integral_toReal_smul
          (unmatched_dens_measurable K hK P X σ σ' s)
          (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
        simp only [Complex.real_smul, Complex.ofReal_mul]
        rw [show (fun c : Hid2.Cont V X.St =>
            (Hid2.spinLaw P σ : ℂ) * (Phi.N2.dens K P X σ σ' s c).toReal *
              (D (Phi.N2.mkH K X σ σ' s ω c) * C (Phi.N2.mkH K X σ σ' s ω c))) =
            (fun c => (Hid2.spinLaw P σ : ℂ) * ((Phi.N2.dens K P X σ σ' s c).toReal *
              (D (Phi.N2.mkH K X σ σ' s ω c) * C (Phi.N2.mkH K X σ σ' s ω c)))) from
          funext fun c => by rw [mul_assoc]]
        rw [integral_const_mul]
        ring
      _ = (Hid2.z12Law K X ω : ℂ) * ∫ c, ∑ σ : Finset V,
          ((Hid2.spinLaw P σ * (Phi.N2.dens K P X σ σ' s c).toReal : ℝ) : ℂ) *
            (D (Phi.N2.mkH K X σ σ' s ω c) * C (Phi.N2.mkH K X σ σ' s ω c))
              ∂(Hid2.contLaw K X.St) := by
        rw [integral_finsetSum _ fun σ _ => hsumint σ]
      _ = 0 := by simp only [hpoint, integral_zero, mul_zero]

/-- The bounded centred phase factor preserves integrability (`projection.md:167`). -/
theorem unmatched_aux_integrable {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}
    (K : PhiConst2) (P : DirectedProblem V d) (X : Hid3.HidIdx3 V d) (q : V × V)
    (C : Hid2.Hid K X.toV2 → ℂ) (hCint : Integrable C (X.muPhi3 K P)) :
    Integrable (fun η => (Hid2.phases K X.toV2 η q - 1) * C η) (X.muPhi3 K P) := by
  let D : Hid2.Hid K X.toV2 → ℂ := fun η => Hid2.phases K X.toV2 η q - 1
  have hcont : Continuous Hid2.phaseVal := by
    unfold Hid2.phaseVal
    fun_prop
  have hbd : ∀ φ : ℝ, ‖Hid2.phaseVal φ‖ ≤ 2 := by
    intro φ
    unfold Hid2.phaseVal
    rw [norm_mul, Complex.norm_ofNat, mul_comm Complex.I (φ : ℂ),
      Complex.norm_exp_ofReal_mul_I, mul_one]
  have hDm : AEStronglyMeasurable D (X.muPhi3 K P) := by
    apply Measurable.aestronglyMeasurable
    unfold D Hid2.phases
    fun_prop
  have hbound : ∀ η, ‖D η‖ ≤ 3 := by
    intro η
    calc
      ‖D η‖ ≤ ‖Hid2.phases K X.toV2 η q‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ ≤ 3 := by
        rw [show Hid2.phases K X.toV2 η q = Hid2.phaseVal _ from rfl]
        norm_num only [norm_one]
        linarith [hbd (η.2.2.2.2.2.1 q)]
  exact hCint.bdd_mul hDm (Filter.Eventually.of_forall hbound)

/-- An auxiliary centred phase output has zero integral when its coefficient omits that phase (`projection.md:167,176`). -/
theorem unmatched_aux_integral_zero {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}
    (hPV : SC.Cover.ProjVanishStmt) (K : PhiConst2) (hK : K.Ok)
    (P : DirectedProblem V d) (X : Hid3.HidIdx3 V d) (q : V × V)
    (C : Hid2.Hid K X.toV2 → ℂ) (hCint : Integrable C (X.muPhi3 K P))
    (hCt : ∀ η (x : ℝ), C (withPhase η q x) = C η) :
    ∫ η, (Hid2.phases K X.toV2 η q - 1) * C η ∂(X.muPhi3 K P) = 0 := by
  classical
  have := Phi.N2.unitLaw_prob
  have := Phi.N2.phaseLaw1_prob
  have := Phi.N2.thLaw1_prob K hK
  have hcubeProb : IsProbabilityMeasure (Hid2.cubeLaw (V := V)) := by
    unfold Hid2.cubeLaw
    infer_instance
  have hphaseProb : IsProbabilityMeasure (Hid2.phaseLaw (V := V)) := by
    unfold Hid2.phaseLaw
    infer_instance
  have hthProb : IsProbabilityMeasure (Hid2.thLaw K X.toV2.St) := by
    unfold Hid2.thLaw
    infer_instance
  have hphaseProd : IsProbabilityMeasure
      ((Hid2.phaseLaw (V := V)).prod (Hid2.thLaw K X.toV2.St)) := by
    infer_instance
  let D : Hid2.Hid K X.toV2 → ℂ := fun η => Hid2.phases K X.toV2 η q - 1
  have hInt : Integrable (fun η => D η * C η) (X.muPhi3 K P) :=
    unmatched_aux_integrable K P X q C hCint
  change ∫ η, D η * C η ∂(Hid2.muPhi2 K P X.toV2) = 0
  rw [Phi.N2.integral_decomp hInt]
  apply Finset.sum_eq_zero
  intro σ _
  apply Finset.sum_eq_zero
  intro σ' _
  apply Finset.sum_eq_zero
  intro s _
  apply Finset.sum_eq_zero
  intro ω _
  by_cases hc0 : ENNReal.ofReal (Phi.N2.wt K P X.toV2 σ ω) = 0
  · rw [hc0]
    simp
  · have hb := Phi.N2.integrable_comp_of hInt σ σ' s ω hc0
    rw [integrable_withDensity_iff_integrable_smul'
      (unmatched_dens_measurable K hK P X.toV2 σ σ' s)
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)] at hb
    have hzero : ∫ c : Hid2.Cont V X.toV2.St,
        (Phi.N2.dens K P X.toV2 σ σ' s c).toReal •
          (D (Phi.N2.mkH K X.toV2 σ σ' s ω c) * C (Phi.N2.mkH K X.toV2 σ σ' s ω c))
          ∂(Hid2.contLaw K X.toV2.St) = 0 := by
      let F : Hid2.Cont V X.toV2.St → ℂ := fun c =>
        (Phi.N2.dens K P X.toV2 σ σ' s c).toReal •
          (D (Phi.N2.mkH K X.toV2 σ σ' s ω c) * C (Phi.N2.mkH K X.toV2 σ σ' s ω c))
      change ∫ c, F c ∂(Hid2.contLaw K X.toV2.St) = 0
      change Integrable F (Hid2.contLaw K X.toV2.St) at hb
      unfold Hid2.contLaw at hb ⊢
      rw [integral_prod _ hb]
      apply integral_eq_zero_of_ae
      filter_upwards [hb.prod_right_ae] with cube hcube
      rw [integral_prod_symm _ hcube]
      apply integral_eq_zero_of_ae
      filter_upwards [hcube.swap.prod_right_ae] with θ hθ
      unfold Hid2.phaseLaw
      apply integral_pi_update_eq_zero Hid2.phaseLaw1 q _ hθ
      intro w
      have hc := hCt (Phi.N2.mkH K X.toV2 σ σ' s ω (cube, w, θ))
      have heq : ∀ x : ℝ, F (cube, Function.update w q x, θ) =
          (Hid2.phaseVal x - 1) *
            ((Phi.N2.dens K P X.toV2 σ σ' s (cube, w, θ)).toReal : ℂ) *
              C (Phi.N2.mkH K X.toV2 σ σ' s ω (cube, w, θ)) := by
        intro x
        have hc' : C (Phi.N2.mkH K X.toV2 σ σ' s ω (cube, Function.update w q x, θ)) =
            C (Phi.N2.mkH K X.toV2 σ σ' s ω (cube, w, θ)) := hc x
        change C (σ, σ', s, ω, cube, Function.update w q x, θ) =
          C (σ, σ', s, ω, cube, w, θ) at hc'
        have hd : Phi.N2.dens K P X.toV2 σ σ' s (cube, Function.update w q x, θ) =
            Phi.N2.dens K P X.toV2 σ σ' s (cube, w, θ) := rfl
        simp only [F, D, Phi.N2.mkH, Hid2.phases, Function.update_self, Complex.real_smul]
        rw [hd, hc']
        ring
      change ∫ x, F (cube, Function.update w q x, θ) ∂Hid2.phaseLaw1 = 0
      simp only [heq]
      simpa only [mul_assoc] using hPV.2
        (((Phi.N2.dens K P X.toV2 σ σ' s (cube, w, θ)).toReal : ℂ) *
          C (Phi.N2.mkH K X.toV2 σ σ' s ω (cube, w, θ)))
    rw [integral_withDensity_eq_integral_toReal_smul
      (unmatched_dens_measurable K hK P X.toV2 σ σ' s)
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top), hzero, mul_zero]

/-- Projection §4: the centred unmatched remainder has `muPhi3`-mean zero (`projection.md:175–177`, `d6phi3Final.lean:59`). -/
theorem unmatched_vanish_proof (hPV : SC.Cover.ProjVanishStmt) {V : Type} [Fintype V] [DecidableEq V]
    {d : ℕ} (hd : 2 ≤ d) {Tag : Type} [Fintype Tag] [DecidableEq Tag] (K : PhiConst2)
    (hK : K.Ok) (P : DirectedProblem V d) (X : Hid3.HidIdx3 V d)
    (hℓ : ∀ a, 1 ≤ Hid2.ℓA X.toV2 a) (pn : KIDPin K X Tag)
    (hunm : UnmOK K P X pn) (u : Fin 3 → ℂ) :
    ∫ η, pn.unmatched P u η ∂(X.muPhi3 K P) = 0 := by
  classical
  rcases hunm with ⟨hz, hact, htog, hphase, hic, hia, -⟩
  have hpint : Integrable (fun η => ∑ j ∈ pn.unmTerms,
      (SCAn.Poisson.hcD P.G (fun _ => lamc d) (pn.unmSite j) (Hid2.spin K X.toV2 η) : ℂ) *
        pn.unmCoef u j η) (X.muPhi3 K P) := by
    exact integrable_finsetSum _ fun j hj =>
      unmatched_physical_integrable K P X.toV2 (pn.unmSite j) (pn.unmCoef u j) (hic u j hj)
  have haint : Integrable (fun η => ∑ j ∈ pn.auxTerms,
      (Hid2.phases K X.toV2 η (pn.auxEdge j) - 1) * pn.auxCoef u j η)
      (X.muPhi3 K P) := by
    exact integrable_finsetSum _ fun j hj =>
      unmatched_aux_integrable K P X (pn.auxEdge j) (pn.auxCoef u j) (hia u j hj)
  unfold KIDPin.unmatched
  rw [integral_add hpint haint]
  change (∫ η, (∑ j ∈ pn.unmTerms,
      (SCAn.Poisson.hcD P.G (fun _ => lamc d) (pn.unmSite j) (Hid2.spin K X.toV2 η) : ℂ) *
        pn.unmCoef u j η) ∂(Hid2.muPhi2 K P X.toV2)) +
    (∫ η, (∑ j ∈ pn.auxTerms,
      (Hid2.phases K X.toV2 η (pn.auxEdge j) - 1) * pn.auxCoef u j η)
        ∂(Hid2.muPhi2 K P X.toV2)) = 0
  rw [integral_finsetSum (μ := Hid2.muPhi2 K P X.toV2) _ fun j hj =>
      unmatched_physical_integrable K P X.toV2 (pn.unmSite j) (pn.unmCoef u j) (hic u j hj),
    integral_finsetSum (μ := Hid2.muPhi2 K P X.toV2) _ fun j hj =>
      unmatched_aux_integrable K P X (pn.auxEdge j) (pn.auxCoef u j) (hia u j hj)]
  have hpzero : ∑ j ∈ pn.unmTerms, ∫ η,
      (SCAn.Poisson.hcD P.G (fun _ => lamc d) (pn.unmSite j) (Hid2.spin K X.toV2 η) : ℂ) *
        pn.unmCoef u j η ∂(Hid2.muPhi2 K P X.toV2) = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    exact unmatched_physical_integral_zero hPV hd K hK P X.toV2 hℓ (pn.unmSite j) (hz j hj)
      (pn.unmCoef u j) (hic u j hj) (hact u j hj) (htog u j hj)
  have hazero : ∑ j ∈ pn.auxTerms, ∫ η,
      (Hid2.phases K X.toV2 η (pn.auxEdge j) - 1) * pn.auxCoef u j η
        ∂(Hid2.muPhi2 K P X.toV2) = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    exact unmatched_aux_integral_zero hPV K hK P X (pn.auxEdge j)
      (pn.auxCoef u j) (hia u j hj) (hphase u j hj)
  rw [hpzero, hazero, add_zero]

end CritFPTAS.SC.KID
