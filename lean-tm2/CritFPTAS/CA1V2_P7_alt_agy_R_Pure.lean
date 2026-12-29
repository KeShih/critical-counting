import CritFPTAS.CA1V2_P7K_S5a
import CritFPTAS.CA1V2_P7K_S6_a
import CritFPTAS.CA1V2_P7K_S6_b
import CritFPTAS.CA1V2_P7K_S6_c
import CritFPTAS.CA1V2_P7K_S6_d
import CritFPTAS.CA1V2_P7K_S6_e
import CritFPTAS.CA1V2_P7_alt_agy_FilterGeom
import CritFPTAS.CA1V2_P7_alt_agy_TreeLoc

/-!
# CA-1 v2, P7 (altAgy, R). Pure `(σ, s, u, φ)` evaluation, `condE` disintegration, and fibre collapse

Provides the shared engine for both unconditional `Step4` and `Step6g` (`K10Assembly`):
1. `redrawK_sum_one` and `condE_of_pure`: eliminates `Hid2.redrawK`, `Hid2.act x.P`, `ω`, `θ`
   whenever an integrand agrees on `S6.onSupport` with a bounded measurable function of `(s, u, φ)`.
2. `capDet`, `matrixW_embed0`, `coord_inj`, `stoppedProb_sum_one`, `stoppedProb_congr`.
3. `preL_row_geom`: every row of `eL ∈ S6.preL` of a residual grouping has valid `D6.index`,
   `D6.physical`, `D4.slotRoot`, `recombinable`, `z4Geom`, `1 ≤ pos < x.t`, and `alt = none`.
4. `pureOutput`, `pureOutZ`, `pureVal`, `z4Val_eq_pureVal`, `pureVal_bm`, `condE_z4Val_eq_pure`.
5. `slotProduct_lab`, `rowFaces_labInc`, `declarations_lab`, `covered_lab`,
   `uncov_pre_eq_fiberwise`, `uncov_fibre_eq_pure`.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P7.R.altAgy

open Finset MeasureTheory AH ReadoutAsm CA2 SC.Phi SC.Words D8 P7K P7K.S6 P7.Regularity
open ConcreteC (vEnc vDec)
open CritFPTAS.CA1V2J.P7.altAgy (plan_g_ge2 word_clean clean_slot_full slotRoot_adj group_block_origin)

set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-! ## Section 1. Eliminating `Hid2.redrawK` from `P7K.condE` -/

section PureCondE

variable {d : ℕ} (L : Plan d) (p : Par) (x : Instc d)

/-- `Hid2.redrawK x.P A σ` is a probability mass function on `Finset x.V` whenever
`σ ∈ indepSets x.P.G x.P.S` (for ANY subset `A`, regardless of `Hid2.act` vs `actGS`). -/
theorem redrawK_sum_one (hd : 2 ≤ d) (A : Finset x.V) {σ : Finset x.V}
    (hσ : σ ∈ indepSets x.P.G x.P.S) :
    ∑ σ' : Finset x.V, Hid2.redrawK x.P A σ σ' = 1 := by
  let S_red := (indepSets x.P.G x.P.S).filter fun τ => τ \ A = σ \ A
  have hmem : σ ∈ S_red := Finset.mem_filter.mpr ⟨hσ, rfl⟩
  have hZpos : 0 < ∑ τ ∈ S_red, gibbsW x.P τ :=
    Finset.sum_pos' (fun τ _ => le_of_lt (N2.gibbsW_pos x.P hd τ)) ⟨σ, hmem, N2.gibbsW_pos x.P hd σ⟩
  have hZne : (∑ τ ∈ S_red, gibbsW x.P τ) ≠ 0 := ne_of_gt hZpos
  unfold Hid2.redrawK
  have hsum : ∀ σ' : Finset x.V,
      (if σ' ∈ indepSets x.P.G x.P.S ∧ σ' \ A = σ \ A then
        gibbsW x.P σ' / ∑ τ ∈ S_red, gibbsW x.P τ else 0) =
      if σ' ∈ S_red then gibbsW x.P σ' / ∑ τ ∈ S_red, gibbsW x.P τ else 0 := fun σ' =>
    if_congr (Finset.mem_filter (s := indepSets x.P.G x.P.S) (p := fun τ => τ \ A = σ \ A) (a := σ')).symm rfl rfl
  rw [Finset.sum_congr rfl fun σ' _ => hsum σ', Finset.sum_ite_mem, Finset.univ_inter, ← Finset.sum_div]
  exact div_self hZne

/-- **Pure `condE` disintegration**: if `φ : D6.Sample L p x → ℂ` agrees with a bounded
measurable function `G s u φp` on `z.1 = σ` and `S6.onSupport L p x (embed0 z)`, then
`condE σ φ = ∫ u ∂cubeLaw, ∫ φp ∂phaseLaw, ∑ s, statusLaw u s * G s u φp`. -/
theorem condE_of_pure (hd : 2 ≤ d) (hK : (D6.Grid L p x).Ok)
    {σ : Finset x.V} (hσ : σ ∈ indepSets x.P.G x.P.S)
    (φ : D6.Sample L p x → ℂ)
    (G : ((D6.hidden x L p).toV2.St → Bool) → (D8.Dart x → ℝ) → (D8.Dart x → ℝ) → ℂ)
    (hGm : ∀ s, Measurable fun up : (D8.Dart x → ℝ) × (D8.Dart x → ℝ) => G s up.1 up.2)
    (hGb : ∃ C : ℝ, ∀ s u φp, ‖G s u φp‖ ≤ C)
    (heq : ∀ z : D6.Sample L p x, z.1 = σ → S6.onSupport L p x (S6.embed0 L p x z) →
      φ z = G z.2.2.1 z.2.2.2.2.1 z.2.2.2.2.2.1) :
    P7K.condE (L := L) (p := p) (x := x) σ φ =
      ∫ u : D8.Dart x → ℝ, ∫ φp : D8.Dart x → ℝ,
        (∑ s : (D6.hidden x L p).toV2.St → Bool,
          (Hid2.statusLaw (D6.Grid L p x).hProm (D6.hidden x L p).toV2.stDart u s : ℂ) * G s u φp)
      ∂Hid2.phaseLaw ∂Hid2.cubeLaw := by
  classical
  let K := D6.Grid L p x
  let X := (D6.hidden x L p).toV2
  obtain ⟨C, hC⟩ := hGb
  have hC0 : 0 ≤ max C 0 := le_max_right _ _
  have hC' : ∀ s u φp, ‖G s u φp‖ ≤ max C 0 := fun s u φp => (hC s u φp).trans (le_max_left _ _)
  have hh01 : ∀ t, 0 ≤ K.hProm t ∧ K.hProm t ≤ 1 := hK.2.2.2.2.2.2.2.1
  have hhm : Measurable K.hProm := (hK.2.2.2.2.2.2.1 0).continuous.measurable
  have hunit : IsProbabilityMeasure Hid2.unitLaw := N2.unitLaw_prob
  have hph1 : IsProbabilityMeasure Hid2.phaseLaw1 := N2.phaseLaw1_prob
  have hth1 : IsProbabilityMeasure (Hid2.thLaw1 K) := N2.thLaw1_prob K hK
  have hcube : IsProbabilityMeasure (Hid2.cubeLaw (V := x.V)) := by unfold Hid2.cubeLaw; infer_instance
  have hphase : IsProbabilityMeasure (Hid2.phaseLaw (V := x.V)) := by unfold Hid2.phaseLaw; infer_instance
  have hth : IsProbabilityMeasure (Hid2.thLaw K X.St) := by unfold Hid2.thLaw; infer_instance
  obtain ⟨hz0, hz1, -⟩ :=
    SC.Z12.z12_law hK.2.2.2.2.1 hK.2.2.2.2.2.1 (Hid2.JA X) (Hid2.ℓA X) (fun _ => le_max_left 1 _)
  have hst_nn : ∀ u s, 0 ≤ Hid2.statusLaw K.hProm X.stDart u s := fun u s => by
    unfold Hid2.statusLaw
    refine Finset.prod_nonneg fun st _ => ?_
    cases s st <;> simp only [↓reduceIte, Bool.false_eq_true]
    · linarith [(hh01 (u (X.stDart st))).2]
    · exact (hh01 (u (X.stDart st))).1
  have hst_le1 : ∀ u s, Hid2.statusLaw K.hProm X.stDart u s ≤ 1 := fun u s => by
    unfold Hid2.statusLaw
    refine Finset.prod_le_one₀ (fun st _ => ?_) (fun st _ => ?_)
    · cases s st <;> simp only [↓reduceIte, Bool.false_eq_true]
      · linarith [(hh01 (u (X.stDart st))).2]
      · exact (hh01 (u (X.stDart st))).1
    · cases s st <;> simp only [↓reduceIte, Bool.false_eq_true]
      · linarith [(hh01 (u (X.stDart st))).1]
      · exact (hh01 (u (X.stDart st))).2
  have hred_nn : ∀ u σ', 0 ≤ Hid2.redrawK (D7.PS x) (Hid2.act (D7.PS x) K.hProm u) σ σ' := fun u σ' => by
    rw [D7.redrawK_PS]
    unfold Hid2.redrawK
    split_ifs
    · exact div_nonneg (le_of_lt (N2.gibbsW_pos x.P hd σ'))
        (Finset.sum_nonneg fun τ _ => le_of_lt (N2.gibbsW_pos x.P hd τ))
    · exact le_rfl
  have hred_le1 : ∀ u σ', Hid2.redrawK (D7.PS x) (Hid2.act (D7.PS x) K.hProm u) σ σ' ≤ 1 := fun u σ' => by
    have hsum1 := redrawK_sum_one x hd (Hid2.act (D7.PS x) K.hProm u) hσ
    calc Hid2.redrawK (D7.PS x) (Hid2.act (D7.PS x) K.hProm u) σ σ'
        = Hid2.redrawK x.P (Hid2.act (D7.PS x) K.hProm u) σ σ' := by rw [D7.redrawK_PS]
      _ ≤ ∑ τ : Finset x.V, Hid2.redrawK x.P (Hid2.act (D7.PS x) K.hProm u) σ τ :=
          Finset.single_le_sum (fun τ _ => by rw [← D7.redrawK_PS]; exact hred_nn u τ) (Finset.mem_univ σ')
      _ = 1 := hsum1
  have hact_m : Measurable (fun u : D8.Dart x → ℝ => Hid2.act (D7.PS x) K.hProm u) := by
    intro s _
    rw [show (fun u : D8.Dart x → ℝ => Hid2.act (D7.PS x) K.hProm u) ⁻¹' s =
        ⋃ A ∈ s, (fun u : D8.Dart x → ℝ => Hid2.act (D7.PS x) K.hProm u) ⁻¹' ({A} : Set (Finset x.V)) by
      ext u; simp]
    refine MeasurableSet.biUnion (Set.to_countable s) fun A _ => ?_
    have : (fun u : D8.Dart x → ℝ => Hid2.act (D7.PS x) K.hProm u) ⁻¹' ({A} : Set (Finset x.V)) =
        ⋂ v : x.V, if v ∈ A then {u | v ∈ Hid2.act (D7.PS x) K.hProm u}
          else {u | v ∉ Hid2.act (D7.PS x) K.hProm u} := by
      ext u
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Finset.ext_iff, Set.mem_iInter]
      exact forall_congr' fun v => by split_ifs with hv <;> simp [hv]
    rw [this]
    refine MeasurableSet.iInter fun v => ?_
    have hv_m : MeasurableSet {u : D8.Dart x → ℝ | v ∈ Hid2.act (D7.PS x) K.hProm u} := by
      have : {u : D8.Dart x → ℝ | v ∈ Hid2.act (D7.PS x) K.hProm u} =
          ⋂ v₁ ∈ (D7.PS x).G.neighborFinset v,
            ({u : D8.Dart x → ℝ | K.hProm (u (v, v₁)) = 1} ∩
             {u : D8.Dart x → ℝ | K.hProm (u (v₁, v)) = 0}) := by
        ext u; simp [Hid2.act]
      rw [this]
      exact Finset.measurableSet_biInter _ fun v₁ _ =>
        ((hhm.comp (measurable_pi_apply (v, v₁))) (measurableSet_singleton (1 : ℝ))).inter
          ((hhm.comp (measurable_pi_apply (v₁, v))) (measurableSet_singleton (0 : ℝ)))
    split_ifs <;> [exact hv_m; exact hv_m.compl]
  have hst_m : ∀ s, Measurable (fun u : D8.Dart x → ℝ => Hid2.statusLaw K.hProm X.stDart u s) := fun s => by
    unfold Hid2.statusLaw
    refine Finset.measurable_prod _ fun st _ => ?_
    cases s st
    · exact measurable_const.sub (hhm.comp (measurable_pi_apply (X.stDart st)))
    · exact hhm.comp (measurable_pi_apply (X.stDart st))
  have hred_m : ∀ σ', Measurable (fun u : D8.Dart x → ℝ =>
      Hid2.redrawK (D7.PS x) (Hid2.act (D7.PS x) K.hProm u) σ σ') := fun σ' =>
    (measurable_of_finite (fun A : Finset x.V => Hid2.redrawK (D7.PS x) A σ σ')).comp hact_m
  let wDens : Finset x.V → (X.St → Bool) → Hid2.Cont x.V X.St → ℝ := fun σ' s c =>
    Hid2.statusLaw K.hProm X.stDart c.1 s * Hid2.redrawK (D7.PS x) (Hid2.act (D7.PS x) K.hProm c.1) σ σ'
  have hdens_eq : ∀ σ' s, N2.dens K (D7.PS x) X σ σ' s = fun c => ENNReal.ofReal (wDens σ' s c) := fun _ _ => rfl
  have hw_m : ∀ σ' s, Measurable (wDens σ' s) := fun σ' s =>
    ((hst_m s).comp measurable_fst).mul ((hred_m σ').comp measurable_fst)
  have hw_nn : ∀ σ' s c, 0 ≤ wDens σ' s c := fun σ' s c => mul_nonneg (hst_nn c.1 s) (hred_nn c.1 σ')
  have hw_le1 : ∀ σ' s c, wDens σ' s c ≤ 1 := fun σ' s c =>
    mul_le_one₀ (hst_le1 c.1 s) (hred_nn c.1 σ') (hred_le1 c.1 σ')
  have hterm : ∀ σ' s ω,
      ∫ c, φ (N2.mkH K X σ σ' s ω c) ∂N2.nuD K (D7.PS x) X σ σ' s =
        ∫ u : D8.Dart x → ℝ, ∫ φp : D8.Dart x → ℝ,
          (Hid2.redrawK (D7.PS x) (Hid2.act (D7.PS x) K.hProm u) σ σ' : ℂ) *
            ((Hid2.statusLaw K.hProm X.stDart u s : ℂ) * G s u φp)
        ∂Hid2.phaseLaw ∂Hid2.cubeLaw := by
    intro σ' s ω
    unfold N2.nuD
    rw [hdens_eq]
    have hwd_m : Measurable (fun c : Hid2.Cont x.V X.St => ENNReal.ofReal (wDens σ' s c)) :=
      ENNReal.measurable_ofReal.comp (hw_m σ' s)
    rw [integral_withDensity_eq_integral_toReal_smul hwd_m (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    have hpt : ∀ c : Hid2.Cont x.V X.St,
        (ENNReal.ofReal (wDens σ' s c)).toReal • φ (N2.mkH K X σ σ' s ω c) =
        (wDens σ' s c : ℂ) * G s c.1 c.2.1 := by
      intro c
      rw [ENNReal.toReal_ofReal (hw_nn σ' s c), Complex.real_smul]
      by_cases hw0 : wDens σ' s c = 0
      · simp [hw0]
      · have hw_pos : 0 < wDens σ' s c := lt_of_le_of_ne (hw_nn σ' s c) (Ne.symm hw0)
        have hst_pos : 0 < Hid2.statusLaw K.hProm X.stDart c.1 s := by
          by_contra hle; push Not at hle
          have h0 : Hid2.statusLaw K.hProm X.stDart c.1 s = 0 := le_antisymm hle (hst_nn c.1 s)
          exact hw0 (by simp [wDens, h0])
        have hred_pos : 0 < Hid2.redrawK (D7.PS x) (Hid2.act (D7.PS x) K.hProm c.1) σ σ' := by
          by_contra hle; push Not at hle
          have h0 : Hid2.redrawK (D7.PS x) (Hid2.act (D7.PS x) K.hProm c.1) σ σ' = 0 := le_antisymm hle (hred_nn c.1 σ')
          exact hw0 (by simp [wDens, h0])
        have hσ' : σ' ∈ indepSets x.P.G x.P.S := by
          by_contra hno
          have h0 : Hid2.redrawK (D7.PS x) (Hid2.act (D7.PS x) K.hProm c.1) σ σ' = 0 := by
            rw [D7.redrawK_PS]; unfold Hid2.redrawK; simp [hno]
          linarith
        have hsupp : S6.onSupport L p x (S6.embed0 L p x (N2.mkH K X σ σ' s ω c)) :=
          ⟨hσ, hσ', hst_pos, hred_pos⟩
        rw [heq (N2.mkH K X σ σ' s ω c) rfl hsupp]
        rfl
    simp_rw [hpt]
    let F_c : Hid2.Cont x.V X.St → ℂ := fun c => (wDens σ' s c : ℂ) * G s c.1 c.2.1
    have hF_int : Integrable F_c (Hid2.cubeLaw.prod (Hid2.phaseLaw.prod (Hid2.thLaw K X.St))) := by
      refine Integrable.of_bound ?_ (max C 0) (ae_of_all _ fun c => ?_)
      · exact ((Complex.continuous_ofReal.measurable.comp (hw_m σ' s)).mul
          ((hGm s).comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd)))).aestronglyMeasurable
      · simp only [F_c, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hw_nn σ' s c)]
        calc wDens σ' s c * ‖G s c.1 c.2.1‖ ≤ 1 * max C 0 :=
              mul_le_mul (hw_le1 σ' s c) (hC' s c.1 c.2.1) (norm_nonneg _) zero_le_one
          _ = max C 0 := one_mul _
    change ∫ c, F_c c ∂(Hid2.cubeLaw.prod (Hid2.phaseLaw.prod (Hid2.thLaw K X.St))) = _
    rw [integral_prod F_c hF_int]
    refine integral_congr_ae (ae_of_all _ fun u => ?_)
    have hinner : Integrable (fun y : (D8.Dart x → ℝ) × (X.St → ℝ) =>
        (wDens σ' s (u, y) : ℂ) * G s u y.1) (Hid2.phaseLaw.prod (Hid2.thLaw K X.St)) := by
      refine Integrable.of_bound ?_ (max C 0) (ae_of_all _ fun y => ?_)
      · change AEStronglyMeasurable (fun y : (D8.Dart x → ℝ) × (X.St → ℝ) =>
          (wDens σ' s (u, (fun _ => 0, fun _ => 0)) : ℂ) * G s u y.1) _
        exact (measurable_const.mul ((hGm s).comp (measurable_const.prodMk measurable_fst))).aestronglyMeasurable
      · simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hw_nn σ' s (u, y))]
        calc wDens σ' s (u, y) * ‖G s u y.1‖ ≤ 1 * max C 0 :=
              mul_le_mul (hw_le1 σ' s (u, y)) (hC' s u y.1) (norm_nonneg _) zero_le_one
          _ = max C 0 := one_mul _
    change ∫ y : (D8.Dart x → ℝ) × (X.St → ℝ), (wDens σ' s (u, y) : ℂ) * G s u y.1
      ∂(Hid2.phaseLaw.prod (Hid2.thLaw K X.St)) = _
    rw [integral_prod _ hinner]
    refine integral_congr_ae (ae_of_all _ fun φp => ?_)
    change ∫ _ : X.St → ℝ, (wDens σ' s (u, (fun _ => 0, fun _ => 0)) : ℂ) * G s u φp ∂Hid2.thLaw K X.St = _
    rw [integral_const, probReal_univ, one_smul]
    simp only [wDens, Complex.ofReal_mul]
    ring
  have hH_int : ∀ σ' s, Integrable (fun up : (D8.Dart x → ℝ) × (D8.Dart x → ℝ) =>
      (Hid2.redrawK (D7.PS x) (Hid2.act (D7.PS x) K.hProm up.1) σ σ' : ℂ) *
        ((Hid2.statusLaw K.hProm X.stDart up.1 s : ℂ) * G s up.1 up.2))
      (Hid2.cubeLaw.prod Hid2.phaseLaw) := by
    intro σ' s
    refine Integrable.of_bound ?_ (max C 0) (ae_of_all _ fun up => ?_)
    · exact ((Complex.continuous_ofReal.measurable.comp ((hred_m σ').comp measurable_fst)).mul
        ((Complex.continuous_ofReal.measurable.comp ((hst_m s).comp measurable_fst)).mul
          (hGm s))).aestronglyMeasurable
    · simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (hred_nn up.1 σ'), abs_of_nonneg (hst_nn up.1 s)]
      calc Hid2.redrawK (D7.PS x) (Hid2.act (D7.PS x) K.hProm up.1) σ σ' *
            (Hid2.statusLaw K.hProm X.stDart up.1 s * ‖G s up.1 up.2‖)
          ≤ 1 * (1 * max C 0) := mul_le_mul (hred_le1 up.1 σ')
            (mul_le_mul (hst_le1 up.1 s) (hC' s up.1 up.2) (norm_nonneg _) zero_le_one)
            (mul_nonneg (hst_nn up.1 s) (norm_nonneg _)) zero_le_one
        _ = max C 0 := by ring
  have hinner_ph : ∀ σ' s u, Integrable (fun φp : D8.Dart x → ℝ =>
      (Hid2.redrawK (D7.PS x) (Hid2.act (D7.PS x) K.hProm u) σ σ' : ℂ) *
        ((Hid2.statusLaw K.hProm X.stDart u s : ℂ) * G s u φp)) Hid2.phaseLaw := by
    intro σ' s u
    refine Integrable.of_bound ?_ (max C 0) (ae_of_all _ fun φp => ?_)
    · exact (measurable_const.mul (measurable_const.mul
        ((hGm s).comp (measurable_const.prodMk measurable_id)))).aestronglyMeasurable
    · simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (hred_nn u σ'), abs_of_nonneg (hst_nn u s)]
      calc Hid2.redrawK (D7.PS x) (Hid2.act (D7.PS x) K.hProm u) σ σ' *
            (Hid2.statusLaw K.hProm X.stDart u s * ‖G s u φp‖)
          ≤ 1 * (1 * max C 0) := mul_le_mul (hred_le1 u σ')
            (mul_le_mul (hst_le1 u s) (hC' s u φp) (norm_nonneg _) zero_le_one)
            (mul_nonneg (hst_nn u s) (norm_nonneg _)) zero_le_one
        _ = max C 0 := by ring
  unfold P7K.condE
  change ∑ σ' : Finset x.V, ∑ s : X.St → Bool, ∑ ω : Hid2.Z12Om K X,
      (Hid2.z12Law K X ω : ℂ) * ∫ c, φ (N2.mkH K X σ σ' s ω c) ∂N2.nuD K (D7.PS x) X σ σ' s = _
  simp_rw [hterm, ← Finset.sum_mul]
  have hz1' : ∑ ω : Hid2.Z12Om K X, Hid2.z12Law K X ω = 1 := hz1
  have hz1c : (∑ ω : Hid2.Z12Om K X, (Hid2.z12Law K X ω : ℂ)) = 1 := by
    rw [← Complex.ofReal_sum, hz1', Complex.ofReal_one]
  simp_rw [hz1c, one_mul]
  have h_int_u : ∀ σ' s, Integrable (fun u : D8.Dart x → ℝ => ∫ φp : D8.Dart x → ℝ,
      (Hid2.redrawK (D7.PS x) (Hid2.act (D7.PS x) K.hProm u) σ σ' : ℂ) *
        ((Hid2.statusLaw K.hProm X.stDart u s : ℂ) * G s u φp) ∂Hid2.phaseLaw) Hid2.cubeLaw :=
    fun σ' s => (hH_int σ' s).integral_prod_left
  simp_rw [← integral_finsetSum univ fun s _ => h_int_u _ s]
  rw [← integral_finsetSum univ fun σ' _ => integrable_finsetSum univ fun s _ => h_int_u σ' s]
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  simp_rw [← integral_finsetSum univ fun s _ => hinner_ph _ s u]
  rw [← integral_finsetSum univ fun σ' _ => integrable_finsetSum univ fun s _ => hinner_ph σ' s u]
  refine integral_congr_ae (ae_of_all _ fun φp => ?_)
  have hsum_red : (∑ σ' : Finset x.V, (Hid2.redrawK (D7.PS x) (Hid2.act (D7.PS x) K.hProm u) σ σ' : ℂ)) = 1 := by
    rw [← Complex.ofReal_sum]
    simp_rw [D7.redrawK_PS]
    rw [redrawK_sum_one x hd _ hσ, Complex.ofReal_one]
  simp_rw [← Finset.mul_sum, ← Finset.sum_mul, hsum_red, one_mul]
  rfl

end PureCondE

/-! ## Section 2. Deterministic cap, matrix weights at `embed0`, and `stoppedProb` -/

section DetHelpers

variable {d m : ℕ}

private theorem vEnc_inj (x : Instc d) : Function.Injective (vEnc : x.V → ℕ) := fun a b h =>
  (Fintype.equivFin x.V).injective (Fin.ext h)

private theorem sideSlot_ne {n : ℕ} (J : Fin n) (l : Fin (n - 1)) : D2.sideSlot J l ≠ J := by
  cases n with
  | zero => exact J.elim0
  | succ m => exact Fin.succAbove_ne J l

/-- Deterministic depth cap of a slot index (identical to `S6.capAt`, independent of `η`). -/
def capDet (L : Plan d) (x : Instc d) (w : Word d x.t) (i : D6.Index d x.t) : ℕ :=
  Geo3.rhoN4 x.P.GS (D6.vertex x w)
    (SCTransport.rIdx d (D6.weight x w i (D6.physical x w i)))
    L.Cm L.Cp x.t (((D6.physical x w i).map Prod.fst).getD i.st)

theorem capAt_eq_capDet (L : Plan d) (p : Par) (x : Instc d) (w : Word d x.t)
    (η : Ω L p x) (i : D6.Index d x.t) :
    S6.capAt L p x w η i = capDet L x w i := rfl

private theorem capH_ge_one {C : ℕ} (hC : 1 ≤ C) (a : ℕ∞) :
    (1 : ℕ∞) ≤ Probe3LEVELS.capH C a := by
  unfold Probe3LEVELS.capH
  calc (1 : ℕ∞) = (1 : ℕ∞) * 1 := by simp
    _ ≤ (C : ℕ∞) * (1 + a) := mul_le_mul' (by exact_mod_cast hC) le_self_add

theorem capDet_pos_of_weight_ne_one (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
    (x : Instc d) (w : Word d x.t) {i : D6.Index d x.t} {j : ℕ} {s₀ : Fin d} {u₀ : x.V}
    (hphys : D6.physical x w i = some (j, s₀))
    (hroot : D4.slotRoot x w j s₀ = some u₀)
    (hw1 : D6.weight x w i (some (j, s₀)) ≠ 1) :
    1 ≤ capDet (plan hd Q ε h) x w i := by
  have hV0_pos : 0 < D6.originalWeight x u₀ :=
    SCCutsPre.V0c_pos hd x.V x.P.GS x.P.GS_degree_le u₀
  have hV0_le1 : D6.originalWeight x u₀ ≤ 1 := by
    unfold D6.originalWeight SCCutsPre.V0c SCTransport.V0
    exact min_le_left _ _
  have hW_pos : 0 < D6.weight x w i (some (j, s₀)) := by
    unfold D6.weight
    dsimp only
    rw [hroot]
    dsimp only
    cases i with
    | inr _ => exact hV0_pos
    | inl _ => exact lt_min zero_lt_one (add_pos_of_pos_of_nonneg hV0_pos (D6.markSum_nonneg x w _ _))
  have hW_le1 : D6.weight x w i (some (j, s₀)) ≤ 1 := by
    unfold D6.weight
    dsimp only
    rw [hroot]
    dsimp only
    cases i with
    | inr _ => exact hV0_le1
    | inl _ => exact min_le_left _ _
  have hW_lt1 : D6.weight x w i (some (j, s₀)) < 1 := lt_of_le_of_ne hW_le1 hw1
  have h1_lt : (1 : ℝ) < 1 / D6.weight x w i (some (j, s₀)) := (one_lt_div hW_pos).mpr hW_lt1
  have hd_gt1 : (1 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 1 < d)
  have hlog_pos : 0 < Real.logb (d : ℝ) (1 / D6.weight x w i (some (j, s₀))) :=
    Real.logb_pos hd_gt1 h1_lt
  have hR_ge1 : 1 ≤ SCTransport.rIdx d (D6.weight x w i (D6.physical x w i)) := by
    rw [hphys]
    exact Nat.ceil_pos.mpr hlog_pos
  have hCm : 1 ≤ (plan hd Q ε h).Cm := by change 1 ≤ ConcreteCA1.L.CmT; decide
  have hCp : 1 ≤ (plan hd Q ε h).Cp := le_trans (by decide : 1 ≤ 97) (D0.cap_ge hd ε)
  unfold capDet Geo3.rhoN4 Probe3LEVELS.rhoCap
  set R := SCTransport.rIdx d (D6.weight x w i (D6.physical x w i))
  set H := Geo3.capHi x.P.GS (D6.vertex x w) (plan hd Q ε h).Cm
    (((D6.physical x w i).map Prod.fst).getD i.st)
  set F := Geo3.capFi x.P.GS (D6.vertex x w) (plan hd Q ε h).Cp x.t
    (((D6.physical x w i).map Prod.fst).getD i.st)
  have hH1 : (1 : ℕ∞) ≤ H := capH_ge_one hCm _
  have hF1 : (1 : ℕ∞) ≤ F := capH_ge_one hCp _
  have hR1 : (1 : ℕ∞) ≤ (R : ℕ∞) := by exact_mod_cast hR_ge1
  have hmin_ge1 : (1 : ℕ∞) ≤ min (R : ℕ∞) (min H F) := le_min hR1 (le_min hH1 hF1)
  have hmin_ne_top : min (R : ℕ∞) (min H F) ≠ ⊤ :=
    ne_top_of_le_ne_top (ENat.natCast_ne_top R) (min_le_left _ _)
  cases hm : min (R : ℕ∞) (min H F) with
  | top => exact absurd hm hmin_ne_top
  | coe k =>
    rw [hm] at hmin_ge1
    simpa using (Nat.cast_le (α := ℕ∞)).mp hmin_ge1

/-- Every dart's matrix collision address belongs to `(D6.hidden x L p).toV2.Ard`. -/
theorem dart_addr_mem_Ard (L : Plan d) (p : Par) (x : Instc d) (q : D8.Dart x) :
    Nat.pair (vEnc q.1) (Nat.pair (vEnc q.2 + 1) 2) ∈ (D6.hidden x L p).toV2.Ard := by
  change Nat.pair (vEnc q.1) (Nat.pair (vEnc q.2 + 1) 2) ∈ D6.addresses x (horizon L p x)
  unfold D6.addresses
  refine mem_biUnion.mpr ⟨q.1, mem_univ _, mem_biUnion.mpr ⟨vEnc q.2 + 1, mem_Icc.mpr ⟨by omega, ?_⟩,
    mem_image.mpr ⟨2, mem_range.mpr ?_, rfl⟩⟩⟩
  · have hlt : vEnc q.2 < Fintype.card x.V := (Fintype.equivFin x.V q.2).isLt
    have hcard : Fintype.card x.V ≤ horizon L p x :=
      le_trans (le_max_right _ _) (le_max_left _ _)
    omega
  · have hc4 : 4 ≤ ConcreteCA1.L.codeAT d := by
      unfold ConcreteCA1.L.codeAT; rw [sq]; nlinarith
    have hpow : 4 ≤ ConcreteCA1.L.codeAT d ^ (vEnc q.2 + 1) :=
      calc 4 ≤ ConcreteCA1.L.codeAT d := hc4
        _ = ConcreteCA1.L.codeAT d ^ 1 := (pow_one _).symm
        _ ≤ ConcreteCA1.L.codeAT d ^ (vEnc q.2 + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    omega

/-- At the initial tail `S6.embed0`, `D8.matrixW` is identically `2`. -/
theorem matrixW_embed0 (L : Plan d) (p : Par) (x : Instc d) (z : D6.Sample L p x) (q : D8.Dart x) :
    D8.matrixW L p x (S6.embed0 L p x z) q = 2 := by
  unfold D8.matrixW
  rw [dif_pos (dart_addr_mem_Ard L p x q)]
  simp [D7.W, D7.collisions, S6.embed0, P7.embed, P7.Matrix.initial, wV, AH.unitRoot]

theorem coord_eq_some (L : Plan d) (p : Par) (x : Instc d) (q : D8.Dart x) :
    P7.Matrix.coord L p x q =
      some (.inr (.inr (.inl ⟨Nat.pair (vEnc q.1) (Nat.pair (vEnc q.2 + 1) 2),
        dart_addr_mem_Ard L p x q⟩))) := by
  unfold P7.Matrix.coord
  rw [dif_pos (dart_addr_mem_Ard L p x q)]

theorem coord_inj (L : Plan d) (p : Par) (x : Instc d) :
    Function.Injective (P7.Matrix.coord L p x) := by
  intro q₁ q₂ h
  rw [coord_eq_some, coord_eq_some] at h
  have h1 := Sum.inl.inj (Sum.inr.inj (Sum.inr.inj (Option.some.inj h)))
  have h2 : Nat.pair (vEnc q₁.1) (Nat.pair (vEnc q₁.2 + 1) 2) =
      Nat.pair (vEnc q₂.1) (Nat.pair (vEnc q₂.2 + 1) 2) :=
    congrArg Subtype.val h1
  obtain ⟨ha, hb⟩ := Nat.pair_eq_pair.mp h2
  have hb' : vEnc q₁.2 = vEnc q₂.2 := by have := (Nat.pair_eq_pair.mp hb).1; omega
  exact Prod.ext (vEnc_inj x ha) (vEnc_inj x hb')

/-- The deterministic stopping-mask distribution `D8.stoppedProb` sums to `1`. -/
theorem stoppedProb_sum_one (L : Plan d) (x : Instc d) (a : D8.Request x) (D : D8.Labels x) :
    ∑ B ∈ (D8.roots L x a).powerset, (D8.stoppedProb L x a D B : ℂ) = 1 := by
  rw [← Complex.ofReal_sum]
  suffices h : ∑ B ∈ (D8.roots L x a).powerset, D8.stoppedProb L x a D B = 1 by
    rw [h, Complex.ofReal_one]
  have hpt : ∀ B ∈ (D8.roots L x a).powerset,
      D8.stoppedProb L x a D B =
        (∏ z ∈ B, SCShort.thCDF L.block.thDens (∑ j ∈ D, D8.massAt L x a z j)) *
        (∏ z ∈ D8.roots L x a \ B, SCShort.thTail L.block.thDens (∑ j ∈ D, D8.massAt L x a z j)) := by
    intro B hB
    have hsub := Finset.mem_powerset.mp hB
    unfold D8.stoppedProb
    dsimp only
    rw [Finset.prod_ite, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hsub,
      Finset.filter_notMem_eq_sdiff]
  rw [Finset.sum_congr rfl hpt, ← Finset.prod_add
    (fun z => SCShort.thCDF L.block.thDens (∑ j ∈ D, D8.massAt L x a z j))
    (fun z => SCShort.thTail L.block.thDens (∑ j ∈ D, D8.massAt L x a z j))
    (D8.roots L x a)]
  exact Finset.prod_eq_one fun z _ => by unfold SCShort.thTail; ring

/-- `D8.stoppedProb` depends on `a` only through `path`, `idx`, `rho`, `pos`, and `exempt`. -/
theorem stoppedProb_congr (L : Plan d) (x : Instc d) {a₁ a₂ : D8.Request x} (D : D8.Labels x)
    (hpath : a₁.path = a₂.path) (hidx : a₁.idx = a₂.idx) (hrho : a₁.inc.1.rho = a₂.inc.1.rho)
    (hpos : a₁.inc.1.pos = a₂.inc.1.pos) (hex : D8.exempt x a₁ = D8.exempt x a₂) :
    D8.roots L x a₁ = D8.roots L x a₂ ∧
    (D8.possible L x a₁ ↔ D8.possible L x a₂) ∧
    (∀ B, D8.stopped L x a₁ B = D8.stopped L x a₂ B) ∧
    (∀ B, D8.stoppedProb L x a₁ D B = D8.stoppedProb L x a₂ D B) := by
  have htr : D8.tree x a₁ = D8.tree x a₂ := by unfold D8.tree; rw [hpath, hidx, hrho]
  have hr : D8.roots L x a₁ = D8.roots L x a₂ := by unfold D8.roots; rw [htr]
  have hwit : D8.witness L x a₁ = D8.witness L x a₂ := by
    funext z v; unfold D8.witness; rw [htr, hpath, hpos]
  have hp : D8.possible L x a₁ ↔ D8.possible L x a₂ := by unfold D8.possible; rw [htr, hpath, hwit]
  have hst : ∀ B, D8.stopped L x a₁ B = D8.stopped L x a₂ B := fun B => by unfold D8.stopped; rw [htr]
  have hmass : ∀ z j, D8.massAt L x a₁ z j = D8.massAt L x a₂ z j := fun z j => by
    unfold D8.massAt; rw [hex, htr, hwit]
  refine ⟨hr, hp, hst, fun B => ?_⟩
  unfold D8.stoppedProb
  rw [hr]
  refine Finset.prod_congr rfl fun z _ => ?_
  simp only [hmass]

end DetHelpers

/-! ## Section 3. Geometry of every row of `eL ∈ S6.preL` -/

section PreLGeom

variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d)
local notation "L₀" => (plan hd Q ε h)

theorem index_physical_dir {w : Word d x.t} {I : IRec2 d} {q : D4.Inc d} {s : Fin d}
    (hnm : q.2.nm = none) (hsl : q.1.slot = some s.val) (hpos : q.1.pos < x.t) :
    let i : D6.Index d x.t := .inr (⟨q.1.pos, by omega⟩, s)
    D6.index x I q = some i ∧ D6.physical x w i = some (q.1.pos, s) ∧
      S6.slotFin q.1 = some s := by
  intro i
  have hsf : S6.slotFin q.1 = some s := by unfold S6.slotFin; rw [hsl]; simp [s.isLt]
  refine ⟨?_, rfl, hsf⟩
  unfold D6.index
  rw [hsl, hnm]
  simp [D6.atFin, show q.1.pos < x.t + 1 by omega, s.isLt, i]

theorem index_physical_named {w : Word d x.t} (hw : x.P.live w) {I : IRec2 d} {q : D4.Inc d}
    {u : WWord d} {s : Fin d} {nm : TieName d}
    (hterm_s : I.base.term.s = u.s) (hterm_e : I.base.term.e = u.e)
    (hu_s1 : 1 ≤ u.s) (hu_le : u.e < x.t) (hclean : SCB25.cleanBare x.P w u.s u.e)
    (hpos_in : u.s ≤ q.1.pos ∧ q.1.pos ≤ u.e)
    (hsl : q.1.slot = some s.val) (hnm : q.2.nm = some nm)
    (hne_chron : s ≠ AH.N.RD8S.slotL (letterAt w ⟨q.1.pos, by omega⟩)) :
    ∃ i : D6.Index d x.t, D6.index x I q = some i ∧ D6.physical x w i = some (q.1.pos, s) ∧
      S6.slotFin q.1 = some s := by
  have hcl := clean_slot_full x w hw hu_s1 (by omega : u.e + 1 ≤ x.t) hclean (mem_Icc.mpr hpos_in)
  have hs_side : s ∈ D6.sides x w q.1.pos := hcl.2.2 s hne_chron
  have hrole_le : D4.roleNo nm.role ≤ 3 := by cases nm.role <;> decide
  have hrole_pos : 1 ≤ D4.roleNo nm.role := by cases nm.role <;> decide
  have hr_lt : D4.roleNo nm.role * (d + 2) + s.val < D0.roles d := by
    unfold D0.roles; have := s.isLt; nlinarith
  have hspan_eq : I.base.term.span = u.e + 1 - u.s := by
    change I.base.term.e + 1 - I.base.term.s = _; rw [hterm_s, hterm_e]
  have hs_lt1 : I.base.term.s < x.t + 1 := by rw [hterm_s]; omega
  have hsp_lt : I.base.term.span < x.t + 2 := by rw [hspan_eq]; omega
  have hoff_lt : q.1.pos - I.base.term.s < x.t + 2 + 1 := by rw [hterm_s]; omega
  let win : D6.Window d x.t :=
    (⟨I.base.term.s, hs_lt1⟩, ⟨I.base.term.span, hsp_lt⟩,
      ⟨q.1.pos - I.base.term.s, hoff_lt⟩, ⟨D4.roleNo nm.role * (d + 2) + s.val, hr_lt⟩)
  refine ⟨.inl win, ?_, ?_, ?_⟩
  · unfold D6.index
    rw [hsl, hnm]
    simp [D6.atFin, hs_lt1, hsp_lt, hoff_lt, hr_lt, win]
  · unfold D6.physical D6.request
    dsimp only [win]
    have hj_eq : I.base.term.s + (q.1.pos - I.base.term.s) = q.1.pos := by rw [hterm_s]; omega
    have hdiv : (D4.roleNo nm.role * (d + 2) + s.val) / (d + 2) = D4.roleNo nm.role := by
      have := s.isLt
      rw [mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), add_zero]
    have hmod : (D4.roleNo nm.role * (d + 2) + s.val) % (d + 2) = s.val := by
      have := s.isLt
      rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    rw [hj_eq, if_pos ⟨by omega, by rw [hterm_s, hspan_eq]; omega, by rw [hdiv]; omega⟩, hmod]
    simp [D6.atFin, s.isLt, Fin.eta, hs_side]
  · unfold S6.slotFin; rw [hsl]; simp [s.isLt]

theorem atSlotL_fields {w : Word d x.t} {wd i : ℕ} {name : Option (TieName d)} {s : Fin d}
    {q : D4.Inc d} (hq : q ∈ S6.atSlotL x w wd i name s) :
    q.1.pos = i ∧ q.1.slot = some s.val ∧ q.2.nm = name ∧ q.1.alt = none := by
  obtain ⟨lab, hlab, rfl⟩ := List.mem_map.mp hq
  rcases List.mem_cons.mp hlab with rfl | hlab
  · exact ⟨rfl, rfl, rfl, rfl⟩
  · unfold D4.outputs at hlab
    obtain ⟨path, -, hr⟩ := List.mem_flatMap.mp hlab
    simp only [List.mem_cons, List.mem_flatMap, List.mem_filterMap] at hr
    rcases hr with rfl | ⟨q0, -, rfl | ⟨⟨e0, test⟩, -, he⟩⟩
    · exact ⟨rfl, rfl, rfl, rfl⟩
    · exact ⟨rfl, rfl, rfl, rfl⟩
    · split at he
      · cases he
      · cases he; exact ⟨rfl, rfl, rfl, rfl⟩

theorem z4Geom_of_clean {w : Word d x.t} (hw : x.P.live w) {i : D6.Index d x.t}
    {j : ℕ} {s : Fin d} {u₀ : x.V}
    (hj1 : 1 ≤ j) (hjt : j < x.t)
    (hphys : D6.physical x w i = some (j, s))
    (hroot : D4.slotRoot x w j s = some u₀) :
    S6.z4Geom x w i j s u₀ (capDet L₀ x w i) := by
  have hadj : x.P.GS.Adj (D6.vertex x w j) u₀ := slotRoot_adj x w hw (le_of_lt hjt) hroot
  have hbp := SCB25.bare_path_props x.P w ((SC.KID.bare_path_simple x.P w).1 hw)
  have hpre : D6.previous x w j = none → D6.vertex x w j = x.P.root := by
    intro h0; unfold D6.previous at h0; simp [show j ≠ 0 by omega] at h0
  have hpre_adj : ∀ v', D6.previous x w j = some v' → x.P.G.Adj v' (D6.vertex x w j) := by
    intro v' hv'
    unfold D6.previous at hv'
    rw [if_neg (by omega)] at hv'
    cases hv'
    have hgs := hbp.2.1 (j - 1) (by omega)
    rw [show j - 1 + 1 = j by omega] at hgs
    exact hgs.1
  exact ⟨hadj, hpre, hpre_adj, fun hw1 =>
    capDet_pos_of_weight_ne_one hd Q ε h x w hphys hroot hw1⟩

/-- Every row of every `eL ∈ S6.preL` of a residual grouping has valid `D6.index`, `D6.physical`,
`D4.slotRoot`, `recombinable`, `z4Geom`, `1 ≤ pos < x.t`, and `alt = none`. -/
theorem preL_row_geom (hx : OK (L₀).K ε p x) {w : Word d x.t} (hw : x.P.live w)
    {r : Replay d x.t} (hr : r ∈ P7.residual L₀ p x w)
    {bs : List (D4.Block d)} (hbs : bs ∈ D4.group (L₀).block.g r r.work [])
    {eL : List (Part d x.t)}
    (heL : eL ∈ S6.preL L₀ p x w (bs.map (D4.restrictTo (L₀).block.g p.R r)))
    {a : P7.Entry d} (ha : a ∈ P7.ordered x eL) :
    ∃ (i : D6.Index d x.t) (s : Fin d) (u₀ : x.V),
      D6.index x a.1 a.2 = some i ∧
      D6.physical x w i = some (a.2.1.pos, s) ∧
      D4.slotRoot x w a.2.1.pos s = some u₀ ∧
      S6.recombinable x w i a.2 ∧
      S6.z4Geom x w i a.2.1.pos s u₀ (capDet L₀ x w i) ∧
      1 ≤ a.2.1.pos ∧ a.2.1.pos < x.t ∧ a.2.1.alt = none := by
  classical
  have hR : 1 ≤ p.R := hx.1
  have hg : 2 ≤ (L₀).block.g := plan_g_ge2 hd Q ε h
  have hfin : r ∈ finals L₀ p x (permanents x.P w) := (List.mem_filter.mp hr).1
  obtain ⟨hblk, -⟩ := P7K.S3w.residual_blocks hd hR hg hr hbs
  have horig := group_block_origin x (P3.layer_valid p x L₀ w hR hg hfin).1
    (P7.Stretch.bounds_layer hR hg hfin) (pre := []) (ws := []) (by simp) hbs
  obtain ⟨⟨WL, hGenL, rfl⟩, -, -⟩ := (MP.mem_preL L₀ p x w).mp heL
  obtain ⟨fs, hfs, hwire, -⟩ := hGenL
  obtain ⟨P, hP, haP⟩ := List.mem_flatMap.mp ha
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp haP
  obtain ⟨W, hW, rfl⟩ := List.mem_map.mp hP
  rw [S6.rows_emit] at hq
  obtain ⟨F, hF, hWF⟩ := S6.forall₂_mem_right hwire hW
  obtain ⟨h_b, hh_b, hFh⟩ := S6.forall₂_mem_right hfs hF
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hh_b
  obtain ⟨qs, hqs, rfl⟩ := (MP.mem_wirePre x).mp hWF
  change q ∈ D4.rows (D4.project F.recd.base qs) at hq
  rw [S6.rows_project] at hq
  obtain ⟨q0, hq0, hqq0⟩ := S6.forall₂_mem_right hqs hq
  obtain ⟨c0, o0, r0, rfl⟩ := MP.arrowsPre_wire hqq0
  have hterm_eq : (D4.emit L₀ x w (D4.matrix WL) {F with recd := D4.project F.recd.base qs}).recd.base.term =
      F.recd.base.term := rfl
  unfold S6.framesL at hFh
  obtain ⟨s_f, -, hFh⟩ := List.mem_flatMap.mp hFh
  obtain ⟨front, hfront, hFh⟩ := List.mem_flatMap.mp hFh
  obtain ⟨back, hback, rfl⟩ := List.mem_map.mp hFh
  rw [S6.rows_project] at hq0
  have hterm_b : D4.terminal (D4.restrictTo (L₀).block.g p.R r b) = b.terminal :=
    P7K.S3w.restrict_terminal _ _ _ _
  rcases List.mem_append.mp hq0 with hfr | hbk
  · -- Stretch `.stop` row
    have hf := S6.forall₂_of_product (f := id)
      (xs := S6.stopMenusL x w (D4.skeleton p.R (D4.restrictTo (L₀).block.g p.R r b) s_f))
      (by rw [List.map_id]; exact hfront)
    obtain ⟨menu, hmenu, hqm⟩ := S6.forall₂_mem_right hf hfr
    obtain ⟨ij, hij, rfl⟩ := List.mem_map.mp hmenu
    unfold S6.stoppedL at hqm
    split at hqm
    · rename_i hij_lt
      rcases List.mem_singleton.mp hqm with rfl
      have hij_piv : ij.1 ∈ (D4.skeleton p.R (D4.restrictTo (L₀).block.g p.R r b) s_f).strPiv :=
        (List.of_mem_zip hij).1
      have hstr_eq : (D4.skeleton p.R (D4.restrictTo (L₀).block.g p.R r b) s_f).strPiv =
          b.stretch.map (fun u => u.st.cdPiv.getD 0) := by
        unfold D4.skeleton
        dsimp only
        rw [P7K.S3w.restrict_stretch]
      rw [hstr_eq] at hij_piv
      obtain ⟨u, hu_str, hu_mk⟩ := List.mem_map.mp hij_piv
      have hu_in_b : Item.wd u ∈ b.work := by unfold D4.Block.work; simp [hu_str]
      have hu_in_r : Item.wd u ∈ r.work := (horig b hb).1 u hu_str
      have hcl := word_clean L₀ p x w hR hg hw hfin hu_in_r
      obtain ⟨k_cd, hk_cd⟩ := (hblk b hb).stretchCD u hu_str
      have hstpos := ((hblk b hb).words u hu_in_b).2
      unfold WWord.StPos at hstpos
      rw [hk_cd] at hstpos
      have hij_eq : ij.1 = k_cd := by rw [← hu_mk, hk_cd]; rfl
      have hj1 : 1 ≤ ij.1 := by omega
      have hjt : ij.1 < x.t := by omega
      have hcl_full := clean_slot_full x w hw hcl.1 (by omega : u.e + 1 ≤ x.t) hcl.2.2.2.2
        (j := ij.1) (mem_Icc.mpr ⟨by omega, by omega⟩)
      set s0 := AH.N.RD8S.slotL (letterAt w ⟨ij.1, hij_lt⟩)
      have hu₀ : D4.slotRoot x w ij.1 s0 = some (D6.vertex x w (ij.1 + 1)) := hcl_full.2.1
      obtain ⟨hidx, hphys, hsf⟩ := index_physical_dir x (w := w) (I := _)
        (q := MP.wire c0 o0 r0 (D4.annotate ij.1 none (D4.vacant ij.1 s0 .stop))) (s := s0) rfl rfl hjt
      exact ⟨_, s0, D6.vertex x w (ij.1 + 1), hidx, hphys, hu₀, ⟨s0, hsf, hphys⟩,
        z4Geom_of_clean hd Q ε h x hw hj1 hjt hphys hu₀, hj1, hjt, rfl⟩
    · simp at hqm
  · -- Terminal row
    unfold S6.terminalRowsL at hback
    rw [hterm_b] at hback
    cases hbt : b.terminal with
    | ob _ _ _ => rw [hbt] at hback; simp at hback; subst hback; simp at hbk
    | wd u =>
      rw [hbt] at hback
      dsimp only at hback
      have hu_in_b : Item.wd u ∈ b.work := by unfold D4.Block.work; rw [hbt]; simp
      have hu_in_r : Item.wd u ∈ r.work := ((horig b hb).2.2 u hbt).1
      have hcl := word_clean L₀ p x w hR hg hw hfin hu_in_r
      have hstpos := ((hblk b hb).words u hu_in_b).2
      unfold WWord.StPos at hstpos
      have hts : (D4.emit L₀ x w (D4.matrix WL)
          {hist := D4.restrictTo (L₀).block.g p.R r b,
           recd := D4.project (D4.project (D4.skeleton p.R (D4.restrictTo (L₀).block.g p.R r b) s_f) (front ++ back)).base qs}).recd.base.term.s = u.s := by
        simp [D4.emit, D4.project, D4.skeleton, hterm_b, hbt]; rfl
      have hte : (D4.emit L₀ x w (D4.matrix WL)
          {hist := D4.restrictTo (L₀).block.g p.R r b,
           recd := D4.project (D4.project (D4.skeleton p.R (D4.restrictTo (L₀).block.g p.R r b) s_f) (front ++ back)).base qs}).recd.base.term.e = u.e := by
        simp [D4.emit, D4.project, D4.skeleton, hterm_b, hbt]; rfl
      cases hust : u.st with
      | CD k_cd =>
        rw [hust] at hback hstpos
        obtain ⟨q1, hq1, hback_eq⟩ := List.mem_map.mp hback
        rw [← hback_eq] at hbk
        obtain rfl : q0 = q1 := List.mem_singleton.mp hbk
        obtain ⟨hp1, hs1, hnm1, halt1⟩ := atSlotL_fields x hq1
        have hj1 : 1 ≤ q0.1.pos := by omega
        have hjt : q0.1.pos < x.t := by omega
        have hcl_full := clean_slot_full x w hw hcl.1 (by omega : u.e + 1 ≤ x.t) hcl.2.2.2.2
          (j := q0.1.pos) (mem_Icc.mpr ⟨by omega, by omega⟩)
        have hroot_ex : ∃ u₀, D4.slotRoot x w q0.1.pos s_f = some u₀ := by
          by_cases hsf_eq : s_f = AH.N.RD8S.slotL (letterAt w ⟨q0.1.pos, hjt⟩)
          · exact ⟨D6.vertex x w (q0.1.pos + 1), hsf_eq ▸ hcl_full.2.1⟩
          · obtain ⟨u₀, hu₀, -⟩ := (Finset.mem_filter.mp (hcl_full.2.2 s_f hsf_eq)).2.2.2
            exact ⟨u₀, hu₀⟩
        obtain ⟨u₀, hu₀⟩ := hroot_ex
        obtain ⟨hidx, hphys, hsf⟩ := index_physical_dir x (w := w) (I := _)
          (q := MP.wire c0 o0 r0 q0) (s := s_f) hnm1 hs1 hjt
        exact ⟨_, s_f, u₀, hidx, hphys, hu₀, ⟨s_f, hsf, hphys⟩,
          z4Geom_of_clean hd Q ε h x hw hj1 hjt hphys hu₀, hj1, hjt, halt1⟩
      | CP a_s =>
        rw [hust] at hback hstpos
        obtain ⟨q1, hq1, hback_eq⟩ := List.mem_map.mp hback
        rw [← hback_eq] at hbk
        obtain rfl : q0 = q1 := List.mem_singleton.mp hbk
        unfold S6.sideMenuL at hq1
        split at hq1
        · rename_i ha_lt
          obtain ⟨l, -, hq1⟩ := List.mem_flatMap.mp hq1
          obtain ⟨hp1, hs1, hnm1, halt1⟩ := atSlotL_fields x hq1
          have hpos_in : u.s ≤ q0.1.pos ∧ q0.1.pos ≤ u.e := by rw [hp1]; exact ⟨hstpos.1, hstpos.2⟩
          have hj1 : 1 ≤ q0.1.pos := by omega
          have hjt : q0.1.pos < x.t := by omega
          have hcl_full := clean_slot_full x w hw hcl.1 (by omega : u.e + 1 ≤ x.t) hcl.2.2.2.2
            (j := q0.1.pos) (mem_Icc.mpr hpos_in)
          set s0 := D2.sideSlot (AH.N.RD8S.slotL (letterAt w ⟨a_s.piv, ha_lt⟩)) l
          have hne_chron : s0 ≠ AH.N.RD8S.slotL (letterAt w ⟨q0.1.pos, hjt⟩) := by
            have h1 : (⟨q0.1.pos, hjt⟩ : Fin x.t) = ⟨a_s.piv, ha_lt⟩ := Fin.ext hp1
            rw [h1]; exact sideSlot_ne _ _
          obtain ⟨u₀, hu₀, -⟩ := (Finset.mem_filter.mp (hcl_full.2.2 s0 hne_chron)).2.2.2
          obtain ⟨idx, hidx, hphys, hsf⟩ := index_physical_named x hw hts hte hcl.1
            (by omega) hcl.2.2.2.2 hpos_in hs1 hnm1 hne_chron
          exact ⟨idx, s0, u₀, hidx, hphys, hu₀, ⟨s0, hsf, hphys⟩,
            z4Geom_of_clean hd Q ε h x hw hj1 hjt hphys hu₀, hj1, hjt, halt1⟩
        · simp at hq1
      | CO a_s b_s =>
        rw [hust] at hback hstpos
        obtain ⟨q1, hq1, hm⟩ := List.mem_flatMap.mp hback
        obtain ⟨q2, hq2, hif⟩ := List.mem_filterMap.mp hm
        split at hif
        · have hback_eq : back = [q1, q2] := (Option.some.inj hif).symm
          have handle_side : ∀ (c_s : Side d) (role : Role) (q_r : D4.Inc d),
              u.s ≤ c_s.piv ∧ c_s.piv ≤ u.e →
              q_r ∈ S6.sideMenuL x w (D4.restrictTo (L₀).block.g p.R r b) u role c_s →
              ∃ (i : D6.Index d x.t) (s : Fin d) (u₀ : x.V),
                D6.index x (D4.emit L₀ x w (D4.matrix WL)
                    {hist := D4.restrictTo (L₀).block.g p.R r b,
                     recd := D4.project (D4.project (D4.skeleton p.R (D4.restrictTo (L₀).block.g p.R r b) s_f) (front ++ back)).base qs}).recd (MP.wire c0 o0 r0 q_r) = some i ∧
                D6.physical x w i = some ((MP.wire c0 o0 r0 q_r).1.pos, s) ∧
                D4.slotRoot x w (MP.wire c0 o0 r0 q_r).1.pos s = some u₀ ∧
                S6.recombinable x w i (MP.wire c0 o0 r0 q_r) ∧
                S6.z4Geom x w i (MP.wire c0 o0 r0 q_r).1.pos s u₀ (capDet L₀ x w i) ∧
                1 ≤ (MP.wire c0 o0 r0 q_r).1.pos ∧ (MP.wire c0 o0 r0 q_r).1.pos < x.t ∧
                (MP.wire c0 o0 r0 q_r).1.alt = none := by
            intro c_s role q_r hc_in hqr
            unfold S6.sideMenuL at hqr
            split at hqr
            · rename_i hc_lt
              obtain ⟨l, -, hqr⟩ := List.mem_flatMap.mp hqr
              obtain ⟨hp1, hs1, hnm1, halt1⟩ := atSlotL_fields x hqr
              have hpos_in : u.s ≤ q_r.1.pos ∧ q_r.1.pos ≤ u.e := by rw [hp1]; exact hc_in
              have hj1 : 1 ≤ q_r.1.pos := by omega
              have hjt : q_r.1.pos < x.t := by omega
              have hcl_full := clean_slot_full x w hw hcl.1 (by omega : u.e + 1 ≤ x.t)
                hcl.2.2.2.2 (j := q_r.1.pos) (mem_Icc.mpr hpos_in)
              set s0 := D2.sideSlot (AH.N.RD8S.slotL (letterAt w ⟨c_s.piv, hc_lt⟩)) l
              have hne_chron : s0 ≠ AH.N.RD8S.slotL (letterAt w ⟨q_r.1.pos, hjt⟩) := by
                have h1 : (⟨q_r.1.pos, hjt⟩ : Fin x.t) = ⟨c_s.piv, hc_lt⟩ := Fin.ext hp1
                rw [h1]; exact sideSlot_ne _ _
              obtain ⟨u₀, hu₀, -⟩ := (Finset.mem_filter.mp (hcl_full.2.2 s0 hne_chron)).2.2.2
              obtain ⟨idx, hidx, hphys, hsf⟩ := index_physical_named x hw hts hte hcl.1
                (by omega) hcl.2.2.2.2 hpos_in hs1 hnm1 hne_chron
              exact ⟨idx, s0, u₀, hidx, hphys, hu₀, ⟨s0, hsf, hphys⟩,
                z4Geom_of_clean hd Q ε h x hw hj1 hjt hphys hu₀, hj1, hjt, halt1⟩
            · simp at hqr
          rw [hback_eq] at hbk
          rcases List.mem_cons.mp hbk with rfl | hbk
          · exact handle_side a_s .oA q0 ⟨hstpos.2.1, hstpos.2.2.1⟩ hq1
          · rcases List.mem_singleton.mp hbk with rfl
            exact handle_side b_s .oB q0 ⟨hstpos.2.2.2.1, hstpos.2.2.2.2⟩ hq2
        · cases hif
      | U1 _ | U2 _ _ | U3 _ _ => rw [hust] at hback; simp at hback

end PreLGeom

/-! ## Section 4. Pure `(σ, s, u, φ)` valuation, `BM`, and `condE_z4Val_eq_pure` -/

section PureEval

variable {d m : ℕ} (L : Plan d) (p : Par) (x : Instc d) (w : Word d x.t)

/-- Clamped cube coordinate matching `D8.cube`. -/
def clampU (u : D8.Dart x → ℝ) : D8.Dart x → ℝ := fun q => max 0 (min 1 (u q))

/-- Slot status map extracted directly from `s : X.St → Bool`. -/
def pmOf (s : (D6.hidden x L p).toV2.St → Bool) (i : D6.Index d x.t) : D8.Dart x → Bool :=
  fun e => D6.promote x w (D6.statusOf x (D6.hidden x L p) s) (D6.physical x w i) e.1 e.2

/-- Deterministic request for row `(I, q)` at index `i` (using `capDet`). -/
def reqDet (I : IRec2 d) (q : D4.Inc d) (i : D6.Index d x.t) : D8.Request x :=
  let z : RowD := {q.1 with traj := legsEdgeCount q.1, term := .z4, rho := capDet L x w i}
  ⟨w, I, (z, {(D4.annotate q.2.wd q.2.nm z).2 with out := q.2.out, rcv := q.2.rcv}), i⟩

open Classical in
/-- Deterministic deformation at mask `B`. -/
def sdefDet (I : IRec2 d) (q : D4.Inc d) (i : D6.Index d x.t) (B : D8.Mask d) : D8.Deform d :=
  if D8.possible L x (reqDet L x w I q i) then
    some (D8.stopped L x (reqDet L x w I q i) B, (1 : ℂ))
  else none

/-- Canonical sample built purely from `(σ, s, u, φp)`. -/
def mkSample (σ : Finset x.V) (s : (D6.hidden x L p).toV2.St → Bool)
    (u φp : D8.Dart x → ℝ) : D6.Sample L p x :=
  (σ, σ, s, fun _ => (false, 0), (u, φp, fun _ => 0))

theorem mkSample_measurable (σ : Finset x.V) (s : (D6.hidden x L p).toV2.St → Bool) :
    Measurable fun up : (D8.Dart x → ℝ) × (D8.Dart x → ℝ) =>
      S6.embed0 L p x (mkSample L p x σ s up.1 up.2) := by
  unfold S6.embed0 P7.embed mkSample
  refine (measurable_const.prodMk (measurable_const.prodMk (measurable_const.prodMk
    (measurable_const.prodMk (measurable_fst.prodMk (measurable_snd.prodMk measurable_const)))))).prodMk
    measurable_const

/-- Pure `(u, φ)` output matching `D8.output` at `S6.embed0` (where `matrixW = 2`). -/
def pureOutput (u φ : D8.Dart x → ℝ) (r : RowD) (D : D8.SlotD x.V d)
    (pins : D8.Mask d) (z : SC.Proj.Pos (d - 1))
    (pm : D8.Dart x → Bool) (R : (D8.Dart x → Bool) → ℂ) : ℂ :=
  let K := D6.Grid L p x
  let y := D8.zVD D z
  let T := (pins.filter fun γ => γ ≠ [] ∧ γ.dropLast = z).image (D8.zVD D)
  let Qz := SC.Cover.incTags x.P.GS y
  let W := D8.WqT K y T
  let f := D8.fqT y
  let field := fun c : ℂ => @SCCube.k8Field (D8.Dart x) _ D8.ordVV Qz (fun _ => c) W f
  let uc := clampU x u
  let B := fun q e => SCCube.Bmat (fun _ : Unit => field (R pm)) () q e uc
  let ρ : D8.Dart x → ℂ := fun q => Hid2.phaseVal (φ q)
  match r.ch with
  | .phys => SCCube.k8Rt Qz (fun _ => R pm) W f uc
  | .aux =>
    let q := D4.undart x (r.phase.getD 0)
    (ρ q - 1) * B q q
  | .mat =>
    let (a, b) := r.matIO.getD (0, 0)
    let q := D4.undart x a
    let e := D4.undart x b
    let entry :=
      if e ∈ Qz then B q e
      else if ∃ γ ∈ pins, D8.occEdgeD D γ = e ∧ D8.arm x D γ = r.legs[1]? then
        let diff := R (Function.update pm e true) - R (Function.update pm e false)
        (-((deriv K.hProm (uc e) : ℝ) : ℂ)) * field diff q uc
      else 0
    ρ q * 2 * entry
  | _ => 0

/-- Pure `(σ, u, φ)` output sum over layout nodes matching `S6.outZ` at `S6.embed0`. -/
def pureOutZ (σ : Finset x.V) (u φ : D8.Dart x → ℝ) (i : D6.Index d x.t) (n : ℕ)
    (sdef : D8.Deform d) (g : Option ℕ) (r : RowD) (pm : D8.Dart x → Bool) : ℂ :=
  let K := D6.Grid L p x
  let D := D8.slot x w i n
  let pins := D8.terminals x K D sdef
  ∑ z ∈ SC.Proj.nodes (D8.layout x K D sdef),
    if D8.arm x D z = some (D4.mainLeg r) then
      pureOutput L p x u φ r D pins z pm (D8.heat x K D sdef pins σ g z)
    else 0

/-- Pure `(σ, s, u, φ)` row value matching `S6.z4Val (S6.embed0 z)` on `onSupport` for all rows
of `eL ∈ S6.preL`. Completely independent of `σ'`, `ω`, `θ`, and `Hid2.act`. -/
def pureVal (σ : Finset x.V) (s : (D6.hidden x L p).toV2.St → Bool) (u φ : D8.Dart x → ℝ)
    (eL : List (Part d x.t)) (a : P7.Entry d) : ℂ :=
  match D6.index x a.1 a.2 with
  | none => 0
  | some i =>
    let n := capDet L x w i
    let req := reqDet L x w a.1 a.2 i
    let pm := pmOf L p x w s i
    let D := P7.deliveries x w eL
    D8.multiplier x w a.2 *
      match a.2.1.ch with
      | .fore =>
        match D6.physical x w i with
        | none => 0
        | some (j, s₀) =>
          match D4.slotRoot x w j s₀ with
          | none => 0
          | some u₀ =>
            ∑ B ∈ (D8.roots L x req).powerset, (D8.stoppedProb L x req D B : ℂ) *
              S6.foreF L p x w σ i j s₀ u₀ n (sdefDet L x w a.1 a.2 i B) pm
      | .stop =>
        match D6.physical x w i with
        | none => 0
        | some (j, s₀) =>
          ∑ B ∈ (D8.roots L x req).powerset, (D8.stoppedProb L x req D B : ℂ) *
            S6.stopF L p x w σ i j s₀ n (sdefDet L x w a.1 a.2 i B)
              (some (D5.stopGap a.1.base a.2.1.pos)) pm
      | .phys | .aux | .mat =>
        let g_row : Option ℕ :=
          if a.2.2.nm.isNone && D8.successor x w a.2.1 then
            let M := P7.Stretch.allMarks (permanents x.P w) eL
            let h := SC.KID.firstGap a.2.1.pos (x.t - a.2.1.pos) M
            if h ≤ x.t - a.2.1.pos then some h else none
          else none
        ∑ B ∈ (D8.roots L x req).powerset, (D8.stoppedProb L x req D B : ℂ) *
          pureOutZ L p x w σ u φ i n (sdefDet L x w a.1 a.2 i B) g_row a.2.1 pm

theorem pureOutput_eq_output (z : D6.Sample L p x) (r : RowD) (D : D8.SlotD x.V d)
    (pins : D8.Mask d) (y : SC.Proj.Pos (d - 1)) (pm : D8.Dart x → Bool)
    (R : (D8.Dart x → Bool) → ℂ) :
    D8.output L p x (S6.embed0 L p x z) r D pins y pm R =
      pureOutput L p x z.2.2.2.2.1 z.2.2.2.2.2.1 r D pins y pm R := by
  unfold D8.output pureOutput
  cases r.ch <;> simp only [matrixW_embed0]
  all_goals rfl

theorem pureOutZ_eq_outZ (z : D6.Sample L p x) (i : D6.Index d x.t) (n : ℕ)
    (sdef : D8.Deform d) (g : Option ℕ) (r : RowD) (pm : D8.Dart x → Bool) :
    S6.outZ L p x w (S6.embed0 L p x z) i n sdef g r pm =
      pureOutZ L p x w z.1 z.2.2.2.2.1 z.2.2.2.2.2.1 i n sdef g r pm := by
  unfold S6.outZ pureOutZ
  refine Finset.sum_congr rfl fun y _ => ?_
  split_ifs
  · exact pureOutput_eq_output L p x z r _ _ y pm _
  · rfl

/-- For short output rows (`ch ∈ {.phys, .aux, .mat}`), `S6.collapsedVal (embed0 z)` equals
`pureVal` unconditionally (no `onSupport` needed). -/
theorem collapsedVal_eq_pureVal_short (z : D6.Sample L p x) (eL : List (Part d x.t)) (a : P7.Entry d)
    {i : D6.Index d x.t}
    (hidx : D6.index x a.1 a.2 = some i)
    (hrec : S6.recombinable x w i a.2)
    (halt : a.2.1.alt = none)
    (hch_s : a.2.1.ch ≠ .fore ∧ a.2.1.ch ≠ .stop) :
    S6.collapsedVal L p x w (S6.embed0 L p x z) eL a =
      pureVal L p x w z.1 z.2.2.1 z.2.2.2.2.1 z.2.2.2.2.2.1 eL a := by
  classical
  have hreq : (⟨w, a.1, S6.changeInc L p x w (S6.embed0 L p x z) i a.2, i⟩ : D8.Request x) =
      reqDet L x w a.1 a.2 i := rfl
  have hpm : D8.status L p x w (S6.embed0 L p x z) i = pmOf L p x w z.2.2.1 i := rfl
  have hcap : S6.capAt L p x w (S6.embed0 L p x z) i = capDet L x w i := rfl
  cases hch : a.2.1.ch with
  | fore => exact absurd hch hch_s.1
  | stop => exact absurd hch hch_s.2
  | phys | aux | mat =>
    have hsh : D4.short a.2.1 = true := by simp [D4.short, hch]
    unfold S6.collapsedVal pureVal
    simp only [hidx, hrec, hch, hcap, hreq, hpm, ↓reduceIte]
    congr 1
    by_cases hnm : a.2.2.nm.isNone = true
    · have hb22 : S6.b22Row a.2 := ⟨hnm, hsh⟩
      rw [if_pos hb22]
      have hgap_eq : ∀ g_row : Option ℕ,
          P7.gapProbe L p x w (S6.embed0 L p x z) a.1 i a.2.2.wd a.2.1 (P7.deliveries x w eL) 1 g_row =
          ∑ B ∈ (D8.roots L x (reqDet L x w a.1 a.2 i)).powerset,
            (D8.stoppedProb L x (reqDet L x w a.1 a.2 i) (P7.deliveries x w eL) B : ℂ) *
            pureOutZ L p x w z.1 z.2.2.2.2.1 z.2.2.2.2.2.1 i (capDet L x w i)
              (sdefDet L x w a.1 a.2 i B) g_row a.2.1 (pmOf L p x w z.2.2.1 i) := by
        intro g_row
        unfold P7.gapProbe
        dsimp only
        have hnm_none : a.2.2.nm = none := Option.isNone_iff_eq_none.mp hnm
        have hex : D8.exempt x (P7.dirReq L p x w (S6.embed0 L p x z) a.1 i a.2.2.wd a.2.1) =
            D8.exempt x (reqDet L x w a.1 a.2 i) := by
          simp [D8.exempt, P7.dirReq, D4.annotate, reqDet, hnm_none]
        obtain ⟨hroots, hposs, hstopped, hprob⟩ := stoppedProb_congr L x (P7.deliveries x w eL)
          (a₁ := P7.dirReq L p x w (S6.embed0 L p x z) a.1 i a.2.2.wd a.2.1)
          (a₂ := reqDet L x w a.1 a.2 i) rfl rfl rfl rfl hex
        rw [hroots]
        refine Finset.sum_congr rfl fun B _ => ?_
        rw [hprob B]
        congr 1
        have hsdef : (if D8.possible L x (P7.dirReq L p x w (S6.embed0 L p x z) a.1 i a.2.2.wd a.2.1)
            then some (D8.stopped L x (P7.dirReq L p x w (S6.embed0 L p x z) a.1 i a.2.2.wd a.2.1) B, (1 : ℂ))
            else none) = sdefDet L x w a.1 a.2 i B := by
          unfold sdefDet; simp only [hposs, hstopped]
        rw [hsdef]
        unfold P7.atGap pureOutZ
        have hcap' : D6.cap x w L (D6.actual x w L (D6.observed x L p (S6.embed0 L p x z).1).status) i =
            capDet L x w i := rfl
        simp only [hcap', hpm]
        refine Finset.sum_congr rfl fun y _ => ?_
        split_ifs
        · exact pureOutput_eq_output L p x z a.2.1 _ _ y _ _
        · rfl
      by_cases hsucc : D8.successor x w a.2.1 = true
      · simp only [hnm, hsucc, Bool.and_self, ↓reduceIte]
        unfold SC.KID.kAtFirstMark
        split_ifs <;> exact hgap_eq _
      · simp only [hnm, hsucc, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
        exact hgap_eq none
    · have hnb : ¬ S6.b22Row a.2 := fun hb => hnm hb.1
      rw [if_neg hnb]
      simp only [hnm, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      unfold P7.lawProbe
      refine Finset.sum_congr rfl fun B _ => ?_
      congr 1
      unfold D8.atDepth pureOutZ
      have hpath_r : (reqDet L x w a.1 a.2 i).path = w := rfl
      have hidx_r : (reqDet L x w a.1 a.2 i).idx = i := rfl
      have hrho_r : (reqDet L x w a.1 a.2 i).inc.1.rho = capDet L x w i := rfl
      have hch_ci : (reqDet L x w a.1 a.2 i).inc.1.ch = a.2.1.ch := rfl
      have hml_ci : D4.mainLeg (reqDet L x w a.1 a.2 i).inc.1 = D4.mainLeg a.2.1 := rfl
      have halt_ci : (reqDet L x w a.1 a.2 i).inc.1.alt = none := halt
      simp only [hreq, hpath_r, hidx_r, hrho_r, hch_ci, hch, hpm, sdefDet]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [hml_ci]
      by_cases harm : D8.arm x (D8.slot x w i (capDet L x w i)) y = some (D4.mainLeg a.2.1)
      · rw [if_pos harm, if_pos harm]
        unfold D8.endpoint
        rw [halt_ci]
        dsimp only
        rw [pureOutput_eq_output L p x z]
        have hinc_eq : (reqDet L x w a.1 a.2 i).inc.1.ch = a.2.1.ch ∧
            (reqDet L x w a.1 a.2 i).inc.1.phase = a.2.1.phase ∧
            (reqDet L x w a.1 a.2 i).inc.1.matIO = a.2.1.matIO ∧
            (reqDet L x w a.1 a.2 i).inc.1.legs = a.2.1.legs := ⟨rfl, rfl, rfl, rfl⟩
        unfold pureOutput
        simp only [hinc_eq]
        rfl
      · rw [if_neg harm, if_neg harm]

/-- On `onSupport`, `S6.z4Val (embed0 z)` equals `pureVal` for every row satisfying
`recombinable`, `z4Geom`, and `alt = none`. -/
theorem z4Val_eq_pureVal (z : D6.Sample L p x) (eL : List (Part d x.t)) (a : P7.Entry d)
    {i : D6.Index d x.t} {s₀ : Fin d} {u₀ : x.V}
    (hidx : D6.index x a.1 a.2 = some i)
    (hphys : D6.physical x w i = some (a.2.1.pos, s₀))
    (hroot : D4.slotRoot x w a.2.1.pos s₀ = some u₀)
    (hrec : S6.recombinable x w i a.2)
    (hgeom : S6.z4Geom x w i a.2.1.pos s₀ u₀ (capDet L x w i))
    (halt : a.2.1.alt = none)
    (hsupp : S6.onSupport L p x (S6.embed0 L p x z)) :
    S6.z4Val L p x w (S6.embed0 L p x z) eL a =
      pureVal L p x w z.1 z.2.2.1 z.2.2.2.2.1 z.2.2.2.2.2.1 eL a := by
  have hreq : (⟨w, a.1, S6.changeInc L p x w (S6.embed0 L p x z) i a.2, i⟩ : D8.Request x) =
      reqDet L x w a.1 a.2 i := rfl
  have hpm : D8.status L p x w (S6.embed0 L p x z) i = pmOf L p x w z.2.2.1 i := rfl
  have hcap : S6.capAt L p x w (S6.embed0 L p x z) i = capDet L x w i := rfl
  cases hch : a.2.1.ch with
  | fore =>
    have hnb : ¬ S6.b22Row a.2 := fun hb => by have := hb.2; simp [D4.short, hch] at this
    unfold S6.z4Val pureVal
    simp only [hidx, hphys, hroot, hrec, hnb, hch, hsupp, hcap, hgeom, hpm,
      true_or, not_false_eq_true, and_self, ↓reduceIte, sdefDet]
    rw [hreq]
    rfl
  | stop =>
    have hnb : ¬ S6.b22Row a.2 := fun hb => by have := hb.2; simp [D4.short, hch] at this
    unfold S6.z4Val pureVal
    simp only [hidx, hphys, hroot, hrec, hnb, hch, hsupp, hcap, hgeom, hpm,
      or_true, not_false_eq_true, and_self, ↓reduceIte, sdefDet]
    rw [hreq]
    rfl
  | phys | aux | mat =>
    have hns : ¬ (a.2.1.ch = .fore ∨ a.2.1.ch = .stop) := by simp [hch]
    have h1 : S6.z4Val L p x w (S6.embed0 L p x z) eL a =
        S6.collapsedVal L p x w (S6.embed0 L p x z) eL a := by
      unfold S6.z4Val
      simp only [hidx, hphys, hroot, hns, false_and, and_false, ↓reduceIte]
    rw [h1]
    exact collapsedVal_eq_pureVal_short L p x w z eL a hidx hrec halt ⟨by simp [hch], by simp [hch]⟩

private theorem bm_list_sum {α β : Type*} [MeasurableSpace α] (l : List β) (f : β → α → ℂ)
    (hf : ∀ b ∈ l, BM (f b)) : BM (fun a => (l.map fun b => f b a).sum) := by
  induction l with
  | nil => simpa using BM.const (0 : ℂ)
  | cons b l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (hf b List.mem_cons_self).add (ih fun c hc => hf c (List.mem_cons_of_mem b hc))

/-- Bounded measurability of `pureVal` in `(u, φ)`. -/
theorem pureVal_bm (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
    (hx : OK (plan hd Q ε h).K ε p x) (hw : x.P.live w)
    {r : Replay d x.t} (hr : r ∈ P7.residual (plan hd Q ε h) p x w)
    {bs : List (D4.Block d)} (hbs : bs ∈ D4.group (plan hd Q ε h).block.g r r.work [])
    {eL : List (Part d x.t)}
    (heL : eL ∈ S6.preL (plan hd Q ε h) p x w (bs.map (D4.restrictTo (plan hd Q ε h).block.g p.R r)))
    {a : P7.Entry d} (ha : a ∈ P7.ordered x eL)
    (σ : Finset x.V) (s : (D6.hidden x (plan hd Q ε h) p).toV2.St → Bool) :
    BM (fun up : (D8.Dart x → ℝ) × (D8.Dart x → ℝ) =>
      pureVal (plan hd Q ε h) p x w σ s up.1 up.2 eL a) := by
  classical
  let L₀ := plan hd Q ε h
  have hL : 1 ≤ L₀.block.Lblk := le_trans (by decide : 1 ≤ 8) (le_max_left _ _)
  have hb : 2 ≤ L₀.block.bblk := (ConcreteCA1.L.blocks_pos d (D0.small hd ε)).2
  have hh : ContDiff ℝ 2 (D6.Grid L₀ p x).hProm := (P6.grid hd Q ε h p x).2.1.2.2.2.2.2.2.1 2
  obtain ⟨i, s₀, u₀, hidx, hphys, hroot, hrec, hgeom, -, -, halt⟩ :=
    preL_row_geom hd Q ε h p x hx hw hr hbs heL ha
  by_cases hfs : a.2.1.ch = .fore ∨ a.2.1.ch = .stop
  · have hconst : (fun up : (D8.Dart x → ℝ) × (D8.Dart x → ℝ) =>
        pureVal L₀ p x w σ s up.1 up.2 eL a) =
        fun _ => pureVal L₀ p x w σ s (fun _ => 0) (fun _ => 0) eL a := by
      funext up
      rcases hfs with hc | hc <;> unfold pureVal <;> simp only [hidx, hc]
    rw [hconst]
    exact BM.const _
  · push Not at hfs
    have heq : (fun up : (D8.Dart x → ℝ) × (D8.Dart x → ℝ) =>
        pureVal L₀ p x w σ s up.1 up.2 eL a) =
        fun up => S6.menuVal L₀ p x w (S6.embed0 L₀ p x (mkSample L₀ p x σ s up.1 up.2)) eL a := by
      funext up
      change pureVal L₀ p x w (mkSample L₀ p x σ s up.1 up.2).1
        (mkSample L₀ p x σ s up.1 up.2).2.2.1 (mkSample L₀ p x σ s up.1 up.2).2.2.2.2.1
        (mkSample L₀ p x σ s up.1 up.2).2.2.2.2.2.1 eL a = _
      rw [← collapsedVal_eq_pureVal_short L₀ p x w (mkSample L₀ p x σ s up.1 up.2) eL a
        hidx hrec halt hfs]
      by_cases hb2 : S6.b22Row a.2
      · exact (S6.collapseB22_proof p x hd Q ε h hx w hw r hr bs hbs eL heL a ha hb2 _).symm
      · exact (S6.collapseTerms_proof p x hd Q ε h hx w hw r hr bs hbs eL heL a ha hb2 _).symm
    rw [heq]
    unfold S6.menuVal
    refine bm_list_sum (S6.variants L₀ x w a.1 a.2) _ fun v _ => ?_
    by_cases hd_w : Disjoint (P7.Stretch.allMarks (permanents x.P w) eL) v.1.forbWin
    · simp only [if_pos hd_w]
      exact (P7K.averagedRow_bm L₀ p x w hh hd hL hb (a.1, v) (P7.deliveries x w eL)).comp
        (mkSample_measurable L₀ p x σ s)
    · simp only [if_neg hd_w]
      exact BM.const 0

/-- **Key pure bridge**: for every `eL ∈ S6.preL` and independent `σ`, `P7K.condE` of the
`S6.z4Val` product equals the `(u, φ, s)`-integral of the `pureVal` product (no `redrawK`). -/
theorem condE_z4Val_eq_pure (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
    (hx : OK (plan hd Q ε h).K ε p x) (hw : x.P.live w)
    {r : Replay d x.t} (hr : r ∈ P7.residual (plan hd Q ε h) p x w)
    {bs : List (D4.Block d)} (hbs : bs ∈ D4.group (plan hd Q ε h).block.g r r.work [])
    {eL : List (Part d x.t)}
    (heL : eL ∈ S6.preL (plan hd Q ε h) p x w (bs.map (D4.restrictTo (plan hd Q ε h).block.g p.R r)))
    {σ : Finset x.V} (hσ : σ ∈ indepSets x.P.G x.P.S) :
    let L₀ := plan hd Q ε h
    P7K.condE (L := L₀) (p := p) (x := x) σ (fun z =>
        ∏ j : P7.Occ x eL, S6.z4Val L₀ p x w (S6.embed0 L₀ p x z) eL ((P7.ordered x eL).get j)) =
      ∫ u : D8.Dart x → ℝ, ∫ φp : D8.Dart x → ℝ,
        (∑ s : (D6.hidden x L₀ p).toV2.St → Bool,
          (Hid2.statusLaw (D6.Grid L₀ p x).hProm (D6.hidden x L₀ p).toV2.stDart u s : ℂ) *
            ∏ j : P7.Occ x eL, pureVal L₀ p x w σ s u φp eL ((P7.ordered x eL).get j))
      ∂Hid2.phaseLaw ∂Hid2.cubeLaw := by
  intro L₀
  have hK := (P6.grid hd Q ε h p x).2.1
  let G : ((D6.hidden x L₀ p).toV2.St → Bool) → (D8.Dart x → ℝ) → (D8.Dart x → ℝ) → ℂ :=
    fun s u φp => ∏ j : P7.Occ x eL, pureVal L₀ p x w σ s u φp eL ((P7.ordered x eL).get j)
  have hbm : ∀ s, BM (fun up : (D8.Dart x → ℝ) × (D8.Dart x → ℝ) => G s up.1 up.2) := fun s =>
    BM.prod univ fun j _ =>
      pureVal_bm p x w hd Q ε h hx hw hr hbs heL (List.get_mem _ j) σ s
  have hGm : ∀ s, Measurable fun up : (D8.Dart x → ℝ) × (D8.Dart x → ℝ) => G s up.1 up.2 :=
    fun s => (hbm s).1
  have hGb : ∃ C : ℝ, ∀ s u φp, ‖G s u φp‖ ≤ C := by
    choose M hM0 hM using fun s => (hbm s).2
    refine ⟨∑ s : (D6.hidden x L₀ p).toV2.St → Bool, M s, fun s u φp => ?_⟩
    exact (hM s (u, φp)).trans (Finset.single_le_sum (fun s' _ => hM0 s') (Finset.mem_univ s))
  refine condE_of_pure L₀ p x hd hK hσ _ G hGm hGb fun z hz1 hsupp => ?_
  refine Finset.prod_congr rfl fun j _ => ?_
  obtain ⟨i, s₀, u₀, hidx, hphys, hroot, hrec, hgeom, -, -, halt⟩ :=
    preL_row_geom hd Q ε h p x hx hw hr hbs heL (List.get_mem _ j)
  rw [z4Val_eq_pureVal L₀ p x w z eL _ hidx hphys hroot hrec hgeom halt hsupp, hz1]

end PureEval

/-! ## Section 5. Label invariance of `slotProduct` / `covered` and per-fibre collapse -/

section FibreCollapse

variable {d m : ℕ} (L : Plan d) (p : Par) (x : Instc d) (Q : Quadrature d m)
  (w : Word d x.t) (ρ : Fin x.t → Fin m)

theorem slotProduct_lab (σ : Finset x.V) (W : List (D4.Frame d x.t)) :
    ((S6.MP.place L x w (W.map S6.MP.labF)).map (P7.slotProduct L p x Q w ρ σ)).prod =
      ((S6.MP.place L x w W).map (P7.slotProduct L p x Q w ρ σ)).prod := by
  rw [S6.MP.place_labF]
  unfold S6.MP.place
  rw [List.map_map, List.map_map]
  congr 1
  refine List.map_congr_left fun F _ => ?_
  simp only [Function.comp_apply, P7.slotProduct]
  have hres : D8.resolved (D4.emit L x w (D4.matrix (W.map S6.MP.labF)) (S6.MP.labF F)) =
      D8.resolved (D4.emit L x w (D4.matrix W) F) := by
    unfold D8.resolved
    change (D4.rows (S6.MP.labF F).recd).filterMap _ = (D4.rows F.recd).filterMap _
    rw [S6.MP.rows_labF, List.filterMap_map]
    rfl
  rw [hres]; rfl

theorem rowFaces_labInc (q : D4.Inc d) :
    D4.rowFaces L x w (S6.MP.labInc q) = D4.rowFaces L x w q := by
  unfold D4.rowFaces
  rfl

theorem declarations_lab (W : List (D4.Frame d x.t))
    (hform : ∀ F ∈ W, F.recd = D4.project F.recd.base (D4.rows F.recd)) :
    (S6.MP.place L x w (W.map S6.MP.labF)).flatMap (fun J => D4.declarations L x w J.hist J.recd) =
      (S6.MP.place L x w W).flatMap (fun J => D4.declarations L x w J.hist J.recd) := by
  rw [S6.MP.place_labF]
  unfold S6.MP.place
  rw [List.flatMap_map, List.flatMap_map]
  refine List.flatMap_congr fun F hF => ?_
  have hF_rx : F.recd.rx = (D4.rows F.recd).map Prod.snd := by
    conv_lhs => rw [hform F hF]
    rfl
  have hF_rows : F.recd.base.rows = (D4.rows F.recd).map Prod.fst := by
    conv_lhs => rw [hform F hF]
    rfl
  unfold D4.declarations
  have hfow : ∀ k, Option.map RowX.rid
      (firstOfWord (D4.emit L x w (D4.matrix (W.map S6.MP.labF)) (S6.MP.labF F)).recd.rx k) =
      Option.map RowX.rid
        (firstOfWord (D4.emit L x w (D4.matrix W) F).recd.rx k) := by
    intro k
    have haux : ∀ rs : List (D4.Inc d),
        Option.map RowX.rid (firstOfWord ((rs.map S6.MP.labInc).map Prod.snd) k) =
          Option.map RowX.rid (firstOfWord (rs.map Prod.snd) k) := by
      intro rs
      induction rs with
      | nil => rfl
      | cons q rs ih =>
        unfold firstOfWord at ih ⊢
        simp only [List.map_cons, List.find?_cons]
        by_cases hk : q.2.wd = k
        · simp [S6.MP.labInc, hk]
        · simp only [S6.MP.labInc, hk, decide_false]
          exact ih
    change Option.map RowX.rid (firstOfWord ((D4.rows F.recd).map S6.MP.labInc |>.map Prod.snd) k) =
      Option.map RowX.rid (firstOfWord F.recd.rx k)
    rw [hF_rx]
    exact haux (D4.rows F.recd)
  have htf : D4.terminalFaces L x w (D4.emit L x w (D4.matrix (W.map S6.MP.labF)) (S6.MP.labF F)).recd =
      D4.terminalFaces L x w (D4.emit L x w (D4.matrix W) F).recd := by
    unfold D4.terminalFaces
    dsimp only
    rw [hfow]
    congr 1
    change (D4.rows (S6.MP.labF F).recd).flatMap (D4.rowFaces L x w) =
      (D4.rows F.recd).flatMap (D4.rowFaces L x w)
    rw [S6.MP.rows_labF, List.flatMap_map]
    exact List.flatMap_congr fun q _ => rowFaces_labInc L x w q
  have hds : ((D4.emit L x w (D4.matrix (W.map S6.MP.labF)) (S6.MP.labF F)).recd.base.rows.filterMap
        (D4.tagOf x)).toFinset =
      ((D4.emit L x w (D4.matrix W) F).recd.base.rows.filterMap (D4.tagOf x)).toFinset := by
    congr 1
    change (((D4.rows F.recd).map S6.MP.labInc |>.map Prod.fst).filterMap (D4.tagOf x)) =
      (F.recd.base.rows.filterMap (D4.tagOf x))
    rw [hF_rows, List.map_map, List.filterMap_map, List.filterMap_map]
    rfl
  dsimp only
  rw [hfow, htf, hds]
  rfl

theorem covered_lab (W : List (D4.Frame d x.t))
    (hform : ∀ F ∈ W, F.recd = D4.project F.recd.base (D4.rows F.recd)) :
    P7K.covered L x w (S6.MP.place L x w (W.map S6.MP.labF)) ↔
      P7K.covered L x w (S6.MP.place L x w W) := by
  unfold P7K.covered
  rw [declarations_lab L x w W hform, S6.MP.place_labF]
  unfold S6.MP.place
  simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  refine forall₂_congr fun F _ => ?_
  change (∀ q ∈ D4.rows (S6.MP.labF F).recd, _) ↔ (∀ q ∈ D4.rows F.recd, _)
  rw [S6.MP.rows_labF]
  simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  refine forall₂_congr fun q _ => ?_
  have hdem : D4.demand (S6.MP.labInc q).1 = D4.demand q.1 := rfl
  have htag : D4.tagOf x (S6.MP.labInc q).1 = D4.tagOf x q.1 := rfl
  have hland : ∀ a D, (D4.land x w (S6.MP.labInc q) a D).isSome = (D4.land x w q a D).isSome := by
    intro a D
    unfold D4.land
    change (Option.bind (guard (q.2.wd ≠ D.owner ∨ D.str = true)) _).isSome = _
    by_cases hg : q.2.wd ≠ D.owner ∨ D.str = true
    · simp only [guard, if_pos hg, pure, Option.bind_some]
      cases D.faces.zipIdx.find? fun z => decide (a ∈ z.1.tags) <;> rfl
    · simp [guard, hg]
  simp only [hdem, htag, hland]

open Classical in
/-- Partition the uncovered `pre` sum into fibres over uncovered `WL ∈ SWL`. -/
theorem uncov_pre_eq_fiberwise (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
    (hx : OK (plan hd Q ε h).K ε p x) (hw : x.P.live w) (ρ : Fin x.t → Fin m)
    {r : Replay d x.t} (hr : r ∈ P7.residual (plan hd Q ε h) p x w)
    {bs : List (D4.Block d)} (hbs : bs ∈ D4.group (plan hd Q ε h).block.g r r.work []) :
    let L₀ := plan hd Q ε h
    let hs := bs.map (D4.restrictTo L₀.block.g p.R r)
    (((P7K.pre L₀ p x w hs).filter fun e => !decide (P7K.covered L₀ x w e)).map
        (P7.rawAverage L₀ p x Q w ρ)).sum =
      ∑ WL ∈ S6.MP.SWL L₀ p x w hs,
        if ¬ P7K.covered L₀ x w (S6.MP.place L₀ x w WL) then
          ∑ W ∈ (S6.MP.SW L₀ p x w hs).filter (fun W => W.map S6.MP.labF = WL),
            P7.rawAverage L₀ p x Q w ρ (S6.MP.place L₀ x w W)
        else 0 := by
  classical
  intro L₀ hs
  have hR : 1 ≤ p.R := hx.1
  have hg : 2 ≤ L₀.block.g := plan_g_ge2 hd Q ε h
  have hnd : ∀ h' ∈ hs, ∀ s, (D4.skeleton p.R h' s).strPiv.Nodup := by
    intro h' hh' s
    obtain ⟨b, hb', rfl⟩ := List.mem_map.mp hh'
    exact S6.MP.strPiv_nodup ((P7K.S3w.residual_blocks hd hR hg hr hbs).1 b hb') s
  have hfilt_sum : ∀ {α : Type} (l : List α) (P : α → Bool) (f : α → ℂ),
      ((l.filter P).map f).sum = (l.map fun a => if P a then f a else 0).sum := by
    intro α l P f
    induction l with
    | nil => simp
    | cons a l ih => cases hP : P a <;> simp [hP, ih]
  rw [hfilt_sum, S6.MP.sum_pre,
    ← Finset.sum_fiberwise_of_maps_to (g := fun W => W.map S6.MP.labF)
      (t := S6.MP.SWL L₀ p x w hs) (fun W hW => S6.MP.labW_mem L₀ p x w hnd hW)]
  refine Finset.sum_congr rfl fun WL hWL => ?_
  by_cases hcov : P7K.covered L₀ x w (S6.MP.place L₀ x w WL)
  · rw [if_neg (not_not.mpr hcov)]
    refine Finset.sum_eq_zero fun W hW => ?_
    obtain ⟨hWS, hl⟩ := Finset.mem_filter.mp hW
    have hformW := fun F hF => (S6.MP.gen_props L₀ p x w ((S6.MP.mem_SW L₀ p x w).mp hWS).1 F hF).2
    have hcovW : P7K.covered L₀ x w (S6.MP.place L₀ x w W) := by
      rw [← covered_lab L₀ x w W hformW, hl]; exact hcov
    simp [hcovW]
  · rw [if_pos hcov]
    refine Finset.sum_congr rfl fun W hW => ?_
    obtain ⟨hWS, hl⟩ := Finset.mem_filter.mp hW
    have hformW := fun F hF => (S6.MP.gen_props L₀ p x w ((S6.MP.mem_SW L₀ p x w).mp hWS).1 F hF).2
    have hncW : ¬ P7K.covered L₀ x w (S6.MP.place L₀ x w W) := by
      rw [← covered_lab L₀ x w W hformW, hl]; exact hcov
    simp [hncW]

open Classical in
/-- **Per-fibre collapse to `pureVal`**: for any `WL ∈ SWL`, the sum of `rawAverage` over its
pre-placement fibre equals the `pureVal` integral (with `redrawK` eliminated). -/
theorem uncov_fibre_eq_pure (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
    (hx : OK (plan hd Q ε h).K ε p x) (hw : x.P.live w) (ρ : Fin x.t → Fin m)
    {r : Replay d x.t} (hr : r ∈ P7.residual (plan hd Q ε h) p x w)
    {bs : List (D4.Block d)} (hbs : bs ∈ D4.group (plan hd Q ε h).block.g r r.work [])
    {WL : List (D4.Frame d x.t)}
    (hWL : WL ∈ S6.MP.SWL (plan hd Q ε h) p x w (bs.map (D4.restrictTo (plan hd Q ε h).block.g p.R r))) :
    let L₀ := plan hd Q ε h
    let hs := bs.map (D4.restrictTo L₀.block.g p.R r)
    let eL := S6.MP.place L₀ x w WL
    ∑ W ∈ (S6.MP.SW L₀ p x w hs).filter (fun W => W.map S6.MP.labF = WL),
        P7.rawAverage L₀ p x Q w ρ (S6.MP.place L₀ x w W) =
      (eL.map (P7.cycleSign x)).prod * P7.Matrix.factor L₀ p x (P7.matrixRows x eL) *
        ∑ σ ∈ indepSets x.P.G x.P.S, (gibbsW x.P σ : ℂ) *
          (eL.map (P7.slotProduct L₀ p x Q w ρ σ)).prod *
          ∫ u : D8.Dart x → ℝ, ∫ φp : D8.Dart x → ℝ,
            (∑ s : (D6.hidden x L₀ p).toV2.St → Bool,
              (Hid2.statusLaw (D6.Grid L₀ p x).hProm (D6.hidden x L₀ p).toV2.stDart u s : ℂ) *
                ∏ j : P7.Occ x eL, pureVal L₀ p x w σ s u φp eL ((P7.ordered x eL).get j))
          ∂Hid2.phaseLaw ∂Hid2.cubeLaw := by
  classical
  intro L₀ hs eL
  have hK := (P6.grid hd Q ε h p x).2.1
  have hL : 1 ≤ L₀.block.Lblk := le_trans (by decide : 1 ≤ 8) (le_max_left _ _)
  have hb : 2 ≤ L₀.block.bblk := (ConcreteCA1.L.blocks_pos d (D0.small hd ε)).2
  have hh : ContDiff ℝ 2 (D6.Grid L₀ p x).hProm := hK.2.2.2.2.2.2.1 2
  have hR : 1 ≤ p.R := hx.1
  have hg : 2 ≤ L₀.block.g := plan_g_ge2 hd Q ε h
  have hnd : ∀ h' ∈ hs, ∀ s, (D4.skeleton p.R h' s).strPiv.Nodup := by
    intro h' hh' s
    obtain ⟨b, hb', rfl⟩ := List.mem_map.mp hh'
    exact S6.MP.strPiv_nodup ((P7K.S3w.residual_blocks hd hR hg hr hbs).1 b hb') s
  have heL_mem : eL ∈ S6.preL L₀ p x w hs :=
    (S6.MP.mem_preL L₀ p x w).mpr ⟨⟨WL, ((S6.MP.mem_SWL L₀ p x w).mp hWL).1, rfl⟩,
      ((S6.MP.mem_SWL L₀ p x w).mp hWL).2⟩
  have hW_eq : ∀ W ∈ (S6.MP.SW L₀ p x w hs).filter (fun W => W.map S6.MP.labF = WL),
      P7.rawAverage L₀ p x Q w ρ (S6.MP.place L₀ x w W) =
      ∑ σ ∈ indepSets x.P.G x.P.S,
        ((gibbsW x.P σ : ℂ) * (eL.map (P7.slotProduct L₀ p x Q w ρ σ)).prod) *
          S6.MP.Gv L₀ p x w σ (P7K.slotsOf x eL) (S6.MP.place L₀ x w W) := by
    intro W hW
    obtain ⟨hWS, hl⟩ := Finset.mem_filter.mp hW
    rw [P7K.rawAverage_cond L₀ p x Q w ρ hd hK hh hL hb]
    rw [← Finset.sum_subset (Finset.subset_univ (indepSets x.P.G x.P.S))]
    · refine Finset.sum_congr rfl fun σ hσ => ?_
      have hpreW : S6.MP.place L₀ x w W ∈ P7K.pre L₀ p x w hs :=
        (S6.MP.mem_pre L₀ p x w).mpr ⟨⟨W, ((S6.MP.mem_SW L₀ p x w).mp hWS).1, rfl⟩,
          ((S6.MP.mem_SW L₀ p x w).mp hWS).2⟩
      have hmat : P7K.condValue L₀ p x w σ (S6.MP.place L₀ x w W) =
          S6.condMat L₀ p x w σ (S6.MP.place L₀ x w W) :=
        S6.matrixTail_proof p x hd Q ε h hx w hw r hr bs hbs _ hpreW σ
      have hslots : P7K.slotsOf x (S6.MP.place L₀ x w W) = P7K.slotsOf x eL := by
        rw [← S6.MP.slotsOf_lab L₀ x w W, hl]
      have hsp : ((S6.MP.place L₀ x w W).map (P7.slotProduct L₀ p x Q w ρ σ)).prod =
          (eL.map (P7.slotProduct L₀ p x Q w ρ σ)).prod := by
        rw [← slotProduct_lab L₀ p x Q w ρ σ W, hl]
      simp only [Hid2.spinLaw, if_pos hσ, S6.MP.Gv, if_pos hslots, hsp, hmat]
      ring
    · intro σ _ hσ; simp [Hid2.spinLaw, hσ]
  rw [Finset.sum_congr rfl hW_eq, Finset.sum_comm]
  simp_rw [← Finset.mul_sum]
  have hfib : ∀ σ ∈ indepSets x.P.G x.P.S,
      ∑ W ∈ (S6.MP.SW L₀ p x w hs).filter (fun W => W.map S6.MP.labF = WL),
        S6.MP.Gv L₀ p x w σ (P7K.slotsOf x eL) (S6.MP.place L₀ x w W) =
      (eL.map (P7.cycleSign x)).prod * P7.Matrix.factor L₀ p x (P7.matrixRows x eL) *
        ∫ u : D8.Dart x → ℝ, ∫ φp : D8.Dart x → ℝ,
          (∑ s : (D6.hidden x L₀ p).toV2.St → Bool,
            (Hid2.statusLaw (D6.Grid L₀ p x).hProm (D6.hidden x L₀ p).toV2.stDart u s : ℂ) *
              ∏ j : P7.Occ x eL, pureVal L₀ p x w σ s u φp eL ((P7.ordered x eL).get j))
        ∂Hid2.phaseLaw ∂Hid2.cubeLaw := by
    intro σ hσ
    rw [S6.MP.fibre_sum L₀ p x w hd hK hh hL hb σ (P7K.slotsOf x eL) hnd hWL]
    unfold S6.MP.Hv
    rw [if_pos rfl]
    congr 1
    have hmenu_z4 : (fun z : D6.Sample L₀ p x =>
        ∏ j : P7.Occ x eL, S6.menuVal L₀ p x w (S6.embed0 L₀ p x z) eL ((P7.ordered x eL).get j)) =
        fun z => ∏ j : P7.Occ x eL, S6.z4Val L₀ p x w (S6.embed0 L₀ p x z) eL ((P7.ordered x eL).get j) := by
      funext z
      refine Finset.prod_congr rfl fun j _ => ?_
      have ha := List.get_mem (P7.ordered x eL) j
      have h1 : S6.menuVal L₀ p x w (S6.embed0 L₀ p x z) eL ((P7.ordered x eL).get j) =
          S6.collapsedVal L₀ p x w (S6.embed0 L₀ p x z) eL ((P7.ordered x eL).get j) := by
        by_cases hb2 : S6.b22Row ((P7.ordered x eL).get j).2
        · exact S6.collapseB22_proof p x hd Q ε h hx w hw r hr bs hbs eL heL_mem _ ha hb2 _
        · exact S6.collapseTerms_proof p x hd Q ε h hx w hw r hr bs hbs eL heL_mem _ ha hb2 _
      rw [h1, S6.z4One_proof p x hd Q ε h hx w hw r hr bs hbs eL heL_mem _ ha _]
    rw [hmenu_z4]
    exact condE_z4Val_eq_pure p x w hd Q ε h hx hw hr hbs heL_mem hσ
  rw [Finset.sum_congr rfl fun σ hσ => by rw [hfib σ hσ], Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => by ring

end FibreCollapse

end CritFPTAS.CA1V2J.P7.R.altAgy
end
