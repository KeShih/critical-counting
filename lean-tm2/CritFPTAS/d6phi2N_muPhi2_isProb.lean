import CritFPTAS.d6phi2Defs
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Node proof `muPhi2_isProb` (d6phi2; frozen statement in `d6phi2Nodes`)

Proves the frozen node verbatim in namespace `CritFPTAS.SC.Phi.N2` (the assembly restates it).
Imports only the sorry-free `d6phi2Defs`.  Reused: root `AH.sum_gibbsW`, `lamc_pos`, `Z_pos`,
`SC.Z12.z12_law`; Mathlib `Real.volume_Icc`, `integral_cos`, `ofReal_integral_eq_lintegral_ofReal`,
`Measure.pi.instIsProbabilityMeasure`, `measurable_finset_iff`, `measurable_of_finite`.
-/

namespace CritFPTAS.SC.Phi.N2

open MeasureTheory Finset

variable {d : ℕ} {V : Type} [Fintype V] [DecidableEq V]

/-- The uniform law on `[0,1]` is a probability measure. -/
theorem unitLaw_prob : IsProbabilityMeasure Hid2.unitLaw := by
  constructor
  simp [Hid2.unitLaw, Real.volume_Icc]

/-- The phase-angle law with density `(1 + cos φ)/2π` on `[0, 2π)` is a probability measure. -/
theorem phaseLaw1_prob : IsProbabilityMeasure Hid2.phaseLaw1 := by
  constructor
  rw [Hid2.phaseLaw1, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hcont : Continuous fun φ : ℝ => (1 + Real.cos φ) / (2 * Real.pi) :=
    (continuous_const.add Real.continuous_cos).div_const _
  rw [← ofReal_integral_eq_lintegral_ofReal]
  · have hI : ∫ x in Set.Ico 0 (2 * Real.pi), (1 + Real.cos x) / (2 * Real.pi) = 1 := by
      rw [integral_Ico_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le hpi.le, intervalIntegral.integral_div,
        intervalIntegral.integral_add intervalIntegrable_const
          (Real.continuous_cos.intervalIntegrable _ _), integral_cos]
      simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one, Real.sin_two_pi,
        Real.sin_zero, sub_zero, add_zero]
      field_simp
    rw [hI, ENNReal.ofReal_one]
  · exact (hcont.integrableOn_Icc).mono_set Set.Ico_subset_Icc_self
  · refine Filter.Eventually.of_forall fun x => ?_
    exact div_nonneg (by linarith [Real.neg_one_le_cos x]) hpi.le

/-- The threshold law is a probability measure. -/
theorem thLaw1_prob (K : PhiConst2) (hK : K.Ok) : IsProbabilityMeasure (Hid2.thLaw1 K) := by
  obtain ⟨-, -, -, -, -, -, -, -, hcd, hnn, hsupp, hint, -⟩ := hK
  constructor
  rw [Hid2.thLaw1, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hcont : Continuous K.thDens := (hcd 0).continuous
  have hsub : Function.support K.thDens ⊆ Set.Icc (1 / 2 : ℝ) 1 := fun x hx => hsupp x hx
  have hInt : Integrable K.thDens :=
    (integrableOn_iff_integrable_of_support_subset hsub).mp hcont.integrableOn_Icc
  have hI : ∫ x, K.thDens x = 1 := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Set.Icc (1 / 2 : ℝ) 1)]
    · exact hint
    · intro x hx
      by_contra h
      exact hx (hsupp x h)
  rw [← ofReal_integral_eq_lintegral_ofReal hInt (Filter.Eventually.of_forall hnn), hI,
    ENNReal.ofReal_one]

/-- The status law sums to one over the status tables. -/
theorem statusLaw_sum {St : Type} [Fintype St] [DecidableEq St] (h : ℝ → ℝ) (stDart : St → V × V)
    (u : V × V → ℝ) : ∑ s : St → Bool, Hid2.statusLaw h stDart u s = 1 := by
  unfold Hid2.statusLaw
  rw [show (∑ s : St → Bool, ∏ i, (if s i = true then h (u (stDart i)) else 1 - h (u (stDart i)))) =
      ∏ i, ∑ b : Bool, (if b = true then h (u (stDart i)) else 1 - h (u (stDart i))) from
    (Fintype.prod_sum (fun (i : St) (b : Bool) =>
      if b = true then h (u (stDart i)) else 1 - h (u (stDart i)))).symm]
  simp

/-- The status law is nonnegative. -/
theorem statusLaw_nonneg {St : Type} [Fintype St] {h : ℝ → ℝ} (hh : ∀ x, 0 ≤ h x ∧ h x ≤ 1)
    (stDart : St → V × V) (u : V × V → ℝ) (s : St → Bool) : 0 ≤ Hid2.statusLaw h stDart u s := by
  unfold Hid2.statusLaw
  refine Finset.prod_nonneg fun i _ => ?_
  split_ifs
  · exact (hh _).1
  · linarith [(hh (u (stDart i))).2]

theorem gibbsW_pos (P : DirectedProblem V d) (hd : 2 ≤ d) (σ : Finset V) : 0 < AH.gibbsW P σ := by
  unfold AH.gibbsW
  exact div_pos (pow_pos (lamc_pos hd) _) (Z_pos (G := P.G) (lamc_pos hd).le P.S)

/-- The redraw kernel is nonnegative. -/
theorem redrawK_nonneg (P : DirectedProblem V d) (hd : 2 ≤ d) (A σ σ' : Finset V) :
    0 ≤ Hid2.redrawK P A σ σ' := by
  unfold Hid2.redrawK
  split_ifs
  · exact div_nonneg (gibbsW_pos P hd σ').le
      (Finset.sum_nonneg fun τ _ => (gibbsW_pos P hd τ).le)
  · exact le_rfl

/-- The redraw kernel has mass one at an independent configuration. -/
theorem redrawK_sum (P : DirectedProblem V d) (hd : 2 ≤ d) (A : Finset V) {σ : Finset V}
    (hσ : σ ∈ indepSets P.G P.S) : ∑ σ', Hid2.redrawK P A σ σ' = 1 := by
  classical
  unfold Hid2.redrawK
  set N := ∑ τ ∈ (indepSets P.G P.S).filter (fun τ => τ \ A = σ \ A), AH.gibbsW P τ
  have hN : 0 < N := by
    have hmem : σ ∈ (indepSets P.G P.S).filter (fun τ => τ \ A = σ \ A) :=
      Finset.mem_filter.mpr ⟨hσ, rfl⟩
    exact lt_of_lt_of_le (gibbsW_pos P hd σ)
      (Finset.single_le_sum (f := fun τ => AH.gibbsW P τ)
        (fun τ _ => (gibbsW_pos P hd τ).le) hmem)
  rw [← Finset.sum_filter]
  have hfil : (Finset.univ.filter fun σ' : Finset V => σ' ∈ indepSets P.G P.S ∧ σ' \ A = σ \ A) =
      (indepSets P.G P.S).filter (fun τ => τ \ A = σ \ A) := by
    ext τ; simp
  rw [hfil, ← Finset.sum_div]
  exact div_self hN.ne'

/-- The active set is a measurable function of the cube. -/
theorem act_measurable (P : DirectedProblem V d) {h : ℝ → ℝ} (hh : Measurable h) :
    Measurable fun u : V × V → ℝ => Hid2.act P h u := by
  classical
  refine measurable_finset_iff.mpr fun z => ?_
  have hset : {u : V × V → ℝ | z ∈ Hid2.act P h u} =
      ⋂ v, {u | P.G.Adj z v → (h (u (z, v)) = 1 ∧ h (u (v, z)) = 0)} := by
    ext u; simp [Hid2.act]
  have hms : MeasurableSet {u : V × V → ℝ | z ∈ Hid2.act P h u} := by
    rw [hset]
    refine MeasurableSet.iInter fun v => ?_
    by_cases hadj : P.G.Adj z v
    · simp only [hadj, true_implies]
      exact (measurableSet_eq_fun (hh.comp (measurable_pi_apply _)) measurable_const).inter
        (measurableSet_eq_fun (hh.comp (measurable_pi_apply _)) measurable_const)
    · simp [hadj]
  exact measurableSet_setOfPred.mp hms

/-- The density of the continuous part given the discrete coordinates. -/
noncomputable def dens (K : PhiConst2) (P : DirectedProblem V d) (X : Hid2.HidIdx V d)
    (σ σ' : Finset V) (s : X.St → Bool) (c : Hid2.Cont V X.St) : ENNReal :=
  ENNReal.ofReal (Hid2.statusLaw K.hProm X.stDart c.1 s *
    Hid2.redrawK P (Hid2.act P K.hProm c.1) σ σ')

theorem muPhi2_eq (K : PhiConst2) (P : DirectedProblem V d) (X : Hid2.HidIdx V d) :
    Hid2.muPhi2 K P X = ∑ σ : Finset V, ∑ σ' : Finset V, ∑ s : X.St → Bool, ∑ ω : Hid2.Z12Om K X,
      ENNReal.ofReal (Hid2.spinLaw P σ * Hid2.z12Law K X ω) •
        ((Hid2.contLaw (V := V) K X.St).withDensity (dens K P X σ σ' s)).map
          (fun c => ((σ, σ', s, ω, c) : Hid2.Hid K X)) := rfl

/-- **Node D6-HID-PROB** (proved; frozen statement in `d6phi2Nodes`). -/
theorem muPhi2_isProb (K : PhiConst2) (hK : K.Ok) (P : DirectedProblem V d) (hd : 2 ≤ d)
    (X : Hid2.HidIdx V d) (hℓ : ∀ a, 1 ≤ Hid2.ℓA X a) :
    MeasureTheory.IsProbabilityMeasure (Hid2.muPhi2 K P X) := by
  classical
  have hh01 : ∀ x, 0 ≤ K.hProm x ∧ K.hProm x ≤ 1 := hK.2.2.2.2.2.2.2.1
  have hhm : Measurable K.hProm := (hK.2.2.2.2.2.2.1 0).continuous.measurable
  have hε : 0 < K.epsZ12 := hK.2.2.2.2.1
  have hC : 0 ≤ K.CZ12 := hK.2.2.2.2.2.1
  have := unitLaw_prob
  have := phaseLaw1_prob
  have := thLaw1_prob K hK
  have hν : IsProbabilityMeasure (Hid2.contLaw (V := V) K X.St) := by
    unfold Hid2.contLaw Hid2.cubeLaw Hid2.phaseLaw Hid2.thLaw; infer_instance
  obtain ⟨hz0, hz1, -⟩ := SC.Z12.z12_law hε hC (Hid2.JA X) (Hid2.ℓA X) hℓ
  have hfm : ∀ σ σ' s, Measurable (dens K P X σ σ' s) := by
    intro σ σ' s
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
        ((act_measurable P hhm).comp measurable_fst)
  -- the inner mass is one at an independent configuration
  have hinner : ∀ σ ∈ indepSets P.G P.S,
      ∑ σ', ∑ s, ∫⁻ c, dens K P X σ σ' s c ∂(Hid2.contLaw (V := V) K X.St) = 1 := by
    intro σ hσ
    have hpt : ∀ c, ∑ σ', ∑ s, dens K P X σ σ' s c = 1 := by
      intro c
      unfold dens
      have e1 : ∀ σ', ∑ s, ENNReal.ofReal (Hid2.statusLaw K.hProm X.stDart c.1 s *
          Hid2.redrawK P (Hid2.act P K.hProm c.1) σ σ') = ENNReal.ofReal (∑ s,
          Hid2.statusLaw K.hProm X.stDart c.1 s * Hid2.redrawK P (Hid2.act P K.hProm c.1) σ σ') :=
        fun σ' => (ENNReal.ofReal_sum_of_nonneg fun s _ =>
          mul_nonneg (statusLaw_nonneg hh01 _ _ _) (redrawK_nonneg P hd _ _ _)).symm
      rw [Finset.sum_congr rfl fun σ' _ => e1 σ', ← ENNReal.ofReal_sum_of_nonneg fun σ' _ =>
        Finset.sum_nonneg fun s _ =>
          mul_nonneg (statusLaw_nonneg hh01 _ _ _) (redrawK_nonneg P hd _ _ _)]
      simp_rw [← Finset.sum_mul, statusLaw_sum, one_mul]
      rw [redrawK_sum P hd _ hσ, ENNReal.ofReal_one]
    have e2 : ∀ σ', ∑ s, ∫⁻ c, dens K P X σ σ' s c ∂(Hid2.contLaw (V := V) K X.St) =
        ∫⁻ c, ∑ s, dens K P X σ σ' s c ∂(Hid2.contLaw (V := V) K X.St) :=
      fun σ' => (lintegral_finsetSum _ fun s _ => hfm σ σ' s).symm
    rw [Finset.sum_congr rfl fun σ' _ => e2 σ',
      ← lintegral_finsetSum _ fun σ' _ => Finset.measurable_sum _ fun s _ => hfm σ σ' s]
    simp_rw [hpt]
    simp
  constructor
  rw [muPhi2_eq]
  simp only [Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply, smul_eq_mul]
  have hmap : ∀ (σ σ' : Finset V) (s : X.St → Bool) (ω : Hid2.Z12Om K X),
      (((Hid2.contLaw (V := V) K X.St).withDensity (dens K P X σ σ' s)).map
        (fun c => ((σ, σ', s, ω, c) : Hid2.Hid K X))) Set.univ =
      ∫⁻ c, dens K P X σ σ' s c ∂(Hid2.contLaw (V := V) K X.St) := by
    intro σ σ' s ω
    have hg : Measurable fun c : Hid2.Cont V X.St => ((σ, σ', s, ω, c) : Hid2.Hid K X) :=
      measurable_const.prodMk (measurable_const.prodMk (measurable_const.prodMk
        (measurable_const.prodMk measurable_id)))
    rw [Measure.map_apply hg MeasurableSet.univ, Set.preimage_univ,
      withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  simp only [hmap]
  have hσ : ∀ σ : Finset V, ∑ σ' : Finset V, ∑ s : X.St → Bool, ∑ ω : Hid2.Z12Om K X,
      ENNReal.ofReal (Hid2.spinLaw P σ * Hid2.z12Law K X ω) *
        ∫⁻ c, dens K P X σ σ' s c ∂(Hid2.contLaw (V := V) K X.St) =
      ∑ ω : Hid2.Z12Om K X, ENNReal.ofReal (Hid2.spinLaw P σ * Hid2.z12Law K X ω) := by
    intro σ
    simp_rw [← Finset.sum_mul, ← Finset.mul_sum]
    by_cases hi : σ ∈ indepSets P.G P.S
    · rw [hinner σ hi, mul_one]
    · have h0 : ∀ ω, ENNReal.ofReal (Hid2.spinLaw P σ * Hid2.z12Law K X ω) = 0 := by
        intro ω; simp [Hid2.spinLaw, hi]
      simp [h0]
  simp only [hσ]
  have hsp0 : ∀ σ : Finset V, 0 ≤ Hid2.spinLaw P σ := by
    intro σ; unfold Hid2.spinLaw; split_ifs
    · exact (gibbsW_pos P hd σ).le
    · exact le_rfl
  have hsp1 : ∑ σ : Finset V, Hid2.spinLaw P σ = 1 := by
    unfold Hid2.spinLaw
    rw [Finset.sum_ite_mem, Finset.univ_inter]
    exact AH.sum_gibbsW P hd
  have hz0' : ∀ ω, 0 ≤ Hid2.z12Law K X ω := hz0
  have hz1' : ∑ ω, Hid2.z12Law K X ω = 1 := hz1
  rw [Finset.sum_congr rfl fun σ _ => (ENNReal.ofReal_sum_of_nonneg fun ω _ =>
      mul_nonneg (hsp0 σ) (hz0' ω)).symm,
    ← ENNReal.ofReal_sum_of_nonneg fun σ _ => Finset.sum_nonneg fun ω _ =>
      mul_nonneg (hsp0 σ) (hz0' ω),
    ← Finset.sum_mul_sum, hsp1, hz1', mul_one, ENNReal.ofReal_one]

end CritFPTAS.SC.Phi.N2
