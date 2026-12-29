import CritFPTAS.CA1V2_P7_alt_agy_Z4
import CritFPTAS.SCCubeCalc
import CritFPTAS.d6phi2Final
import CritFPTAS.SCProjFinal

/-!
# CA-1 v2, P7 (altAgy). Smoothness, `muPhi2` disintegration, and status factorization
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P7.altAgy

open Finset MeasureTheory AH ReadoutAsm CA2 SC.Phi SC.Words D8
open CritFPTAS.Probe2Layout CritFPTAS.Probe2Layout.PTree
open CritFPTAS.SCCutsPre (Cut IsCut)

set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-! ## Section 1: Densities `fqT`, `WqT`, smoothness, and `actGS` -/

section CubeSmooth

theorem fMinus_contDiff (n : ℕ∞) : ContDiff ℝ n (D8.minusBump.normed volume) :=
  D8.minusBump.contDiff_normed

theorem fPlus_contDiff (n : ℕ∞) : ContDiff ℝ n (SC.Phi.N2.thBump.normed volume) :=
  SC.Phi.N2.thBump.contDiff_normed

theorem fMinus_int : ∫ s in (0 : ℝ)..1, D8.minusBump.normed volume s = 1 := by
  rw [intervalIntegral.integral_of_le zero_le_one,
    MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero]
  · exact D8.minusBump.integral_normed
  · intro x hx
    by_contra hne
    have hs : x ∈ Function.support (D8.minusBump.normed volume) := hne
    rw [D8.minusBump.support_normed_eq, Real.ball_eq_Ioo] at hs
    simp only [D8.minusBump, Set.mem_Ioo] at hs
    exact hx ⟨by linarith [hs.1], by linarith [hs.2]⟩

theorem fPlus_int : ∫ s in (0 : ℝ)..1, SC.Phi.N2.thBump.normed volume s = 1 := by
  rw [intervalIntegral.integral_of_le zero_le_one,
    MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero]
  · exact SC.Phi.N2.thBump.integral_normed
  · intro x hx
    by_contra hne
    have hs : x ∈ Function.support (SC.Phi.N2.thBump.normed volume) := hne
    rw [SC.Phi.N2.thBump.support_normed_eq, Real.ball_eq_Ioo] at hs
    simp only [SC.Phi.N2.thBump, Set.mem_Ioo] at hs
    exact hx ⟨by linarith [hs.1], by linarith [hs.2]⟩

theorem fMinus_plateau {x : ℝ} (hx : D8.minusBump.normed volume x ≠ 0) :
    SC.Phi.N2.hStep x = 0 := by
  have hs : x ∈ Function.support (D8.minusBump.normed volume) := hx
  rw [D8.minusBump.support_normed_eq, Real.ball_eq_Ioo] at hs
  simp only [D8.minusBump, Set.mem_Ioo] at hs
  exact Real.smoothTransition.zero_of_nonpos (by linarith [hs.2])

theorem fPlus_plateau {x : ℝ} (hx : SC.Phi.N2.thBump.normed volume x ≠ 0) :
    SC.Phi.N2.hStep x = 1 := by
  have hs : x ∈ Function.support (SC.Phi.N2.thBump.normed volume) := hx
  rw [SC.Phi.N2.thBump.support_normed_eq, Real.ball_eq_Ioo] at hs
  simp only [SC.Phi.N2.thBump, Set.mem_Ioo] at hs
  exact Real.smoothTransition.one_of_one_le (by linarith [hs.1])

variable {V : Type} [Fintype V] [DecidableEq V]

theorem fqT_cont (y : V) (q : V × V) : Continuous (D8.fqT y q) := by
  unfold D8.fqT; split_ifs
  · exact (fPlus_contDiff 0).continuous
  · exact (fMinus_contDiff 0).continuous

theorem fqT_int (y : V) (q : V × V) : ∫ s in (0 : ℝ)..1, D8.fqT y q s = 1 := by
  unfold D8.fqT; split_ifs
  · exact fPlus_int
  · exact fMinus_int

theorem fqT_C2 (y : V) (q : V × V) : ContDiff ℝ 2 (D8.fqT y q) := by
  unfold D8.fqT; split_ifs
  · exact fPlus_contDiff 2
  · exact fMinus_contDiff 2

theorem WqT_eq (K : PhiConst2) (y : V) (T : Finset V) (q : V × V) :
    D8.WqT K y T q = (fun s => 1 - K.hProm s) ∨ D8.WqT K y T q = fun _ => 1 := by
  by_cases hc : q.2 = y ∧ q.1 ∈ T
  · exact Or.inl (funext fun s => if_pos hc)
  · exact Or.inr (funext fun s => if_neg hc)

theorem WqT_cont (K : PhiConst2) (hh : Continuous K.hProm) (y : V) (T : Finset V) (q : V × V) :
    Continuous (D8.WqT K y T q) := by
  rcases WqT_eq K y T q with h | h <;> rw [h]
  · exact continuous_const.sub hh
  · exact continuous_const

theorem WqT_C2 (K : PhiConst2) (hh : ContDiff ℝ 2 K.hProm) (y : V) (T : Finset V) (q : V × V) :
    ContDiff ℝ 2 (D8.WqT K y T q) := by
  rcases WqT_eq K y T q with h | h <;> rw [h]
  · exact contDiff_const.sub hh
  · exact contDiff_const

theorem primitive_C2 {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g) :
    ContDiff ℝ 2 (fun x => ∫ s in (0 : ℝ)..x, g s) := by
  have hd : ∀ x, HasDerivAt (fun x => ∫ s in (0 : ℝ)..x, g s) (g x) x :=
    fun x => (hg.continuous.integral_hasStrictDerivAt 0 x).hasDerivAt
  have hderiv : deriv (fun x => ∫ s in (0 : ℝ)..x, g s) = g := funext fun x => (hd x).deriv
  rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num, contDiff_succ_iff_deriv]
  refine ⟨fun x => (hd x).differentiableAt, fun h => absurd h (by simp), by rw [hderiv]; exact hg⟩

theorem ofReal_C2 {Q : Type*} [Fintype Q] {r : (Q → ℝ) → ℝ} (hr : ContDiff ℝ 2 r) :
    ContDiff ℝ 2 (fun uc => (r uc : ℂ)) :=
  Complex.ofRealCLM.contDiff.comp hr

open Classical in
/-- Graph-`GS` active set: `y ∈ actGS` iff every `GS`-incident dart `(y, v)` has `hProm = 1`
and `(v, y)` has `hProm = 0`. -/
def actGS {d : ℕ} (x : Instc d) (K : PhiConst2) (u : D8.Dart x → ℝ) : Finset x.V :=
  univ.filter fun y => ∀ v, x.P.GS.Adj y v → K.hProm (u (y, v)) = 1 ∧ K.hProm (u (v, y)) = 0

/-- Any nonzero physical output `k8Rt` at `y` forces `y ∈ actGS x K u`. -/
theorem k8Rt_mem_actGS {d : ℕ} (x : Instc d) (K : PhiConst2) (hK : K.hProm = SC.Phi.N2.hStep)
    (y : x.V) (T : Finset x.V) (R0 : (D8.Dart x → ℝ) → ℂ) (u : D8.Dart x → ℝ)
    (h : SCCube.k8Rt (SC.Cover.incTags x.P.GS y) R0 (D8.WqT K y T) (D8.fqT y) u ≠ 0) :
    y ∈ actGS x K u := by
  classical
  unfold SCCube.k8Rt at h
  have hp : (∏ q ∈ SC.Cover.incTags x.P.GS y,
      SCCube.Lq (D8.WqT K y T) (D8.fqT y) q (u q)) ≠ 0 := by
    intro h0; apply h; rw [h0]; simp
  rw [Finset.prod_ne_zero_iff] at hp
  have hf : ∀ q ∈ SC.Cover.incTags x.P.GS y, D8.fqT y q (u q) ≠ 0 := fun q hq h0 =>
    hp q hq (by unfold SCCube.Lq; rw [h0, mul_zero])
  unfold actGS
  refine mem_filter.mpr ⟨mem_univ _, fun v hv => ⟨?_, ?_⟩⟩
  · have hq : (y, v) ∈ SC.Cover.incTags x.P.GS y :=
      mem_filter.mpr ⟨mem_univ _, hv, Or.inl rfl⟩
    have h1 := hf _ hq
    simp only [D8.fqT, if_pos rfl] at h1
    rw [hK]; exact fPlus_plateau h1
  · have hq : (v, y) ∈ SC.Cover.incTags x.P.GS y :=
      mem_filter.mpr ⟨mem_univ _, hv.symm, Or.inr rfl⟩
    have h1 := hf _ hq
    have hne : v ≠ y := hv.ne'
    simp only [D8.fqT, if_neg hne] at h1
    rw [hK]; exact fMinus_plateau h1

end CubeSmooth

/-! ## Section 2: `Hid2.muPhi2` disintegration and independent status factorization -/

section Disintegration

theorem statusWt_sum_one {E : Type*} [Fintype E] [DecidableEq E] (π : E → ℝ) :
    (∑ τ : E → Bool, ∏ e : E, if τ e = true then π e else 1 - π e) = 1 := by
  rw [← Fintype.prod_sum (fun (e : E) (b : Bool) => if b = true then π e else 1 - π e)]
  exact Finset.prod_eq_one fun e _ => by simp [Fintype.sum_bool]

variable {d : ℕ} (L : Plan d) (p : Par) (x : Instc d)

/-- Any bounded measurable function of `(σ, σ', s, u, φ)` (independent of `ω, θ`) integrates under
`D7.sampleLaw L p x` by summing over `σ ∈ indepSets`, integrating `(u, φ)`, and summing over `σ'`
and `s` with weights `redrawK` and `statusLaw`. -/
theorem muPhi2_integral_eq (hd : 2 ≤ d) (hK : (D6.Grid L p x).Ok)
    (G : Finset x.V → Finset x.V → ((D6.hidden x L p).toV2.St → Bool) →
      (D8.Dart x → ℝ) → (D8.Dart x → ℝ) → ℂ)
    (hm : ∀ σ σ' s, Measurable fun up : (D8.Dart x → ℝ) × (D8.Dart x → ℝ) => G σ σ' s up.1 up.2)
    (hb : ∃ C : ℝ, ∀ σ σ' s u φ, ‖G σ σ' s u φ‖ ≤ C) :
    (∫ η : D6.Sample L p x, G η.1 η.2.1 η.2.2.1 η.2.2.2.2.1 η.2.2.2.2.2.1 ∂D7.sampleLaw L p x) =
      ∑ σ ∈ indepSets x.P.G x.P.S, (gibbsW x.P σ : ℂ) *
        ∫ u : D8.Dart x → ℝ, ∫ φ : D8.Dart x → ℝ,
          (∑ σ' : Finset x.V, (Hid2.redrawK (D7.PS x) (Hid2.act (D7.PS x) (D6.Grid L p x).hProm u) σ σ' : ℂ) *
            ∑ s : (D6.hidden x L p).toV2.St → Bool,
              (Hid2.statusLaw (D6.Grid L p x).hProm (D6.hidden x L p).toV2.stDart u s : ℂ) *
                G σ σ' s u φ)
          ∂Hid2.phaseLaw ∂Hid2.cubeLaw := by
  classical
  let K := D6.Grid L p x
  let X := (D6.hidden x L p).toV2
  obtain ⟨C, hC⟩ := hb
  have hh01 : ∀ t, 0 ≤ K.hProm t ∧ K.hProm t ≤ 1 := hK.2.2.2.2.2.2.2.1
  have hhm : Measurable K.hProm := (hK.2.2.2.2.2.2.1 0).continuous.measurable
  have hunit : IsProbabilityMeasure (Hid2.unitLaw) := N2.unitLaw_prob
  have hph1 : IsProbabilityMeasure (Hid2.phaseLaw1) := N2.phaseLaw1_prob
  have hth1 : IsProbabilityMeasure (Hid2.thLaw1 K) := N2.thLaw1_prob K hK
  have hcube : IsProbabilityMeasure (Hid2.cubeLaw (V := x.V)) := by
    unfold Hid2.cubeLaw; infer_instance
  have hphase : IsProbabilityMeasure (Hid2.phaseLaw (V := x.V)) := by
    unfold Hid2.phaseLaw; infer_instance
  have hth : IsProbabilityMeasure (Hid2.thLaw K X.St) := by
    unfold Hid2.thLaw; infer_instance
  have hcont : IsProbabilityMeasure (Hid2.contLaw (V := x.V) K X.St) := by
    unfold Hid2.contLaw; infer_instance
  obtain ⟨hz0, hz1, -⟩ :=
    SC.Z12.z12_law hK.2.2.2.2.1 hK.2.2.2.2.2.1 (Hid2.JA X) (Hid2.ℓA X) (fun _ => le_max_left 1 _)
  have hz0' : ∀ ω, 0 ≤ Hid2.z12Law K X ω := hz0
  have hz1' : ∑ ω, Hid2.z12Law K X ω = 1 := hz1
  have hsp0 : ∀ σ : Finset x.V, 0 ≤ Hid2.spinLaw x.P σ := fun σ => by
    unfold Hid2.spinLaw; split_ifs
    · exact (N2.gibbsW_pos x.P hd σ).le
    · exact le_rfl
  have hst_nn : ∀ u s, 0 ≤ Hid2.statusLaw K.hProm X.stDart u s :=
    fun u s => N2.statusLaw_nonneg hh01 X.stDart u s
  have hst_le1 : ∀ u s, Hid2.statusLaw K.hProm X.stDart u s ≤ 1 := fun u s =>
    Finset.prod_le_one₀ (fun i _ => by
      split_ifs
      · exact (hh01 _).1
      · linarith [(hh01 (u (X.stDart i))).2])
      (fun i _ => by
      split_ifs
      · exact (hh01 _).2
      · linarith [(hh01 (u (X.stDart i))).1])
  have hred_nn : ∀ u σ σ', 0 ≤ Hid2.redrawK (D7.PS x) (Hid2.act (D7.PS x) K.hProm u) σ σ' :=
    fun u σ σ' => N2.redrawK_nonneg (D7.PS x) hd _ σ σ'
  have hred_le1 : ∀ u σ σ', Hid2.redrawK (D7.PS x) (Hid2.act (D7.PS x) K.hProm u) σ σ' ≤ 1 := by
    intro u σ σ'
    rw [D7.redrawK_PS]
    unfold Hid2.redrawK
    split_ifs with hc
    · have hmem : σ' ∈ (indepSets x.P.G x.P.S).filter fun τ =>
          τ \ Hid2.act (D7.PS x) K.hProm u = σ \ Hid2.act (D7.PS x) K.hProm u :=
        mem_filter.mpr hc
      have hpos : 0 < ∑ τ ∈ (indepSets x.P.G x.P.S).filter fun τ =>
          τ \ Hid2.act (D7.PS x) K.hProm u = σ \ Hid2.act (D7.PS x) K.hProm u, gibbsW x.P τ :=
        lt_of_lt_of_le (N2.gibbsW_pos x.P hd σ')
          (Finset.single_le_sum (fun τ _ => (N2.gibbsW_pos x.P hd τ).le) hmem)
      exact (div_le_one hpos).mpr
        (Finset.single_le_sum (fun τ _ => (N2.gibbsW_pos x.P hd τ).le) hmem)
    · exact zero_le_one
  have hact_m : Measurable (fun u : D8.Dart x → ℝ => Hid2.act (D7.PS x) K.hProm u) :=
    N2.act_measurable (D7.PS x) hhm
  have hst_m : ∀ s : X.St → Bool,
      Measurable (fun u : D8.Dart x → ℝ => Hid2.statusLaw K.hProm X.stDart u s) := by
    intro s
    refine Finset.measurable_prod univ fun i _ => ?_
    by_cases hs : s i = true
    · simp only [hs, ↓reduceIte]; exact hhm.comp (measurable_pi_apply _)
    · simp only [hs, Bool.false_eq_true, ↓reduceIte]
      exact measurable_const.sub (hhm.comp (measurable_pi_apply _))
  have hred_m : ∀ σ σ' : Finset x.V,
      Measurable (fun u : D8.Dart x → ℝ => Hid2.redrawK (D7.PS x) (Hid2.act (D7.PS x) K.hProm u) σ σ') :=
    fun σ σ' => (measurable_of_finite fun A : Finset x.V => Hid2.redrawK (D7.PS x) A σ σ').comp hact_m
  let wDens : Finset x.V → Finset x.V → (X.St → Bool) → Hid2.Cont x.V X.St → ℝ :=
    fun σ σ' s c => Hid2.statusLaw K.hProm X.stDart c.1 s *
      Hid2.redrawK (D7.PS x) (Hid2.act (D7.PS x) K.hProm c.1) σ σ'
  have hw_m : ∀ σ σ' s, Measurable (wDens σ σ' s) :=
    fun σ σ' s => ((hst_m s).comp measurable_fst).mul ((hred_m σ σ').comp measurable_fst)
  have hw_nn : ∀ σ σ' s c, 0 ≤ wDens σ σ' s c :=
    fun σ σ' s c => mul_nonneg (hst_nn c.1 s) (hred_nn c.1 σ σ')
  have hw_le1 : ∀ σ σ' s c, wDens σ σ' s c ≤ 1 :=
    fun σ σ' s c => mul_le_one₀ (hst_le1 c.1 s) (hred_nn c.1 σ σ') (hred_le1 c.1 σ σ')
  let F : D6.Sample L p x → ℂ := fun η => G η.1 η.2.1 η.2.2.1 η.2.2.2.2.1 η.2.2.2.2.2.1
  have hmF : Measurable F := by
    let disc : D6.Sample L p x → Finset x.V × Finset x.V × (X.St → Bool) :=
      fun η => (η.1, η.2.1, η.2.2.1)
    have hdisc : Measurable disc :=
      measurable_fst.prodMk ((measurable_fst.comp measurable_snd).prodMk
        (measurable_fst.comp (measurable_snd.comp measurable_snd)))
    have hcont_p : Measurable (fun η : D6.Sample L p x => (η.2.2.2.2.1, η.2.2.2.2.2.1)) :=
      (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))).prodMk
        (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))))
    have hF_eq : F = fun η => ∑ a : Finset x.V × Finset x.V × (X.St → Bool),
        if disc η = a then G a.1 a.2.1 a.2.2 η.2.2.2.2.1 η.2.2.2.2.2.1 else 0 := by
      funext η; rw [Finset.sum_ite_eq univ (disc η)]; simp [F, disc]
    rw [hF_eq]
    refine Finset.measurable_sum univ fun a _ =>
      Measurable.ite (hdisc (measurableSet_singleton a)) ((hm a.1 a.2.1 a.2.2).comp hcont_p) measurable_const
  let μterm : Finset x.V → Finset x.V → (X.St → Bool) → Hid2.Z12Om K X → Measure (D6.Sample L p x) :=
    fun σ σ' s ω => ENNReal.ofReal (Hid2.spinLaw x.P σ * Hid2.z12Law K X ω) •
      ((Hid2.contLaw (V := x.V) K X.St).withDensity fun c => ENNReal.ofReal (wDens σ σ' s c)).map
        fun c => (σ, σ', s, ω, c)
  have hF_meas_cont : ∀ σ σ' s,
      Measurable (fun c : Hid2.Cont x.V X.St => G σ σ' s c.1 c.2.1) :=
    fun σ σ' s => (hm σ σ' s).comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  have hF_int_dens : ∀ σ σ' s,
      Integrable (fun c : Hid2.Cont x.V X.St => G σ σ' s c.1 c.2.1)
        ((Hid2.contLaw (V := x.V) K X.St).withDensity fun c => ENNReal.ofReal (wDens σ σ' s c)) := by
    intro σ σ' s
    have hwm_enn : Measurable (fun c : Hid2.Cont x.V X.St => ENNReal.ofReal (wDens σ σ' s c)) :=
      ENNReal.measurable_ofReal.comp (hw_m σ σ' s)
    rw [integrable_withDensity_iff_integrable_smul₀' hwm_enn.aemeasurable
      (ae_of_all _ fun c => ENNReal.ofReal_lt_top)]
    refine Integrable.of_bound
      ((ENNReal.measurable_toReal.comp hwm_enn).aestronglyMeasurable.smul
        (hF_meas_cont σ σ' s).aestronglyMeasurable)
      C (ae_of_all _ fun c => ?_)
    have hsm : ((ENNReal.ofReal (wDens σ σ' s c)).toReal : ℝ) = wDens σ σ' s c :=
      ENNReal.toReal_ofReal (hw_nn σ σ' s c)
    rw [norm_smul, hsm, Real.norm_eq_abs, abs_of_nonneg (hw_nn σ σ' s c)]
    calc wDens σ σ' s c * ‖G σ σ' s c.1 c.2.1‖ ≤ 1 * C :=
          mul_le_mul (hw_le1 σ σ' s c) (hC σ σ' s c.1 c.2.1) (norm_nonneg _) zero_le_one
      _ = C := one_mul C
  have hF_int_term : ∀ σ σ' s ω, Integrable F (μterm σ σ' s ω) := by
    intro σ σ' s ω
    unfold μterm
    refine Integrable.smul_measure ?_ ENNReal.ofReal_ne_top
    have hinj : Measurable (fun c : Hid2.Cont x.V X.St => (σ, σ', s, ω, c)) :=
      measurable_const.prodMk (measurable_const.prodMk (measurable_const.prodMk
        (measurable_const.prodMk measurable_id)))
    exact (integrable_map_measure hmF.aestronglyMeasurable hinj.aemeasurable).mpr
      (hF_int_dens σ σ' s)
  have hsum_int : ∀ {α : Type} (s : Finset α) (ν : α → Measure (D6.Sample L p x)),
      (∀ a ∈ s, Integrable F (ν a)) →
      Integrable F (∑ a ∈ s, ν a) ∧
      ∫ η, F η ∂(∑ a ∈ s, ν a) = ∑ a ∈ s, ∫ η, F η ∂(ν a) := by
    intro α s ν hν
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      obtain ⟨hint, heq⟩ := ih fun b hb => hν b (mem_insert_of_mem hb)
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact ⟨(hν a (mem_insert_self _ _)).add_measure hint,
        by rw [integral_add_measure (hν a (mem_insert_self _ _)) hint, heq]⟩
  have hint_s : ∀ σ σ' s, Integrable F (∑ ω : Hid2.Z12Om K X, μterm σ σ' s ω) :=
    fun σ σ' s => (hsum_int univ _ fun ω _ => hF_int_term σ σ' s ω).1
  have hint_σ' : ∀ σ σ', Integrable F (∑ s : X.St → Bool, ∑ ω : Hid2.Z12Om K X, μterm σ σ' s ω) :=
    fun σ σ' => (hsum_int univ _ fun s _ => hint_s σ σ' s).1
  have hint_σ : ∀ σ, Integrable F (∑ σ' : Finset x.V, ∑ s : X.St → Bool, ∑ ω : Hid2.Z12Om K X, μterm σ σ' s ω) :=
    fun σ => (hsum_int univ _ fun σ' _ => hint_σ' σ σ').1
  have hH_int : ∀ σ σ' s,
      Integrable (fun up : (D8.Dart x → ℝ) × (D8.Dart x → ℝ) =>
        (Hid2.redrawK (D7.PS x) (Hid2.act (D7.PS x) K.hProm up.1) σ σ' : ℂ) *
          ((Hid2.statusLaw K.hProm X.stDart up.1 s : ℂ) * G σ σ' s up.1 up.2))
        (Hid2.cubeLaw.prod Hid2.phaseLaw) := by
    intro σ σ' s
    refine Integrable.of_bound ?_ C (ae_of_all _ fun up => ?_)
    · have h1 : Measurable (fun up : (D8.Dart x → ℝ) × (D8.Dart x → ℝ) =>
          (Hid2.redrawK (D7.PS x) (Hid2.act (D7.PS x) K.hProm up.1) σ σ' : ℂ)) :=
        Complex.continuous_ofReal.measurable.comp ((hred_m σ σ').comp measurable_fst)
      have h2 : Measurable (fun up : (D8.Dart x → ℝ) × (D8.Dart x → ℝ) =>
          (Hid2.statusLaw K.hProm X.stDart up.1 s : ℂ)) :=
        Complex.continuous_ofReal.measurable.comp ((hst_m s).comp measurable_fst)
      exact (h1.mul (h2.mul (hm σ σ' s))).aestronglyMeasurable
    · simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (hred_nn up.1 σ σ'), abs_of_nonneg (hst_nn up.1 s)]
      calc Hid2.redrawK (D7.PS x) (Hid2.act (D7.PS x) K.hProm up.1) σ σ' *
            (Hid2.statusLaw K.hProm X.stDart up.1 s * ‖G σ σ' s up.1 up.2‖)
          ≤ 1 * (1 * C) := mul_le_mul (hred_le1 up.1 σ σ')
            (mul_le_mul (hst_le1 up.1 s) (hC σ σ' s up.1 up.2) (norm_nonneg _) zero_le_one)
            (mul_nonneg (hst_nn up.1 s) (norm_nonneg _)) zero_le_one
        _ = C := by ring
  have hterm_eval : ∀ σ σ' s ω,
      (∫ η, F η ∂μterm σ σ' s ω) =
        ((Hid2.spinLaw x.P σ * Hid2.z12Law K X ω : ℝ) : ℂ) *
          ∫ u : D8.Dart x → ℝ, ∫ φ : D8.Dart x → ℝ,
            ((Hid2.redrawK (D7.PS x) (Hid2.act (D7.PS x) K.hProm u) σ σ' : ℂ) *
              ((Hid2.statusLaw K.hProm X.stDart u s : ℂ) * G σ σ' s u φ))
          ∂Hid2.phaseLaw ∂Hid2.cubeLaw := by
    intro σ σ' s ω
    unfold μterm
    rw [integral_smul_measure, ENNReal.toReal_ofReal (mul_nonneg (hsp0 σ) (hz0' ω)),
      Complex.real_smul]
    congr 1
    have hinj : Measurable (fun c : Hid2.Cont x.V X.St => (σ, σ', s, ω, c)) :=
      measurable_const.prodMk (measurable_const.prodMk (measurable_const.prodMk
        (measurable_const.prodMk measurable_id)))
    rw [integral_map hinj.aemeasurable hmF.aestronglyMeasurable]
    simp only [F]
    rw [integral_withDensity_eq_integral_toReal_smul
      (show Measurable (fun c : Hid2.Cont x.V X.St => ENNReal.ofReal (wDens σ σ' s c)) from
        ENNReal.measurable_ofReal.comp (hw_m σ σ' s))
      (ae_of_all _ fun c => ENNReal.ofReal_lt_top)]
    have hrew : (fun c : Hid2.Cont x.V X.St => (ENNReal.ofReal (wDens σ σ' s c)).toReal • G σ σ' s c.1 c.2.1) =
        fun c : Hid2.Cont x.V X.St =>
          ((Hid2.redrawK (D7.PS x) (Hid2.act (D7.PS x) K.hProm c.1) σ σ' : ℂ) *
            ((Hid2.statusLaw K.hProm X.stDart c.1 s : ℂ) * G σ σ' s c.1 c.2.1)) := by
      funext c
      rw [ENNReal.toReal_ofReal (hw_nn σ σ' s c), Complex.real_smul]
      simp only [wDens, Complex.ofReal_mul]; ring
    rw [hrew]
    have hproj : Integrable (fun c : Hid2.Cont x.V X.St =>
        (Hid2.redrawK (D7.PS x) (Hid2.act (D7.PS x) K.hProm c.1) σ σ' : ℂ) *
          ((Hid2.statusLaw K.hProm X.stDart c.1 s : ℂ) * G σ σ' s c.1 c.2.1))
        (Hid2.cubeLaw.prod (Hid2.phaseLaw.prod (Hid2.thLaw K X.St))) := by
      refine Integrable.of_bound ?_ C (ae_of_all _ fun c => ?_)
      · have h1 : Measurable (fun c : Hid2.Cont x.V X.St =>
            (Hid2.redrawK (D7.PS x) (Hid2.act (D7.PS x) K.hProm c.1) σ σ' : ℂ)) :=
          Complex.continuous_ofReal.measurable.comp ((hred_m σ σ').comp measurable_fst)
        have h2 : Measurable (fun c : Hid2.Cont x.V X.St =>
            (Hid2.statusLaw K.hProm X.stDart c.1 s : ℂ)) :=
          Complex.continuous_ofReal.measurable.comp ((hst_m s).comp measurable_fst)
        exact (h1.mul (h2.mul (hF_meas_cont σ σ' s))).aestronglyMeasurable
      · simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (hred_nn c.1 σ σ'), abs_of_nonneg (hst_nn c.1 s)]
        calc Hid2.redrawK (D7.PS x) (Hid2.act (D7.PS x) K.hProm c.1) σ σ' *
              (Hid2.statusLaw K.hProm X.stDart c.1 s * ‖G σ σ' s c.1 c.2.1‖)
            ≤ 1 * (1 * C) := mul_le_mul (hred_le1 c.1 σ σ')
              (mul_le_mul (hst_le1 c.1 s) (hC σ σ' s c.1 c.2.1) (norm_nonneg _) zero_le_one)
              (mul_nonneg (hst_nn c.1 s) (norm_nonneg _)) zero_le_one
          _ = C := by ring
    unfold Hid2.contLaw
    rw [integral_prod _ hproj]
    refine integral_congr_ae (ae_of_all _ fun u => ?_)
    dsimp only
    rw [integral_fun_fst (f := fun φ : D8.Dart x → ℝ =>
      (Hid2.redrawK (D7.PS x) (Hid2.act (D7.PS x) K.hProm u) σ σ' : ℂ) *
        ((Hid2.statusLaw K.hProm X.stDart u s : ℂ) * G σ σ' s u φ))]
    simp [Measure.real]
  have hinner_ph : ∀ σ σ' s u,
      Integrable (fun φ : D8.Dart x → ℝ =>
        (Hid2.redrawK (D7.PS x) (Hid2.act (D7.PS x) K.hProm u) σ σ' : ℂ) *
          ((Hid2.statusLaw K.hProm X.stDart u s : ℂ) * G σ σ' s u φ)) Hid2.phaseLaw := by
    intro σ σ' s u
    refine Integrable.of_bound ?_ C (ae_of_all _ fun φ => ?_)
    · exact (measurable_const.mul (measurable_const.mul
        ((hm σ σ' s).comp (measurable_const.prodMk measurable_id)))).aestronglyMeasurable
    · simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (hred_nn u σ σ'), abs_of_nonneg (hst_nn u s)]
      calc Hid2.redrawK (D7.PS x) (Hid2.act (D7.PS x) K.hProm u) σ σ' *
            (Hid2.statusLaw K.hProm X.stDart u s * ‖G σ σ' s u φ‖)
          ≤ 1 * (1 * C) := mul_le_mul (hred_le1 u σ σ')
            (mul_le_mul (hst_le1 u s) (hC σ σ' s u φ) (norm_nonneg _) zero_le_one)
            (mul_nonneg (hst_nn u s) (norm_nonneg _)) zero_le_one
        _ = C := by ring
  have hsample : D7.sampleLaw L p x =
      ∑ σ : Finset x.V, ∑ σ' : Finset x.V, ∑ s : X.St → Bool, ∑ ω : Hid2.Z12Om K X, μterm σ σ' s ω := by
    show Hid2.muPhi2 K (D7.PS x) X = _
    unfold Hid2.muPhi2
    rw [D7.spinLaw_PS]
  change ∫ η, F η ∂D7.sampleLaw L p x = _
  rw [hsample, (hsum_int univ _ fun σ _ => hint_σ σ).2]
  have hstep : ∀ σ : Finset x.V,
      (∫ η, F η ∂(∑ σ' : Finset x.V, ∑ s : X.St → Bool, ∑ ω : Hid2.Z12Om K X, μterm σ σ' s ω)) =
        (Hid2.spinLaw x.P σ : ℂ) *
          ∫ u : D8.Dart x → ℝ, ∫ φ : D8.Dart x → ℝ,
            (∑ σ' : Finset x.V, (Hid2.redrawK (D7.PS x) (Hid2.act (D7.PS x) K.hProm u) σ σ' : ℂ) *
              ∑ s : X.St → Bool, (Hid2.statusLaw K.hProm X.stDart u s : ℂ) * G σ σ' s u φ)
            ∂Hid2.phaseLaw ∂Hid2.cubeLaw := by
    intro σ
    rw [(hsum_int univ _ fun σ' _ => hint_σ' σ σ').2]
    simp_rw [(hsum_int univ _ fun s _ => hint_s σ _ s).2]
    simp_rw [(hsum_int univ _ fun ω _ => hF_int_term σ _ _ ω).2]
    simp_rw [hterm_eval, Complex.ofReal_mul, mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]
    have hz1c : (∑ ω : Hid2.Z12Om K X, (Hid2.z12Law K X ω : ℂ)) = 1 := by
      rw [← Complex.ofReal_sum, hz1', Complex.ofReal_one]
    simp_rw [hz1c, one_mul]
    congr 1
    have h_int_u : ∀ σ' s, Integrable (fun u : D8.Dart x → ℝ => ∫ φ : D8.Dart x → ℝ,
        (Hid2.redrawK (D7.PS x) (Hid2.act (D7.PS x) K.hProm u) σ σ' : ℂ) *
          ((Hid2.statusLaw K.hProm X.stDart u s : ℂ) * G σ σ' s u φ) ∂Hid2.phaseLaw) Hid2.cubeLaw :=
      fun σ' s => (hH_int σ σ' s).integral_prod_left
    simp_rw [← integral_finsetSum univ fun s _ => h_int_u _ s]
    rw [← integral_finsetSum univ fun σ' _ => integrable_finsetSum univ fun s _ => h_int_u σ' s]
    refine integral_congr_ae (ae_of_all _ fun u => ?_)
    simp_rw [← integral_finsetSum univ fun s _ => hinner_ph σ _ s u]
    rw [← integral_finsetSum univ fun σ' _ => integrable_finsetSum univ fun s _ => hinner_ph σ σ' s u]
    refine integral_congr_ae (ae_of_all _ fun φ => ?_)
    refine Finset.sum_congr rfl fun σ' _ => (Finset.mul_sum ..).symm
  simp_rw [hstep]
  rw [← Finset.sum_subset (Finset.subset_univ (indepSets x.P.G x.P.S))]
  · refine Finset.sum_congr rfl fun σ hσ => by simp only [Hid2.spinLaw, if_pos hσ]; rfl
  · intro σ _ hσ; simp [Hid2.spinLaw, hσ]

/-- Key lookup in `(D6.hidden x L p).toV2.St` for a valid slot `(j, s₀)` and `G`-adjacent dart `q`. -/
def slotStKey (w : Word d x.t) (j : ℕ) (s₀ : Fin d) (q : D8.Dart x)
    (hpre : D6.previous x w j = none → D6.vertex x w j = x.P.root)
    (hpre_adj : ∀ v', D6.previous x w j = some v' → x.P.G.Adj v' (D6.vertex x w j))
    (hq : x.P.G.Adj q.1 q.2) : (D6.hidden x L p).toV2.St :=
  ⟨(D6.vertex x w j, ((D6.previous x w j).getD x.P.root, D6.vertex x w j), s₀, q, 0), by
    change _ ∈ D6.keys x
    unfold D6.keys
    refine mem_filter.mpr ⟨mem_univ _, rfl, ?_, hq⟩
    cases hp0 : D6.previous x w j with
    | none => right; simp only [hp0, Option.getD_none]; exact Prod.ext rfl (hpre hp0)
    | some v' => left; simp only [hp0, Option.getD_some]; exact hpre_adj v' hp0⟩

theorem slotStKey_spec (w : Word d x.t) (j : ℕ) (s₀ : Fin d) (q : D8.Dart x)
    (hpre : D6.previous x w j = none → D6.vertex x w j = x.P.root)
    (hpre_adj : ∀ v', D6.previous x w j = some v' → x.P.G.Adj v' (D6.vertex x w j))
    (hq : x.P.G.Adj q.1 q.2) (s : (D6.hidden x L p).toV2.St → Bool) :
    (D6.hidden x L p).toV2.stDart (slotStKey L p x w j s₀ q hpre hpre_adj hq) = q ∧
    D6.promote x w (D6.statusOf x (D6.hidden x L p) s) (some (j, s₀)) q.1 q.2 =
      s (slotStKey L p x w j s₀ q hpre hpre_adj hq) := by
  refine ⟨rfl, ?_⟩
  have hmem : (D6.vertex x w j, ((D6.previous x w j).getD x.P.root, D6.vertex x w j), s₀, (q.1, q.2),
      (D6.hidden x L p).copyD (D6.vertex x w j) s₀) ∈ (D6.hidden x L p).keys :=
    (slotStKey L p x w j s₀ q hpre hpre_adj hq).2
  simp only [D6.promote, D6.statusOf, Hid3.HidIdx3.stOfD, dif_pos hmem, slotStKey]
  rfl

/-- Splitting a Bernoulli expectation over a predicate `P : E → Prop` when `f` depends only on `P`
and `g` depends only on `¬ P`. -/
private theorem statusAvg_split_pred {E : Type*} [Fintype E] [DecidableEq E]
    (π : E → ℝ) (P : E → Prop) [DecidablePred P]
    (f g : (E → Bool) → ℂ)
    (hf : ∀ s₁ s₂, (∀ e, P e → s₁ e = s₂ e) → f s₁ = f s₂)
    (hg : ∀ s₁ s₂, (∀ e, ¬ P e → s₁ e = s₂ e) → g s₁ = g s₂) :
    SCCube.statusAvg π (fun s => f s * g s) = SCCube.statusAvg π f * SCCube.statusAvg π g := by
  let eP : (E → Bool) ≃ ({e // P e} → Bool) × ({e // ¬ P e} → Bool) :=
    Equiv.piEquivPiSubtypeProd P (fun _ => Bool)
  let w1 : ({e // P e} → Bool) → ℝ := fun τ => ∏ e, if τ e = true then π e.1 else 1 - π e.1
  let w2 : ({e // ¬ P e} → Bool) → ℝ := fun τ => ∏ e, if τ e = true then π e.1 else 1 - π e.1
  have hw_split : ∀ s : E → Bool, SCCube.statusWt π s = w1 (eP s).1 * w2 (eP s).2 := by
    intro s
    unfold SCCube.statusWt w1 w2
    rw [← Fintype.prod_subtype_mul_prod_subtype P]
    rfl
  let f' : ({e // P e} → Bool) → ℂ := fun τ => f (eP.symm (τ, fun _ => false))
  let g' : ({e // ¬ P e} → Bool) → ℂ := fun τ => g (eP.symm (fun _ => false, τ))
  have hf_eq : f = fun s => f' (eP s).1 := funext fun s => hf _ _ fun e he => by
    simp [eP, Equiv.piEquivPiSubtypeProd, he]
  have hg_eq : g = fun s => g' (eP s).2 := funext fun s => hg _ _ fun e he => by
    simp [eP, Equiv.piEquivPiSubtypeProd, he]
  have hcalc : ∀ (h1 : ({e // P e} → Bool) → ℂ) (h2 : ({e // ¬ P e} → Bool) → ℂ),
      SCCube.statusAvg π (fun s => h1 (eP s).1 * h2 (eP s).2) =
        (∑ τ, (w1 τ : ℂ) * h1 τ) * (∑ τ, (w2 τ : ℂ) * h2 τ) := by
    intro h1 h2
    unfold SCCube.statusAvg
    simp_rw [hw_split, Complex.ofReal_mul]
    rw [← Equiv.sum_comp eP.symm, Fintype.sum_prod_type]
    simp only [Equiv.apply_symm_apply]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun τ1 _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ2 _ => by ring
  have hsum1 : ∑ τ, (w1 τ : ℂ) = 1 := by
    rw [← Complex.ofReal_sum, statusWt_sum_one (fun e : {e // P e} => π e.1), Complex.ofReal_one]
  have hsum2 : ∑ τ, (w2 τ : ℂ) = 1 := by
    rw [← Complex.ofReal_sum, statusWt_sum_one (fun e : {e // ¬ P e} => π e.1), Complex.ofReal_one]
  have hf1 : SCCube.statusAvg π f = ∑ τ, (w1 τ : ℂ) * f' τ := by
    have h := hcalc f' (fun _ => 1)
    simp only [mul_one, hsum2] at h
    rwa [hf_eq]
  have hg1 : SCCube.statusAvg π g = ∑ τ, (w2 τ : ℂ) * g' τ := by
    have h := hcalc (fun _ => 1) g'
    simp only [one_mul, mul_one, hsum1] at h
    rwa [hg_eq]
  rw [hf1, hg1, ← hcalc f' g']
  congr 1; funext s; rw [hf_eq, hg_eq]

/-- Generic Bernoulli expectation factorization over disjoint subsets of keys:
if each `F_k` depends only on `s` restricted to `S_k`, and the `S_k` are pairwise disjoint, then
the `statusLaw` expectation of `∏_k F_k(s)` equals `∏_k E_{statusLaw}[F_k]`. -/
theorem statusLaw_prod_indep {E : Type*} [Fintype E] [DecidableEq E]
    (π : E → ℝ) {ι : Type*} [DecidableEq ι] (I : Finset ι)
    (S : ι → Finset E) (hdisj : (I : Set ι).PairwiseDisjoint S)
    (F : ι → (E → Bool) → ℂ)
    (hdep : ∀ k ∈ I, ∀ s₁ s₂ : E → Bool, (∀ e ∈ S k, s₁ e = s₂ e) → F k s₁ = F k s₂) :
    SCCube.statusAvg π (fun s => ∏ k ∈ I, F k s) =
      ∏ k ∈ I, SCCube.statusAvg π (F k) := by
  induction I using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    unfold SCCube.statusAvg SCCube.statusWt
    simp only [mul_one, ← Complex.ofReal_sum]
    rw [statusWt_sum_one π, Complex.ofReal_one]
  | insert a I ha ih =>
    simp_rw [Finset.prod_insert ha]
    have hdisj_a : Disjoint (S a) (I.biUnion S) := by
      rw [Finset.disjoint_biUnion_right]
      intro b hb
      exact hdisj (mem_insert_self a I) (mem_insert_of_mem hb) (fun h => ha (h ▸ hb))
    have hsp := statusAvg_split_pred π (fun e => e ∈ S a) (F a) (fun s => ∏ k ∈ I, F k s)
      (hdep a (mem_insert_self a I)) (fun s₁ s₂ h => Finset.prod_congr rfl fun k hk =>
        hdep k (mem_insert_of_mem hk) s₁ s₂ fun e he =>
          h e (disjoint_right.mp hdisj_a (mem_biUnion.mpr ⟨k, hk, he⟩)))
    rw [hsp, ih (hdisj.subset (Finset.subset_insert a I))
      (fun k hk => hdep k (mem_insert_of_mem hk))]

/-- Restricting a Bernoulli expectation to the subset `{e // P e}` when `F` depends only on `P`. -/
private theorem statusAvg_restrict_pred {E : Type*} [Fintype E] [DecidableEq E]
    (π : E → ℝ) (P : E → Prop) [DecidablePred P]
    (F : (E → Bool) → ℂ) (hF : ∀ s₁ s₂, (∀ e, P e → s₁ e = s₂ e) → F s₁ = F s₂) :
    SCCube.statusAvg π F =
      ∑ τ : {e // P e} → Bool,
        ((∏ e : {e // P e}, if τ e = true then π e.1 else 1 - π e.1 : ℝ) : ℂ) *
          F (fun e => if h : P e then τ ⟨e, h⟩ else false) := by
  let eP : (E → Bool) ≃ ({e // P e} → Bool) × ({e // ¬ P e} → Bool) :=
    Equiv.piEquivPiSubtypeProd P (fun _ => Bool)
  unfold SCCube.statusAvg
  rw [← Equiv.sum_comp eP.symm, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun τ1 _ => ?_
  have hFc : ∀ τ2 : {e // ¬ P e} → Bool,
      F (eP.symm (τ1, τ2)) = F (fun e => if h : P e then τ1 ⟨e, h⟩ else false) := fun τ2 =>
    hF _ _ fun e he => by simp [eP, Equiv.piEquivPiSubtypeProd, he]
  have hw : ∀ τ2 : {e // ¬ P e} → Bool,
      SCCube.statusWt π (eP.symm (τ1, τ2)) =
      (∏ e : {e // P e}, if τ1 e = true then π e.1 else 1 - π e.1) *
      (∏ e : {e // ¬ P e}, if τ2 e = true then π e.1 else 1 - π e.1) := by
    intro τ2
    unfold SCCube.statusWt
    rw [← Fintype.prod_subtype_mul_prod_subtype P]
    congr 1
    · refine Fintype.prod_congr _ _ fun e => by simp [eP, Equiv.piEquivPiSubtypeProd, e.2]
    · refine Fintype.prod_congr _ _ fun e => by simp [eP, Equiv.piEquivPiSubtypeProd, e.2]
  simp_rw [hFc, hw, Complex.ofReal_mul, mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]
  rw [← Complex.ofReal_sum, statusWt_sum_one (fun e : {e // ¬ P e} => π e.1),
    Complex.ofReal_one, one_mul]

/-- Pulling back a `Dart`-indexed function through a single slot's `D6.promote` preserves
the Bernoulli status average (for any function depending only on `G`-adjacent darts). -/
theorem statusAvg_slot_eq (w : Word d x.t) (j : ℕ) (s₀ : Fin d)
    (hpre : D6.previous x w j = none → D6.vertex x w j = x.P.root)
    (hpre_adj : ∀ v', D6.previous x w j = some v' → x.P.G.Adj v' (D6.vertex x w j))
    (u : D8.Dart x → ℝ) (F : (D8.Dart x → Bool) → ℂ)
    (hF_adj : ∀ pm₁ pm₂ : D8.Dart x → Bool,
      (∀ q : D8.Dart x, x.P.G.Adj q.1 q.2 → pm₁ q = pm₂ q) → F pm₁ = F pm₂) :
    SCCube.statusAvg (fun k : (D6.hidden x L p).toV2.St => (D6.Grid L p x).hProm (u ((D6.hidden x L p).toV2.stDart k)))
      (fun s => F (fun q => D6.promote x w (D6.statusOf x (D6.hidden x L p) s) (some (j, s₀)) q.1 q.2)) =
    SCCube.statusAvg (fun q : D8.Dart x => (D6.Grid L p x).hProm (u q)) F := by
  classical
  let K := D6.Grid L p x
  let X := (D6.hidden x L p).toV2
  let Pq : D8.Dart x → Prop := fun q => x.P.G.Adj q.1 q.2
  let emb : {q : D8.Dart x // Pq q} → X.St :=
    fun q => slotStKey L p x w j s₀ q.1 hpre hpre_adj q.2
  have hemb_inj : Function.Injective emb := fun q₁ q₂ h =>
    Subtype.ext (congrArg (fun k : X.St => k.1.2.2.2.1) h)
  let Pk : X.St → Prop := fun k => ∃ q : {q : D8.Dart x // Pq q}, emb q = k
  let eqSt : {q : D8.Dart x // Pq q} ≃ {k : X.St // Pk k} :=
    Equiv.ofBijective (fun q => ⟨emb q, q, rfl⟩)
      ⟨fun q₁ q₂ h => hemb_inj (congrArg Subtype.val h), fun ⟨k, q, hq⟩ => ⟨q, Subtype.ext hq⟩⟩
  have hdepL : ∀ s₁ s₂ : X.St → Bool, (∀ k, Pk k → s₁ k = s₂ k) →
      F (fun q => D6.promote x w (D6.statusOf x (D6.hidden x L p) s₁) (some (j, s₀)) q.1 q.2) =
      F (fun q => D6.promote x w (D6.statusOf x (D6.hidden x L p) s₂) (some (j, s₀)) q.1 q.2) := by
    intro s₁ s₂ hs
    refine hF_adj _ _ fun q hq => ?_
    rw [(slotStKey_spec L p x w j s₀ q hpre hpre_adj hq s₁).2,
      (slotStKey_spec L p x w j s₀ q hpre hpre_adj hq s₂).2]
    exact hs (emb ⟨q, hq⟩) ⟨⟨q, hq⟩, rfl⟩
  rw [statusAvg_restrict_pred _ Pk _ hdepL, statusAvg_restrict_pred _ Pq _ hF_adj]
  refine Fintype.sum_equiv (Equiv.arrowCongr eqSt.symm (Equiv.refl Bool)) _ _ fun τ => ?_
  congr 1
  · congr 1
    refine Fintype.prod_equiv eqSt.symm _ _ fun k => ?_
    have hdart : (D6.hidden x L p).toV2.stDart k.1 = (eqSt.symm k).1 := by
      have hval := congrArg Subtype.val (eqSt.apply_symm_apply k)
      rw [← hval]
      exact (slotStKey_spec L p x w j s₀ (eqSt.symm k).1 hpre hpre_adj (eqSt.symm k).2 (fun _ => false)).1
    simp [hdart]
  · refine hF_adj _ _ fun q hq => ?_
    rw [(slotStKey_spec L p x w j s₀ q hpre hpre_adj hq _).2]
    have hpk : Pk (emb ⟨q, hq⟩) := ⟨⟨q, hq⟩, rfl⟩
    change (if h : Pk (emb ⟨q, hq⟩) then τ ⟨emb ⟨q, hq⟩, h⟩ else false) =
      if h : Pq q then τ (eqSt ⟨q, h⟩) else false
    rw [dif_pos hpk, dif_pos hq]
    rfl

/-- Under `statusLaw > 0`, no leaf of `promAt (layout x K D e) st` can have a label in `actGS x K u`. -/
theorem leaves_not_mem_actGS (w : Word d x.t)
    {j : ℕ} {s₀ : Fin d} {u₀ : x.V} {i : D6.Index d x.t} {n : ℕ}
    (hphys : D6.physical x w i = some (j, s₀))
    (hadj : x.P.GS.Adj (D6.vertex x w j) u₀)
    (hpre : D6.previous x w j = none → D6.vertex x w j = x.P.root)
    (hpre_adj : ∀ v', D6.previous x w j = some v' → x.P.G.Adj v' (D6.vertex x w j))
    (hcut : IsCut x.P.GS (d - 1 + 1) u₀ (some (D8.slot x w i n).u) (D8.slot x w i n).c)
    (e : D8.Deform d) (u : D8.Dart x → ℝ) (pm : D8.Dart x → Bool)
    (hpm_pos : 0 < SCCube.statusWt (fun q : D8.Dart x => (D6.Grid L p x).hProm (u q)) pm) :
    let K := D6.Grid L p x
    let D := D8.slot x w i n
    let pins := D8.terminals x K D e
    let st := D8.marks x D (pins ∪ D8.terminals x K D none) pm
    let T := SC.Proj.promAt (D8.layout x K D e) st
    ∀ γ ∈ SC.Proj.leaves T, ∀ y, CompT11.layLab D.c γ = some y → y ∉ actGS x K u := by
  classical
  intro K D pins st T γ hγ y hy hact
  have hact' := (mem_filter.mp hact).2
  have hpm_ne0 : ∀ q : D8.Dart x, pm q = true → K.hProm (u q) ≠ 0 := fun q hq => by
    have hne := Finset.prod_ne_zero_iff.mp (ne_of_gt hpm_pos) q (mem_univ q)
    simpa [hq] using hne
  have hpm_ne1 : ∀ q : D8.Dart x, pm q = false → K.hProm (u q) ≠ 1 := fun q hq => by
    have hne := Finset.prod_ne_zero_iff.mp (ne_of_gt hpm_pos) q (mem_univ q)
    simp only [hq, Bool.false_eq_true, ↓reduceIte] at hne
    exact fun h1 => hne (by rw [h1, sub_self])
  have promAt_leaf_cases : ∀ (t : PTree (d - 1)) (st' : SC.Proj.Pos (d - 1) → Bool)
      (γ : SC.Proj.Pos (d - 1)), γ ∈ SC.Proj.leaves (SC.Proj.promAt t st') →
      (γ ∈ SC.Proj.leaves t ∧ (γ ≠ [] → st' γ = false)) ∨
      (γ ∈ SC.Proj.nodes t ∧ ∃ k : Fin (d - 1 + 1),
        γ ++ [k] ∈ SC.Proj.leaves t ∧ st' (γ ++ [k]) = true) := by
    intro t
    induction t with
    | leaf =>
      intro st' γ hγ
      obtain rfl := CompT11.N.mem_leaves_leaf_t11.mp hγ
      exact Or.inl ⟨CompT11.N.mem_leaves_leaf_t11.mpr rfl, fun h => absurd rfl h⟩
    | node c ih =>
      intro st' γ hγ
      simp only [SC.Proj.promAt] at hγ
      split_ifs at hγ with hex
      · obtain rfl := CompT11.N.mem_leaves_leaf_t11.mp hγ
        obtain ⟨k, hlf, hstk⟩ := hex
        have hck : c k = leaf := by cases h : c k <;> simp [h, SC.Proj.isLeaf] at hlf ⊢
        refine Or.inr ⟨CompT11.nil_mem_nodes_node_t11 c, k, ?_, hstk⟩
        exact CompT11.N.mem_leaves_node_t11.mpr ⟨k, [], rfl, by rw [hck]; exact CompT11.N.mem_leaves_leaf_t11.mpr rfl⟩
      · obtain ⟨k, γ', rfl, hγ'⟩ := CompT11.N.mem_leaves_node_t11.mp hγ
        rcases ih k (fun δ => st' (k :: δ)) γ' hγ' with ⟨hL, hstF⟩ | ⟨hN, k', hLk, hstk⟩
        · refine Or.inl ⟨CompT11.N.mem_leaves_node_t11.mpr ⟨k, γ', rfl, hL⟩, fun _ => ?_⟩
          cases γ' with
          | nil =>
            have hck : c k = leaf := by
              cases h : c k with
              | leaf => rfl
              | node c' =>
                rw [h] at hL
                obtain ⟨_, _, hc, _⟩ := CompT11.N.mem_leaves_node_t11.mp hL
                cases hc
            by_contra htrue
            have hst' : st' [k] = true := by cases h : st' [k] <;> simp_all
            exact hex ⟨k, by rw [hck]; rfl, hst'⟩
          | cons _ _ => exact hstF (by simp)
        · exact Or.inr ⟨(CompT11.mem_nodes_cons_t11 k γ').mpr hN, k',
            CompT11.N.mem_leaves_node_t11.mpr ⟨k, γ' ++ [k'], rfl, hLk⟩, hstk⟩
  have hnil_not_leaf : ([] : SC.Proj.Pos (d - 1)) ∉ SC.Proj.leaves (D8.layout x K D e) := by
    have hrootS : ([] : List (Fin (d - 1 + 1 + 1))) ∈ D.c.S := hcut.root_mem
    have hT0 : T0D D ≠ leaf := by unfold T0D CompT11.layT; simp [CompT11.treeOf, hrootS]
    have hlay : D8.layout x K D e ≠ leaf := by
      cases e with
      | none => exact hT0
      | some sv =>
        unfold D8.layout
        cases ht : T0D D with
        | leaf => exact absurd ht hT0
        | node c => simp only [SC.Proj.shortAt]; split_ifs <;> simp [PTree.cap]
    cases h : D8.layout x K D e with
    | leaf => exact absurd h hlay
    | node c =>
      intro hm
      obtain ⟨_, _, hc, _⟩ := CompT11.N.mem_leaves_node_t11.mp hm
      cases hc
  rcases promAt_leaf_cases (D8.layout x K D e) st γ hγ with ⟨hL, hstF⟩ | ⟨hN, k, hLk, hstk⟩
  · have hne : γ ≠ [] := fun h0 => hnil_not_leaf (h0 ▸ hL)
    have hpin : γ ∈ pins := mem_filter.mpr ⟨hL, by simp [hy]⟩
    have hpm0 : pm (D8.occEdgeD D γ) = false := by
      simpa [st, D8.marks, hpin] using hstF hne
    obtain ⟨δ, hδ, hwδ, hlabδ⟩ := CompT11.layLab_word_t11 D.c hcut.root_mem hy
    obtain ⟨α, i₀, hwa, rfl⟩ := wordOf_dropLast hne hwδ
    have hadj_gs := hcut.adj (α ++ [i₀]) hδ (by simp)
    rw [List.dropLast_concat] at hadj_gs
    have hocc : D8.occEdgeD D γ = (y, D.c.lab α) := by
      unfold D8.occEdgeD D8.zVD
      rw [if_neg hne, hy]
      simp [CompT11.layLab, hwa]
    have hne1 := hpm_ne1 (y, D.c.lab α) (hocc ▸ hpm0)
    exact hne1 (hact' (D.c.lab α) (hlabδ ▸ hadj_gs.symm)).1
  · have hst_true : γ ++ [k] ∈ pins ∪ D8.terminals x K D none ∧
        pm (D8.occEdgeD D (γ ++ [k])) = true := by
      simpa [st, D8.marks, Bool.and_eq_true, decide_eq_true_eq] using hstk
    have hsome_k : (CompT11.layLab D.c (γ ++ [k])).isSome := by
      rcases mem_union.mp hst_true.1 with h1 | h2
      · exact (mem_filter.mp h1).2
      · exact (mem_filter.mp h2).2
    obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp hsome_k
    have hocc : D8.occEdgeD D (γ ++ [k]) = (c, y) := by
      unfold D8.occEdgeD D8.zVD
      rw [if_neg (by simp), List.dropLast_concat, hc, hy]
      rfl
    obtain ⟨δ, hδ, hwδ, hlabδ⟩ := CompT11.layLab_word_t11 D.c hcut.root_mem hc
    obtain ⟨α, i₀, hwa, rfl⟩ := wordOf_dropLast (by simp : γ ++ [k] ≠ []) hwδ
    rw [List.dropLast_concat] at hwa
    have hya : D.c.lab α = y := by simpa [CompT11.layLab, hwa] using hy
    have hadj_gs := hcut.adj (α ++ [i₀]) hδ (by simp)
    rw [List.dropLast_concat, hya, hlabδ] at hadj_gs
    exact hpm_ne0 (c, y) (hocc ▸ hst_true.2) (hact' c hadj_gs).2

end Disintegration

end CritFPTAS.CA1V2J.P7.altAgy
