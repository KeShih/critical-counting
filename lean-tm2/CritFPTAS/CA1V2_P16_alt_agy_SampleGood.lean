import CritFPTAS.CA1V2_P16_alt_agy_SiteGas

/-!
# CA-1 v2, P16 (`altAgy`). Full `SampleGood` Support Event and `kbd_of_siteFineCoreOfGood`

Upgrades `altAgyR2.onLiveIndep` (`η.1 ∈ indepSets x.P.G x.P.S`) to the full `D7.sampleLaw`-a.e.
support event `SampleGood`:
1. `η.1 ∈ indepSets x.P.G x.P.S` (spin `σ` is an independent set in `S`),
2. `η.2.1 ∈ indepSets x.P.G x.P.S` (redraw `σ'` is an independent set in `S`),
3. `η.2.1 \ act(u) = η.1 \ act(u)` (spin and redraw agree outside the active set `𝒜(u)`),
4. `0 < Hid2.statusLaw K₀.hProm X₀.toV2.stDart u s` (every drawn status has positive probability).

Exports `sampleLaw_sampleGood_ae`, `onLiveSampleGood`, `square_of_live_sampleGood`,
`SiteFineCoreOfGood`, and `kbd_of_siteFineCoreOfGood`.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P16.altAgy

open Finset MeasureTheory AH SCB25 ReadoutAsm CA2 SC.Phi D4 P21 P16
open CritFPTAS.CA1V2J.P16.altAgy.W2

set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

/-! ## 1. The `D7.sampleLaw`-a.e. support event `SampleGood` -/

section SampleGoodEvent

variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d)

local notation "L₀" => (plan hd Q ε h)
local notation "K₀" => (D6.Grid L₀ p x)
local notation "X₀" => (D6.hidden x L₀ p)
local notation "H₀" => (D6.Sample L₀ p x)
local notation "A₀" => (D7.Cover L₀ p x)
local notation "a₀" => (coverWt L₀ p x)
local notation "τ₀" => (D0.tolerance hd ε h)
local notation "g₀" => (D0.layout hd ε)
local notation "B₀" => (D0.base0 hd ε h)
local notation "C₀" => (D0.obstacle hd ε)
local notation "M₀" => (make hd Q ε h p x)
local notation "cmp₀" => (comparison hd Q ε h p x)

/-- Full support event of `D7.sampleLaw L₀ p x = Hid2.muPhi2 K₀ (D7.PS x) X₀.toV2`:
both spin and redraw are independent sets in `x.P.S`, they agree off the active set `𝒜(u)`,
and the drawn status table has strictly positive Bernoulli weight under `K₀.hProm (u ·)`. -/
def SampleGood (η : H₀) : Prop :=
  let A := Hid2.act (D7.PS x) (K₀).hProm (Hid2.cube K₀ (X₀).toV2 η)
  η.1 ∈ indepSets x.P.G x.P.S ∧
  η.2.1 ∈ indepSets x.P.G x.P.S ∧
  η.2.1 \ A = η.1 \ A ∧
  0 < Hid2.statusLaw (K₀).hProm (X₀).toV2.stDart (Hid2.cube K₀ (X₀).toV2 η) η.2.2.1

lemma SampleGood.indep_spin {η : H₀} (hg : SampleGood hd Q ε h p x η) :
    η.1 ∈ indepSets x.P.G x.P.S := hg.1

lemma SampleGood.indep_redraw {η : H₀} (hg : SampleGood hd Q ε h p x η) :
    η.2.1 ∈ indepSets x.P.G x.P.S := hg.2.1

lemma SampleGood.agree_off_act {η : H₀} (hg : SampleGood hd Q ε h p x η) :
    η.2.1 \ Hid2.act (D7.PS x) (K₀).hProm (Hid2.cube K₀ (X₀).toV2 η) =
    η.1 \ Hid2.act (D7.PS x) (K₀).hProm (Hid2.cube K₀ (X₀).toV2 η) := hg.2.2.1

lemma SampleGood.statusLaw_pos {η : H₀} (hg : SampleGood hd Q ε h p x η) :
    0 < Hid2.statusLaw (K₀).hProm (X₀).toV2.stDart (Hid2.cube K₀ (X₀).toV2 η) η.2.2.1 :=
  hg.2.2.2

private lemma measurable_hProm_cube (q : x.V × x.V) :
    Measurable (fun η : H₀ => (K₀).hProm (Hid2.cube K₀ (X₀).toV2 η q)) := by
  have hK : (K₀).Ok := P16.grid_ok hd Q ε h p x
  have hcont : Continuous (K₀).hProm := (hK.2.2.2.2.2.2.1 0).continuous
  have hcube : Measurable (fun η : H₀ => Hid2.cube K₀ (X₀).toV2 η q) :=
    (measurable_pi_apply q).comp
      (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))))
  exact hcont.measurable.comp hcube

private lemma measurableSet_mem_act (z : x.V) :
    MeasurableSet {η : H₀ | z ∈ Hid2.act (D7.PS x) (K₀).hProm (Hid2.cube K₀ (X₀).toV2 η)} := by
  have heq : {η : H₀ | z ∈ Hid2.act (D7.PS x) (K₀).hProm (Hid2.cube K₀ (X₀).toV2 η)} =
      ⋂ v : {v : x.V // x.P.GS.Adj z v},
        ({η : H₀ | (K₀).hProm (Hid2.cube K₀ (X₀).toV2 η (z, v.1)) = 1} ∩
         {η : H₀ | (K₀).hProm (Hid2.cube K₀ (X₀).toV2 η (v.1, z)) = 0}) := by
    ext η
    simp only [Set.mem_ofPred_eq, D7.mem_act_PS, Set.mem_iInter, Set.mem_inter_iff, Subtype.forall]
  rw [heq]
  refine MeasurableSet.iInter fun v => ?_
  exact ((measurable_hProm_cube hd Q ε h p x (z, v.1)) (measurableSet_singleton 1)).inter
    ((measurable_hProm_cube hd Q ε h p x (v.1, z)) (measurableSet_singleton 0))

lemma measurableSet_sampleGood :
    MeasurableSet {η : H₀ | SampleGood hd Q ε h p x η} := by
  have h1 : MeasurableSet {η : H₀ | η.1 ∈ indepSets x.P.G x.P.S} :=
    measurable_fst MeasurableSet.of_discrete
  have h2 : MeasurableSet {η : H₀ | η.2.1 ∈ indepSets x.P.G x.P.S} :=
    (measurable_fst.comp measurable_snd) MeasurableSet.of_discrete
  have h3 : MeasurableSet {η : H₀ |
      η.2.1 \ Hid2.act (D7.PS x) (K₀).hProm (Hid2.cube K₀ (X₀).toV2 η) =
      η.1 \ Hid2.act (D7.PS x) (K₀).hProm (Hid2.cube K₀ (X₀).toV2 η)} := by
    have heq : {η : H₀ |
        η.2.1 \ Hid2.act (D7.PS x) (K₀).hProm (Hid2.cube K₀ (X₀).toV2 η) =
        η.1 \ Hid2.act (D7.PS x) (K₀).hProm (Hid2.cube K₀ (X₀).toV2 η)} =
        ⋂ z : x.V,
          ({η : H₀ | z ∈ Hid2.act (D7.PS x) (K₀).hProm (Hid2.cube K₀ (X₀).toV2 η)} ∪
           {η : H₀ | z ∈ η.2.1 ↔ z ∈ η.1}) := by
      ext η
      simp only [Set.mem_ofPred_eq, Finset.ext_iff, Finset.mem_sdiff, Set.mem_iInter,
        Set.mem_union]
      constructor
      · intro h z
        by_cases hz : z ∈ Hid2.act (D7.PS x) (K₀).hProm (Hid2.cube K₀ (X₀).toV2 η)
        · exact Or.inl hz
        · right; simpa [hz] using h z
      · intro h z
        rcases h z with hz | hiff
        · simp [hz]
        · simp [hiff]
    rw [heq]
    refine MeasurableSet.iInter fun z => (measurableSet_mem_act hd Q ε h p x z).union ?_
    have hm : Measurable (fun η : H₀ => (η.1, η.2.1)) :=
      measurable_fst.prodMk (measurable_fst.comp measurable_snd)
    exact hm (MeasurableSet.of_discrete (s := {q : Finset x.V × Finset x.V | z ∈ q.2 ↔ z ∈ q.1}))
  have h4 : MeasurableSet {η : H₀ |
      0 < Hid2.statusLaw (K₀).hProm (X₀).toV2.stDart (Hid2.cube K₀ (X₀).toV2 η) η.2.2.1} := by
    have heq : {η : H₀ |
        0 < Hid2.statusLaw (K₀).hProm (X₀).toV2.stDart (Hid2.cube K₀ (X₀).toV2 η) η.2.2.1} =
        ⋃ s : (X₀).toV2.St → Bool,
          ({η : H₀ | η.2.2.1 = s} ∩
           {η : H₀ | 0 < Hid2.statusLaw (K₀).hProm (X₀).toV2.stDart
             (Hid2.cube K₀ (X₀).toV2 η) s}) := by
      ext η
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff]
      exact ⟨fun h => ⟨η.2.2.1, rfl, h⟩, fun ⟨s, hs, h⟩ => hs ▸ h⟩
    rw [heq]
    refine MeasurableSet.iUnion fun s => ?_
    have hs1 : MeasurableSet {η : H₀ | η.2.2.1 = s} :=
      (measurable_fst.comp (measurable_snd.comp measurable_snd))
        (MeasurableSet.of_discrete (s := {s}))
    have hms : Measurable (fun η : H₀ =>
        Hid2.statusLaw (K₀).hProm (X₀).toV2.stDart (Hid2.cube K₀ (X₀).toV2 η) s) := by
      unfold Hid2.statusLaw
      refine Finset.measurable_prod univ fun i _ => ?_
      by_cases hsi : s i = true
      · simp only [hsi, ↓reduceIte]
        exact measurable_hProm_cube hd Q ε h p x ((X₀).toV2.stDart i)
      · simp only [hsi]
        exact measurable_const.sub (measurable_hProm_cube hd Q ε h p x ((X₀).toV2.stDart i))
    exact hs1.inter (measurableSet_lt (measurable_const (a := (0 : ℝ))) hms)
  exact h1.inter (h2.inter (h3.inter h4))

theorem sampleLaw_not_sampleGood_zero :
    D7.sampleLaw L₀ p x {η : H₀ | ¬ SampleGood hd Q ε h p x η} = 0 := by
  let S : Set H₀ := {η : H₀ | ¬ SampleGood hd Q ε h p x η}
  have hSm : MeasurableSet S := (measurableSet_sampleGood hd Q ε h p x).compl
  have hK : (K₀).Ok := P16.grid_ok hd Q ε h p x
  have hProm_mem : ∀ y, 0 ≤ (K₀).hProm y ∧ (K₀).hProm y ≤ 1 := hK.2.2.2.2.2.2.2.1
  unfold D7.sampleLaw Hid2.muPhi2
  simp only [Measure.finsetSum_apply, Measure.smul_apply, smul_eq_mul]
  refine Finset.sum_eq_zero fun σ _ => Finset.sum_eq_zero fun σ' _ =>
    Finset.sum_eq_zero fun s _ => Finset.sum_eq_zero fun ω _ => ?_
  by_cases hσ : σ ∈ indepSets x.P.G x.P.S
  · have hmap : Measurable (fun c : Hid2.Cont x.V (X₀).toV2.St => (σ, σ', s, ω, c)) :=
      measurable_const.prodMk (measurable_const.prodMk (measurable_const.prodMk
        (measurable_const.prodMk measurable_id)))
    rw [Measure.map_apply hmap hSm]
    set T : Set (Hid2.Cont x.V (X₀).toV2.St) :=
      (fun c => (σ, σ', s, ω, c)) ⁻¹' S
    have hTm : MeasurableSet T := hmap hSm
    rw [MeasureTheory.withDensity_apply _ hTm]
    have hzero : Set.EqOn
        (fun c : Hid2.Cont x.V (X₀).toV2.St =>
          ENNReal.ofReal (Hid2.statusLaw (K₀).hProm (X₀).toV2.stDart c.1 s *
            Hid2.redrawK (D7.PS x) (Hid2.act (D7.PS x) (K₀).hProm c.1) σ σ'))
        0 T := by
      intro c hc
      have hbad : ¬ SampleGood hd Q ε h p x (σ, σ', s, ω, c) := hc
      have hst_nn : 0 ≤ Hid2.statusLaw (K₀).hProm (X₀).toV2.stDart c.1 s := by
        unfold Hid2.statusLaw
        refine Finset.prod_nonneg fun i _ => ?_
        have h01 := hProm_mem (c.1 ((X₀).toV2.stDart i))
        split_ifs <;> linarith
      by_cases hσ' : σ' ∈ indepSets x.P.G x.P.S
      · by_cases hact : σ' \ Hid2.act (D7.PS x) (K₀).hProm c.1 =
            σ \ Hid2.act (D7.PS x) (K₀).hProm c.1
        · have hst0 : Hid2.statusLaw (K₀).hProm (X₀).toV2.stDart c.1 s = 0 := by
            apply le_antisymm _ hst_nn
            by_contra hpos
            exact hbad ⟨hσ, hσ', hact, lt_of_not_ge hpos⟩
          simp [hst0]
        · have hr0 : Hid2.redrawK (D7.PS x) (Hid2.act (D7.PS x) (K₀).hProm c.1) σ σ' = 0 := by
            unfold Hid2.redrawK
            rw [if_neg (fun h => hact h.2)]
          simp [hr0]
      · have hr0 : Hid2.redrawK (D7.PS x) (Hid2.act (D7.PS x) (K₀).hProm c.1) σ σ' = 0 := by
          unfold Hid2.redrawK
          rw [D7.indepSets_PS, if_neg (fun h => hσ' h.1)]
        simp [hr0]
    have hint : ∫⁻ c in T,
        ENNReal.ofReal (Hid2.statusLaw (K₀).hProm (X₀).toV2.stDart c.1 s *
          Hid2.redrawK (D7.PS x) (Hid2.act (D7.PS x) (K₀).hProm c.1) σ σ')
        ∂Hid2.contLaw K₀ (X₀).toV2.St = 0 := by
      rw [MeasureTheory.setLIntegral_congr_fun hTm hzero]
      simp
    rw [hint, mul_zero]
  · rw [D7.spinLaw_PS]
    simp [Hid2.spinLaw, hσ]

theorem sampleLaw_sampleGood_ae :
    ∀ᵐ η ∂D7.sampleLaw L₀ p x, SampleGood hd Q ε h p x η := by
  rw [ae_iff]
  exact sampleLaw_not_sampleGood_zero hd Q ε h p x

/-! ## 2. `SampleGood`-restricted carrier and `kbd_of_siteFineCoreOfGood` -/

section LiveCarrier
variable (D : P16.Data hd Q ε h p x)
local notation "Φ₀" => (P16.carrier hd Q ε h p x D)
local notation "E₀" => (scoreB26 K₀ x.P X₀ D.eu C₀)

open Classical in
/-- Live-path and `SampleGood`-restricted `PhiB25Data`. Zeroing `Zdirect` off `SampleGood`
preserves `phi_eq` and `Zdirect_int` because `D7.sampleLaw` puts zero mass outside `SampleGood`. -/
def onLiveSampleGood : PhiB25Data x.P Q x.Dr p.rb p.bexp x.n x.t x.T where
  Hid0 := H₀
  μ0 := D7.sampleLaw L₀ p x
  probH0 := D7.sampleLaw_prob L₀ p x hd (P16.grid_ok hd Q ε h p x)
  A20 := A₀
  a20Law := a₀
  a20_nonneg := fun _ => measureReal_nonneg
  a20_sum := cover_sum L₀ p x (P16.grid_ok hd Q ε h p x)
  Phi := fun w ρ u z v => if x.P.live w then (Φ₀).Phi w ρ u z v else 0
  Zdirect := fun w ρ η a u z v =>
    if x.P.live w ∧ SampleGood hd Q ε h p x η then (Φ₀).Zdirect w ρ η a u z v else 0
  phi_eq := by
    intro w ρ u z v
    by_cases hw : x.P.live w
    · simp only [if_pos hw]
      rw [(Φ₀).phi_eq w ρ u z v]
      congr 1
      change (∫ η, ∑ a : A₀, (a₀ a : ℂ) * (Φ₀).Zdirect w ρ η a u z v ∂D7.sampleLaw L₀ p x) =
        ∫ η, ∑ a : A₀, (a₀ a : ℂ) *
          (if x.P.live w ∧ SampleGood hd Q ε h p x η then (Φ₀).Zdirect w ρ η a u z v else 0)
        ∂D7.sampleLaw L₀ p x
      refine integral_congr_ae ?_
      filter_upwards [sampleLaw_sampleGood_ae hd Q ε h p x] with η hη
      have hη' : SampleGood hd Q ε h p x η := hη
      refine sum_congr rfl fun a _ => ?_
      rw [if_pos ⟨hw, hη'⟩]
    · simp [hw]
  Zdirect_int := by
    intro w ρ u z v
    by_cases hw : x.P.live w
    · have hae : ∀ᵐ η ∂D7.sampleLaw L₀ p x,
          (∑ a : A₀, (a₀ a : ℂ) * (Φ₀).Zdirect w ρ η a u z v) =
          (∑ a : A₀, (a₀ a : ℂ) *
            if x.P.live w ∧ SampleGood hd Q ε h p x η then (Φ₀).Zdirect w ρ η a u z v else 0) := by
        filter_upwards [sampleLaw_sampleGood_ae hd Q ε h p x] with η hη
        have hη' : SampleGood hd Q ε h p x η := hη
        refine sum_congr rfl fun a _ => ?_
        rw [if_pos ⟨hw, hη'⟩]
      have haeSq : ∀ᵐ η ∂D7.sampleLaw L₀ p x,
          (∑ a : A₀, a₀ a * ‖(Φ₀).Zdirect w ρ η a u z v‖ ^ 2) =
          (∑ a : A₀, a₀ a *
            ‖if x.P.live w ∧ SampleGood hd Q ε h p x η then (Φ₀).Zdirect w ρ η a u z v else 0‖ ^ 2) := by
        filter_upwards [sampleLaw_sampleGood_ae hd Q ε h p x] with η hη
        have hη' : SampleGood hd Q ε h p x η := hη
        refine sum_congr rfl fun a _ => ?_
        rw [if_pos ⟨hw, hη'⟩]
      exact ⟨((Φ₀).Zdirect_int w ρ u z v).1.congr hae, ((Φ₀).Zdirect_int w ρ u z v).2.congr haeSq⟩
    · simp [hw]
  score := E₀
  score_ge_one := (Φ₀).score_ge_one
  lpred := D.lp
  b29_int := D.exp_int

local notation "Ψ_g" => (onLiveSampleGood hd Q ε h p x D)

/-- Live-charge condition restricted to `SampleGood`. -/
def LiveChargeSampleGood (u : U3) (z v : ℂ) : Prop :=
  ∀ (w : Word d x.t) (η : H₀) (a : A₀),
    (x.P.bareRun w).isSome → maskBare x.P x.n x.T w ≠ 0 →
    P16.variation (D.lp η a u z v) w ≤ (τ₀).ξ * E₀ w η a ∧
    (x.P.live w → SampleGood hd Q ε h p x η →
      ∀ θ s, Copies.charge hd Q ε h p x w η a u z v θ s ≤
        2 * Real.exp (2 * P16.linear (D.lp η a u z v) w + 2 * (τ₀).χ * E₀ w η a))

theorem point_live_sampleGood (u : U3) (z v : ℂ)
    (hc : LiveChargeSampleGood hd Q ε h p x D u z v) :
    B25PointHyps x.P Q x.Dr p.rb p.bexp x.n x.t x.T Ψ_g u z v (g₀).g
      (D0.padding hd ε) (cPiB25 d) B₀ (τ₀).ρ (τ₀).χ (τ₀).χ' (τ₀).ξ := by
  classical
  constructor
  · exact fun η a w hb hm => b28_of_variation _ _ (hc w η a hb hm).1
  intro w η a hb hm
  have hdec : ∃ b : Witness.Sig (permBare x.P w) → ℂ,
      (∀ ρ, (Ψ_g).Zdirect w ρ η a u z v =
        ∑ s, (Witness.wt (permBare x.P w) B₀ (τ₀).ρ s : ℂ) * b s) ∧
      ∀ s, ‖b s‖ ^ 2 ≤ 2 * Real.exp
        (2 * P16.linear (D.lp η a u z v) w + 2 * (τ₀).χ * E₀ w η a) := by
    by_cases hw : x.P.live w ∧ SampleGood hd Q ε h p x η
    · obtain ⟨θ, b, he, hb'⟩ := Copies.decompose hd Q ε h p x w η a u z v
      refine ⟨b, fun ρ => ?_, fun s => (hb' s).trans ((hc w η a hb hm).2 hw.1 hw.2 θ s)⟩
      simp only [onLiveSampleGood, if_pos hw]
      exact he
    · refine ⟨fun _ => 0, fun _ => by simp [onLiveSampleGood, hw], fun s => ?_⟩
      simp only [norm_zero, zero_pow (by decide : 2 ≠ 0)]
      positivity
  obtain ⟨b, he, hb'⟩ := hdec
  have hobs : (1 : ℝ) ≤ C₀ := by
    unfold D0.obstacle; linarith [Nat.cast_nonneg (α := ℝ) (D0.padding hd ε)]
  have hE := scoreB26_ge_one K₀ x.P X₀ D.eu D.nonneg hobs w η a
  have hπ : ((permBare x.P w).card : ℝ) ≤ cPiB25 d * E₀ w η a :=
    (target_pi_count_rObs (by omega : 1 ≤ d) x.P w hb).2.2 _
      (scoreB26_ge _ _ _ _ D.nonneg hobs w η a)
  have hχ : 0 < (τ₀).χ' := (D0.kbdSpec hd ε h).2.2.1
  have hχ' : (τ₀).χ' ≤ 1 / 2 := (D0.kbdSpec hd ε h).2.2.2.1
  have hr := (D0.tolerance_pos hd ε h).2.2.2.2.1
  have hB := zero_lt_one.trans_le (D0.base0_ge hd ε h)
  have hw' : 1 ≤ D0.padding hd ε := by unfold D0.padding; omega
  let P := permBare x.P w
  let k := fun s : Witness.Sig P => s.val.card
  refine ⟨E₀ w η a, Witness.Sig P, inferInstance, fun s => Witness.contracted d m x.t (b s),
    Witness.wt P B₀ (τ₀).ρ, k, k, fun _ => 0, zero_le_one.trans hE, le_rfl, hπ,
    fun s => (Witness.price P hB hr s).le, ?_, fun s => Witness.edge _, ?_, ?_, ?_,
    Witness.strat _ _ _ hw' hB.le hr.le⟩
  · intro ρ
    exact (he ρ).trans (sum_congr rfl fun s _ => congrArg (_ * ·) (Witness.eval _ ρ).symm)
  · exact fun s => Witness.p4 Q w (b s) (hb' s)
  · exact fun s => ⟨Witness.ties (b s) (half_pos hχ) (by linarith only [hχ']) hE,
      mul_nonneg (by positivity) (zero_le_one.trans hE)⟩
  · exact fun s => (Nat.le_add_left _ _).trans (Nat.le_mul_of_pos_left _ hw')

theorem square_of_live_charge_sampleGood (hx : OK (L₀).K ε p x) (D : P16.Data hd Q ε h p x)
    {u : U3} (hu : ∀ j, ‖u j‖ ≤ (L₀).K.ρu) {z : ℂ} (hz : ‖z‖ ≤ Real.exp (L₀).K.ν)
    {v : ℂ} (hv : v ∈ InterpLog.tube (L₀).K.rv)
    (hs : LiveChargeSampleGood hd Q ε h p x D u z v) :
    P16.SquareBound hd Q ε h p x u z v := by
  classical
  refine le_trans (posterior_to_joint hd x.P Q x.Dr p.rb p.bexp x.n x.T
    (fun w ρ => (M₀).kit.model.base.phiAt w ρ u z v)
    (P16.avg hd Q ε h p x u z v) ?_) ?_
  · exact fun w hw ρ =>
      (analytic_proof hd Q ε h p x hx w hw ρ u z v ((P8.dom_tube hd Q ε h).2 hv)).2
  let Φ := onLiveSampleGood hd Q ε h p x D
  have hp := point_live_sampleGood hd Q ε h p x D u z v hs
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hn, hD, hT, _⟩ := hx
  have hK := (D0.kbdSpec hd ε h).2.2.2.2.2.2.2.2 x.P Q
  refine le_trans (le_of_eq (sum_congr rfl fun w _ => ?_))
    (hK x.Dr (x.P.sdl_sandwich_bounds hD) p.rb p.bexp x.n x.t x.T hT
      (fun w ρ _ _ _ => Φ.Phi w ρ u z v) (L₀).K.ρu (L₀).K.ν (L₀).K.rv (L₀).K.CB
      le_rfl ⟨fixed Φ u z v, rfl, ?_, fun y _ r _ s _ =>
        fixed_point Φ u z v hp y r s⟩ u hu z hz v hv)
  · by_cases hw : x.P.live w
    · have he (ρ) : Φ.Phi w ρ u z v = cmp₀ w ρ u z v := by
        simp only [Φ, onLiveSampleGood, if_pos hw]; rfl
      simp_rw [he]
      unfold P16.comparison pathWt
      rw [← sum_mul, ← Complex.ofReal_sum, postW_sum Q hd, Complex.ofReal_one, one_mul,
        norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
        mul_pow, sq_abs, sq_abs, mul_assoc]
    · have h0 : liveMass (x.P.toTree hd) w = 0 :=
        if_neg (show ¬ (x.P.toTree hd).live w from hw)
      simp [pathWt, h0]
  · have h26 := (D0.b26 hd ε h).choose_spec.choose_spec.choose_spec.2.2.2.2 (D7.PS x) Q
    have hk := P16.grid_ok hd Q ε h p x
    have hB := h26 x.n x.T x.t hn K₀ hk (X₀).toV2 (fun _ => le_max_left 1 _)
      a₀ (fun _ => measureReal_nonneg) (cover_sum L₀ p x hk).le D.eu
      (fun w _ => D.nonneg w)
      (fun w hw τ a => by
        rw [D7.bareRun_PS] at hw
        rw [D7.zWord_PS, D7.biasBare_PS]
        exact D.moment w hw τ a) D.meas
    unfold SCB26.B26IntIface at hB ⊢
    simp only [D7.bareE_PS, D7.rObs_PS] at hB
    exact hB

/-- `LiveCopy` restricted to `SampleGood`. -/
def LiveCopySampleGood (f : Predict.Units hd Q ε h p x) (r : Predict.Input hd Q ε h p x)
    (u : U3) (z v : ℂ) : Prop :=
  ∀ w, x.P.live w → maskBare x.P x.n x.T w ≠ 0 →
  ∀ (η : H₀), SampleGood hd Q ε h p x η → ∀ (a : A₀) (θ : Fin x.t → Fin m)
    (s : Witness.Sig (permBare x.P w)),
    Copies.Budget x.P w (Copies.names hd Q ε h p x w)
      (Copies.normalized hd Q ε h p x w η a u z v θ s)
      (P16.linear (Predict.play hd Q ε h p x f r (Score.view hd Q ε h p x η) a u z v) w)
      ((τ₀).χ * scoreB26 K₀ x.P X₀ (Predict.pay hd Q ε h p x f) C₀ w η a)

theorem square_of_live_sampleGood (hx : OK (L₀).K ε p x)
    {u : U3} (hu : ∀ j, ‖u j‖ ≤ (L₀).K.ρu) {z : ℂ} (hz : ‖z‖ ≤ Real.exp (L₀).K.ν)
    {v : ℂ} (hv : v ∈ InterpLog.tube (L₀).K.rv)
    (f : Predict.Units hd Q ε h p x) (r : Predict.Input hd Q ε h p x)
    (hf : Predict.Nonneg hd Q ε h p x f) (hp : Predict.Paid hd Q ε h p x f)
    (hs : LiveCopySampleGood hd Q ε h p x f r u z v) :
    P16.SquareBound hd Q ε h p x u z v := by
  apply square_of_live_charge_sampleGood hd Q ε h p x hx (Predict.data hd Q ε h p x f r hf hp)
    hu hz hv
  intro w η a hw hm
  refine ⟨Predict.variation_paid hd Q ε h p x f r hf hp u z v w ⟨hw, hm⟩ η a, fun hl hη θ s => ?_⟩
  rw [mul_assoc 2 (τ₀).χ]
  exact Copies.budget_charge hd Q x.P w _ _ _ _ (hs w hl hm η hη a θ s)

end LiveCarrier

/-- **Site-extended component core on `SampleGood`** for an arbitrary `eu : Predict.Units`. -/
def SiteFineCoreOfGood (eu : Predict.Units hd Q ε h p x) (C : ℝ) : Prop :=
  (L₀).block.g < x.t → x.t < x.P.S.card →
  (∃ w : Word d x.t, x.P.live w ∧ maskBare x.P x.n x.T w ≠ 0) →
  ∀ u : U3, u ≠ 0 → (∀ j, ‖u j‖ ≤ (L₀).K.ρu) →
  ∀ z : ℂ, z ≠ 0 → ‖z‖ ≤ Real.exp (L₀).K.ν →
  ∀ v ∈ InterpLog.tube (L₀).K.rv,
  ∃ r : Predict.Input hd Q ε h p x,
  ∀ w : Word d x.t, x.P.live w → maskBare x.P x.n x.T w ≠ 0 →
  ∀ η : D6.Sample L₀ p x, SampleGood hd Q ε h p x η →
  ∀ a : D7.Cover L₀ p x,
  ∀ θ : Fin x.t → Fin m,
  ∃ (δ : ℝ) (_hδ : 0 < δ)
    (partW : CanonPart d x.t → ℝ) (edgeW : P7.Entry d → CanonPart d x.t → ℝ)
    (_hpW : ∀ u, 0 ≤ partW u) (_heW : ∀ e t, 0 ≤ edgeW e t),
    (∀ r₀ : PlacedReq hd Q ε h p x w,
      ‖rawExact hd Q ε h p x w η a u z v θ r₀.1.1.2‖ *
          Real.exp (δ * ((footprint' L₀ x r₀.1.1.2).card : ℝ)) ≤
        ∑ f ∈ validChoices hd Q ε h p x w η r₀,
          ∏ i : Fin r₀.1.1.2.length, nodeWeight partW edgeW (mkNode hd Q ε h p x w r₀ f i)) ∧
    (Connected.exponent (optional' hd Q ε h p x w η a u z v θ) δ +
        (∑ γ ∈ allReqComps hd Q ε h p x w η,
          if compSingles x w γ = ∅ then
            compWeight partW edgeW γ * altCore.cperm hd ε h ^ (compSig x w γ).card
          else 0) ≤
      P16.linear (Predict.play hd Q ε h p x eu r
          (Score.view hd Q ε h p x η) a u z v) w +
        (D0.tolerance hd ε h).χ * scoreEOf hd Q ε h p x eu w η a / 2 +
        Real.log (D0.base0 hd ε h)) ∧
    (∑ j : Fin x.t,
      (∑ γ ∈ (allReqComps hd Q ε h p x w η).filter (fun γ => j ∈ compMarks x w γ),
        compWeight partW edgeW γ * altCore.cperm hd ε h ^ (compSig x w γ).card *
          (2 : ℝ) ^ (compMarks x w γ \ compSingles x w γ).card) ^ 2 ≤
      2 * (C * (L₀).K.ρu) ^ 2 * P16K.P4R.schurM hd ε h * scoreEOf hd Q ε h p x eu w η a)

/-- **Direct `out.kbd` (`SCB25.KBDBody`) from `SiteFineCoreOfGood eu C`**. -/
theorem kbd_of_siteFineCoreOfGood (hx : OK (L₀).K ε p x)
    (eu : Predict.Units hd Q ε h p x)
    (heu_nn : Predict.Nonneg hd Q ε h p x eu)
    (heu_paid : 1 ≤ x.t → Predict.Paid hd Q ε h p x eu)
    {C : ℝ}
    (hT2 : D0.tube hd ε h ≤ altAgyR2.tubeR2 hd ε h C (altAgyR2.G_R2 hd ε))
    (hc : SiteFineCoreOfGood hd Q ε h p x eu C) :
    KBDBody hd x.P Q (make hd Q ε h p x).kit.model.base.phiAt
      (L₀).K.ρu (L₀).K.ν (L₀).K.rv (L₀).K.CB x.n x.T := by
  by_cases ht : x.t ≤ (L₀).block.g
  · exact Short.kbd_short hd Q ε h p x hx ht
  by_cases hn : x.P.S.card ≤ x.t
  · exact P16.kbd_long hd Q ε h p x hx hn
  by_cases hm : ∃ w : Word d x.t, x.P.live w ∧ maskBare x.P x.n x.T w ≠ 0
  · intro u hu z hz v hv
    by_cases hz' : z = 0
    · subst z; exact P16.zero_cost_bound hd Q ε h p x hx u hv
    by_cases hu' : u = 0
    · subst u; exact P16.zero_input_bound hd Q ε h p x hx z hv
    obtain ⟨r, hr⟩ := hc (lt_of_not_ge ht) (lt_of_not_ge hn) hm u hu' hu z hz' hz v hv
    have ht1 : 1 ≤ x.t := by omega
    have hconst := altAgyR2.constR2_of_tube hd ε h Q (altAgyR2.G_R2 hd ε) hT2 (C := C)
    have hB := zero_lt_one.trans_le (D0.base0_ge hd ε h)
    have hρ := (D0.tolerance_pos hd ε h).2.2.2.2.1
    refine square_of_live_sampleGood hd Q ε h p x hx hu hz hv
      eu r heu_nn (heu_paid ht1) ?_
    intro w hw hmask η hη a θ D
    obtain ⟨δ, hδ, partW, edgeW, hpW, heW, hdom, hR5, hsq⟩ := hr w hw hmask η hη a θ
    let S := mkSiteFineSys hd Q ε h p x w η a u z v θ hx hw δ partW edgeW hpW heW hdom
    have hE0 : 0 ≤ scoreEOf hd Q ε h p x eu w η a :=
      zero_le_one.trans (SCB25.scoreB26_ge_one (D6.Grid L₀ p x) x.P (D6.hidden x L₀ p)
        (Predict.pay hd Q ε h p x eu) (fun w _ _ a => heu_nn w a _)
        (show (1 : ℝ) ≤ D0.obstacle hd ε by
          unfold D0.obstacle; linarith [Nat.cast_nonneg (α := ℝ) (D0.padding hd ε)]) w η a)
    have hR5' : Connected.exponent (optional' hd Q ε h p x w η a u z v θ) δ +
        S.unmarked (altCore.cperm hd ε h) ≤
        P16.linear (Predict.play hd Q ε h p x eu r
          (Score.view hd Q ε h p x η) a u z v) w +
          (D0.tolerance hd ε h).χ * scoreEOf hd Q ε h p x eu w η a / 2 +
          Real.log (D0.base0 hd ε h) := by
      rw [mkSiteFineSys_unmarked]; exact hR5
    have hsq' : ∑ j, S.markedAt (altCore.cperm hd ε h) j ^ 2 ≤
        (D0.tolerance hd ε h).χ * scoreEOf hd Q ε h p x eu w η a := by
      have h1 : ∑ j : Fin x.t, S.markedAt (altCore.cperm hd ε h) j ^ 2 ≤
          ∑ j : Fin x.t,
            (∑ γ ∈ (allReqComps hd Q ε h p x w η).filter (fun γ => j ∈ compMarks x w γ),
              compWeight partW edgeW γ * altCore.cperm hd ε h ^ (compSig x w γ).card *
                (2 : ℝ) ^ (compMarks x w γ \ compSingles x w γ).card) ^ 2 := by
        refine sum_le_sum fun j _ => ?_
        have hnn : 0 ≤ S.markedAt (altCore.cperm hd ε h) j := by
          unfold altCore.FineSys.markedAt
          exact sum_nonneg fun γ _ => sum_nonneg fun A _ => by
            split_ifs
            · exact mul_nonneg (S.W_nonneg γ) (pow_nonneg (altCore.cperm_pos hd ε h).le _)
            · exact le_rfl
        exact pow_le_pow_left₀ hnn
          (mkSiteFineSys_markedAt_le hd Q ε h p x w η a u z v θ hx hw δ partW edgeW hpW heW hdom
            (altCore.cperm_pos hd ε h).le j) 2
      refine h1.trans (hsq.trans (mul_le_mul_of_nonneg_right ?_ hE0))
      exact hconst
    refine S.budget hB hρ (Copies.names hd Q ε h p x w) D _
      (E := Connected.exponent (optional' hd Q ε h p x w η a u z v θ) δ)
      (fun k _ => signed_bound' hd Q ε h p x w η a u z v θ hx hw hδ D k) hR5' hsq'
  · exact P16.kbd_zero_mask hd Q ε h p x hx fun w hw => by_contra fun he => hm ⟨w, hw, he⟩

end SampleGoodEvent

end CritFPTAS.CA1V2J.P16.altAgy
end
