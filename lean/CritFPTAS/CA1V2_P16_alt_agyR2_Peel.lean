import CritFPTAS.CA1V2_P16_alt_named_Chain
import CritFPTAS.CA1V2_P16_alt_agy_AllRows
import CritFPTAS.CA1V2_P7_alt_agy_Boundary
import CritFPTAS.SCShortFinal
import CritFPTAS.SCProjFinal

/-!
# CA-1 v2, P16 (`altAgyR2`). Peel upgrade, `indepSets` restriction, two-site obstruction, and Revision-3 / zero-stop foundations

Upgrades the `altNamed` Schur route (`CA1V2_P16_alt_named_Chain.lean`) with three essential
fixes and proves the foundational R2 lemmas:

1. **`onLiveIndep` and `LiveCopyIndep`**: `D6.Sample` has unconstrained `η.1 : Finset x.V`,
   whereas `SC.Proj.K6First` / `K6Switch` require `TFeas` (hence `η.1 ∈ indepSets x.P.G x.P.S`).
   Because `D7.sampleLaw = Hid2.muPhi2` has factor `spinLaw x.P σ` supported strictly on
   `indepSets x.P.G x.P.S`, zeroing `Zdirect` off `indepSets x.P.G x.P.S` preserves `phi_eq`
   and `Zdirect_int` verbatim (`sampleLaw_indep_ae`, `square_of_live_indep`).
2. **`PeelBound` / `PeelBoundIndep` / `JointPeelIndep` → `P16.KbdGoal`** (`kbdGoal_of_peel`):
   replaces the singleton-only `ProductBound` (`q j A = 0` for `A ≠ ∅`) with the multi-site
   `Copies.Peel` bound (`Copies.weight q j ≤ altNamed.rate C G w η b j`), and fixes the
   quantifier order in `altNamed.kbdGoal_of_named` so `C` and `G` depend on `(hd, ε, h)`.
   Reuses `altNamed.product_loads` and `altNamed.envelope_paid` verbatim.
3. **Formal two-site obstruction to `altNamed.ProductBound` / `altNamed.JointNamed`**:
   - Abstract asymptotic refutation (`productBound_pair_obstruction`) + matching `Copies.Peel`
     construction (`peel_pair_succeeds`): `M` disjoint 2-site pairs of weight `c · ρ² · δ` at
     `δ = 1 / √M`, `E = C₀ + C_W · M · δ² = O(1)` diverge super-exponentially against ANY
     product bound (`exp(½ M log M - O(M)) → ∞`), whereas `Copies.Peel` succeeds uniformly.
   - Concrete `D2`/`D3`/`D4` two-site marked word (`concrete_two_site_marked_word`): builds
     `s ∈ D2.sources d t` with `s.centered.card = 2`, `xdegree = 2`, `lastState = .U1 ⟨k+1, 0⟩`,
     proves every list in `D4.terminalRows` on `.CP` has length `1` (only ONE row at `k+1`),
     and proves the unkept centered side at `k` has `|D2.sideVal d 0 0 (false, some false)| ≥ 1/d`.
4. **Unconditional Revision-3 `P7.MassAgreement` & zero-stop vanishing across all 5 channels**:
   - `massAgreement_rev3` and `pinned_term_bound_uncond` (from `P7.altAgy.boundaryMass_proof`).
   - `unitChange_empty_eq_zero`: `unitChange L₀ p x η a ∅ v = 0` for every channel
     (`.fore`, `.stop`, `.phys`, `.aux`, `.mat`), via `SCShort.z4_no_stop` and `SC.Proj.k1_real`.
   - `concrete_nonempty_mask_witness`: every `z ∈ B j` at a concrete mask forces a non-exempt
     emission witness `e ∈ P7.deliveries x w c`. In particular every quiet placement has `B j = ∅`
     and zero active `.z4` entries (`quiet_mask_empty`, `quiet_z4_entryTotal_zero`).
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P16.altAgyR2
open Finset MeasureTheory AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words Predict P16 altNamed altAgy

set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

/-! ## 1. `indepSets`-restricted live carrier (`onLiveIndep`) -/

section IndepRestriction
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

/-- The set of samples whose spin `η.1` is an independent set of `x.P.G` inside `x.P.S`
is measurable (in fact clopen, since `Finset x.V` has the discrete measurable space). -/
lemma measurableSet_indep :
    MeasurableSet {η : H₀ | η.1 ∈ indepSets x.P.G x.P.S} :=
  measurable_fst (MeasurableSet.of_discrete)

/-- `D7.sampleLaw = Hid2.muPhi2` puts zero measure on non-independent spin configurations. -/
theorem sampleLaw_not_indep_zero :
    D7.sampleLaw L₀ p x {η : H₀ | η.1 ∉ indepSets x.P.G x.P.S} = 0 := by
  let S : Set H₀ := {η : H₀ | η.1 ∉ indepSets x.P.G x.P.S}
  have hSm : MeasurableSet S := (measurableSet_indep hd Q ε h p x).compl
  unfold D7.sampleLaw Hid2.muPhi2
  simp only [Measure.finsetSum_apply, Measure.smul_apply, smul_eq_mul]
  refine Finset.sum_eq_zero fun σ _ => Finset.sum_eq_zero fun σ' _ =>
    Finset.sum_eq_zero fun s _ => Finset.sum_eq_zero fun ω _ => ?_
  by_cases hσ : σ ∈ indepSets x.P.G x.P.S
  · have hmap : Measurable (fun c : Hid2.Cont x.V (X₀).toV2.St => (σ, σ', s, ω, c)) :=
      measurable_const.prodMk (measurable_const.prodMk (measurable_const.prodMk
        (measurable_const.prodMk measurable_id)))
    rw [Measure.map_apply hmap hSm]
    have hempty : (fun c : Hid2.Cont x.V (X₀).toV2.St => (σ, σ', s, ω, c)) ⁻¹' S = ∅ := by
      ext c
      simp [S, hσ]
    rw [hempty, measure_empty, mul_zero]
  · rw [D7.spinLaw_PS]
    simp [Hid2.spinLaw, hσ]

/-- Almost every sample under `D7.sampleLaw` satisfies `η.1 ∈ indepSets x.P.G x.P.S`. -/
theorem sampleLaw_indep_ae :
    ∀ᵐ η ∂D7.sampleLaw L₀ p x, η.1 ∈ indepSets x.P.G x.P.S := by
  rw [ae_iff]
  exact sampleLaw_not_indep_zero hd Q ε h p x

variable (D : Data hd Q ε h p x)
local notation "Φ₀" => (carrier hd Q ε h p x D)
local notation "E₀" => (scoreB26 K₀ x.P X₀ D.eu C₀)

open Classical in
/-- Live-path AND `indepSets`-restricted `PhiB25Data`. Zeroing `Zdirect` off
`indepSets x.P.G x.P.S` preserves `phi_eq` and `Zdirect_int` because `D7.sampleLaw` puts
zero mass there, while granting `TFeas` (needed by `SC.Proj.K6First` / `K6Switch`) inside
every pointwise bound. -/
def onLiveIndep : PhiB25Data x.P Q x.Dr p.rb p.bexp x.n x.t x.T where
  Hid0 := H₀
  μ0 := D7.sampleLaw L₀ p x
  probH0 := D7.sampleLaw_prob L₀ p x hd (grid_ok hd Q ε h p x)
  A20 := A₀
  a20Law := a₀
  a20_nonneg := fun _ => measureReal_nonneg
  a20_sum := cover_sum L₀ p x (grid_ok hd Q ε h p x)
  Phi := fun w ρ u z v => if x.P.live w then (Φ₀).Phi w ρ u z v else 0
  Zdirect := fun w ρ η a u z v =>
    if x.P.live w ∧ η.1 ∈ indepSets x.P.G x.P.S then (Φ₀).Zdirect w ρ η a u z v else 0
  phi_eq := by
    intro w ρ u z v
    by_cases hw : x.P.live w
    · simp only [if_pos hw]
      rw [(Φ₀).phi_eq w ρ u z v]
      congr 1
      change (∫ η, ∑ a : A₀, (a₀ a : ℂ) * (Φ₀).Zdirect w ρ η a u z v ∂D7.sampleLaw L₀ p x) =
        ∫ η, ∑ a : A₀, (a₀ a : ℂ) *
          (if x.P.live w ∧ η.1 ∈ indepSets x.P.G x.P.S then (Φ₀).Zdirect w ρ η a u z v else 0)
        ∂D7.sampleLaw L₀ p x
      refine integral_congr_ae ?_
      filter_upwards [sampleLaw_indep_ae hd Q ε h p x] with η hη
      have hη' : η.1 ∈ indepSets x.P.G x.P.S := hη
      refine sum_congr rfl fun a _ => ?_
      rw [if_pos ⟨hw, hη'⟩]
    · simp [hw]
  Zdirect_int := by
    intro w ρ u z v
    by_cases hw : x.P.live w
    · have hae : ∀ᵐ η ∂D7.sampleLaw L₀ p x,
          (∑ a : A₀, (a₀ a : ℂ) * (Φ₀).Zdirect w ρ η a u z v) =
          (∑ a : A₀, (a₀ a : ℂ) *
            if x.P.live w ∧ η.1 ∈ indepSets x.P.G x.P.S then (Φ₀).Zdirect w ρ η a u z v else 0) := by
        filter_upwards [sampleLaw_indep_ae hd Q ε h p x] with η hη
        have hη' : η.1 ∈ indepSets x.P.G x.P.S := hη
        refine sum_congr rfl fun a _ => ?_
        rw [if_pos ⟨hw, hη'⟩]
      have haeSq : ∀ᵐ η ∂D7.sampleLaw L₀ p x,
          (∑ a : A₀, a₀ a * ‖(Φ₀).Zdirect w ρ η a u z v‖ ^ 2) =
          (∑ a : A₀, a₀ a *
            ‖if x.P.live w ∧ η.1 ∈ indepSets x.P.G x.P.S then (Φ₀).Zdirect w ρ η a u z v else 0‖ ^ 2) := by
        filter_upwards [sampleLaw_indep_ae hd Q ε h p x] with η hη
        have hη' : η.1 ∈ indepSets x.P.G x.P.S := hη
        refine sum_congr rfl fun a _ => ?_
        rw [if_pos ⟨hw, hη'⟩]
      exact ⟨((Φ₀).Zdirect_int w ρ u z v).1.congr hae, ((Φ₀).Zdirect_int w ρ u z v).2.congr haeSq⟩
    · simp [hw]
  score := E₀
  score_ge_one := (Φ₀).score_ge_one
  lpred := D.lp
  b29_int := D.exp_int

local notation "Ψ₁" => (onLiveIndep hd Q ε h p x D)

/-- Live-charge condition restricted to `η.1 ∈ indepSets x.P.G x.P.S`. -/
def LiveChargeIndep (u : U3) (z v : ℂ) : Prop :=
  ∀ (w : Word d x.t) (η : H₀) (a : A₀),
    (x.P.bareRun w).isSome → maskBare x.P x.n x.T w ≠ 0 →
    variation (D.lp η a u z v) w ≤ (τ₀).ξ * E₀ w η a ∧
    (x.P.live w → η.1 ∈ indepSets x.P.G x.P.S →
      ∀ θ s, Copies.charge hd Q ε h p x w η a u z v θ s ≤
        2 * Real.exp (2 * linear (D.lp η a u z v) w + 2 * (τ₀).χ * E₀ w η a))

theorem point_live_indep (u : U3) (z v : ℂ) (hc : LiveChargeIndep hd Q ε h p x D u z v) :
    B25PointHyps x.P Q x.Dr p.rb p.bexp x.n x.t x.T Ψ₁ u z v (g₀).g
      (D0.padding hd ε) (cPiB25 d) B₀ (τ₀).ρ (τ₀).χ (τ₀).χ' (τ₀).ξ := by
  classical
  constructor
  · exact fun η a w hb hm => b28_of_variation _ _ (hc w η a hb hm).1
  intro w η a hb hm
  have hdec : ∃ b : Witness.Sig (permBare x.P w) → ℂ,
      (∀ ρ, (Ψ₁).Zdirect w ρ η a u z v =
        ∑ s, (Witness.wt (permBare x.P w) B₀ (τ₀).ρ s : ℂ) * b s) ∧
      ∀ s, ‖b s‖ ^ 2 ≤ 2 * Real.exp
        (2 * linear (D.lp η a u z v) w + 2 * (τ₀).χ * E₀ w η a) := by
    by_cases hw : x.P.live w ∧ η.1 ∈ indepSets x.P.G x.P.S
    · obtain ⟨θ, b, he, hb'⟩ := Copies.decompose hd Q ε h p x w η a u z v
      refine ⟨b, fun ρ => ?_, fun s => (hb' s).trans ((hc w η a hb hm).2 hw.1 hw.2 θ s)⟩
      simp only [onLiveIndep, if_pos hw]
      exact he
    · refine ⟨fun _ => 0, fun _ => by simp [onLiveIndep, hw], fun s => ?_⟩
      simp only [norm_zero, zero_pow (by decide : 2 ≠ 0)]
      positivity
  obtain ⟨b, he, hb'⟩ := hdec
  have hE := scoreB26_ge_one K₀ x.P X₀ D.eu D.nonneg (obstacle_ge hd ε) w η a
  have hπ : ((permBare x.P w).card : ℝ) ≤ cPiB25 d * E₀ w η a :=
    (target_pi_count_rObs (by omega : 1 ≤ d) x.P w hb).2.2 _
      (scoreB26_ge _ _ _ _ D.nonneg (obstacle_ge hd ε) w η a)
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

theorem square_of_live_charge_indep (hx : OK (L₀).K ε p x) (D : Data hd Q ε h p x)
    {u : U3} (hu : ∀ j, ‖u j‖ ≤ (L₀).K.ρu) {z : ℂ} (hz : ‖z‖ ≤ Real.exp (L₀).K.ν)
    {v : ℂ} (hv : v ∈ InterpLog.tube (L₀).K.rv) (hs : LiveChargeIndep hd Q ε h p x D u z v) :
    SquareBound hd Q ε h p x u z v := by
  classical
  refine le_trans (posterior_to_joint hd x.P Q x.Dr p.rb p.bexp x.n x.T
    (fun w ρ => (M₀).kit.model.base.phiAt w ρ u z v)
    (avg hd Q ε h p x u z v) ?_) ?_
  · exact fun w hw ρ =>
      (analytic_proof hd Q ε h p x hx w hw ρ u z v ((P8.dom_tube hd Q ε h).2 hv)).2
  let Φ := onLiveIndep hd Q ε h p x D
  have hp := point_live_indep hd Q ε h p x D u z v hs
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hn, hD, hT, _⟩ := hx
  have hK := (D0.kbdSpec hd ε h).2.2.2.2.2.2.2.2 x.P Q
  refine le_trans (le_of_eq (sum_congr rfl fun w _ => ?_))
    (hK x.Dr (x.P.sdl_sandwich_bounds hD) p.rb p.bexp x.n x.t x.T hT
      (fun w ρ _ _ _ => Φ.Phi w ρ u z v) (L₀).K.ρu (L₀).K.ν (L₀).K.rv (L₀).K.CB
      le_rfl ⟨fixed Φ u z v, rfl, ?_, fun y _ r _ s _ =>
        fixed_point Φ u z v hp y r s⟩ u hu z hz v hv)
  · by_cases hw : x.P.live w
    · have he (ρ) : Φ.Phi w ρ u z v = cmp₀ w ρ u z v := by
        simp only [Φ, onLiveIndep, if_pos hw]
        rfl
      simp_rw [he]
      unfold comparison pathWt
      rw [← sum_mul, ← Complex.ofReal_sum, postW_sum Q hd, Complex.ofReal_one, one_mul,
        norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
        mul_pow, sq_abs, sq_abs, mul_assoc]
    · have h0 : liveMass (x.P.toTree hd) w = 0 :=
        if_neg (show ¬ (x.P.toTree hd).live w from hw)
      simp [pathWt, h0]
  · -- Revision 6: B26 read at `D7.PS x`; walk, `bareE`, `rObs` agree (CA1V2_D7_PSWalk).
    have h26 := (D0.b26 hd ε h).choose_spec.choose_spec.choose_spec.2.2.2.2 (D7.PS x) Q
    have hk := grid_ok hd Q ε h p x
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

/-- `LiveCopy` restricted to `η.1 ∈ indepSets x.P.G x.P.S`. -/
def LiveCopyIndep (f : Units hd Q ε h p x) (r : Input hd Q ε h p x) (u : U3) (z v : ℂ) : Prop :=
  ∀ w, x.P.live w → maskBare x.P x.n x.T w ≠ 0 →
  ∀ (η : H₀), η.1 ∈ indepSets x.P.G x.P.S → ∀ (a : A₀) (θ : Fin x.t → Fin m)
    (s : Witness.Sig (permBare x.P w)),
    Copies.Budget x.P w (Copies.names hd Q ε h p x w)
      (Copies.normalized hd Q ε h p x w η a u z v θ s)
      (linear (play hd Q ε h p x f r (Score.view hd Q ε h p x η) a u z v) w)
      ((τ₀).χ * scoreB26 K₀ x.P X₀ (pay hd Q ε h p x f) C₀ w η a)

theorem square_of_live_indep (hx : OK (L₀).K ε p x)
    {u : U3} (hu : ∀ j, ‖u j‖ ≤ (L₀).K.ρu) {z : ℂ} (hz : ‖z‖ ≤ Real.exp (L₀).K.ν)
    {v : ℂ} (hv : v ∈ InterpLog.tube (L₀).K.rv)
    (f : Units hd Q ε h p x) (r : Input hd Q ε h p x)
    (hf : Nonneg hd Q ε h p x f) (hp : Paid hd Q ε h p x f)
    (hs : LiveCopyIndep hd Q ε h p x f r u z v) :
    SquareBound hd Q ε h p x u z v := by
  apply square_of_live_charge_indep hd Q ε h p x hx (data hd Q ε h p x f r hf hp) hu hz hv
  intro w η a hw hm
  refine ⟨variation_paid hd Q ε h p x f r hf hp u z v w ⟨hw, hm⟩ η a, fun hl hη θ s => ?_⟩
  rw [mul_assoc 2 (τ₀).χ]
  exact Copies.budget_charge hd Q x.P w _ _ _ _ (hs w hl hm η hη a θ s)

end IndepRestriction

/-! ## 2. Multi-site `PeelBound` upgrade of `altNamed` → `P16.KbdGoal` -/

section PeelRoute
variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d)
local notation "L₀" => (plan hd Q ε h)
local notation "M₀" => (make hd Q ε h p x)
local notation "H₀" => (D6.Sample L₀ p x)
local notation "A₀" => (D7.Cover L₀ p x)
local notation "K₀" => (D6.Grid L₀ p x)
local notation "X₀" => (D6.hidden x L₀ p)
local notation "τ₀" => (D0.tolerance hd ε h)
local notation "C₀" => (D0.obstacle hd ε)
local notation "f₀" => (altAgy.euStatic hd Q ε h p x)

/-- **R2 + R5 in multi-site `Copies.Peel` form** (unrestricted `η`): replaces the
singleton-only product majorant of `altNamed.ProductBound` with a general multi-site
`Copies.Peel f q` whose incident weight `Copies.weight q j = ∑ A, q j A` is bounded by
`altNamed.rate C G w η b j`. This accommodates multi-site marked words (`|centered| ≥ 2`)
while reusing `altNamed.product_loads` and `altNamed.envelope_paid` unchanged. -/
def PeelBound (r : Input hd Q ε h p x) (u : U3) (z v : ℂ) (C : ℝ) (G : ℕ) : Prop :=
  ∀ w, x.P.live w → maskBare x.P x.n x.T w ≠ 0 → ∀ (η : H₀) (a : A₀),
  ∃ b, Paid1 hd Q ε h p x w η a b ∧
  ∀ (θ : Fin x.t → Fin m) (s : Witness.Sig (permBare x.P w)),
  ∃ (f : Finset (Fin x.t) → ℝ) (q : Fin x.t → Finset (Fin x.t) → ℝ),
    (∀ J, massAt hd Q ε h p x w η a u z v θ s J ≤ f J) ∧
    (∀ j A, 0 ≤ q j A) ∧
    Copies.Peel f q ∧
    f ∅ ≤ Real.exp (linear (play hd Q ε h p x f₀ r (Score.view hd Q ε h p x η) a u z v) w +
      (τ₀).χ * scoreB26 K₀ x.P X₀ (pay hd Q ε h p x f₀) C₀ w η a / 2) ∧
    (∀ j, Copies.weight q j ≤ rate hd Q ε h p x C G w η b j)

/-- **`PeelBound` restricted to `η.1 ∈ indepSets x.P.G x.P.S`** (the exact form needed when
`.phys`/`.aux`/`.mat` rows invoke `SC.Proj.K6First` / `K6Switch` via `D0.proj6`). -/
def PeelBoundIndep (r : Input hd Q ε h p x) (u : U3) (z v : ℂ) (C : ℝ) (G : ℕ) : Prop :=
  ∀ w, x.P.live w → maskBare x.P x.n x.T w ≠ 0 →
  ∀ (η : H₀), η.1 ∈ indepSets x.P.G x.P.S → ∀ (a : A₀),
  ∃ b, Paid1 hd Q ε h p x w η a b ∧
  ∀ (θ : Fin x.t → Fin m) (s : Witness.Sig (permBare x.P w)),
  ∃ (f : Finset (Fin x.t) → ℝ) (q : Fin x.t → Finset (Fin x.t) → ℝ),
    (∀ J, massAt hd Q ε h p x w η a u z v θ s J ≤ f J) ∧
    (∀ j A, 0 ≤ q j A) ∧
    Copies.Peel f q ∧
    f ∅ ≤ Real.exp (linear (play hd Q ε h p x f₀ r (Score.view hd Q ε h p x η) a u z v) w +
      (τ₀).χ * scoreB26 K₀ x.P X₀ (pay hd Q ε h p x f₀) C₀ w η a / 2) ∧
    (∀ j, Copies.weight q j ≤ rate hd Q ε h p x C G w η b j)

/-- **Fibre-majorant `Copies.Peel` form** on `Fibre.joint` (multi-site upgrade of
`altNamed.JointNamed`). -/
def JointPeelIndep (r : Input hd Q ε h p x) (u : U3) (z v : ℂ) (C : ℝ) (G : ℕ) : Prop :=
  ∀ w, x.P.live w → maskBare x.P x.n x.T w ≠ 0 →
  ∀ (η : H₀), η.1 ∈ indepSets x.P.G x.P.S → ∀ (a : A₀),
  ∃ b, Paid1 hd Q ε h p x w η a b ∧
  ∀ θ : Fin x.t → Fin m, ∃ (δ : ℝ) (q : Fin x.t → Finset (Fin x.t) → ℝ), 0 < δ ∧
    Connected.exponent (Fibre.optional hd Q ε h p x w η a u z v θ) δ +
        Real.log (Fibre.joint hd Q ε h p x w η a u z v θ δ ∅) ≤
      linear (play hd Q ε h p x f₀ r (Score.view hd Q ε h p x η) a u z v) w +
        (τ₀).χ * scoreB26 K₀ x.P X₀ (pay hd Q ε h p x f₀) C₀ w η a / 2 +
          Real.log (D0.base0 hd ε h) ∧
    (∀ j A, 0 ≤ q j A) ∧
    Copies.Peel (Fibre.joint hd Q ε h p x w η a u z v θ δ) q ∧
    (∀ j, Copies.weight q j ≤ rate hd Q ε h p x C G w η b j)

/-- **Fibre-majorant `Incident.charge` form** (specializing `JointPeelIndep` to the canonical
peel charges `Incident.charge (Fibre.joint ...)`). -/
def JointChargeIndep (r : Input hd Q ε h p x) (u : U3) (z v : ℂ) (C : ℝ) (G : ℕ) : Prop :=
  ∀ w, x.P.live w → maskBare x.P x.n x.T w ≠ 0 →
  ∀ (η : H₀), η.1 ∈ indepSets x.P.G x.P.S → ∀ (a : A₀),
  ∃ b, Paid1 hd Q ε h p x w η a b ∧
  ∀ θ : Fin x.t → Fin m, ∃ δ : ℝ, 0 < δ ∧
    Connected.exponent (Fibre.optional hd Q ε h p x w η a u z v θ) δ +
        Real.log (Fibre.joint hd Q ε h p x w η a u z v θ δ ∅) ≤
      linear (play hd Q ε h p x f₀ r (Score.view hd Q ε h p x η) a u z v) w +
        (τ₀).χ * scoreB26 K₀ x.P X₀ (pay hd Q ε h p x f₀) C₀ w η a / 2 +
          Real.log (D0.base0 hd ε h) ∧
    ∀ j, Copies.weight (Incident.charge (Fibre.joint hd Q ε h p x w η a u z v θ δ)) j ≤
      rate hd Q ε h p x C G w η b j

/-- `altNamed.ProductBound` is the `A = ∅` special case of `PeelBound`. -/
theorem peel_of_product {r : Input hd Q ε h p x} {u : U3} {z v : ℂ} {C : ℝ} (hC : 0 ≤ C) {G : ℕ}
    (hP : ProductBound hd Q ε h p x r u z v C G) :
    PeelBound hd Q ε h p x r u z v C G := by
  classical
  intro w hw hm η a
  obtain ⟨b, hb, hP'⟩ := hP w hw hm η a
  refine ⟨b, hb, fun θ s => ?_⟩
  obtain ⟨M, hM, hJ⟩ := hP' θ s
  let rj := rate hd Q ε h p x C G w η b
  let q : Fin x.t → Finset (Fin x.t) → ℝ := fun j A => if A = ∅ then rj j else 0
  refine ⟨fun J => M * ∏ j ∈ J, rj j, q, hJ, fun j A => ?_, fun j T hj => ?_, by simpa using hM,
    fun j => by simp [q, Copies.weight, rj]⟩
  · dsimp only [q]
    split
    · exact rate_nonneg hd Q ε h p x hC G w η hb.1 j
    · exact le_rfl
  · dsimp only [q]
    rw [Finset.sum_eq_single_of_mem ∅ (Finset.empty_mem_powerset T)
      (fun A _ hA => by simp only [if_neg hA, zero_mul])]
    rw [if_pos rfl, Finset.sdiff_empty, Finset.prod_insert hj]
    exact le_of_eq (by ring)

theorem peelIndep_of_peel {r : Input hd Q ε h p x} {u : U3} {z v : ℂ} {C : ℝ} {G : ℕ}
    (hP : PeelBound hd Q ε h p x r u z v C G) :
    PeelBoundIndep hd Q ε h p x r u z v C G :=
  fun w hw hm η _ a => hP w hw hm η a

theorem jointPeel_of_charge {r : Input hd Q ε h p x} {u : U3} {z v : ℂ} {C : ℝ} {G : ℕ}
    (hC : JointChargeIndep hd Q ε h p x r u z v C G) :
    JointPeelIndep hd Q ε h p x r u z v C G := by
  intro w hw hm η hη a
  obtain ⟨b, hb, hC'⟩ := hC w hw hm η hη a
  refine ⟨b, hb, fun θ => ?_⟩
  obtain ⟨δ, hδ, h1, h2⟩ := hC' θ
  have hF := zero_lt_one.trans_le (Fibre.empty_ge hd Q ε h p x w η a u z v θ δ)
  exact ⟨δ, Incident.charge (Fibre.joint hd Q ε h p x w η a u z v θ δ), hδ, h1,
    Incident.nonneg _, Incident.peel _ hF, h2⟩

theorem peelIndep_of_joint (hx : OK (L₀).K ε p x) {r : Input hd Q ε h p x} {u : U3} {z v : ℂ}
    {C : ℝ} {G : ℕ} (hJ : JointPeelIndep hd Q ε h p x r u z v C G) :
    PeelBoundIndep hd Q ε h p x r u z v C G := by
  intro w hw hm η hη a
  obtain ⟨b, hb, hJ'⟩ := hJ w hw hm η hη a
  refine ⟨b, hb, fun θ s => ?_⟩
  obtain ⟨δ, q, hδ, h1, hq, hpeel, hwq⟩ := hJ' θ
  set E := Connected.exponent (Fibre.optional hd Q ε h p x w η a u z v θ) δ
  set F := Fibre.joint hd Q ε h p x w η a u z v θ δ
  set B := D0.base0 hd ε h
  have hB : 0 < B := zero_lt_one.trans_le (D0.base0_ge hd ε h)
  have hF : 0 < F ∅ := zero_lt_one.trans_le (Fibre.empty_ge hd Q ε h p x w η a u z v θ δ)
  have hc0 : 0 ≤ Real.exp E / B := by positivity
  refine ⟨fun J => Real.exp E / B * F J, q,
    fun J => Fibre.dominates hd Q ε h p x w η a u z v θ δ hx hw hδ s J, hq, ?_, ?_, hwq⟩
  · intro j T hj
    have he := mul_le_mul_of_nonneg_left (hpeel j T hj) hc0
    rw [Finset.mul_sum] at he
    exact he.trans_eq (sum_congr rfl fun _ _ => mul_left_comm _ _ _)
  · dsimp only
    have he := Real.exp_le_exp.mpr h1
    rw [Real.exp_add, Real.exp_log hF, Real.exp_add _ (Real.log B), Real.exp_log hB] at he
    rw [div_mul_eq_mul_div, div_le_iff₀ hB]
    exact he

/-- **R6 (Peel + `indepSets`)**: `PeelBoundIndep` + `NamedConst` give `LiveCopyIndep` via
`altNamed.product_loads`. -/
theorem liveCopyIndep_of_peel (ht : 1 ≤ x.t) {C : ℝ} (G : ℕ)
    (hc : NamedConst hd Q ε h C G) (r : Input hd Q ε h p x) {u : U3} {z v : ℂ}
    (hB : PeelBoundIndep hd Q ε h p x r u z v C G) :
    LiveCopyIndep hd Q ε h p x f₀ r u z v := by
  intro w hw hm η hη a θ s
  have hbr : (x.P.bareRun w).isSome := x.P.sdl_bareLive_of_live w hw
  obtain ⟨b, hb, hB'⟩ := hB w hw hm η hη a
  obtain ⟨f, q, hmass, hq, hpeel, hf0, hwq⟩ := hB' θ s
  refine ⟨f, q, hmass, hq, hpeel, hf0, ?_⟩
  have hS := scoreB26_ge_one K₀ x.P X₀ (pay hd Q ε h p x f₀)
    (fun w _ _ a => altAgy.euStatic_nonneg hd Q ε h p x w a _) (obstacle_ge hd ε) w η a
  have hS0 : 0 ≤ scoreB26 K₀ x.P X₀ (pay hd Q ε h p x f₀) C₀ w η a := zero_le_one.trans hS
  have hsq : ∑ j, Copies.weight q j ^ 2 ≤ ∑ j, rate hd Q ε h p x C G w η b j ^ 2 :=
    sum_le_sum fun j _ =>
      pow_le_pow_left₀ (sum_nonneg fun A _ => hq j A) (hwq j) 2
  have hL := product_loads hd Q ε h p x ht G w hbr η a hb (C := C)
  exact (hsq.trans hL).trans (mul_le_mul_of_nonneg_right hc hS0)

/-- Interior hypothesis of the Peel route at one instance (with `indepSets`). -/
def PeelInteriorIndep (C : ℝ) (G : ℕ) : Prop :=
  (L₀).block.g < x.t → x.t < x.P.S.card →
  (∃ w : Word d x.t, x.P.live w ∧ maskBare x.P x.n x.T w ≠ 0) →
  ∀ u : U3, u ≠ 0 → (∀ j, ‖u j‖ ≤ (L₀).K.ρu) →
  ∀ z : ℂ, z ≠ 0 → ‖z‖ ≤ Real.exp (L₀).K.ν →
  ∀ v ∈ InterpLog.tube (L₀).K.rv,
  ∃ r : Input hd Q ε h p x, PeelBoundIndep hd Q ε h p x r u z v C G

/-- `out.kbd` at one instance from `PeelInteriorIndep` + `NamedConst`. -/
theorem kbd_of_peel_indep (hx : OK (L₀).K ε p x) {C : ℝ} (G : ℕ)
    (hc : NamedConst hd Q ε h C G) (hi : PeelInteriorIndep hd Q ε h p x C G) :
    KBDBody hd x.P Q (M₀).kit.model.base.phiAt
      (L₀).K.ρu (L₀).K.ν (L₀).K.rv (L₀).K.CB x.n x.T := by
  have ht1 : 1 ≤ x.t := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, ht1⟩ := hx
    exact ht1
  by_cases ht : x.t ≤ (L₀).block.g
  · exact Short.kbd_short hd Q ε h p x hx ht
  by_cases hn : x.P.S.card ≤ x.t
  · exact kbd_long hd Q ε h p x hx hn
  by_cases hm : ∃ w : Word d x.t, x.P.live w ∧ maskBare x.P x.n x.T w ≠ 0
  · intro u hu z hz v hv
    by_cases hz' : z = 0
    · subst z
      exact zero_cost_bound hd Q ε h p x hx u hv
    by_cases hu' : u = 0
    · subst u
      exact zero_input_bound hd Q ε h p x hx z hv
    obtain ⟨r, hB⟩ := hi (lt_of_not_ge ht) (lt_of_not_ge hn) hm u hu' hu z hz' hz v hv
    exact square_of_live_indep hd Q ε h p x hx hu hz hv f₀ r
      (altAgy.euStatic_nonneg hd Q ε h p x) (altAgy.euStatic_paid hd Q ε h p x ht1)
      (liveCopyIndep_of_peel hd Q ε h p x ht1 G hc r hB)
  · exact kbd_zero_mask hd Q ε h p x hx fun w hw => by_contra fun he => hm ⟨w, hw, he⟩

end PeelRoute

/-- **`out.kbd` (`P16.KbdGoal`) from the multi-site Peel route**, with `(d, ε)`-dependent
constants `C hd ε h` and `G hd ε h` (fixing the quantifier bug of `altNamed.kbdGoal_of_named`
where `C, G` were fixed before `d, ε`). -/
theorem kbdGoal_of_peel
    (C : ∀ {d : ℕ}, 2 ≤ d → ∀ ε : ℝ, 0 < ε → ℝ)
    (G : ∀ {d : ℕ}, 2 ≤ d → ∀ ε : ℝ, 0 < ε → ℕ)
    (hc : ∀ {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε),
      NamedConst hd Q ε h (C hd ε h) (G hd ε h))
    (hi : ∀ {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
      (p : Par) (x : Instc d), OK (plan hd Q ε h).K ε p x →
      PeelInteriorIndep hd Q ε h p x (C hd ε h) (G hd ε h)) :
    P16.KbdGoal :=
  fun hd Q ε h p x hx =>
    kbd_of_peel_indep hd Q ε h p x hx (G hd ε h) (hc hd Q ε h) (hi hd Q ε h p x hx)

/-! ## 3. Formal two-site obstruction to `altNamed.ProductBound` & `JointNamed` -/

section TwoSiteObstruction

/-- AM-GM in squared form on an even-cardinality set `J` (`|J| = 2 M`):
`∏ j ∈ J, a j ≤ ((∑ j ∈ J, a j ^ 2) / (2 * M)) ^ M`. -/
theorem am_gm_prod_sq_le {ι : Type*} [DecidableEq ι] (J : Finset ι) (M : ℕ) (hM : 0 < M)
    (hcard : J.card = 2 * M) (a : ι → ℝ) (ha : ∀ j, 0 ≤ a j) :
    ∏ j ∈ J, a j ≤ ((∑ j ∈ J, a j ^ 2) / (2 * (M : ℝ))) ^ M := by
  have h2M : (0 : ℝ) < 2 * (M : ℝ) := by positivity
  have hw_sum : ∑ _j ∈ J, (1 : ℝ) / (2 * (M : ℝ)) = 1 := by
    rw [sum_const, hcard, nsmul_eq_mul]
    push_cast
    field_simp
  have ham := Real.geom_mean_le_arith_mean_weighted J (fun _ => (1 : ℝ) / (2 * (M : ℝ)))
    (fun j => a j ^ 2) (fun _ _ => by positivity) hw_sum (fun j _ => sq_nonneg _)
  have hlhs : ∏ j ∈ J, (a j ^ 2) ^ ((1 : ℝ) / (2 * (M : ℝ))) =
      (∏ j ∈ J, a j) ^ ((1 : ℝ) / (M : ℝ)) := by
    rw [← Real.finsetProd_rpow J a (fun j _ => ha j)]
    refine prod_congr rfl fun j _ => ?_
    rw [← Real.rpow_natCast (a j) 2, ← Real.rpow_mul (ha j)]
    congr 1
    push_cast
    field_simp
  have hrhs : ∑ j ∈ J, (1 : ℝ) / (2 * (M : ℝ)) * a j ^ 2 =
      (∑ j ∈ J, a j ^ 2) / (2 * (M : ℝ)) := by
    rw [← Finset.mul_sum, one_div_mul_eq_div]
  rw [hlhs, hrhs] at ham
  have hprod0 : 0 ≤ ∏ j ∈ J, a j := prod_nonneg fun j _ => ha j
  have hsum0 : 0 ≤ (∑ j ∈ J, a j ^ 2) / (2 * (M : ℝ)) :=
    div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) h2M.le
  have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hprod0 _) ham (Nat.cast_nonneg M)
  rw [← Real.rpow_mul hprod0, one_div_mul_cancel (by positivity : (M : ℝ) ≠ 0), Real.rpow_one,
    Real.rpow_natCast] at hpow
  exact hpow

/-- **Abstract two-site obstruction to `ProductBound` (and `JointNamed`)**:
for any fixed constants `(c_pair, ρ, K, C₀, C_W, ξ, χ, S_step)` with `c_pair > 0`, `ρ > 0`,
`K > 0`, `C₀ ≥ 1`, `C_W ≥ 0`, `ξ ≥ 0`, `χ ≥ 0`, `S_step ≥ 2`, there exists `M : ℕ` (with
`t = S_step * M`, `δ = 1 / √M`, `E = C₀ + C_W * M * δ² = C₀ + C_W`) such that on any subset
`J ⊆ Fin t` of cardinality `2 * M`, NO nonnegative rate `a : Fin t → ℝ` with
`∑ j, a j ^ 2 ≤ K * E` and prefactor `Pref ≤ exp(√(t · ξ · E) + χ · E / 2)` can satisfy
`(c_pair * ρ ^ 2 * δ) ^ M ≤ Pref * ∏ j ∈ J, a j`.

The LHS base scales as `Θ(1 / √M)` while the AM-GM RHS base scales as `Θ(1 / M)`, producing
super-exponential divergence `exp(½ M log M - O(M))` that defeats even the `exp(O(√M))`
linear-predictor prefactor. -/
theorem productBound_pair_obstruction
    {c_pair ρ K C₀ C_W ξ χ : ℝ} {S_step : ℕ}
    (hc : 0 < c_pair) (hρ : 0 < ρ) (hK : 0 < K) (hC0 : 1 ≤ C₀) (hCW : 0 ≤ C_W)
    (_hξ : 0 ≤ ξ) (hχ : 0 ≤ χ) (_hS : 2 ≤ S_step) :
    ∃ M : ℕ, 0 < M ∧
      let t := S_step * M
      let δ := 1 / Real.sqrt (M : ℝ)
      let E := C₀ + C_W * (M : ℝ) * δ ^ 2
      ∀ (J : Finset (Fin t)), J.card = 2 * M →
      ∀ (a : Fin t → ℝ), (∀ j, 0 ≤ a j) → ∑ j, a j ^ 2 ≤ K * E →
      ∀ (Pref : ℝ), Pref ≤ Real.exp (Real.sqrt ((t : ℝ) * ξ * E) + χ * E / 2) →
        Pref * (∏ j ∈ J, a j) < (c_pair * ρ ^ 2 * δ) ^ M := by
  let E₀ : ℝ := C₀ + C_W
  have hE₀ : 0 < E₀ := by unfold E₀; linarith
  let α : ℝ := c_pair * ρ ^ 2
  have hα : 0 < α := by unfold α; positivity
  let R : ℝ := K * E₀ / (2 * α)
  have hR : 0 < R := by unfold R; positivity
  let A : ℝ := Real.sqrt ((S_step : ℝ) * ξ * E₀) + χ * E₀ / 2
  have hA : 0 ≤ A := by unfold A; positivity
  let B : ℝ := max 1 (2 * R * Real.exp (A + 1))
  have hB : 1 ≤ B := le_max_left _ _
  have hB_ge : 2 * R * Real.exp (A + 1) ≤ B := le_max_right _ _
  obtain ⟨M, hM_gt⟩ := exists_nat_gt (B ^ 2)
  have hM_pos : 0 < M := by
    by_contra h0
    have hM0 : M = 0 := by omega
    subst hM0
    simp only [Nat.cast_zero] at hM_gt
    nlinarith [sq_nonneg B]
  have hM_r : (0 : ℝ) < M := Nat.cast_pos.mpr hM_pos
  have hsqrt_gt : B < Real.sqrt (M : ℝ) := by
    rw [Real.lt_sqrt (by linarith)]
    exact hM_gt
  refine ⟨M, hM_pos, ?_⟩
  dsimp only
  have hδ_sq : (1 / Real.sqrt (M : ℝ)) ^ 2 = 1 / (M : ℝ) := by
    rw [div_pow, one_pow, Real.sq_sqrt hM_r.le]
  have hE_eq : C₀ + C_W * (M : ℝ) * (1 / Real.sqrt (M : ℝ)) ^ 2 = E₀ := by
    rw [hδ_sq, mul_one_div, mul_div_cancel_right₀ _ hM_r.ne']
  rw [hE_eq]
  intro J hcard a ha hsum Pref hPref
  have hprod := am_gm_prod_sq_le J M hM_pos hcard a ha
  have hJsum : ∑ j ∈ J, a j ^ 2 ≤ K * E₀ :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ J) fun _ _ _ => sq_nonneg _).trans hsum
  have hprod2 : ∏ j ∈ J, a j ≤ (K * E₀ / (2 * (M : ℝ))) ^ M :=
    hprod.trans (pow_le_pow_left₀ (div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (by positivity))
      (div_le_div_of_nonneg_right hJsum (by positivity)) M)
  have hbase_lt : Real.exp A * (K * E₀ / (2 * (M : ℝ))) < α * (1 / Real.sqrt (M : ℝ)) := by
    have h1 : Real.exp A ≤ Real.exp (A + 1) := Real.exp_le_exp.mpr (by linarith)
    have h2 : K * E₀ / (2 * (M : ℝ)) = R * α / (M : ℝ) := by unfold R; field_simp
    have h3 : Real.sqrt (M : ℝ) * Real.sqrt (M : ℝ) = (M : ℝ) := Real.mul_self_sqrt hM_r.le
    rw [h2, mul_one_div, lt_div_iff₀ (Real.sqrt_pos.mpr hM_r)]
    have h4 : Real.exp A * (R * α / (M : ℝ)) * Real.sqrt (M : ℝ) =
        (Real.exp A * R / Real.sqrt (M : ℝ)) * α := by
      have hsqne : Real.sqrt (M : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hM_r).ne'
      field_simp [h3]
      nlinarith [h3]
    rw [h4]
    refine (mul_lt_mul_of_pos_right ?_ hα).trans_eq (one_mul α)
    rw [div_lt_one (Real.sqrt_pos.mpr hM_r)]
    have hhalf : Real.exp A * R < 2 * R * Real.exp (A + 1) := by
      have : 0 < R * Real.exp A := mul_pos hR (Real.exp_pos A)
      nlinarith [mul_le_mul_of_nonneg_left h1 hR.le]
    exact hhalf.trans_le (hB_ge.trans hsqrt_gt.le)
  have hAM_le : Real.sqrt (((S_step * M : ℕ) : ℝ) * ξ * E₀) + χ * E₀ / 2 ≤ (M : ℝ) * A := by
    have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM_pos
    have hsq_le : Real.sqrt (M : ℝ) ≤ (M : ℝ) := by
      rw [Real.sqrt_le_left hM_r.le]
      nlinarith
    have hsplit : Real.sqrt (((S_step * M : ℕ) : ℝ) * ξ * E₀) =
        Real.sqrt (M : ℝ) * Real.sqrt ((S_step : ℝ) * ξ * E₀) := by
      rw [Nat.cast_mul, show (S_step : ℝ) * (M : ℝ) * ξ * E₀ =
        (M : ℝ) * ((S_step : ℝ) * ξ * E₀) by ring, Real.sqrt_mul hM_r.le]
    rw [hsplit]
    unfold A
    nlinarith [Real.sqrt_nonneg ((S_step : ℝ) * ξ * E₀),
      mul_nonneg hχ hE₀.le]
  have hPref2 : Pref ≤ Real.exp A ^ M := by
    calc Pref ≤ Real.exp (Real.sqrt (((S_step * M : ℕ) : ℝ) * ξ * E₀) + χ * E₀ / 2) := hPref
      _ ≤ Real.exp ((M : ℝ) * A) := Real.exp_le_exp.mpr hAM_le
      _ = Real.exp A ^ M := by rw [Real.exp_nat_mul]
  have hprod_nn : 0 ≤ ∏ j ∈ J, a j := prod_nonneg fun j _ => ha j
  calc Pref * ∏ j ∈ J, a j
      ≤ Real.exp A ^ M * (K * E₀ / (2 * (M : ℝ))) ^ M :=
        mul_le_mul hPref2 hprod2 hprod_nn (pow_nonneg (Real.exp_pos A).le M)
    _ = (Real.exp A * (K * E₀ / (2 * (M : ℝ)))) ^ M := (mul_pow _ _ _).symm
    _ < (α * (1 / Real.sqrt (M : ℝ))) ^ M :=
        pow_lt_pow_left₀ hbase_lt (by positivity) hM_pos.ne'
    _ = (c_pair * ρ ^ 2 * (1 / Real.sqrt (M : ℝ))) ^ M := rfl

/-- **Matching `Copies.Peel` success on the exact same `M` disjoint pairs**:
a multi-site peel charge `q (2m) {2m+1} = q (2m+1) {2m} = w` achieves the exact pair mass
`w ^ M` on all `M` pairs while keeping `∑ j, weight q j ^ 2 = 2 * M * w ^ 2` (which equals
`O(1)` at `w = c · ρ² / √M`). -/
theorem peel_pair_succeeds (M : ℕ) {w : ℝ} (hw : 0 ≤ w) :
    let t := 2 * M
    ∃ (f : Finset (Fin t) → ℝ) (q : Fin t → Finset (Fin t) → ℝ),
      (∀ j A, 0 ≤ q j A) ∧
      Copies.Peel f q ∧
      f ∅ = 1 ∧
      f univ = w ^ M ∧
      ∑ j : Fin t, Copies.weight q j ^ 2 = 2 * (M : ℝ) * w ^ 2 := by
  classical
  let t := 2 * M
  let mate : Fin t → Fin t := fun j =>
    if hj : j.val % 2 = 0 then ⟨j.val + 1, by have := j.isLt; omega⟩
    else ⟨j.val - 1, by have := j.isLt; omega⟩
  have hmate_ne (j : Fin t) : mate j ≠ j := by
    intro he
    have hval := congrArg Fin.val he
    have := j.isLt
    by_cases h0 : j.val % 2 = 0
    · simp [mate, h0] at hval
    · simp [mate, h0] at hval; omega
  have hmate_invol (j : Fin t) : mate (mate j) = j := by
    apply Fin.ext
    have hjlt := j.isLt
    dsimp only [mate]
    split_ifs with h1 h2 h2 <;> simp only [] at h1 h2 ⊢ <;> omega
  let closed : Finset (Fin t) → Prop := fun T => ∀ j ∈ T, mate j ∈ T
  let f : Finset (Fin t) → ℝ := fun T => if closed T then w ^ (T.card / 2) else 0
  let q : Fin t → Finset (Fin t) → ℝ := fun j A => if A = {mate j} then w else 0
  have hcard_pair (j : Fin t) (T : Finset (Fin t)) (hj : j ∉ T) (hm : mate j ∈ T) :
      (insert j T).card = (T \ {mate j}).card + 2 := by
    rw [card_insert_of_notMem hj, card_sdiff_of_subset (singleton_subset_iff.mpr hm), card_singleton]
    have h1 : 1 ≤ T.card := card_pos.mpr ⟨mate j, hm⟩
    omega
  refine ⟨f, q, fun j A => by dsimp only [q]; split <;> [exact hw; exact le_rfl],
    fun j T hj => ?_, ?_, ?_, ?_⟩
  · dsimp only [f]
    by_cases hc : closed (insert j T)
    · rw [if_pos hc]
      have hm_in : mate j ∈ T := by
        have := hc j (mem_insert_self j T)
        rcases mem_insert.mp this with he | hT
        · exact (hmate_ne j he).elim
        · exact hT
      have hc' : closed (T \ {mate j}) := by
        intro x hx
        obtain ⟨hxT, hxne⟩ := mem_sdiff.mp hx
        have hmx : mate x ∈ insert j T := hc x (mem_insert_of_mem hxT)
        have hmx_ne_j : mate x ≠ j := by
          intro hxj
          apply hxne
          rw [mem_singleton, ← hmate_invol x, hxj]
        have hmxT : mate x ∈ T := (mem_insert.mp hmx).resolve_left hmx_ne_j
        have hmx_ne_mj : mate x ≠ mate j := by
          intro hxmj
          have hxj : x = j := by rw [← hmate_invol x, hxmj, hmate_invol j]
          exact hj (hxj ▸ hxT)
        exact mem_sdiff.mpr ⟨hmxT, by simpa using hmx_ne_mj⟩
      have hterm : q j {mate j} * f (T \ {mate j}) ≤
          ∑ A ∈ T.powerset, q j A * f (T \ A) :=
        single_le_sum (f := fun A => q j A * f (T \ A))
          (fun A _ => mul_nonneg (by dsimp only [q]; split <;> [exact hw; exact le_rfl])
            (by dsimp only [f]; split <;> [exact pow_nonneg hw _; exact le_rfl]))
          (mem_powerset.mpr (singleton_subset_iff.mpr hm_in))
      refine le_trans ?_ hterm
      change w ^ ((insert j T).card / 2) ≤
        (if ({mate j} : Finset (Fin t)) = {mate j} then w else 0) *
          (if closed (T \ {mate j}) then w ^ ((T \ {mate j}).card / 2) else 0)
      rw [if_pos rfl, if_pos hc', hcard_pair j T hj hm_in,
        show ((T \ {mate j}).card + 2) / 2 = (T \ {mate j}).card / 2 + 1 by omega,
        pow_succ']
    · rw [if_neg hc]
      exact sum_nonneg fun A _ => mul_nonneg
        (by dsimp only [q]; split <;> [exact hw; exact le_rfl])
        (by split <;> [exact pow_nonneg hw _; exact le_rfl])
  · simp only [f, closed, notMem_empty, false_implies, implies_true, ↓reduceIte, card_empty,
      Nat.zero_div, pow_zero]
  · have hcu : closed (univ : Finset (Fin t)) := fun j _ => mem_univ _
    simp [f, hcu, t]
  · have hwj (j : Fin t) : Copies.weight q j = w := by
      simp [Copies.weight, q]
    simp only [hwj, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, t, Nat.cast_mul,
      Nat.cast_ofNat]

/-- Explicit two-site marked source `s ∈ D2.sources d t` placing one centered `x`-side at
`k` and one centered `x`-side at `k + 1` (`k + 1 < t`, `2 ≤ d`). -/
def twoSiteSource {d t : ℕ} (hd : 2 ≤ d) (k : ℕ) (hk : k + 1 < t) : Source d t :=
  let k0 : Fin t := ⟨k, by omega⟩
  let k1 : Fin t := ⟨k + 1, hk⟩
  let s0 : Fin (d - 1) := ⟨0, by omega⟩
  let v : D2.Sides d t := fun i j =>
    if (i = k0 ∨ i = k1) ∧ j = s0 then (false, some false) else (false, none)
  D2.source false (fun _ => none) (fun _ => (false, false)) v {k0, k1}

/-- **Concrete `D2`/`D3`/`D4` two-site marked word theorem**:
1. `twoSiteSource hd k hk` is a genuine source in `D2.sources d t`;
2. it has `centered.card = 2`, `xdegree = 2`, `wdegree = 0`;
3. `D2.lastState` at `k + 1` is `.U1 ⟨k + 1, 0⟩` (so D3's unique marked move produces `.CP ⟨k+1, 0⟩`);
4. every row list emitted by `D4.terminalRows` on a `.CP` terminal has length `1` (ONLY ONE
   row at `k + 1`, never a second row at `k`);
5. the unkept centered side at `k` has `|D2.sideVal d 0 0 (false, some false)| ≥ 1 / d > 0`. -/
theorem concrete_two_site_marked_word {d t : ℕ} (hd : 2 ≤ d) (k : ℕ) (hk : k + 1 < t) :
    let s := twoSiteSource hd k hk
    s ∈ D2.sources d t ∧
    s.centered.card = 2 ∧
    s.xdegree = 2 ∧
    s.wdegree = 0 ∧
    D2.lastState s (k + 1) = .U1 ⟨k + 1, ⟨0, by omega⟩⟩ ∧
    (∀ (L : Plan d) (x : Instc d) (w : Word d x.t) (h : Replay d x.t) (u : WWord d)
        (a : Side d) (sl : Fin d),
        D4.terminal h = .wd u → u.st = .CP a →
        ∀ rows ∈ D4.terminalRows L x w h sl, rows.length = 1) ∧
    (1 : ℝ) / (d : ℝ) ≤ |D2.sideVal d 0 0 (false, some false)| := by
  let k0 : Fin t := ⟨k, by omega⟩
  let k1 : Fin t := ⟨k + 1, hk⟩
  let s0 : Fin (d - 1) := ⟨0, by omega⟩
  have hk01 : k0 ≠ k1 := fun h => by have := congrArg Fin.val h; simp [k0, k1] at this
  let f : D2.Transitions t := fun _ => none
  let e : Fin t → D2.Ends := fun _ => (false, false)
  let v : D2.Sides d t := fun i j =>
    if (i = k0 ∨ i = k1) ∧ j = s0 then (false, some false) else (false, none)
  let C : Finset (Fin t) := {k0, k1}
  have hmem_src : twoSiteSource hd k hk ∈ D2.sources d t := by
    unfold twoSiteSource D2.sources
    refine List.mem_flatMap.mpr ⟨false, by simp, ?_⟩
    have hf : f ∈ D2.transitions t := by
      refine mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i => ?_, ?_⟩
      · unfold D2.selOpts f
        split_ifs <;> simp
      · intro i j _ hi; simp [D2.isLong, f] at hi
    refine List.mem_flatMap.mpr ⟨f, by simpa [D2.tables, D2.ordered] using hf, ?_⟩
    have he : e ∈ Fintype.piFinset fun i => D2.endOpts (f i) :=
      Fintype.mem_piFinset.mpr fun i => by simp [e, f, D2.endOpts]
    refine List.mem_flatMap.mpr ⟨e, by simpa [D2.endTables, D2.tables, D2.ordered] using he, ?_⟩
    refine List.mem_flatMap.mpr ⟨v, by simp [D2.sideTables, D2.tables, D2.ordered], ?_⟩
    have hC : C ∈ (D2.priorityTimes v).powerset := by
      refine mem_powerset.mpr fun i hi => mem_filter.mpr ⟨mem_univ i, ⟨s0, ?_⟩⟩
      rcases mem_insert.mp hi with rfl | hi'
      · simp [v]
      · rw [mem_singleton.mp hi']; simp [v]
    exact List.mem_map.mpr ⟨C, by simpa [D2.centers, D2.ordered] using hC, rfl⟩
  have hcardC : (twoSiteSource hd k hk).centered.card = 2 := by
    change ({k0, k1} : Finset (Fin t)).card = 2
    exact card_pair hk01
  have hax_false (i : Fin t) :
      D2.axisLabels (v i) false = if i = k0 ∨ i = k1 then {s0} else ∅ := by
    ext j
    simp only [D2.axisLabels, mem_filter, mem_univ, true_and, v]
    by_cases hi : i = k0 ∨ i = k1
    · rw [if_pos hi, mem_singleton]
      by_cases hj : j = s0 <;> simp [hi, hj]
    · rw [if_neg hi]; simp [hi]
  have hax_true (i : Fin t) : D2.axisLabels (v i) true = ∅ := by
    ext j
    simp only [D2.axisLabels, mem_filter, mem_univ, true_and, v, notMem_empty, iff_false]
    split_ifs <;> simp
  have hxdeg : (twoSiteSource hd k hk).xdegree = 2 := by
    change ∑ i : Fin t, (D2.axisLabels (v i) false).card = 2
    simp_rw [hax_false]
    rw [show (∑ i : Fin t, (if i = k0 ∨ i = k1 then ({s0} : Finset (Fin (d - 1))) else ∅).card) =
        ∑ i : Fin t, (if i ∈ ({k0, k1} : Finset (Fin t)) then (1 : ℕ) else 0) from
      sum_congr rfl fun i _ => by
        by_cases hi : i = k0 ∨ i = k1
        · simp [hi]
        · have hi' : i ∉ ({k0, k1} : Finset (Fin t)) := by simpa using hi
          simp [hi, hi']]
    rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, smul_eq_mul, mul_one]
    exact card_pair hk01
  have hwdeg : (twoSiteSource hd k hk).wdegree = 0 := by
    change ∑ i : Fin t, (D2.axisLabels (v i) true).card = 0
    simp [hax_true]
  have hlast : D2.lastState (twoSiteSource hd k hk) (k + 1) = .U1 ⟨k + 1, s0⟩ := by
    have hlab : D2.labels (D2.row (twoSiteSource hd k hk) k1) = {s0} := by
      unfold twoSiteSource
      rw [D2.row_source]
      ext j
      simp only [D2.labels, mem_singleton, D2.selected]
      by_cases hj : j = s0 <;> simp [hj, k1, s0]
    unfold D2.lastState
    rw [dif_pos hk]
    have hne : (D2.labels (D2.row (twoSiteSource hd k hk) k1)).Nonempty := by
      rw [hlab]; exact singleton_nonempty s0
    rw [dif_pos hne]
    congr 1
    congr 1
    refine (Finset.min'_eq_iff _ _ s0).mpr ⟨?_, fun y hy => ?_⟩
    · rw [hlab]; exact mem_singleton_self s0
    · rw [hlab] at hy; rw [mem_singleton.mp hy]
  have hrows : ∀ (L : Plan d) (x : Instc d) (w : Word d x.t) (h : Replay d x.t) (u : WWord d)
      (a : Side d) (sl : Fin d), D4.terminal h = .wd u → u.st = .CP a →
      ∀ rows ∈ D4.terminalRows L x w h sl, rows.length = 1 := by
    intro L x w h u a sl ht hst rows hrows
    simp only [D4.terminalRows, ht, hst] at hrows
    obtain ⟨r, _, rfl⟩ := List.mem_map.mp hrows
    rfl
  have hside : (1 : ℝ) / (d : ℝ) ≤ |D2.sideVal d 0 0 (false, some false)| := by
    have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
    have hdpos : (0 : ℝ) < d := by linarith
    have hqd_pos : 0 < qd d := by unfold qd; apply div_pos <;> linarith
    have hqd_le : qd d ≤ 1 := by
      unfold qd
      rw [div_le_one (by linarith)]
      linarith
    have hp0_pos : 0 < AH.p0 d := by unfold AH.p0; positivity
    have hp0_lt : AH.p0 d < 1 := by
      unfold AH.p0
      rw [div_lt_one (by linarith)]
      linarith
    have hinv_ge : 1 ≤ (1 - AH.p0 d)⁻¹ := by
      rw [one_le_inv₀ (by linarith)]
      linarith
    have hval : D2.sideVal d 0 0 (false, some false) =
        (1 - AH.p0 d)⁻¹ * ((1 / (d : ℝ)) / qd d) := by
      simp [D2.sideVal, D2.selected, SC.Words.yInc]
    rw [hval, abs_of_nonneg (by positivity)]
    have hdiv : 1 / (d : ℝ) ≤ (1 / (d : ℝ)) / qd d := by
      rw [le_div_iff₀ hqd_pos]
      exact mul_le_of_le_one_right (by positivity) hqd_le
    calc (1 : ℝ) / (d : ℝ) = 1 * (1 / (d : ℝ)) := (one_mul _).symm
      _ ≤ (1 - AH.p0 d)⁻¹ * ((1 / (d : ℝ)) / qd d) :=
          mul_le_mul hinv_ge hdiv (by positivity) (by positivity)
  exact ⟨hmem_src, hcardC, hxdeg, hwdeg, hlast, hrows, hside⟩

end TwoSiteObstruction

/-! ## 4. Unconditional Revision-3 `MassAgreement` and zero-stop vanishing -/

section UncondAndZeroStop
variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d)
local notation "L₀" => (plan hd Q ε h)
local notation "C₀" => (D8.placements L₀ p x)
local notation "K₀" => (D6.Grid L₀ p x)

/-- Under Revision 3, `P7.MassAgreement` holds unconditionally for every admissible
`OK` instance (combining `P7.mass_of_boundary` with `P7.altAgy.boundaryMass_proof`). -/
theorem massAgreement_rev3 (hx : OK (L₀).K ε p x) : P7.MassAgreement L₀ p x :=
  P7.mass_of_boundary L₀ p x hx.1 (le_trans (by decide : 2 ≤ 6) (le_max_left _ _))
    (P7.delta_le hd Q ε h) (P7.altAgy.boundaryMass_proof L₀ p x)

open Classical in
/-- Unconditional version of `altAgy.pinned_term_bound` under Revision 3: applies to EVERY
placement `c ∈ D8.placements L₀ p x w` (including `.O`, `.P`, `.wall`), with `P7.MassAgreement`
discharged by `massAgreement_rev3`. -/
theorem pinned_term_bound_uncond (w : Word d x.t) (hx : OK (L₀).K ε p x) (hw : x.P.live w)
    (η : D6.Sample L₀ p x) (a : D7.Cover L₀ p x) {u : U3}
    (hu : ∀ j, ‖u j‖ ≤ (L₀).K.ρu) {z : ℂ} (hz : ‖z‖ ≤ Real.exp (L₀).K.ν) (v : ℂ)
    (θ : Fin x.t → Fin m) (i : Fin (C₀ w).length) :
    let c := (C₀ w).get i
    ∃ B, (∀ j, Readers.Concrete x w c hd Q ε h j (B j)) ∧
      ‖Fibre.raw hd Q ε h p x w η a u z v θ i /
          (Witness.wt (permBare x.P w) (D0.base0 hd ε h)
            (KBDTol.ρ (D0.tolerance hd ε h)) (Copies.signature hd Q ε h p x w i) : ℂ)‖ ≤
        (if (P7.Matrix.darts x (P7.matrixRows x c)).Nodup then (1 : ℝ) else 0) *
          (altAgy.fullReserve hd Q ε h p x w i *
            ((3 * altAgy.replayUnit d) ^ altAgy.degTotal (D8.uGrade c) *
              ((SCAn.A20.a20C (K₀).ε0) ^ (c.map (Outer.demands L₀ x w)).sum *
                Real.exp ((K₀).ε0 * (c.map (Outer.volume L₀ x w)).sum))) *
            ∏ j : P7.Occ x c, ‖altAgy.entryTotal L₀ p x w c hd η v B j‖) :=
  altAgy.pinned_term_bound hd Q ε h p x w hx hw η a hu hz v θ i
    (massAgreement_rev3 hd Q ε h p x hx)

/-! ### Zero-stop vanishing across all 5 row channels -/

private lemma shortAt_false {n : ℕ} (b : ℕ) :
    ∀ (T : Probe2Layout.PTree n), SC.Proj.shortAt b T (fun _ => false) = T
  | .leaf => rfl
  | .node c => by
      simp only [SC.Proj.shortAt, Bool.false_eq_true, ↓reduceIte]
      congr 1
      funext i
      exact shortAt_false b (c i)

private lemma stopped_empty_eq_false (a : D8.Request x) :
    D8.stopped L₀ x a ∅ = fun _ => false := by
  funext z
  unfold D8.stopped SCShort.stoppedFn SCShort.stopSet
  rw [decide_eq_false_iff_not]
  simp only [Finset.mem_filter]
  intro h
  have := h.2.2
  simp at this
  linarith

include hd in
private lemma z4f_false_eq {L b : ℕ} (hL : 1 ≤ L) (hb : 2 ≤ b)
    (T0 : Probe2Layout.PTree (d - 1)) (st σs : SC.Proj.Pos (d - 1) → Bool)
    (ov : Option (SC.Proj.Pos (d - 1) × ℝ))
    (hov : SCShort.OvOK L b T0 (fun _ => false) ov)
    (v : ℂ) (r : SC.Proj.Pos (d - 1)) (hnb : SCShort.NotBelowOv ov r) :
    SCShort.z4f L b T0 (fun _ => false) st ov σs v r =
      (SC.Proj.tf (SC.Proj.promAt T0 st) σs ov r : ℂ) := by
  have hd' : 2 ≤ d - 1 + 1 := by omega
  exact SCShort.z4_no_stop (d - 1) hd' SC.Proj.k1_ofReal (fun hL' hb' => SC.Proj.layout_pieces_ok hL' hb')
    L b T0 st σs ov hL hb hov v r hnb

include hd in
private lemma z4bA_false_eq {L b : ℕ} (hL : 1 ≤ L) (hb : 2 ≤ b)
    (T0 : Probe2Layout.PTree (d - 1)) (st σs : SC.Proj.Pos (d - 1) → Bool)
    (ov : Option (SC.Proj.Pos (d - 1) × ℝ))
    (hov : SCShort.OvOK L b T0 (fun _ => false) ov)
    (σu : Bool) (v : ℂ) (r s : SC.Proj.Pos (d - 1))
    (hnb : ∀ δ : SC.Proj.Pos (d - 1), δ.length = L → SCShort.NotBelowOv ov (r ++ δ)) :
    SCShort.z4bA L b T0 (fun _ => false) st ov σu σs v r s =
      (SC.Proj.bA L (SC.Proj.promAt T0 st) ov σu σs r s : ℂ) := by
  unfold SCShort.z4bA SC.Proj.bA
  split
  · simp
  · have hEq : SC.Proj.blkA (𝕜 := ℂ) L
        (fun δ => SCShort.z4f L b T0 (fun _ => false) st ov σs v (r ++ δ))
        (fun δ => σs (r ++ δ)) s =
        SC.Proj.blkA (𝕜 := ℂ) L
        (fun δ => (SC.Proj.tf (SC.Proj.promAt T0 st) σs ov (r ++ δ) : ℂ))
        (fun δ => σs (r ++ δ)) s := by
      have aux : ∀ (h : ℕ) (x y : SC.Proj.Pos (d - 1) → ℂ) (τ : SC.Proj.Pos (d - 1) → Bool)
          (s : SC.Proj.Pos (d - 1)), (∀ δ, δ.length = h → x δ = y δ) →
          SC.Proj.blkA (𝕜 := ℂ) h x τ s = SC.Proj.blkA (𝕜 := ℂ) h y τ s := by
        intro h
        induction h with
        | zero => intro x y τ s _; cases s <;> rfl
        | succ h ih =>
          intro x y τ s hxy
          cases s with
          | nil => rfl
          | cons j s' =>
            have hfv : ∀ (k : ℕ) (u w : SC.Proj.Pos (d - 1) → ℂ),
                (∀ δ, δ.length = k → u δ = w δ) →
                SC.Proj.fullV (𝕜 := ℂ) k u = SC.Proj.fullV (𝕜 := ℂ) k w := by
              intro k
              induction k with
              | zero => intro u w h0; exact h0 [] rfl
              | succ k ihk =>
                intro u w hk; simp only [SC.Proj.fullV]; congr 1; funext i
                exact ihk _ _ fun δ hδ => hk (i :: δ) (by simp [hδ])
            have hk2 : SC.Proj.k2F (𝕜 := ℂ) h x τ j (j :: s') =
                SC.Proj.k2F (𝕜 := ℂ) h y τ j (j :: s') := by
              unfold SC.Proj.k2F SC.Proj.hK
              have h1 : SC.Proj.fullV (𝕜 := ℂ) (h + 1) x = SC.Proj.fullV (𝕜 := ℂ) (h + 1) y :=
                hfv (h + 1) x y hxy
              have h2 : ∀ i, SC.Proj.fullV (𝕜 := ℂ) h (fun δ => x (i :: δ)) =
                  SC.Proj.fullV (𝕜 := ℂ) h (fun δ => y (i :: δ)) :=
                fun i => hfv h _ _ fun δ hδ => hxy (i :: δ) (by simp [hδ])
              simp only [h1, h2]
            simp only [SC.Proj.blkA, hk2]
            congr 1
            exact ih _ _ _ _ fun δ hδ => hxy (j :: δ) (by simp [hδ])
      exact aux L _ _ _ s fun δ hδ => z4f_false_eq hd hL hb T0 st σs ov hov v (r ++ δ) (hnb δ hδ)
    rw [hEq, (SC.Proj.k1_ofReal L _).2.1]

include hd in
private lemma z4bC_false_eq {L b : ℕ} (hL : 1 ≤ L) (hb : 2 ≤ b)
    (T0 : Probe2Layout.PTree (d - 1)) (st σs : SC.Proj.Pos (d - 1) → Bool)
    (ov : Option (SC.Proj.Pos (d - 1) × ℝ))
    (hov : SCShort.OvOK L b T0 (fun _ => false) ov)
    (σu : Bool) (v : ℂ) (r γ : SC.Proj.Pos (d - 1))
    (hnb : ∀ δ : SC.Proj.Pos (d - 1), δ.length = L → SCShort.NotBelowOv ov (r ++ δ)) :
    SCShort.z4bC L b T0 (fun _ => false) st ov σu σs v r γ =
      (SC.Proj.bC L (SC.Proj.promAt T0 st) ov σu σs r γ : ℂ) := by
  unfold SCShort.z4bC SC.Proj.bC
  split
  · simp
  · have hEq : SC.Proj.blkC (𝕜 := ℂ) L
        (fun δ => SCShort.z4f L b T0 (fun _ => false) st ov σs v (r ++ δ))
        (fun δ => σs (r ++ δ)) γ =
        SC.Proj.blkC (𝕜 := ℂ) L
        (fun δ => (SC.Proj.tf (SC.Proj.promAt T0 st) σs ov (r ++ δ) : ℂ))
        (fun δ => σs (r ++ δ)) γ := by
      have hfv : ∀ (k : ℕ) (u w : SC.Proj.Pos (d - 1) → ℂ),
          (∀ δ, δ.length = k → u δ = w δ) →
          SC.Proj.fullV (𝕜 := ℂ) k u = SC.Proj.fullV (𝕜 := ℂ) k w := by
        intro k
        induction k with
        | zero => intro u w h0; exact h0 [] rfl
        | succ k ihk =>
          intro u w hk; simp only [SC.Proj.fullV]; congr 1; funext i
          exact ihk _ _ fun δ hδ => hk (i :: δ) (by simp [hδ])
      have hblkA : ∀ (k : ℕ) (x y : SC.Proj.Pos (d - 1) → ℂ) (τ : SC.Proj.Pos (d - 1) → Bool)
          (s : SC.Proj.Pos (d - 1)), (∀ δ, δ.length = k → x δ = y δ) →
          SC.Proj.blkA (𝕜 := ℂ) k x τ s = SC.Proj.blkA (𝕜 := ℂ) k y τ s := by
        intro k
        induction k with
        | zero => intro x y τ s _; cases s <;> rfl
        | succ k ih =>
          intro x y τ s hxy
          cases s with
          | nil => rfl
          | cons j s' =>
            have hk2 : SC.Proj.k2F (𝕜 := ℂ) k x τ j (j :: s') =
                SC.Proj.k2F (𝕜 := ℂ) k y τ j (j :: s') := by
              unfold SC.Proj.k2F SC.Proj.hK
              have h1 := hfv (k + 1) x y hxy
              have h2 : ∀ i, SC.Proj.fullV (𝕜 := ℂ) k (fun δ => x (i :: δ)) =
                  SC.Proj.fullV (𝕜 := ℂ) k (fun δ => y (i :: δ)) :=
                fun i => hfv k _ _ fun δ hδ => hxy (i :: δ) (by simp [hδ])
              simp only [h1, h2]
            simp only [SC.Proj.blkA, hk2]
            congr 1
            exact ih _ _ _ _ fun δ hδ => hxy (j :: δ) (by simp [hδ])
      have hxy : ∀ δ : SC.Proj.Pos (d - 1), δ.length = L →
          SCShort.z4f L b T0 (fun _ => false) st ov σs v (r ++ δ) =
            (SC.Proj.tf (SC.Proj.promAt T0 st) σs ov (r ++ δ) : ℂ) :=
        fun δ hδ => z4f_false_eq hd hL hb T0 st σs ov hov v (r ++ δ) (hnb δ hδ)
      unfold SC.Proj.blkC
      congr 1
      funext I
      unfold SC.Proj.blkW
      rw [hfv L _ _ hxy]
      congr 1
      refine sum_congr rfl fun s hs => ?_
      have hsl : s.length = L := (SC.Proj.mem_leaves_full L s).mp hs
      dsimp only
      rw [hblkA L _ _ _ s hxy, hxy s hsl]
    rw [hEq, (SC.Proj.k1_ofReal L _).2.2]

private lemma notBelowOv_shell_of_apart {L b : ℕ} {T0 : Probe2Layout.PTree (d - 1)}
    {ov : Option (SC.Proj.Pos (d - 1) × ℝ)} (hov : SCShort.OvOK L b T0 (fun _ => false) ov)
    {r : SC.Proj.Pos (d - 1)} (hreg : SC.Proj.isRegOf L b T0 (fun _ => false) r = true)
    (hnb : SCShort.NotBelowOv ov r) (hneq : ∀ a pa, ov = some (a, pa) → r ≠ a)
    {δ : SC.Proj.Pos (d - 1)} (hδ : δ.length = L) :
    SCShort.NotBelowOv ov (r ++ δ) := by
  intro a pa he ⟨hp, hne⟩
  obtain ⟨_, m, hm, hlen, _⟩ := hov a pa he
  have hLv : L ∣ r.length := by
    unfold SC.Proj.isRegOf at hreg
    have hmem := of_decide_eq_true hreg
    simp only [SC.Phi.Layout2.inheritLayout, List.mem_map, List.mem_filter,
      Bool.false_eq_true, ↓reduceIte] at hmem
    obtain ⟨⟨p, pk⟩, ⟨hp', -⟩, hEq⟩ := hmem
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
    have aux : ∀ (f : ℕ) (t : Probe2Layout.PTree (d - 1)) (p : SC.Proj.Pos (d - 1))
        (pk : Probe2Layout.PieceKind),
        (p, pk) ∈ SC.Phi.Layout2.layoutAux L b f t → L ∣ p.length := by
      intro f
      induction f with
      | zero =>
        intro t p pk hm0
        simp only [SC.Phi.Layout2.layoutAux, List.mem_singleton, Prod.mk.injEq] at hm0
        rw [hm0.1]; exact dvd_zero L
      | succ f ihf =>
        intro t p pk hm1
        unfold SC.Phi.Layout2.layoutAux at hm1
        split_ifs at hm1
        · rcases List.mem_cons.mp hm1 with h0 | h0
          · rw [(Prod.mk.inj h0).1]; exact dvd_zero L
          · obtain ⟨q, hq, hqm⟩ := List.mem_flatMap.mp h0
            cases hsq : t.sub q with
            | none => rw [hsq] at hqm; simp at hqm
            | some s =>
              rw [hsq] at hqm
              obtain ⟨⟨q', k'⟩, hq', hEq'⟩ := List.mem_map.mp hqm
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq'
              have hql : q.length = L := by
                have auxp : ∀ k (x : SC.Proj.Pos (d - 1)),
                    x ∈ SC.Phi.Layout2.pathsLen (n := d - 1) k → x.length = k := by
                  intro k; induction k with
                  | zero => intro x hx; simp [SC.Phi.Layout2.pathsLen] at hx; simp [hx]
                  | succ k ihk =>
                    intro x hx
                    simp only [SC.Phi.Layout2.pathsLen, List.mem_flatMap, List.mem_map] at hx
                    obtain ⟨i, _, q', hq'', rfl⟩ := hx
                    simp [ihk q' hq'']
                exact auxp L q hq
              rw [List.length_append, hql]
              exact dvd_add dvd_rfl (ihf s q' k' hq')
        · simp only [List.mem_singleton, Prod.mk.injEq] at hm1
          rw [hm1.1]; exact dvd_zero L
    exact aux T0.mx T0 p Probe2Layout.PieceKind.regular hp'
  have hLa : L ∣ a.length := ⟨m, by rw [hlen, mul_comm]⟩
  have hal : a.length < (r ++ δ).length := by
    have hle := hp.length_le
    have hne' : a.length ≠ (r ++ δ).length := fun heq => by
      obtain ⟨t', ht'⟩ := hp
      have ht0 : t' = [] := by
        have := congrArg List.length ht'
        rw [List.length_append] at this
        exact List.eq_nil_of_length_eq_zero (by omega)
      subst ht0
      simp at ht'
      exact hne ht'
    omega
  rw [List.length_append, hδ] at hal
  obtain ⟨ka, hka⟩ := hLa
  obtain ⟨kr, hkr⟩ := hLv
  have hle_a : a.length ≤ r.length := by
    have : L * ka < L * kr + L := by omega
    have hlt : ka < kr + 1 := by
      by_contra hge
      have : L * (kr + 1) ≤ L * ka := Nat.mul_le_mul_left L (by omega)
      linarith [Nat.mul_add L kr 1]
    have : ka ≤ kr := by omega
    have := Nat.mul_le_mul_left L this
    omega
  have hp_r : a <+: r := by
    obtain ⟨t', ht'⟩ := hp
    have haeq := congrArg (List.take a.length) ht'
    rw [List.take_left, List.take_append_of_le_length hle_a] at haeq
    have hlen_eq : (List.take a.length r).length = a.length := List.length_take_of_le hle_a
    exact ⟨r.drop a.length, by rw [haeq, hlen_eq]; exact List.take_append_drop a.length r⟩
  exact hnb a pa he ⟨hp_r, (hneq a pa he).symm⟩

include hd in
private lemma z4expC_false_eq {L b : ℕ} (hL : 1 ≤ L) (hb : 2 ≤ b)
    (T0 : Probe2Layout.PTree (d - 1)) (st σs : SC.Proj.Pos (d - 1) → Bool)
    (ov : Option (SC.Proj.Pos (d - 1) × ℝ))
    (hov : SCShort.OvOK L b T0 (fun _ => false) ov)
    (σu : Bool) (v : ℂ) (f : ℕ) (r z : SC.Proj.Pos (d - 1))
    (hnb : SCShort.NotBelowOv ov r) (hneq : ∀ a pa, ov = some (a, pa) → r ≠ a) :
    SCShort.z4expC L b T0 (fun _ => false) st ov σu σs v f r z =
      (SC.Proj.expC L (SC.Proj.promAt T0 st) (SC.Proj.isRegOf L b T0 (fun _ => false))
        ov σu σs f r z : ℂ) := by
  induction f generalizing r with
  | zero => simp [SCShort.z4expC, SC.Proj.expC]
  | succ f ih =>
    simp only [SCShort.z4expC, SC.Proj.expC, SC.Proj.actT, shortAt_false]
    split_ifs with hp hreg hlen hovm
    · exact z4bC_false_eq hd hL hb T0 st σs ov hov σu v r (z.drop r.length)
        (fun δ hδ => notBelowOv_shell_of_apart hov hreg hnb hneq hδ)
    · simp
    · have hδlen : ((z.take (r.length + L)).drop r.length).length = L := by
        simp; omega
      have hcat : r ++ (z.take (r.length + L)).drop r.length = z.take (r.length + L) := by
        obtain ⟨t', rfl⟩ := hp
        rw [List.take_append, List.take_of_length_le (by omega), List.drop_left]
      have hnb' : SCShort.NotBelowOv ov (z.take (r.length + L)) := by
        rw [← hcat]
        exact notBelowOv_shell_of_apart hov hreg hnb hneq hδlen
      have hneq' : ∀ a pa, ov = some (a, pa) → z.take (r.length + L) ≠ a := by
        intro a pa he hEq
        apply hovm
        rw [he, hEq]; rfl
      rw [z4bA_false_eq hd hL hb T0 st σs ov hov σu v r _
            (fun δ hδ => notBelowOv_shell_of_apart hov hreg hnb hneq hδ),
          ih _ hnb' hneq', Complex.ofReal_mul]
    · simp
    · simp

include hd in
private lemma z4expQ_false_eq {L b : ℕ} (hL : 1 ≤ L) (hb : 2 ≤ b)
    (T0 : Probe2Layout.PTree (d - 1)) (st σs : SC.Proj.Pos (d - 1) → Bool)
    (ov : Option (SC.Proj.Pos (d - 1) × ℝ))
    (hov : SCShort.OvOK L b T0 (fun _ => false) ov)
    (σu : Bool) (v : ℂ) (a : SC.Proj.Pos (d - 1))
    (hov_eq : ∀ a0 pa, ov = some (a0, pa) → a0 = a) (f : ℕ) (r : SC.Proj.Pos (d - 1))
    (hnb : SCShort.NotBelowOv ov r) :
    SCShort.z4expQ L b T0 (fun _ => false) st ov σu σs v f r a =
      (SC.Proj.expQ L (SC.Proj.promAt T0 st) (SC.Proj.isRegOf L b T0 (fun _ => false))
        ov σu σs f r a : ℂ) := by
  induction f generalizing r with
  | zero => simp [SCShort.z4expQ, SC.Proj.expQ]
  | succ f ih =>
    simp only [SCShort.z4expQ, SC.Proj.expQ]
    split_ifs with heq hcond
    · simp
    · have hneq_r : ∀ a0 pa, ov = some (a0, pa) → r ≠ a0 := fun a0 pa h0 =>
        hov_eq a0 pa h0 ▸ heq
      have hδlen : ((a.take (r.length + L)).drop r.length).length = L := by
        simp; omega
      have hcat : r ++ (a.take (r.length + L)).drop r.length = a.take (r.length + L) := by
        obtain ⟨t', rfl⟩ := hcond.1
        rw [List.take_append, List.take_of_length_le (by omega), List.drop_left]
      have hnb' : SCShort.NotBelowOv ov (a.take (r.length + L)) := by
        rw [← hcat]
        exact notBelowOv_shell_of_apart hov hcond.2.1 hnb hneq_r hδlen
      rw [z4bA_false_eq hd hL hb T0 st σs ov hov σu v r _
            (fun δ hδ => notBelowOv_shell_of_apart hov hcond.2.1 hnb hneq_r hδ),
          ih _ hnb', Complex.ofReal_mul]
    · simp

/-- **Zero-stop vanishing across all 5 channels**: when `B = ∅`, `unitChange L₀ p x η a ∅ v = 0`
for every request `a` (`.fore`, `.stop`, `.phys`, `.aux`, `.mat`) and every complex `v : ℂ`. -/
theorem unitChange_empty_eq_zero (η : D6.Sample L₀ p x) (a : D8.Request x) (v : ℂ) :
    altAgy.unitChange L₀ p x η a ∅ v = 0 := by
  have hL : 1 ≤ (D6.Grid L₀ p x).Lblk := (P6.grid hd Q ε h p x).2.1.2.1
  have hb : 2 ≤ (D6.Grid L₀ p x).bblk := by
    change 2 ≤ ConcreteCA1.L.bblkT d (D0.small hd ε)
    unfold ConcreteCA1.L.bblkT
    split_ifs <;> [exact le_max_left _ _; omega]
  have hst : D8.stopped L₀ x a ∅ = fun _ => false := stopped_empty_eq_false hd Q ε h x a
  have hov_none (T0 : Probe2Layout.PTree (d - 1)) :
      SCShort.OvOK (D6.Grid L₀ p x).Lblk (D6.Grid L₀ p x).bblk T0 (fun _ => false) none :=
    fun _ _ h => by cases h
  have hnb_nil (ov : Option (SC.Proj.Pos (d - 1) × ℝ))
      (hov : SCShort.OvOK (D6.Grid L₀ p x).Lblk (D6.Grid L₀ p x).bblk
        (D8.T0D (D8.slot x a.path a.idx a.inc.1.rho)) (fun _ => false) ov) :
      SCShort.NotBelowOv ov [] := by
    intro a0 pa he ⟨hp, _⟩
    obtain ⟨_, m, hm, hlen, _⟩ := hov a0 pa he
    have hle := hp.length_le
    rw [hlen, List.length_nil] at hle
    have : 1 ≤ m * (D6.Grid L₀ p x).Lblk := Nat.mul_pos hm hL
    omega
  have hneq_nil (ov : Option (SC.Proj.Pos (d - 1) × ℝ))
      (hov : SCShort.OvOK (D6.Grid L₀ p x).Lblk (D6.Grid L₀ p x).bblk
        (D8.T0D (D8.slot x a.path a.idx a.inc.1.rho)) (fun _ => false) ov) :
      ∀ a0 pa, ov = some (a0, pa) → ([] : SC.Proj.Pos (d - 1)) ≠ a0 := by
    intro a0 pa he h0
    obtain ⟨_, m, hm, hlen, _⟩ := hov a0 pa he
    subst h0
    simp at hlen
    have : 1 ≤ m * (D6.Grid L₀ p x).Lblk := Nat.mul_pos hm hL
    omega
  unfold altAgy.unitChange
  rw [hst, sub_eq_zero]
  unfold altAgy.unitAtDepth
  cases hch : a.inc.1.ch with
  | fore =>
    dsimp only
    split_ifs
    · rfl
    · congr 1
      have h0 : SCShort.z4DO_f (D6.Grid L₀ p x).Lblk (D6.Grid L₀ p x).bblk
          (D8.T0D (D8.slot x a.path a.idx a.inc.1.rho)) (fun _ => false)
          (D8.marks x (D8.slot x a.path a.idx a.inc.1.rho)
            (D8.terminals x (D6.Grid L₀ p x) (D8.slot x a.path a.idx a.inc.1.rho)
                (some (fun _ => false, v)) ∪
              D8.terminals x (D6.Grid L₀ p x) (D8.slot x a.path a.idx a.inc.1.rho) none)
            (D8.status L₀ p x a.path (P7.Matrix.env L₀ p x η (P7.Matrix.initial L₀ p x)) a.idx))
          (D8.sigTD (D8.slot x a.path a.idx a.inc.1.rho)
            (D6.observed x L₀ p η).redraw) v = 0 := by
        unfold SCShort.z4DO_f
        rw [z4f_false_eq hd hL hb _ _ _ none (hov_none _) v [] (fun _ _ h => by cases h)]
        simp
      rw [h0, sub_zero]
  | stop =>
    dsimp only [D8.link, SCShort.z4U, SCShort.z4UOrig]
    have hfalse : (fun _ : SC.Proj.Pos (d - 1) => (false : Bool) = true) = fun _ => False := by
      funext _; simp
    rw [hfalse]
    cases hc : SC.Phi.K4.k4case2 (D6.Grid L₀ p x).Lblk (D6.Grid L₀ p x).bblk
        (D6.Grid L₀ p x).Bbuf (D6.Grid L₀ p x).omegaK4 (D5.stopGap a.recd.base a.inc.1.pos)
        (D8.T0D (D8.slot x a.path a.idx a.inc.1.rho)) (D8.slot x a.path a.idx a.inc.1.rho).J
        (fun _ => False) with
    | a =>
      simp only [SC.Proj.k4U, hc]
      rw [z4f_false_eq hd hL hb _ _ _ none (hov_none _) v [] (fun _ _ h => by cases h)]
      simp only [SC.Proj.tf, SC.Proj.yT, SC.Proj.parS, ↓reduceIte,
        D8.terminals, D8.layout, shortAt_false, union_self]
      push_cast; ring
    | b => simp [SC.Proj.k4U, hc]
    | d => simp [SC.Proj.k4U, hc]
    | c =>
      have hreach : SC.Proj.Reach (D6.Grid L₀ p x).Lblk
          (SC.Proj.isRegOf (D6.Grid L₀ p x).Lblk (D6.Grid L₀ p x).bblk
            (D8.T0D (D8.slot x a.path a.idx a.inc.1.rho)) (fun _ => false))
          (SC.Proj.k4a (D6.Grid L₀ p x).Lblk (D6.Grid L₀ p x).Bbuf (D6.Grid L₀ p x).omegaK4
            (D5.stopGap a.recd.base a.inc.1.pos) (D8.slot x a.path a.idx a.inc.1.rho).J) :=
        SC.Proj.k4c_reach (stopped := fun _ => false) hL (by rw [hfalse]; exact hc)
      have hov_c : SCShort.OvOK (D6.Grid L₀ p x).Lblk (D6.Grid L₀ p x).bblk
          (D8.T0D (D8.slot x a.path a.idx a.inc.1.rho)) (fun _ => false)
          (some (SC.Proj.k4a (D6.Grid L₀ p x).Lblk (D6.Grid L₀ p x).Bbuf (D6.Grid L₀ p x).omegaK4
            (D5.stopGap a.recd.base a.inc.1.pos) (D8.slot x a.path a.idx a.inc.1.rho).J,
            SC.Proj.pN (d - 1))) := by
        intro a0 pa h0
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h0)
        exact ⟨rfl, hreach⟩
      have hterm_eq : D8.terminals x (D6.Grid L₀ p x) (D8.slot x a.path a.idx a.inc.1.rho)
          (some (fun _ => false, v)) ∪
          D8.terminals x (D6.Grid L₀ p x) (D8.slot x a.path a.idx a.inc.1.rho) none =
          D8.terminals x (D6.Grid L₀ p x) (D8.slot x a.path a.idx a.inc.1.rho) none ∪
          D8.terminals x (D6.Grid L₀ p x) (D8.slot x a.path a.idx a.inc.1.rho) none := by
        simp [D8.terminals, D8.layout, shortAt_false]
      simp only [SC.Proj.k4U, hc, hterm_eq]
      rw [z4f_false_eq hd hL hb _ _ _ none (hov_none _) v [] (fun _ _ h => by cases h),
          z4f_false_eq hd hL hb _ _ _ _ hov_c v [] (hnb_nil _ hov_c)]
      unfold SCShort.z4Q SC.Proj.k3Q
      rw [z4expQ_false_eq hd hL hb _ _ _ _ hov_c _ v _
        (fun a0 pa h0 => (Prod.mk.inj (Option.some.inj h0)).1.symm) _ [] (hnb_nil _ hov_c)]
      simp only [SC.Proj.tf]
      push_cast; ring
  | phys | aux | mat =>
    dsimp only
    have hlay : D8.layout x (D6.Grid L₀ p x) (D8.slot x a.path a.idx a.inc.1.rho)
        (some (fun _ => false, v)) =
        D8.layout x (D6.Grid L₀ p x) (D8.slot x a.path a.idx a.inc.1.rho) none :=
      shortAt_false _ _
    have hterm : D8.terminals x (D6.Grid L₀ p x) (D8.slot x a.path a.idx a.inc.1.rho)
        (some (fun _ => false, v)) =
        D8.terminals x (D6.Grid L₀ p x) (D8.slot x a.path a.idx a.inc.1.rho) none := by
      simp [D8.terminals, hlay]
    rw [hlay, hterm]
    refine sum_congr rfl fun z _ => ?_
    split_ifs
    · congr 1
      funext g
      congr 1
      funext pm
      unfold D8.heat
      refine congrArg (· * _) ?_
      cases g with
      | none =>
        simp only [SCShort.z4K, SCShort.z4KOrig, SCShort.z4C, SC.Proj.k3C, SC.Proj.actT,
          shortAt_false]
        split_ifs
        · exact z4expC_false_eq hd hL hb _ _ _ none (hov_none _) _ v _ [] z
            (fun _ _ h => by cases h) (fun _ _ h => by cases h)
        · rfl
      | some g0 =>
        have hfalse : (fun _ : SC.Proj.Pos (d - 1) => (false : Bool) = true) = fun _ => False := by
          funext _; simp
        simp only [SCShort.z4K, SCShort.z4KOrig, SC.Proj.k4C, hfalse]
        cases hc : SC.Phi.K4.k4case2 (D6.Grid L₀ p x).Lblk (D6.Grid L₀ p x).bblk
            (D6.Grid L₀ p x).Bbuf (D6.Grid L₀ p x).omegaK4 g0
            (D8.T0D (D8.slot x a.path a.idx a.inc.1.rho))
            (D8.slot x a.path a.idx a.inc.1.rho).J (fun _ => False) with
        | a => simp
        | b | d =>
          simp only [SCShort.z4C, SC.Proj.k3C, SC.Proj.actT, shortAt_false]
          split_ifs
          · exact z4expC_false_eq hd hL hb _ _ _ none (hov_none _) _ v _ [] z
              (fun _ _ h => by cases h) (fun _ _ h => by cases h)
          · rfl
        | c =>
          have hreach := SC.Proj.k4c_reach (stopped := fun _ => false) hL (by rw [hfalse]; exact hc)
          have hov_c : SCShort.OvOK (D6.Grid L₀ p x).Lblk (D6.Grid L₀ p x).bblk
              (D8.T0D (D8.slot x a.path a.idx a.inc.1.rho)) (fun _ => false)
              (some (SC.Proj.k4a (D6.Grid L₀ p x).Lblk (D6.Grid L₀ p x).Bbuf
                (D6.Grid L₀ p x).omegaK4 g0 (D8.slot x a.path a.idx a.inc.1.rho).J,
                SC.Proj.pN (d - 1))) := by
            intro a0 pa h0
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h0)
            exact ⟨rfl, hreach⟩
          simp only [SCShort.z4C, SC.Proj.k3C, SC.Proj.actT, shortAt_false]
          split_ifs
          · exact z4expC_false_eq hd hL hb _ _ _ _ hov_c _ v _ [] z
              (hnb_nil _ hov_c) (hneq_nil _ hov_c)
          · rfl
    · rfl

/-- **Non-empty concrete mask forces a non-exempt emission witness**:
if `Readers.Concrete x w c hd Q ε h j (B j)` and `z ∈ B j`, then `1/2 ≤ P8.mass ... z`,
hence there exists an emission `e ∈ P7.deliveries x w c` NOT exempt at `a = reader j` and a
descendant `y ∈ SCShort.subPos (D8.T0D (D8.tree x a)) z` with `D8.witness L₀ x a y e.1`. -/
theorem concrete_nonempty_mask_witness (w : Word d x.t) (c : List (Part d x.t))
    (j : P7.Occ x c) {B : D8.Mask d} (hB : Readers.Concrete x w c hd Q ε h j B)
    {z : SC.Proj.Pos (d - 1)} (hz : z ∈ B) :
    let a := P7.reader x w c hd j
    let D := P7.deliveries x w c
    (1 / 2 : ℝ) ≤ P8.mass L₀ x a D z ∧
      ∃ e ∈ D, Nat.pair (ConcreteC.vEnc e.1) e.2.val ∉ D8.exempt x a ∧
        ∃ y ∈ SCShort.subPos (D8.T0D (D8.tree x a)) z, D8.witness L₀ x a y e.1 := by
  classical
  dsimp only
  have hr : SCShort.ThDensOK (L₀).block.thDens := by
    obtain ⟨_, _, _, _, _, _, _, _, h1, h2, h3, h4, _, _, _⟩ :=
      ConcreteCA1.L.K2TrueAt_ok hd (D0.early_pos hd h)
    exact ⟨h1, h2, h3, h4⟩
  have hzR : z ∈ D8.roots L₀ x (P7.reader x w c hd j) := (mem_powerset.mp hB.1) hz
  have hge : (1 / 2 : ℝ) ≤ P8.mass L₀ x (P7.reader x w c hd j) (P7.deliveries x w c) z := by
    have hm := (P8.mask_iff L₀ x (P7.reader x w c hd j) (P7.deliveries x w c) B hr hB.2.1 z hzR).mp hz
    simpa [P8.threshold, hz] using hm
  refine ⟨hge, ?_⟩
  by_contra hno
  push Not at hno
  have hzero : P8.mass L₀ x (P7.reader x w c hd j) (P7.deliveries x w c) z = 0 := by
    unfold P8.mass
    refine sum_eq_zero fun e he => ?_
    unfold D8.massAt
    by_cases hex : Nat.pair (ConcreteC.vEnc e.1) e.2.val ∈ D8.exempt x (P7.reader x w c hd j)
    · exact if_pos hex
    · rw [if_neg hex]
      unfold SCShort.z1W
      suffices hs : ∑ y ∈ SCShort.subPos (D8.T0D (D8.tree x (P7.reader x w c hd j))) z,
          ∑ _o ∈ ({0} : Finset ℕ),
            (if D8.witness L₀ x (P7.reader x w c hd j) y e.1 then
              ((1 : ℕ) : ℝ) * (d : ℝ) ^ (-(1 - D8.decay L₀) * ((y.length - z.length : ℕ) : ℝ))
            else 0) = 0 by rw [hs, mul_zero]
      refine sum_eq_zero fun y hy => sum_eq_zero fun _ _ => ?_
      rw [if_neg (hno e he hex y hy)]
  linarith

/-- On a quiet placement (`Fibre.quiet x c`), there are no emissions (`deliveries = ∅`),
so every concrete stop mask `B j` is empty. -/
theorem quiet_mask_empty (w : Word d x.t) (c : List (Part d x.t)) (hq : Fibre.quiet x c)
    (j : P7.Occ x c) {B : D8.Mask d} (hB : Readers.Concrete x w c hd Q ε h j B) :
    B = ∅ := by
  refine eq_empty_of_forall_notMem fun z hz => ?_
  obtain ⟨_, e, he, _, _⟩ := concrete_nonempty_mask_witness hd Q ε h x w c j hB hz
  rw [P7.deliveries, Fibre.silent x w c hq] at he
  simp at he

/-- Consequently, every active `.z4` entry on a quiet placement vanishes identically
(`entryTotal = 0`). -/
theorem quiet_z4_entryTotal_zero (w : Word d x.t) (c : List (Part d x.t)) (hq : Fibre.quiet x c)
    (η : D6.Sample L₀ p x) (v : ℂ) (B : P7.Occ x c → D8.Mask d)
    (hB : ∀ j, Readers.Concrete x w c hd Q ε h j (B j))
    (j : P7.Occ x c)
    (hact : j ∈ P7.activeReaders L₀ p x w c hd (P7.Matrix.env L₀ p x η (P7.Matrix.initial L₀ p x))) :
    altAgy.entryTotal L₀ p x w c hd η v B j = 0 := by
  unfold altAgy.entryTotal
  rw [if_pos hact, quiet_mask_empty hd Q ε h x w c hq j (hB j),
    unitChange_empty_eq_zero hd Q ε h p x η _ v, mul_zero]

end UncondAndZeroStop

end CritFPTAS.CA1V2J.P16.altAgyR2
end
