import CritFPTAS.CA1V2_P16K3_Units
import CritFPTAS.CA1V2_P16K3_ForecastTwice
import CritFPTAS.CA1V2_P16K3_Support
import CritFPTAS.CA1V2_P16K3_Norm_cx_Prices
import CritFPTAS.CA1V2_P16_alt_agy_OptDisc
import CritFPTAS.CA1V2_P16K_v2_cx_Issue

/-!
# The signed principal sum on the support of the sample law

The policy is predictable in the bare word. It can depend on the sample
through a finite measurable refinement, including the real part of the
signed sum. The variation constraint holds even outside the support.
A fixed set of words can retain the old forecast and the old prices. A
single residual policy must serve all continuations, including those words.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.Principal
open Finset MeasureTheory AH SCB25 ReadoutAsm CA2 SC.Phi SCProb Predict P16 P16K P16K2 P16K2S
open Classical altAgy altAgy.W2 P16K.P3acx P16K.V2CX NormCX
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 4096

variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d)
local notation "L₀" => (plan hd Q ε h)
local notation "τ₀" => (D0.tolerance hd ε h)
local notation "δ₀" => (δK hd ε h)
local notation "B₀" => (D0.base0 hd ε h)
variable (eu : Predict.Units hd Q ε h p x)
local notation "W₀" => (Word d x.t)
local notation "H₀" => (D6.Sample L₀ p x)
local notation "A₀" => (D7.Cover L₀ p x)
local notation "E₀" => (scoreEOf hd Q ε h p x eu)
local notation "SG" => (SampleGood hd Q ε h p x)
local notation "P₀" => (principalSum hd Q ε h p x)
local notation "R₀" => (principalRest hd Q ε h p x)
local notation "ρ₀" => (D0.tube hd ε h)

private theorem score_pos (hf : Predict.Nonneg hd Q ε h p x eu) (w : W₀) (η : H₀) (a : A₀) : 0 < E₀ w η a :=
  zero_lt_one.trans_le (scoreB26_ge_one _ _ _ _
    (fun b _ _ a => hf b a _) (obstacle_ge hd ε) w η a)

def predicted (w : W₀) (η : H₀) (a : A₀) (u : U3) (z : ℂ) : ℂ :=
  ∑ c ∈ predOptComps hd Q ε h p x w,
    cutOptW hd Q ε h p x w η a u z 0 (firstOrder Q x.t) c

def Caps : Prop :=
  ρ₀ * optDegBase hd ε h ≤ 1/2 ∧
    4 * (2 * (2 * C_rPred hd ε h * ρ₀)^2 * (D0.envelope hd ε h + 1)) ≤ (τ₀).ξ ∧
    4 * (2 * C_disc hd ε h * ρ₀) ≤ (τ₀).χ / 8

local notation "P₁" => (predicted hd Q ε h p x)

/-! A subfamily of the higher-order terms can be predicted. All other
terms are left to the deletion estimate. -/
namespace Mixed
variable (S : ∀ w : Word d x.t, Finset (CutOptComp hd Q ε h p x w))

def residual (w : W₀) (η : H₀) (a : A₀) (u : U3) (z : ℂ) : ℂ :=
  ∑ c ∈ S w, cutOptW hd Q ε h p x w η a u z 0 (firstOrder Q x.t) c

local notation "R₁" => (residual hd Q ε h p x S)

def selected (w : W₀) (η : H₀) (a : A₀) (u : U3) (z : ℂ) : ℂ :=
  P₁ w η a u z + R₁ w η a u z

local notation "Z₁" => (selected hd Q ε h p x S)

/-- The offset leaves exactly a quarter of the exponent after adding the
optional gas. Its dependence on the sample factors through the finite view. -/
def target (w : W₀) (η : H₀) (a : A₀) (u : U3) (z : ℂ) : ℂ :=
  if SG η then Z₁ w η a u z + (((τ₀).χ * E₀ w η a / 32 : ℝ) : ℂ) else 0

local notation "T₁" => (target hd Q ε h p x eu S)

private theorem sum_bm (hx : OK (L₀).K ε p x) (w : W₀) (hw : x.P.live w)
    (a : A₀) (u : U3) (z : ℂ) (C : Finset (CutOptComp hd Q ε h p x w)) :
    P8.BM (fun y : H₀ => ∑ c ∈ C, cutOptW hd Q ε h p x w y a u z 0 (firstOrder Q x.t) c) := by
  let F := fun y => cutOptW hd Q ε h p x w y a u z 0 (firstOrder Q x.t)
  have he : (fun y : H₀ => ∑ c ∈ C, F y c) =
      fun y => ∑ c, @ite ℂ (c ∉ C) (Classical.propDecidable _) 0 (F y c) := by
    funext y
    have eq (c) : @ite ℂ (c ∉ C) (Classical.propDecidable _) 0 (F y c) =
        if c ∈ C then F y c else 0 := by by_cases h : c ∈ C <;> simp [h]
    simp only [eq, ← sum_filter, filter_mem_eq_inter, univ_inter]
  change P8.BM (fun y : H₀ => ∑ c ∈ C, F y c)
  rw [he]
  exact masked_bm hd Q ε h p x w a u z (fun c => c ∉ C) hx hw

private theorem target_bm (hx : OK (L₀).K ε p x) (w : W₀) (hw : x.P.live w)
    (a : A₀) (u : U3) (z : ℂ) : P8.BM (fun y : H₀ => T₁ w y a u z) := by
  have hb : P8.BM (fun y : H₀ => Z₁ w y a u z) :=
    (sum_bm hd Q ε h p x hx w hw a u z (predOptComps hd Q ε h p x w)).add
      (sum_bm hd Q ε h p x hx w hw a u z (S w))
  have he : P8.BM (fun y : H₀ => (((τ₀).χ * E₀ w y a / 32 : ℝ) : ℂ)) :=
    P8.BM.of_fintype (fun q : Score.View hd Q ε h p x =>
      (((τ₀).χ * (eu w a q + D0.obstacle hd ε * (1 + SCB26.rObs x.P x.t w)) / 32 : ℝ) : ℂ))
      (Score.view_meas hd Q ε h p x)
  unfold target
  exact P8.BM.ite (measurableSet_sampleGood hd Q ε h p x) (hb.add he) (P8.BM.const 0)

/-- One policy serves both branches and all continuations of every prefix. -/
def ResidualAt (u : U3) (z : ℂ) (η : H₀) (a : A₀) : Prop :=
  ∃ s : Policy d, (∀ b : W₀, Good x b → variation s b ≤ (τ₀).ξ * E₀ b η a / 4) ∧
    ∀ w : W₀, x.P.live w → maskBare x.P x.n x.T w ≠ 0 →
      (R₁ w η a u z).re ≤ linear s w + 3 * (τ₀).χ * E₀ w η a / 32

/-- A signed issuance table may omit terms with a separate first-power bound. -/
theorem residual_of_gap (hf : Predict.Nonneg hd Q ε h p x eu)
    (u : U3) (z : ℂ) (η : H₀) (a : A₀) (X : W₀ → ℂ)
    (hex : Expansion hd Q ε h p x eu η a X)
    (hrest : ∀ w : W₀, x.P.live w → maskBare x.P x.n x.T w ≠ 0 →
      (R₁ w η a u z).re ≤ (X w).re + (τ₀).χ * E₀ w η a / 32) :
    ResidualAt hd Q ε h p x eu S u z η a := by
  obtain ⟨s, hs, hl⟩ := payment_of_expansion hd Q ε h p x eu hf η a X hex
  refine ⟨s, hs, fun w hw hm => ?_⟩
  linarith only [hrest w hw hm, hl w hw hm]

theorem residual_of_expansion (hf : Predict.Nonneg hd Q ε h p x eu)
    (u : U3) (z : ℂ) (η : H₀) (a : A₀)
    (hex : Expansion hd Q ε h p x eu η a (fun w => R₁ w η a u z)) :
    ResidualAt hd Q ε h p x eu S u z η a := by
  refine residual_of_gap hd Q ε h p x eu S hf u z η a _ hex (fun w _ _ => ?_)
  exact le_add_of_nonneg_right (div_nonneg
    (mul_pos (D0.tolerance_pos hd ε h).1 (score_pos hd Q ε h p x eu hf w η a)).le (by norm_num))

private theorem residual_of_room (hS : ∀ w, S w ⊆ shortOrMultiOptComps hd Q ε h p x w)
    (hf : Predict.Nonneg hd Q ε h p x eu)
    (hx : OK (L₀).K ε p x)
    (u : U3) (z : ℂ) (η : H₀) (a : A₀)
    (hp : Room (L₀).block.g x → ResidualAt hd Q ε h p x eu S u z η a) :
    ResidualAt hd Q ε h p x eu S u z η a := by
  by_cases hr : Room (L₀).block.g x
  · exact hp hr
  refine ⟨0, fun b _ => ?_, fun w hw hm => ?_⟩
  · simpa [variation] using div_nonneg
      (mul_pos (D0.tolerance_pos hd ε h).2.2.2.1 (score_pos hd Q ε h p x eu hf b η a)).le
      (by norm_num : (0:ℝ) ≤ 4)
  · have he : (space x w (L₀).block.g).card < 2 * ((L₀).block.g + 1) :=
      lt_of_not_ge fun hge => hr ⟨w,hw,hm,hge⟩
    have he' : S w = ∅ := by
      have hs := hS w
      rw [short_empty hd Q ε h p x w hx.1 he] at hs
      exact subset_empty.mp hs
    simp only [residual, he', sum_empty, Complex.zero_re, linear_null, zero_add]
    linarith only [mul_pos (D0.tolerance_pos hd ε h).1 (score_pos hd Q ε h p x eu hf w η a)]

private theorem signed (hS : ∀ w, S w ⊆ shortOrMultiOptComps hd Q ε h p x w)
    (hf : Predict.Nonneg hd Q ε h p x eu)
    (hstatic : ∀ w η a, scoreE hd Q ε h p x w η a ≤ 2 * E₀ w η a)
    (hc : Caps hd ε h) (hx : OK (L₀).K ε p x)
    (u : U3) (z : ℂ) (hu : ∀ i, ‖u i‖ ≤ (L₀).K.ρu) (hz : ‖z‖ ≤ Real.exp (L₀).K.ν)
    (η : H₀) (hη : SG η) (a : A₀)
    (hp : Room (L₀).block.g x → ResidualAt hd Q ε h p x eu S u z η a) :
    ∃ r, CoversTarget hd Q ε h p x T₁ eu u z η a r 0 := by
  obtain ⟨hTube, hVar, hDisc⟩ := hc
  by_cases ht : (L₀).block.g + 1 < x.t
  · obtain ⟨s, hs, hl⟩ := residual_of_room hd Q ε h p x eu S hS hf hx u z η a hp
    let r := rPred hd Q ε h p x (Score.view hd Q ε h p x η) a u z 0
    refine ⟨r+s, fun b hb => ?_, fun w hw hm _ => ?_⟩
    · have he := (score_pos hd Q ε h p x eu hf b η a).le
      have ht' : variation r b ≤ (τ₀).ξ * E₀ b η a / 4 := by
        refine (variation_rPred_le hd Q ε h p x hx.1 ht b hb.1 η a hu hz 0 hTube).trans ?_
        let A := 2 * (C_rPred hd ε h * ρ₀)^2 * (D0.envelope hd ε h + 1)
        have hA : 0 ≤ A := by
          have := D0.envelope_pos hd ε h
          unfold A
          positivity
        change A * scoreE hd Q ε h p x b η a ≤ _
        refine (mul_le_mul_of_nonneg_left (hstatic b η a) hA).trans ?_
        rw [← mul_assoc, mul_div_right_comm]
        refine mul_le_mul_of_nonneg_right ?_ he
        dsimp only [A] at hA ⊢
        linarith only [hVar, hA]
      linarith only [variation_add_le r s b, ht', hs b hb]
    · have he := (score_pos hd Q ε h p x eu hf w η a).le
      have hpred : (P₁ w η a u z).re - linear r w ≤ (τ₀).χ * E₀ w η a / 32 := by
        refine (le_abs_self _).trans
          ((perm_collision_discrepancy_le hd Q ε h p x hx ht w hw η a hu hz 0
            (firstOrder Q x.t) hTube).trans ?_)
        have hnn := mul_nonneg (C_disc_nonneg hd ε h) (D0.tube_pos hd ε h).le
        refine (mul_le_mul_of_nonneg_left (hstatic w η a) hnn).trans ?_
        rw [← mul_assoc, mul_div_right_comm]
        exact mul_le_mul_of_nonneg_right (by linarith only [hDisc]) he
      rw [target, if_pos hη, selected, Complex.add_re, Complex.add_re, Complex.ofReal_re,
        linear_add, add_zero]
      linarith only [hpred, hl w hw hm]
  · refine ⟨0, fun b _ => ?_, fun w _ _ _ => ?_⟩
    · simpa [variation] using mul_nonneg (D0.tolerance_pos hd ε h).2.2.2.1.le
        (score_pos hd Q ε h p x eu hf b η a).le
    · have he : (univ : Finset (CutOptComp hd Q ε h p x w)) = ∅ := by
        refine eq_empty_of_forall_notMem fun c _ => ?_
        have := P3acx.horizon hd Q ε h p x w c
        omega
      have he' : S w = ∅ := subset_empty.mp ((subset_univ (S w)).trans (subset_of_eq he))
      simp only [target, if_pos hη, selected, residual, he', predicted, predOptComps,
        he, filter_empty, sum_empty,
        Complex.ofReal_re, linear_null, zero_add, add_zero]
      linarith only [mul_pos (D0.tolerance_pos hd ε h).1 (score_pos hd Q ε h p x eu hf w η a)]

/-- Finite measurable refinement only uses a predicted policy on good samples.
On the complement the target vanishes and zero variation suffices. -/
theorem quantize_good (hS : ∀ w, S w ⊆ shortOrMultiOptComps hd Q ε h p x w)
    (hf : Predict.Nonneg hd Q ε h p x eu)
    (hstatic : ∀ w η a, scoreE hd Q ε h p x w η a ≤ 2 * E₀ w η a)
    (hpaid : Paid hd Q ε h p x eu)
    (hc : Caps hd ε h) (hx : OK (L₀).K ε p x)
    (u : U3) (z : ℂ) (hu : ∀ i, ‖u i‖ ≤ (L₀).K.ρu) (hz : ‖z‖ ≤ Real.exp (L₀).K.ν)
    (hp : Room (L₀).block.g x → ∀ η : H₀, SG η → ∀ a : A₀,
      ResidualAt hd Q ε h p x eu S u z η a) :
    ∃ D : P16.Data hd Q ε h p x, D.eu = pay hd Q ε h p x eu ∧
      ∀ (η : H₀) (a : A₀) (v : ℂ),
        (∀ b : W₀, Good x b → variation (D.lp η a u z v) b ≤ (τ₀).ξ * E₀ b η a) ∧
        ∀ w : W₀, x.P.live w → maskBare x.P x.n x.T w ≠ 0 → SG η →
          (Z₁ w η a u z).re ≤ linear (D.lp η a u z v) w + (τ₀).χ * E₀ w η a / 8 + 1/4 := by
  have hc0 (y : H₀) (_ : y.1 ∈ indepSets x.P.G x.P.S) (a : A₀) :
      ∃ r, CoversTarget hd Q ε h p x T₁ eu u z y a r 0 := by
    by_cases hy : SG y
    · exact signed hd Q ε h p x eu S hS hf hstatic hc hx u z hu hz y hy a (fun hr => hp hr y hy a)
    · refine ⟨0, fun b _ => ?_, fun w _ _ _ => ?_⟩
      · simpa [variation] using mul_nonneg (D0.tolerance_pos hd ε h).2.2.2.1.le
          (score_pos hd Q ε h p x eu hf b y a).le
      · rw [target, if_neg hy, Complex.zero_re, linear_null, zero_add, add_zero]
        linarith only [mul_pos (D0.tolerance_pos hd ε h).1 (score_pos hd Q ε h p x eu hf w y a)]
  obtain ⟨D, hD, hs⟩ := quantizeTarget hd Q ε h p x T₁
    (target_bm hd Q ε h p x eu S hx) eu hf
    hpaid u z hc0
  refine ⟨D, hD, fun y a v => ⟨(hs y a v).1, fun w hw hm hy => ?_⟩⟩
  have hh := (hs y a v).2 w hw hm hy.indep_spin
  rw [target, if_pos hy, Complex.add_re, Complex.ofReal_re] at hh
  linarith only [hh]

section Point
variable (u : U3) (z v : ℂ) (w : Word d x.t) (η : D6.Sample (plan hd Q ε h) p x)
  (a : D7.Cover (plan hd Q ε h) p x) (θ : Fin x.t → Fin m)
local notation "S₀" => (optionalS hd Q ε h p x w η a u z v θ)
local notation "b₀" => (Complex.re (Z₁ w η a u z) + KBDTol.χ τ₀ * E₀ w η a / 8)
local notation "M₀" => (SitePayment.markedLoad hd Q ε h p x w η a u z v θ)
local notation "A₁" => (SitePayment.emptyLoad hd Q ε h p x w η a u z v θ)

/-- Pairing of the normalized classes pays the quantization cost out of
the factor two in the live charge estimate. -/
theorem charge_of_required (hx : OK (L₀).K ε p x)
    (ht : (L₀).block.g < x.t) (hn : x.t < x.P.S.card)
    (hw : x.P.live w) (hm : maskBare x.P x.n x.T w ≠ 0) (hy : SG η)
    (ℓ : ℝ) (hl : (Z₁ w η a u z).re ≤ ℓ + (τ₀).χ * E₀ w η a / 8 + 1/4)
    (hg : ∀ Y : Finset (Site' x), ‖S₀ (univ \ Y)‖ ≤
      Real.exp b₀ * Real.exp (δ₀ * Y.card))
    (hr : Required hd Q ε h p x eu u z v w η a θ) (D : Witness.Sig (permBare x.P w)) :
    Copies.charge hd Q ε h p x w η a u z v θ D ≤
      2 * Real.exp (2 * ℓ + 2 * (τ₀).χ * E₀ w η a) := by
  obtain ⟨H,hH,hj⟩ := hr
  let S := SitePayment.system hd Q ε h p x w η a u z v θ H hH hx ht hn hw hm hy.indep_spin
  have hB := zero_lt_one.trans_le (D0.base0_ge hd ε h)
  have hρ := (D0.tolerance_pos hd ε h).2.2.2.2.1
  have hsb := signed_of_delete hd Q ε h p x u z v w η a θ hx hw hg H D
  refine le_trans (LogPeel.paired_le_log S hd Q hB hρ (Copies.names hd Q ε h p x w) D
    (Copies.normalized hd Q ε h p x w η a u z v θ D)
    (E := b₀ + ∑ j, H j) (l := ℓ + 1/4) (loss := (τ₀).χ * E₀ w η a)
    (fun k _ => hsb k) ?_) ?_
  · change 2 * (b₀ + (∑ j, H j) + A₁ H) +
      (∑ j, Real.log (1 + M₀ H j ^ 2)) ≤
        2 * (ℓ + 1/4 + (τ₀).χ * E₀ w η a + Real.log B₀)
    linarith only [hl,hj]
  · refine le_trans (b := Real.exp (Real.log 2 + (2 * ℓ + 2 * (τ₀).χ * E₀ w η a)))
      (Real.exp_le_exp.mpr ?_) (by rw [Real.exp_add, Real.exp_log (by norm_num : (0:ℝ) < 2)])
    linarith only [Real.log_two_gt_d9]

end Point

/-- The three remaining tests concern only the higher-order policy, the
optional prices and the required prices. All use the same paid score. -/
theorem kbd_of_deletions (hS : ∀ w, S w ⊆ shortOrMultiOptComps hd Q ε h p x w)
    (hf : Predict.Nonneg hd Q ε h p x eu)
    (hstatic : ∀ w η a, scoreE hd Q ε h p x w η a ≤ 2 * E₀ w η a)
    (hpaid : 1 ≤ x.t → Paid hd Q ε h p x eu) (h3 : P16K2.T3 hd ε h)
    (hc : Caps hd ε h) (hx : OK (L₀).K ε p x)
    (rest : (L₀).block.g < x.t → x.t < x.P.S.card → Room (L₀).block.g x →
      ∀ u : U3, u ≠ 0 → (∀ j, ‖u j‖ ≤ (L₀).K.ρu) →
      ∀ z : ℂ, z ≠ 0 → ‖z‖ ≤ Real.exp (L₀).K.ν →
      ∀ η : H₀, SG η → ∀ a : A₀, ResidualAt hd Q ε h p x eu S u z η a)
    (gas : (L₀).block.g < x.t → x.t < x.P.S.card →
      ∀ w : W₀, x.P.live w → maskBare x.P x.n x.T w ≠ 0 →
      ∀ η : H₀, SG η → ∀ a : A₀,
      ∀ u : U3, (∀ j, ‖u j‖ ≤ (L₀).K.ρu) → ∀ z : ℂ, ‖z‖ ≤ Real.exp (L₀).K.ν →
      ∀ v θ (Y : Finset (Site' x)),
      ‖optionalS hd Q ε h p x w η a u z v θ (univ \ Y)‖ ≤
        Real.exp ((Z₁ w η a u z).re + (τ₀).χ * E₀ w η a / 8) * Real.exp (δ₀ * Y.card))
    (joint : (L₀).block.g < x.t → x.t < x.P.S.card →
      ∀ v ∈ InterpLog.tube (L₀).K.rv,
      ∀ w : W₀, x.P.live w → maskBare x.P x.n x.T w ≠ 0 →
      ∀ η : H₀, SG η → ∀ a : A₀, JointPrices hd Q ε h p x eu v w η a) :
    KBDBody hd x.P Q (make hd Q ε h p x).kit.model.base.phiAt
      (L₀).K.ρu (L₀).K.ν (L₀).K.rv (L₀).K.CB x.n x.T := by
  by_cases ht : x.t ≤ (L₀).block.g
  · exact Short.kbd_short hd Q ε h p x hx ht
  by_cases hn : x.P.S.card ≤ x.t
  · exact kbd_long hd Q ε h p x hx hn
  by_cases hm : ∃ w : W₀, x.P.live w ∧ maskBare x.P x.n x.T w ≠ 0
  · have ht' := lt_of_not_ge ht
    have hn' := lt_of_not_ge hn
    intro u hu z hz v hv
    by_cases hz' : z = 0
    · subst z
      exact zero_cost_bound hd Q ε h p x hx u hv
    by_cases hu' : u = 0
    · subst u
      exact zero_input_bound hd Q ε h p x hx z hv
    obtain ⟨D,hD,hpolicy⟩ := quantize_good hd Q ε h p x eu S hS hf hstatic (hpaid (by omega))
      hc hx u z hu hz
      (fun hr => rest ht' hn' hr u hu' hu z hz' hz)
    apply square_of_live_charge_sampleGood hd Q ε h p x hx D hu hz hv
    intro w η a hb hmask
    rw [hD]
    refine ⟨(hpolicy η a v).1 w ⟨hb,hmask⟩, fun hw hy θ σ => ?_⟩
    refine charge_of_required hd Q ε h p x eu S u z v w η a θ hx ht' hn' hw hmask hy _
      ((hpolicy η a v).2 w hw hmask hy)
      (gas ht' hn' w hw hmask η hy a u hu z hz v θ) ?_ σ
    exact required_of_prices hd Q ε h p x eu u z v w η a θ hx hw h3 hu hz
      (hstatic w η a) (joint ht' hn' v hv w hw hmask η hy a)
  · exact kbd_zero_mask hd Q ε h p x hx fun w hw => by_contra fun he => hm ⟨w, hw, he⟩

end Mixed

variable (keep : Word d x.t → Prop)

def principalFamily (w : W₀) : Finset (CutOptComp hd Q ε h p x w) :=
  if keep w then (shortOrMultiOptComps hd Q ε h p x w).filter
    (fun c => ¬ V2CX.correction hd Q ε h p x w c) else ∅

local notation "I₁" => (principalFamily hd Q ε h p x keep)
private theorem family_subset (w : W₀) :
    I₁ w ⊆ shortOrMultiOptComps hd Q ε h p x w := by
  unfold principalFamily
  split
  · exact filter_subset _ _
  · exact empty_subset _

abbrev residual := Mixed.residual hd Q ε h p x I₁

abbrev target := Mixed.target hd Q ε h p x eu I₁

def selected (w : W₀) (η : H₀) (a : A₀) (u : U3) (z : ℂ) : ℂ :=
  if keep w then P₀ w η a u z else predicted hd Q ε h p x w η a u z

local notation "R₁" => (residual hd Q ε h p x keep)
local notation "Z₁" => (selected hd Q ε h p x keep)

private theorem selected_eq (w : W₀) (η : H₀) (a : A₀) (u : U3) (z : ℂ) :
    Mixed.selected hd Q ε h p x I₁ w η a u z = Z₁ w η a u z := by
  by_cases hw : keep w <;> simp [Mixed.selected, selected, Mixed.residual, principalFamily,
    predicted, hw, principal_partition, principalRest]

abbrev ResidualAt := Mixed.ResidualAt hd Q ε h p x eu I₁

theorem residual_of_gap (hf : Predict.Nonneg hd Q ε h p x eu)
    (u : U3) (z : ℂ) (η : H₀) (a : A₀) (X : W₀ → ℂ)
    (hex : Expansion hd Q ε h p x eu η a X)
    (hrest : ∀ w : W₀, x.P.live w → maskBare x.P x.n x.T w ≠ 0 →
      (R₁ w η a u z).re ≤ (X w).re + (τ₀).χ * E₀ w η a / 32) :
    ResidualAt hd Q ε h p x eu keep u z η a :=
  Mixed.residual_of_gap hd Q ε h p x eu I₁ hf u z η a X hex hrest

theorem residual_of_expansion (hf : Predict.Nonneg hd Q ε h p x eu)
    (u : U3) (z : ℂ) (η : H₀) (a : A₀)
    (hex : Expansion hd Q ε h p x eu η a (fun w => R₁ w η a u z)) :
    ResidualAt hd Q ε h p x eu keep u z η a :=
  Mixed.residual_of_expansion hd Q ε h p x eu I₁ hf u z η a hex

theorem quantize_good (hf : Predict.Nonneg hd Q ε h p x eu)
    (hstatic : ∀ w η a, scoreE hd Q ε h p x w η a ≤ 2 * E₀ w η a)
    (hpaid : Paid hd Q ε h p x eu)
    (hc : Caps hd ε h) (hx : OK (L₀).K ε p x)
    (u : U3) (z : ℂ) (hu : ∀ i, ‖u i‖ ≤ (L₀).K.ρu) (hz : ‖z‖ ≤ Real.exp (L₀).K.ν)
    (hp : Room (L₀).block.g x → ∀ η : H₀, SG η → ∀ a : A₀,
      ResidualAt hd Q ε h p x eu keep u z η a) :
    ∃ D : P16.Data hd Q ε h p x, D.eu = pay hd Q ε h p x eu ∧
      ∀ (η : H₀) (a : A₀) (v : ℂ),
        (∀ b : W₀, Good x b → variation (D.lp η a u z v) b ≤ (τ₀).ξ * E₀ b η a) ∧
        ∀ w : W₀, x.P.live w → maskBare x.P x.n x.T w ≠ 0 → SG η →
          (Z₁ w η a u z).re ≤ linear (D.lp η a u z v) w + (τ₀).χ * E₀ w η a / 8 + 1/4 := by
  simpa only [selected_eq] using Mixed.quantize_good hd Q ε h p x eu I₁
    (family_subset hd Q ε h p x keep) hf hstatic hpaid hc hx u z hu hz hp

/-- When higher-order signed terms are retained, only the correction terms
receive numerical markers. -/
def PrincipalPrices (w : W₀) (η : H₀) (a : A₀) : Prop :=
  ∃ H : Site' x → ℝ, (∀ i, 0 < H i) ∧
    (SCCube.b20C δ₀ + 1) * principalSq hd Q ε h p x w η a H +
      2 * ∑ i, H i ^ 2 ≤ (τ₀).χ * E₀ w η a / 8

def Prices (w : W₀) (η : H₀) (a : A₀) : Prop :=
  if keep w then PrincipalPrices hd Q ε h p x eu w η a else
    OptionalPrices hd Q ε h p x eu w η a ∨ MarkerPrices hd Q ε h p x eu w η a ∨
    GroupedPrices hd Q ε h p x eu w η a

section Point
variable (u : U3) (z v : ℂ) (w : Word d x.t) (η : D6.Sample (plan hd Q ε h) p x)
  (a : D7.Cover (plan hd Q ε h) p x) (θ : Fin x.t → Fin m)
local notation "S₀" => (optionalS hd Q ε h p x w η a u z v θ)
local notation "b₀" => (Complex.re (Z₁ w η a u z) + KBDTol.χ τ₀ * E₀ w η a / 8)
local notation "M₀" => (SitePayment.markedLoad hd Q ε h p x w η a u z v θ)
local notation "A₁" => (SitePayment.emptyLoad hd Q ε h p x w η a u z v θ)

theorem gas_of_prices (heu : Predict.Nonneg hd Q ε h p x eu)
    (hx : OK (L₀).K ε p x) (hw : x.P.live w)
    (hu : ∀ i, ‖u i‖ ≤ (L₀).K.ρu) (hz : ‖z‖ ≤ Real.exp (L₀).K.ν)
    (hp : FreeSite (L₀).block.g x w → Prices hd Q ε h p x eu keep w η a)
    (Y : Finset (Site' x)) :
    ‖S₀ (univ \ Y)‖ ≤ Real.exp b₀ * Real.exp (δ₀ * Y.card) := by
  have hold (hg : Gas hd Q ε h p x eu u z v w η a θ)
      (he : Z₁ w η a u z = P₁ w η a u z) :
      ‖S₀ (univ \ Y)‖ ≤ Real.exp b₀ * Real.exp (δ₀ * Y.card) := by
    have heq : cutOptW hd Q ε h p x w η a u z v θ =
        cutOptW hd Q ε h p x w η a u z 0 (firstOrder Q x.t) :=
      funext (order_free hd Q ε h p x w η a u z v θ)
    have hb := hg Y
    rw [heq] at hb
    rw [he]
    exact hb
  by_cases hf : FreeSite (L₀).block.g x w
  · have ht := hp hf
    unfold Prices at ht
    by_cases hsel : keep w
    · rw [if_pos hsel] at ht
      obtain ⟨H, hH, hprice⟩ := ht
      rw [P2cx.Sites.optional_eq hd Q ε h p x w η a u z v θ hx hw,
        selected, if_pos hsel]
      refine (principal_delete hd Q ε h p x w η a hu hz v θ H hH Y).trans
        (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le)
      rw [add_assoc]
      exact add_le_add le_rfl hprice
    · rw [if_neg hsel] at ht
      refine hold ?_ (if_neg hsel)
      rcases ht with h₁|h₂|h₃
      · exact NormCX.gas_of_prices hd Q ε h p x eu u z v w η a θ hx hw hu hz h₁
      · exact NormCX.gas_of_markers hd Q ε h p x eu u z v w η a θ hx hw hu hz h₂
      · exact NormCX.gas_of_grouped hd Q ε h p x eu u z v w η a θ hx hw hu hz h₃
  · have hg := (NormCX.dense hd Q ε h p x eu u z v w η a θ
      heu hf).1
    refine hold (NormCX.gas_of_prices hd Q ε h p x eu u z v w η a θ hx hw hu hz hg) ?_
    have he : (univ : Finset (CutOptComp hd Q ε h p x w)) = ∅ :=
      eq_empty_of_forall_notMem fun c _ => hf (free_of_component hd Q ε h p x w c)
    simp only [selected, principalSum, predicted, predOptComps, he, filter_empty, sum_empty,
      ite_self]

/-- Pairing of the normalized classes pays the quantization cost out of
the factor two in the live charge estimate. -/
theorem charge_of_required (hx : OK (L₀).K ε p x)
    (ht : (L₀).block.g < x.t) (hn : x.t < x.P.S.card)
    (hw : x.P.live w) (hm : maskBare x.P x.n x.T w ≠ 0) (hy : SG η)
    (ℓ : ℝ) (hl : (Z₁ w η a u z).re ≤ ℓ + (τ₀).χ * E₀ w η a / 8 + 1/4)
    (hg : ∀ Y : Finset (Site' x), ‖S₀ (univ \ Y)‖ ≤
      Real.exp b₀ * Real.exp (δ₀ * Y.card))
    (hr : Required hd Q ε h p x eu u z v w η a θ) (D : Witness.Sig (permBare x.P w)) :
    Copies.charge hd Q ε h p x w η a u z v θ D ≤
      2 * Real.exp (2 * ℓ + 2 * (τ₀).χ * E₀ w η a) := by
  refine Mixed.charge_of_required hd Q ε h p x eu I₁ u z v w η a θ hx ht hn hw hm hy ℓ ?_ ?_ hr D
  · rw [selected_eq]
    exact hl
  · rw [selected_eq]
    exact hg

end Point

theorem kbd_of_prices (hf : Predict.Nonneg hd Q ε h p x eu)
    (hstatic : ∀ w η a, scoreE hd Q ε h p x w η a ≤ 2 * E₀ w η a)
    (hpaid : 1 ≤ x.t → Paid hd Q ε h p x eu) (h3 : P16K2.T3 hd ε h)
    (hc : Caps hd ε h) (hx : OK (L₀).K ε p x)
    (rest : (L₀).block.g < x.t → x.t < x.P.S.card → Room (L₀).block.g x →
      ∀ u : U3, u ≠ 0 → (∀ j, ‖u j‖ ≤ (L₀).K.ρu) →
      ∀ z : ℂ, z ≠ 0 → ‖z‖ ≤ Real.exp (L₀).K.ν →
      ∀ η : H₀, SG η → ∀ a : A₀, ResidualAt hd Q ε h p x eu keep u z η a)
    (gas : (L₀).block.g < x.t → x.t < x.P.S.card →
      ∀ w : W₀, x.P.live w → maskBare x.P x.n x.T w ≠ 0 → FreeSite (L₀).block.g x w →
      ∀ η : H₀, SG η → ∀ a : A₀, Prices hd Q ε h p x eu keep w η a)
    (joint : (L₀).block.g < x.t → x.t < x.P.S.card →
      ∀ v ∈ InterpLog.tube (L₀).K.rv,
      ∀ w : W₀, x.P.live w → maskBare x.P x.n x.T w ≠ 0 →
      ∀ η : H₀, SG η → ∀ a : A₀, JointPrices hd Q ε h p x eu v w η a) :
    KBDBody hd x.P Q (make hd Q ε h p x).kit.model.base.phiAt
      (L₀).K.ρu (L₀).K.ν (L₀).K.rv (L₀).K.CB x.n x.T := by
  refine Mixed.kbd_of_deletions hd Q ε h p x eu I₁ (family_subset hd Q ε h p x keep)
    hf hstatic hpaid h3 hc hx rest ?_ joint
  intro ht hn w hw hm η hy a u hu z hz v θ Y
  rw [selected_eq]
  exact gas_of_prices hd Q ε h p x eu keep u z v w η a θ hf hx hw hu hz
    (fun hfree => gas ht hn w hw hm hfree η hy a) Y

/-- A shared paid score funds the principal strategy and the three tests.
The radius and permanent discrepancy bounds depend only on d and ε. -/
theorem kbd_of_shared (hf : Predict.Nonneg hd Q ε h p x eu)
    (hstatic : ∀ w η a, scoreE hd Q ε h p x w η a ≤ 2 * E₀ w η a)
    (hpaid : 1 ≤ x.t → Paid hd Q ε h p x eu)
    (hx : OK (L₀).K ε p x)
    (rest : (L₀).block.g < x.t → x.t < x.P.S.card → Room (L₀).block.g x →
      ∀ u : U3, u ≠ 0 → (∀ j, ‖u j‖ ≤ (L₀).K.ρu) →
      ∀ z : ℂ, z ≠ 0 → ‖z‖ ≤ Real.exp (L₀).K.ν →
      ∀ η : H₀, SG η → ∀ a : A₀, ResidualAt hd Q ε h p x eu keep u z η a)
    (gas : (L₀).block.g < x.t → x.t < x.P.S.card →
      ∀ w : W₀, x.P.live w → maskBare x.P x.n x.T w ≠ 0 → FreeSite (L₀).block.g x w →
      ∀ η : H₀, SG η → ∀ a : A₀, Prices hd Q ε h p x eu keep w η a)
    (joint : (L₀).block.g < x.t → x.t < x.P.S.card →
      ∀ v ∈ InterpLog.tube (L₀).K.rv,
      ∀ w : W₀, x.P.live w → maskBare x.P x.n x.T w ≠ 0 →
      ∀ η : H₀, SG η → ∀ a : A₀, JointPrices hd Q ε h p x eu v w η a) :
    KBDBody hd x.P Q (make hd Q ε h p x).kit.model.base.phiAt
      (L₀).K.ρu (L₀).K.ν (L₀).K.rv (L₀).K.CB x.n x.T :=
  kbd_of_prices hd Q ε h p x eu keep hf hstatic hpaid (t3 hd ε h)
    (NormCX.forecast_caps_twice hd ε h) hx rest gas joint

end CritFPTAS.CA1V2J.P16.P16K3.Principal

end

noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.Principal
open Finset MeasureTheory AH SCB25 ReadoutAsm CA2 SC.Phi SCProb Predict P16 P16K P16K2 P16K2S
open Classical altAgy altAgy.W2 P16K.P3acx P16K.V2CX NormCX
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 4096

variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d) (keep : Word d x.t → Prop)
local notation "L₀" => (plan hd Q ε h)
local notation "W₀" => (Word d x.t)
local notation "H₀" => (D6.Sample L₀ p x)
local notation "A₀" => (D7.Cover L₀ p x)
local notation "SG" => (SampleGood hd Q ε h p x)
local notation "U₁" => (units hd Q ε h p x)

/-- The chosen units already pay for both predictor coefficients. -/
theorem kbd_of_units (hx : OK (L₀).K ε p x)
    (rest : (L₀).block.g < x.t → x.t < x.P.S.card → Room (L₀).block.g x →
      ∀ u : U3, u ≠ 0 → (∀ j, ‖u j‖ ≤ (L₀).K.ρu) →
      ∀ z : ℂ, z ≠ 0 → ‖z‖ ≤ Real.exp (L₀).K.ν →
      ∀ η : H₀, SG η → ∀ a : A₀, ResidualAt hd Q ε h p x U₁ keep u z η a)
    (gas : (L₀).block.g < x.t → x.t < x.P.S.card →
      ∀ w : W₀, x.P.live w → maskBare x.P x.n x.T w ≠ 0 → FreeSite (L₀).block.g x w →
      ∀ η : H₀, SG η → ∀ a : A₀, Prices hd Q ε h p x U₁ keep w η a)
    (joint : (L₀).block.g < x.t → x.t < x.P.S.card →
      ∀ v ∈ InterpLog.tube (L₀).K.rv,
      ∀ w : W₀, x.P.live w → maskBare x.P x.n x.T w ≠ 0 →
      ∀ η : H₀, SG η → ∀ a : A₀, JointPrices hd Q ε h p x U₁ v w η a) :
    KBDBody hd x.P Q (make hd Q ε h p x).kit.model.base.phiAt
      (L₀).K.ρu (L₀).K.ν (L₀).K.rv (L₀).K.CB x.n x.T :=
  kbd_of_shared hd Q ε h p x U₁ keep (units_nonneg hd Q ε h p x)
    (static_le_units hd Q ε h p x) (units_paid hd Q ε h p x) hx rest gas joint

end CritFPTAS.CA1V2J.P16.P16K3.Principal
end
