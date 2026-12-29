import CritFPTAS.CA1V2I
import CritFPTAS.CA1V2_P16K3_Norm_cx_Pack
import CritFPTAS.CA1V2_P16K3_Norm_cx_Signed
import CritFPTAS.CA1V2_P16K3_Norm_cx_Links
import CritFPTAS.CA1V2_P16K3_Norm_cx_Terminal
import CritFPTAS.CA1V2_P16K3_Norm_cx_Cross
import CritFPTAS.CA1V2_P16K3_Norm_cx_Pair
import CritFPTAS.CA1V2_P16_alt_agy_OptVar
import CritFPTAS.CA1V2_P16_Truth_cx_Tail
import CritFPTAS.CA1V2_P7K_S4_c_StopRow

/-!
# P16K3. A common score for the two normalized endpoint tests

The price lemmas and the original conditional interfaces are in
`Norm_cx_Prices`. The shifted observation moment is proved in
`Norm_cx_Links`. Here both estimates use its actual funded logarithms.
The scale stays fixed on all samples with positive status weight. On
the other samples the budget and the assembly are still pointwise.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SCProb Predict P16 P16K P16K2 P16K2S
open Classical altAgy altAgy.W2 P16K.P3acx

set_option autoImplicit false
set_option maxHeartbeats 350000
set_option maxRecDepth 4096

namespace NormCX
variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d)
local notation "L₀" => (plan hd Q ε h)
local notation "τ₀" => (D0.tolerance hd ε h)
local notation "δ₀" => (δK hd ε h)
local notation "r₀" => (D0.tube hd ε h)
local notation "χ₀" => (KBDTol.χ τ₀)
local notation "W₀" => (Word d x.t)
local notation "A₀" => (D7.Cover L₀ p x)
local notation "H₀" => (D6.Sample L₀ p x)
local notation "I₀" => (Predict.Input hd Q ε h p x)

variable (u : U3) (z v : ℂ) (w : Word d x.t)
  (η : D6.Sample (plan hd Q ε h) p x) (a : D7.Cover (plan hd Q ε h) p x)
  (θ : Fin x.t → Fin m)

section Policy

/-- Scalar input to the existing variation theorem. -/
def PolicyCaps : Prop :=
  r₀ * optDegBase hd ε h ≤ 1 / 2 ∧
    4 * (C_rPred hd ε h * r₀)^2 * (D0.envelope hd ε h + 1) ≤ (τ₀).ξ

local notation "q₀" => (Score.view hd Q ε h p x η)
local notation "R₀" => (rPred hd Q ε h p x)
local notation "E₀" => (scoreE hd Q ε h p x w η a)
local notation "C₀" => (predOptComps hd Q ε h p x w)
local notation "P₀" => (Complex.re (∑ c ∈ C₀, cutOptW hd Q ε h p x w η a u z v θ c))

/-- Only the actual signed deficit at the word has to be bounded.
In particular no estimate on deleted terms on every extension is needed. -/
def Deficit : Prop :=
  P₀ - linear (R₀ q₀ a u z v) w ≤ χ₀ * E₀ / 16

variable (g : Predict.Units hd Q ε h p x)
local notation "f₀" => (enriched hd Q ε h p x g)

theorem policy_variation (hc : PolicyCaps hd ε h) (hr : 1 ≤ p.R)
    (ht : (L₀).block.g + 1 < x.t) (hw : Good x w)
    (hu : ∀ i, ‖u i‖ ≤ (L₀).K.ρu) (hz : ‖z‖ ≤ Real.exp (L₀).K.ν) :
    variation (R₀ q₀ a u z v) w ≤ allowance hd Q ε h p x f₀ q₀ a w := by
  have he : 0 ≤ scoreEOf hd Q ε h p x f₀ w η a :=
    zero_le_one.trans (scoreB26_ge_one _ _ _ _ (fun b _ _ A => enriched_nn hd Q ε h p x g b A _)
      (obstacle_ge hd ε) w η a)
  have henv := D0.envelope_pos hd ε h
  have ht' : 0 ≤ 2 * (C_rPred hd ε h * r₀)^2 * (D0.envelope hd ε h + 1) := by positivity
  refine (variation_rPred_le hd Q ε h p x hr ht w hw.1 η a hu hz v hc.1).trans ?_
  change _ * E₀ ≤ (τ₀).ξ * scoreEOf hd Q ε h p x f₀ w η a
  refine (mul_le_mul_of_nonneg_left (static_le_enriched hd Q ε h p x w η a g) ht').trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by linarith only [hc.2]) he

theorem forecast_of_deficit (hx : OK (L₀).K ε p x) (hc : PolicyCaps hd ε h)
    (ht : (L₀).block.g + 1 < x.t) (hw : x.P.live w) (hm : maskBare x.P x.n x.T w ≠ 0)
    (hu : ∀ i, ‖u i‖ ≤ (L₀).K.ρu) (hz : ‖z‖ ≤ Real.exp (L₀).K.ν)
    (hl : Deficit hd Q ε h p x u z v w η a θ) :
    Forecast hd Q ε h p x f₀ R₀ u z v w η a θ := by
  have hg : Good x w := ⟨x.P.sdl_bareLive_of_live w hw,hm⟩
  unfold Forecast
  rw [P16K.P3.linear_play_eq hd Q ε h p x f₀ _ _ _ _ _ _
    (fun b hb => policy_variation hd Q ε h p x u z v b η a g hc hx.1 ht hb hu hz) w hg]
  unfold Deficit at hl
  linarith only [hl, mul_le_mul_of_nonneg_left (static_le_enriched hd Q ε h p x w η a g)
    (D0.tolerance_pos hd ε h).1.le]

/-- The signed test concerns just the unrestricted policy. It is
independent of the new score and its calibration. -/
def DeficitTest : Prop :=
  (L₀).block.g + 1 < x.t →
  ∀ u : U3, (∀ i, ‖u i‖ ≤ (L₀).K.ρu) → ∀ z : ℂ, ‖z‖ ≤ Real.exp (L₀).K.ν →
    ∀ v ∈ InterpLog.tube (L₀).K.rv, ∀ w : W₀, x.P.live w → maskBare x.P x.n x.T w ≠ 0 →
      ∀ η : H₀, η.1 ∈ indepSets x.P.G x.P.S → ∀ (a : A₀) (θ : Fin x.t → Fin m),
        Deficit hd Q ε h p x u z v w η a θ

theorem policyCaps_of_cap (hcap : r₀ ≤ Issuer.cap hd ε h) : PolicyCaps hd ε h := by
  obtain ⟨ht,hv,_⟩ := Issuer.bounds hd ε h hcap
  exact ⟨ht, by linarith only [hv,(D0.tolerance_pos hd ε h).2.2.2.1]⟩

/-- The actual permanent count picks out the required subset of the
simultaneous issuer bound. No sample support condition is used. -/
theorem deficit_of_cap (hx : OK (L₀).K ε p x) (hcap : r₀ ≤ Issuer.cap hd ε h) :
    DeficitTest hd Q ε h p x := by
  intro ht u hu z hz v _ w hw _ η _ a θ
  refine (collision_le hd Q ε h p x w η a u z hx hw v θ).trans ?_
  refine Issuer.subset_price hd ε h Q p x hcap hx.1 ht w hw η a hu hz _ ?_ ?_
  · exact fun i hi => mem_range.mpr (Nat.lt_succ_of_le (CA1V2J.P3.perm_bound x w i hi))
  · exact (target_pi_count_rObs (by omega) x.P w (x.P.sdl_bareLive_of_live w hw)).2.2 _
      (scoreB26_ge (D6.Grid L₀ p x) x.P (D6.hidden x L₀ p)
        (Predict.pay hd Q ε h p x (euStatic hd Q ε h p x))
        (fun b _ _ A => euStatic_nonneg hd Q ε h p x b A _) (obstacle_ge hd ε) w η a)

end Policy

namespace Stop
variable (β α : ℝ)
local notation "F₀" => (reserve hd Q ε h p x β α)
local notation "f₀" => (enriched hd Q ε h p x F₀)
local notation "s₀" => (D0.small hd ε)
local notation "s₁" => (localScale hd Q ε h p x w η β α a)
local notation "D₁" => (charge hd Q ε h p x w η s₀ s₁)
local notation "E₁" => (scoreEOf hd Q ε h p x f₀ w η a)
local notation "B₁" => (χ₀ * E₁ / 16)

def siteCharge : Site' x → ℝ := Sum.elim D₁ (fun _ => 0)
local notation "H₁" => (siteCharge hd Q ε h p x w η a β α)

lemma siteCharge_nn (i : Site' x) : 0 ≤ H₁ i := by
  cases i with
  | inl k => exact charge_nn hd Q ε h p x w η s₀ s₁ k
  | inr _ => exact le_rfl

lemma siteCharge_total : (∑ i, H₁ i) = ∑ i, D₁ i := by
  simp only [Fintype.sum_sum_type,siteCharge,Sum.elim_inl,Sum.elim_inr,sum_const_zero,add_zero]

/-- Remaining costs after the stopped links have been charged once.
The gas may also use a separate payment for matrix output darts. -/
def GasAfterStops : Prop :=
  ∃ X : Site' x → ℝ, (∀ i, 0 ≤ X i) ∧
    ∃ k : CutOptComp hd Q ε h p x w → Site' x, (∀ c, k c ∈ V2CX.sites hd Q ε h p x w c) ∧
      SCCube.b20C δ₀ * predictableSq hd Q ε h p x w η a + (∑ i, X i) +
        ∑ i, Real.log (1 + errorsAt hd Q ε h p x w η a (H₁ + X) k i) ≤ B₁

def JointAfterStops : Prop :=
  ∃ X : Fin (x.t+1) → ℝ, (∀ i, 0 ≤ X i) ∧
    ∃ b : Comp hd Q ε h p x w → Fin (x.t+1), (∀ c, b c ∈ fp hd Q ε h p x w c.1) ∧
      2 * ((∑ i, X i) + 2 * ∑ i, extra hd Q ε h p x v w η a (D₁ + X) b i) +
        (∑ j, Real.log (1 + markedAt hd Q ε h p x v w η a (D₁ + X) j ^ 2)) ≤
          7 * (χ₀ * E₁) / 8 + 2 * Real.log (D0.base0 hd ε h)

theorem funded_gas (hf : NormCX.Stop.Funding hd Q ε h β α) (ht : 1 ≤ x.t) (hw : x.P.live w)
    (hr : GasAfterStops hd Q ε h p x w η a β α) :
    GroupedPrices hd Q ε h p x f₀ w η a := by
  obtain ⟨X,hX,k,hk,hc⟩ := hr
  refine ⟨H₁ + X,fun i => add_nonneg (siteCharge_nn hd Q ε h p x w η a β α i) (hX i),
    k,hk,?_⟩
  rw [show ∑ i, (H₁ + X) i = (∑ i, H₁ i) + ∑ i, X i from sum_add_distrib,siteCharge_total]
  linarith only [hc,local_budget hd Q ε h p x w η β α a hf.1.le (hf.2.2 p x ht)
    (x.P.sdl_bareLive_of_live w hw)]

theorem funded_joint (hf : NormCX.Stop.Funding hd Q ε h β α) (ht : 1 ≤ x.t) (hw : x.P.live w)
    (hr : JointAfterStops hd Q ε h p x v w η a β α) :
    JointPrices hd Q ε h p x f₀ v w η a := by
  obtain ⟨X,hX,b,hb,hc⟩ := hr
  refine ⟨D₁ + X,fun i => add_nonneg (charge_nn hd Q ε h p x w η s₀ s₁ i) (hX i),
    b,hb,?_⟩
  rw [show ∑ i, (D₁ + X) i = (∑ i, D₁ i) + ∑ i, X i from sum_add_distrib]
  linarith only [hc,local_budget hd Q ε h p x w η β α a hf.1.le (hf.2.2 p x ht)
    (x.P.sdl_bareLive_of_live w hw)]


/-- Optional components only exist on words with a free site. -/
def GasPrices : Prop :=
  ∀ w : W₀, x.P.live w → maskBare x.P x.n x.T w ≠ 0 → FreeSite (L₀).block.g x w →
    ∀ η : H₀, η.1 ∈ indepSets x.P.G x.P.S → ∀ a : A₀,
      GasAfterStops hd Q ε h p x w η a β α

def ComponentPrices : Prop :=
  ∀ v ∈ InterpLog.tube (L₀).K.rv, ∀ w : W₀, x.P.live w → maskBare x.P x.n x.T w ≠ 0 →
    ∀ η : H₀, η.1 ∈ indepSets x.P.G x.P.S → ∀ a : A₀,
      JointAfterStops hd Q ε h p x v w η a β α

/-- If the horizon is short the optional gas vanishes. Otherwise use
the variation bound once on all extensions, then price the deficit only
at the word being tested. -/
theorem tests_funded (hx : OK (L₀).K ε p x) (h3 : P16K2.T3 hd ε h)
    (hc : PolicyCaps hd ε h) (hl : DeficitTest hd Q ε h p x)
    (ht : 1 ≤ x.t) (hf : NormCX.Stop.Funding hd Q ε h β α)
    (ho : GasPrices hd Q ε h p x β α) (hj : ComponentPrices hd Q ε h p x β α)
    (hu : ∀ i, ‖u i‖ ≤ (L₀).K.ρu) (hz : ‖z‖ ≤ Real.exp (L₀).K.ν)
    (hv : v ∈ InterpLog.tube (L₀).K.rv) :
    ∃ r : I₀, Tests hd Q ε h p x f₀ r u z v := by
  have hn := enriched_nn hd Q ε h p x F₀
  refine ⟨if Free hd Q ε h x then rPred hd Q ε h p x else 0,?_⟩
  intro b hb hm y hy A t
  refine ⟨?_,?_,required_of_prices hd Q ε h p x f₀ u z v b y A t hx hb h3 hu hz
    (static_le_enriched hd Q ε h p x b y A F₀)
    (funded_joint hd Q ε h p x v b y A β α hf ht hb (hj v hv b hb hm y hy A))⟩
  · by_cases hfree : FreeSite (L₀).block.g x b
    · exact gas_of_grouped hd Q ε h p x f₀ u z v b y A t hx hb hu hz
        (funded_gas hd Q ε h p x b y A β α hf ht hb (ho b hb hm hfree y hy A))
    · exact gas_of_prices hd Q ε h p x f₀ u z v b y A t hx hb hu hz
        (dense hd Q ε h p x f₀ u z v b y A t hn hfree).1
  · split
    next hfree =>
      obtain ⟨c,_,_,hcf⟩ := hfree
      have ht' : (L₀).block.g + 1 < x.t := by
        have := room_of_free x c hcf
        omega
      exact forecast_of_deficit hd Q ε h p x u z v b y A t F₀ hx hc ht' hb hm hu hz
        (hl ht' u hu z hz v hv b hb hm y hy A t)
    next hfree =>
      exact (dense hd Q ε h p x f₀ u z v b y A t hn (fun h => hfree ⟨b,hb,hm,h⟩)).2


section Replacement

open private CritFPTAS.CA1V2J.P16.P16K3.NormCX.Stop.sample_eq_view
  CritFPTAS.CA1V2J.P16.P16K3.NormCX.Stop.replace_status
  CritFPTAS.CA1V2J.P16.P16K3.NormCX.Stop.replace_spins
  CritFPTAS.CA1V2J.P16.P16K3.NormCX.Stop.replace_trials
  CritFPTAS.CA1V2J.P16.P16K3.NormCX.Stop.exposure_eq_view
  from CritFPTAS.CA1V2_P16K3_Norm_cx_Support

private lemma proposal_transfer (q r : Score.View hd Q ε h p x)
    (h₁ : q.1.1 = r.1.1) (h₂ : q.2 = r.2) (h₃ : q.1.2.1 = r.1.2.1)
    (ht : logProposal hd Q ε h p x s₀ α w a r ≤ correction hd Q ε h p x β w a r) :
    logProposal hd Q ε h p x s₀ α w a q ≤ correction hd Q ε h p x β w a q := by
  have hs : logProposal hd Q ε h p x s₀ α w a q =
      logProposal hd Q ε h p x s₀ α w a r := by
    unfold logProposal price load increment depth value
    rw [CritFPTAS.CA1V2J.P16.P16K3.NormCX.Stop.sample_eq_view hd Q ε h p x q r h₁ h₂ h₃]
  have he : correction hd Q ε h p x β w a q = correction hd Q ε h p x β w a r := by
    unfold correction
    rw [CritFPTAS.CA1V2J.P16.P16K3.NormCX.Stop.exposure_eq_view hd Q ε h p x w a q r h₁ h₂]
  rw [hs,he]
  exact ht

/-- Only the status bits and spin pair enter the two quantities in
the comparison. One may replace the continuous cube by any compatible
one, including for an original table of weight zero. -/
theorem localScale_of_replacement (hc : ShiftCaps hd) (ha : Calibrated hd Q ε h β α)
    (hw : (x.P.bareRun w).isSome) (c : x.V × x.V → ℝ)
    (hg : SampleGood hd Q ε h p x (replaceCube hd Q ε h p x η c)) : s₁ = α := by
  unfold localScale
  apply if_pos
  unfold reserve
  split
  · let y := replaceCube hd Q ε h p x η c
    exact proposal_transfer hd Q ε h p x w a β α (Score.view hd Q ε h p x η)
      (Score.view hd Q ε h p x y) (CritFPTAS.CA1V2J.P16.P16K3.NormCX.Stop.replace_status hd Q ε h p x η c)
      (CritFPTAS.CA1V2J.P16.P16K3.NormCX.Stop.replace_spins hd Q ε h p x η c) (CritFPTAS.CA1V2J.P16.P16K3.NormCX.Stop.replace_trials hd Q ε h p x η c)
      (logProposal_le_correction hd Q ε h p x w y β α hc ha hw hg a)
  exact le_rfl

theorem scale_compatible (hc : ShiftCaps hd) (ha : Calibrated hd Q ε h β α)
    (hw : (x.P.bareRun w).isSome) (hy : η.1 ∈ indepSets x.P.G x.P.S)
    (hs : Compatible hd Q ε h p x η) : s₁ = α := by
  by_cases hl : legal hd Q ε h p x (Score.view hd Q ε h p x η)
  · obtain ⟨c,hc'⟩ := compatible_sample hd Q ε h p x η hy hl hs
    exact localScale_of_replacement hd Q ε h p x w η a β α hc ha hw c hc'
  unfold localScale
  apply if_pos
  unfold reserve
  rw [if_neg hl]

/-- This includes the vacant atom, for every bit table and every cube. -/
theorem diagonal_scale (hc : ShiftCaps hd) (ha : Calibrated hd Q ε h β α)
    (hw : (x.P.bareRun w).isSome) (hy : η.1 ∈ indepSets x.P.G x.P.S)
    (he : η.2.1 = η.1) : s₁ = α := by
  exact scale_compatible hd Q ε h p x w η a β α hc ha hw hy (compatible_diag hd Q ε h p x η he)

end Replacement

section Geometry
open SC.Words Truth
local notation "cs₀" => (D8.placements L₀ p x w)
local notation "T₀" => (Fin (x.t+1))
local notation "U₀" => (Truth.issuers hd ε h Q p x w)
local notation "M₁" => (Truth.Menus.scale hd ε h Q p x w η s₁)

/-- This version of the footprint argument does not require optionality.
It includes required components with named rows. -/
theorem pos_mem (hr : 1 ≤ p.R) {c : List (Part d x.t)}
    (hc : c ∈ cs₀) {j : Fin x.t} {e : P7.Entry d}
    (he : e ∈ P7.ordered x c) (hp : e.2.1.pos = j.val) :
    j.castSucc ∈ Fibre.footprint L₀ c := by
  rw [← P21.Occurrence.placed_map] at hc
  obtain ⟨⟨idx,c'⟩,hpl,rfl⟩ := List.mem_map.mp hc
  obtain ⟨I,hi,hm⟩ := List.mem_flatMap.mp he
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hm
  have hg : 2 ≤ (L₀).block.g := le_trans (by decide : 2 ≤ 6) (le_max_left _ _)
  have hpad := (inPad_of_placed hr hg hpl hi).pos_sub q.1 (List.of_mem_zip hq).1
  change q.1.pos = j.val at hp
  rw [hp] at hpad
  exact footprint_subset_of_mem hi
    (sites_mem_of_supp j.isLt.le (mem_union_left _ (mem_union_left _ hpad)))

theorem issuers_subset (hr : 1 ≤ p.R) (i : Fin (cs₀).length) :
    (U₀ i).image Fin.castSucc ⊆ fp hd Q ε h p x w i := by
  intro l hl
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hl
  obtain ⟨e,he,hp,_⟩ := (mem_filter.mp hj).2
  exact pos_mem hd Q ε h p x w hr (List.get_mem _ i) he hp

/-- All sign assignments have the same absolute price. -/
theorem abs_mark (J : Finset (Fin x.t)) (s : Fin x.t → Bool) :
    |Signs.mark M₁ J s| = Real.exp (-(∑ j ∈ J, D₁ j.castSucc)) := by
  rw [Signs.mark,Finset.abs_prod,← sum_neg_distrib,Real.exp_sum]
  refine prod_congr rfl fun j _ => ?_
  have hm := zero_lt_one.trans_le (Menus.scale_ge hd ε h Q p x w η s₁ j)
  rw [charge,Fin.snoc_castSucc,Real.exp_neg,Real.exp_log (price_pos ..)]
  change |Signs.bit (M₁ j) (s j)| = (M₁ j)⁻¹
  cases s j <;> simp [Signs.bit,abs_of_pos (inv_pos.mpr hm)]

theorem footprint_discount (F : Finset T₀) (J : Finset (Fin x.t))
    (hj : J.image Fin.castSucc ⊆ F) (s : Fin x.t → Bool) :
    Real.exp (-(∑ i ∈ F, D₁ i)) ≤ |Signs.mark M₁ J s| := by
  rw [abs_mark,Real.exp_le_exp,neg_le_neg_iff]
  refine le_trans (le_of_eq ?_) (sum_le_sum_of_subset_of_nonneg hj
    (fun i _ _ => charge_nn hd Q ε h p x w η s₀ s₁ i))
  rw [sum_image (Fin.castSucc_injective _).injOn]

theorem required_discount (hr : 1 ≤ p.R) (γ : Comp hd Q ε h p x w) (s : Fin x.t → Bool) :
    mass hd Q ε h p x v w η a D₁ γ ≤
      |Signs.mark M₁ (U₀ γ.1) s| * mass hd Q ε h p x v w η a 0 γ := by
  have hn := mass_nn hd Q ε h p x v w η a 0 γ
  simp only [mass,Pi.zero_apply,sum_const_zero,neg_zero,Real.exp_zero,one_mul] at hn ⊢
  exact mul_le_mul_of_nonneg_right (footprint_discount hd Q ε h p x w η a β α _ _
    (issuers_subset hd Q ε h p x w hr γ.1) s) hn

local notation "F₂" => (V2CX.sites hd Q ε h p x w)
local notation "R₂" => (atRadius hd Q ε h p x w η a)

/-- The same normalization applies to the dart-extended gas. -/
theorem optional_discount (hr : 1 ≤ p.R) (c : CutOptComp hd Q ε h p x w)
    (i : Fin (cs₀).length) (hi : (cs₀).get i = c.1.1.2) (s : Fin x.t → Bool) :
    Split.discounted F₂ R₂ δ₀ H₁ c ≤
      |Signs.mark M₁ (U₀ i) s| * (Real.exp (δ₀ * (F₂ c).card) * R₂ c) := by
  have hsub : (U₀ i).image Fin.castSucc ⊆ cutOptF hd Q ε h p x w c := by
    have hh := issuers_subset hd Q ε h p x w hr i
    rwa [fp,hi] at hh
  have he : (∑ l ∈ F₂ c, H₁ l) = ∑ l ∈ cutOptF hd Q ε h p x w c, D₁ l := by
    rw [V2CX.sites,footprint'_eq_union,sum_union (by simp [Finset.disjoint_left]),
      sum_image Sum.inl_injective.injOn,sum_image Sum.inr_injective.injOn]
    simp [siteCharge,cutOptF]
  rw [Split.discounted,he]
  exact mul_le_mul_of_nonneg_right (footprint_discount hd Q ε h p x w η a β α _ _ hsub s)
    (mul_nonneg (Real.exp_pos _).le (atRadius_nn ..))

end Geometry


section StringSums
open Truth Truth.Menus
local notation "T₃" => (Fin (x.t+1))
local notation "L₃" => (Truth.Menus.gapSum hd ε h s₁)

/-- A gap vector can occur inside a larger component. Discount the full
footprint of that component. The resulting bound is uniform in what
else is present and allows a tilt on the sum of the gaps. -/
theorem footprint_strings (ha : 0 < α) {ρ : ℝ} (hr : 0 ≤ ρ)
    (hρ : ρ * L₃ ≤ 1/2) (N : ℕ)
    (S : ∀ k, Finset (Gaps x k)) (J : ∀ k, Gaps x k → Fin k → Fin x.t)
    (I : ∀ k, Gaps x k → Fin k → IRec2 d) (F : ∀ k, Gaps x k → Finset T₃)
    (hj : ∀ k, ∀ G ∈ S k, Function.Injective (J k G))
    (hi : ∀ k, ∀ G ∈ S k, ∀ i, D5.stopGap (I k G i).base (J k G i).val = (G i).val+1)
    (hf : ∀ k, ∀ G ∈ S k, ∀ i, (J k G i).castSucc ∈ F k G) :
    ∑ k ∈ range N, (if 1 ≤ k then
      ∑ G ∈ S k, Real.exp (-(∑ j ∈ F k G, D₁ j)) *
        ∏ i, ρ * (Real.exp (s₀ * (((G i).val+1 : ℕ) : ℝ) / 4) *
          menuWeight hd Q ε h p x w η (J k G i) ((G i).val+1) (I k G i) r₀)
      else 0) ≤ 2 * (ρ * L₃) := by
  have hs := localScale_pos hd Q ε h p x w η β α a ha
  refine le_trans ?_ (strings_total hd ε h Q p x w η s₁ hs hr hρ (fun _ => false)
    N S J I hj hi)
  refine sum_le_sum fun k _ => ?_
  split
  · refine sum_le_sum fun G hG => mul_le_mul_of_nonneg_right
      (footprint_discount hd Q ε h p x w η a β α (F k G) (univ.image (J k G)) ?_ _)
      (prod_nonneg fun _ _ => mul_nonneg hr (mul_nonneg (Real.exp_pos _).le (menuWeight_nn ..)))
    intro l hl
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hl
    obtain ⟨i,_,rfl⟩ := mem_image.mp hj
    exact hf k G hG i
  exact le_rfl

end StringSums

end Stop
end NormCX

open NormCX NormCX.Stop

/-- The remaining component estimates use one scale across the whole
interpolation tube. The score has already been constructed, including
its conditional exponential moment. -/
theorem normCoreInterior_of_funding_cx {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m)
    (ε : ℝ) (h : 0 < ε) (p : Par) (x : Instc d) (hx : OK (plan hd Q ε h).K ε p x)
    (h3 : P16K2.T3 hd ε h) (hc : PolicyCaps hd ε h)
    (hl : DeficitTest hd Q ε h p x) (β α : ℝ) (hf : NormCX.Stop.Funding hd Q ε h β α)
    (ho : GasPrices hd Q ε h p x β α) (hj : ComponentPrices hd Q ε h p x β α) :
    NormCoreInterior hd Q ε h p x := by
  apply normCore_of_tests hd Q ε h p x hx
  intro ht _ _ u _ hu z _ hz v hv
  have ht' : 1 ≤ x.t := by omega
  let g := reserve hd Q ε h p x β α
  exact ⟨enriched hd Q ε h p x g,enriched_nn hd Q ε h p x g,
    enriched_paid hd Q ε h p x g ht',
    tests_funded hd Q ε h p x u z v β α hx h3 hc hl ht' hf ho hj hu hz hv⟩

/-- Conditional assembly in which the constants are supplied by the
shifted N15 estimate. -/
theorem normCoreInterior_of_shifted_cx {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m)
    (ε : ℝ) (h : 0 < ε) (p : Par) (x : Instc d) (hx : OK (plan hd Q ε h).K ε p x)
    (h3 : P16K2.T3 hd ε h) (hc : PolicyCaps hd ε h) (hs : ShiftCaps hd)
    (hl : DeficitTest hd Q ε h p x)
    (ho : ∀ β α, NormCX.Stop.Funding hd Q ε h β α → GasPrices hd Q ε h p x β α)
    (hj : ∀ β α, NormCX.Stop.Funding hd Q ε h β α → ComponentPrices hd Q ε h p x β α) :
    NormCoreInterior hd Q ε h p x := by
  obtain ⟨β,α,hf⟩ := funding_exists hd Q ε h hs
  exact normCoreInterior_of_funding_cx hd Q ε h p x hx h3 hc hl β α hf (ho β α hf) (hj β α hf)

/-- One remaining conditional spin estimate, with no scalar projections.
The inner region is supplied by Signed.inner. The outer estimate need only
hold at inputs where the zero policy has not already met the test. -/
theorem normCoreInterior_of_entropy_cx {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m)
    (ε : ℝ) (h : 0 < ε) (p : Par) (x : Instc d) (hx : OK (plan hd Q ε h).K ε p x)
    (he : ∀ R : ℝ, 0 < R →
      (∀ u : U3, (∀ i, ‖u i‖ ≤ (plan hd Q ε h).K.ρu) →
        ∀ z : ℂ, ‖z‖ ≤ Real.exp (plan hd Q ε h).K.ν → ‖u‖ * ‖z‖ ≤ R →
        ∀ v ∈ InterpLog.tube (plan hd Q ε h).K.rv,
          Entropy.Budget hd Q ε h p x (Signed.menu hd Q ε h p x u z v 0)) →
      (plan hd Q ε h).block.g < x.t → x.t < x.P.S.card →
      (∃ w : Word d x.t, x.P.live w ∧ maskBare x.P x.n x.T w ≠ 0) →
      ∀ u : U3, (∀ i, ‖u i‖ ≤ (plan hd Q ε h).K.ρu) →
      ∀ z : ℂ, ‖z‖ ≤ Real.exp (plan hd Q ε h).K.ν → R < ‖u‖ * ‖z‖ →
      ∀ v ∈ InterpLog.tube (plan hd Q ε h).K.rv,
        ¬ Entropy.Budget hd Q ε h p x (Signed.menu hd Q ε h p x u z v 0) →
        ∃ r, Entropy.Budget hd Q ε h p x (Signed.menu hd Q ε h p x u z v r)) :
    NormCoreInterior hd Q ε h p x := by
  apply Signed.norm_of_endpoint hd Q ε h p x hx
  intro ht hn hw u _ hu z _ hz v hv
  obtain ⟨R,hr,hi⟩ := Signed.inner hd Q ε h p x hx (by omega)
  by_cases h0 : Entropy.Budget hd Q ε h p x (Signed.menu hd Q ε h p x u z v 0)
  · exact ⟨0,h0⟩
  have hgt : R < ‖u‖ * ‖z‖ := lt_of_not_ge fun hle => h0 (hi u hu z hz hle v hv)
  exact he R hr hi ht hn hw u hu z hz hgt v hv h0

end CritFPTAS.CA1V2J.P16.P16K3
end

/-! ## Stop rows in the placed lists

This section applies the menu estimates to both actual comparison
weights. The residual estimates in `RowEstimates` use only geometric
bounds for numerical stops, truncated at the actual row cost. -/

noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.NormCX.Stop

open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SCProb Predict P16 P16K P16K2 P16K2S
open Classical altAgy altAgy.W2 P16K.P3acx
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 4096

variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d) (w : Word d x.t)
  (η : D6.Sample (plan hd Q ε h) p x) (a : D7.Cover (plan hd Q ε h) p x)
  (β α : ℝ)
local notation "L₀" => (plan hd Q ε h)
local notation "s₀" => (D0.small hd ε)
local notation "r₀" => (D0.tube hd ε h)
local notation "s₁" => (localScale hd Q ε h p x w η β α a)
local notation "D₁" => (charge hd Q ε h p x w η s₀ s₁)

section Records
open SC.Words P7K
open private CA1V2J.P4.grouped_slices CA1V2J.P4.accounts CA1V2J.P4.Slices.sep
  CA1V2J.P4.Slices.ord CA1V2J.P4.Slices.parent CA1V2J.P4.Slices.free
  CA1V2J.P4.piece_gap from CritFPTAS.CA1V2_P4
local notation "cs₀" => (D8.placements L₀ p x w)

/-- The pivot ordering also holds on covered placements. Only the
final layer invariant and the grouping are used here. -/
private lemma block_data (hr : 1 ≤ p.R) (hg : 2 ≤ (L₀).block.g)
    {b : Replay d x.t} (hb : b ∈ finals L₀ p x (permanents x.P w))
    {bs : List (D4.Block d)} (hs : bs ∈ D4.group (L₀).block.g b b.work [])
    {B : D4.Block d} (hB : B ∈ bs) : S3w.BlockOK (L₀).block.g x.t B := by
  change b ∈ CA1V2J.P3.layer L₀ p x w (rounds L₀ p x (permanents x.P w)) at hb
  have hv := (CA1V2J.P3.layer_valid p x L₀ w hr hg hb).1
  have hp := CA1V2J.P3.separated hv.gap hv.lohi
  have hmax := P21.Gap.bounded hr hg hb
  obtain ⟨hz,hcl⟩ := CA1V2J.P4.grouped_slices (by omega : 1 ≤ (L₀).block.g) hv hmax
    (CA1V2J.P4.accounts hd p x L₀ w hr hg hb) (ws := []) (xs := b.work)
      (by simp) (by simp) hp hs
  have hwork : ∀ y ∈ B.work, y ∈ bs.flatMap D4.Block.work :=
    fun y hy => List.mem_flatMap.mpr ⟨B,hB,hy⟩
  refine ⟨(hcl B hB).1, CA1V2J.P4.piece_gap (CA1V2J.P4.Slices.sep hz) hB,
    fun y hy => CA1V2J.P4.Slices.ord hz y (hwork y hy),?_,?_,?_⟩
  · intro u hu
    have hm := CA1V2J.P4.Slices.free hz u (hwork _ hu)
    simp only [List.map_nil, List.nil_append] at hm
    exact hv.pos u (mem_words hm)
  · intro y hy
    obtain ⟨z,hz',_,he⟩ := CA1V2J.P4.Slices.parent hz y (hwork y hy)
    simp only [List.map_nil, List.nil_append] at hz'
    exact he.trans (hmax z hz')
  · intro u hu
    have hm := CA1V2J.P4.Slices.free hz u (hwork _ (by rw [D4.Block.work,hu]; simp))
    simp only [List.map_nil, List.nil_append] at hm
    obtain ⟨l,r,t,ht⟩ := hv.last
    obtain ⟨L,hl⟩ := List.getLast?_eq_some_iff.mp ht
    have hm' := hmax (.ob l r t) (by rw [hl]; simp)
    have hle := hv.lohi (.ob l r t) (by rw [hl]; simp)
    rw [hl] at hm hp
    have he := (List.pairwise_append.mp hp).2.2 _ ((List.mem_append.mp hm).resolve_right
      (by simp)) _ (List.mem_singleton_self _)
    simp only [Item.hi,Item.lo] at hm' hle he
    omega

/-- An actual numerical stop row has exactly the incidence and gap
of the numerical menu. This applies without restrictions on the
terminal, other parts, short labels or their matrix outputs. -/
theorem numerical_row (hr : 1 ≤ p.R) {c : List (Part d x.t)} (hc : c ∈ cs₀)
    {e : P7.Entry d} (he : e ∈ P7.ordered x c)
    (hst : e.2.1.ch = .stop) {g r : ℕ} (het : e.2.1.term = .u4E g r) :
    ∃ i : Fin x.t, e.2 = inc x w i g r ∧ D5.stopGap e.1.base i.val = g ∧
      (1 ≤ g ∧ g ≤ x.t+1) ∧ r < D4.depth x w i.val (AH.N.RD8S.slotL (letterAt w i)) := by
  have hg : 2 ≤ (L₀).block.g := le_trans (by decide : 2 ≤ 6) (le_max_left _ _)
  obtain ⟨J,hJ,q,hq,rfl⟩ := S4c.mem_ordered x he
  change q.1.ch = .stop at hst
  change q.1.term = .u4E g r at het
  rw [← P21.Occurrence.placed_map] at hc
  obtain ⟨⟨idx,c'⟩,hpl,rfl⟩ := List.mem_map.mp hc
  obtain ⟨⟨hidx,hsp⟩,hco⟩ := (P21.Occurrence.placed_mem L₀ p x w).mp hpl
  obtain ⟨bs,hbs,hlo⟩ := P21.Occurrence.layout_of_split (CA1V2J.P3.perm_bound x w) hidx hsp
  have hdec := (hco.resolve_left (List.ne_nil_of_mem hJ)).1
  rw [hlo] at hdec
  obtain ⟨fs,wired,hfs,hw,_,heq⟩ := S1.mem_decorate.mp hdec
  rw [heq] at hJ
  obtain ⟨W,hW,rfl⟩ := List.mem_map.mp hJ
  obtain ⟨F,hF,hwF⟩ := S3w.forall₂_mem hw hW
  obtain ⟨b,hb,hFb⟩ := S3w.forall₂_mem hfs hF
  obtain ⟨B,hB,rfl⟩ := List.mem_map.mp hb
  have hbo := block_data hd Q ε h p x w hr hg (P21.Slice.final_mem hidx) hbs hB
  obtain ⟨hsort,hlt,hm⟩ := S4c.strPiv_sorted hbo
  unfold D4.wire at hwF
  obtain ⟨qs,hqs,rfl⟩ := List.mem_map.mp hwF
  rw [S4c.rows_emit_project] at hq
  obtain ⟨o,ho,har⟩ := P7.component_mem hqs hq
  have hch : o.1.ch = .stop := (S3w.arrows_same har).ch.symm.trans hst
  have hqo : q = o := by
    simp [D4.arrows,hch,D4.demand] at har
    exact har
  subst o
  obtain ⟨s,front,hf,back,hback,hrows,_,hrec⟩ := S4c.frame_rows hFb
  rw [hrows] at ho
  have hfront := (List.mem_append.mp ho).resolve_right (fun hb => S4c.back_not_stop hback hb hst)
  unfold D4.stopMenus at hf
  obtain ⟨⟨i,j⟩,hij,hstp⟩ := P7.component_mem hf hfront
  have hlinks : (i,j) ∈ F.recd.base.strPiv.zip
      (F.recd.base.strPiv.tail ++ [F.recd.base.tmark]) := by
    rw [hrec]
    exact hij
  have hpivs : F.recd.base.strPiv = B.stretch.map (fun u => u.st.cdPiv.getD 0) := by
    rw [hrec]
    change (D4.stretch (D4.restrictTo _ _ _ _)).map _ = _
    rw [S3w.restrict_stretch]
  have htm : F.recd.base.tmark = D4.mark B.terminal := by
    rw [hrec]
    change D4.mark (D4.terminal (D4.restrictTo _ _ _ _)) = _
    rw [S3w.restrict_terminal]
  have hpw : (F.recd.base.strPiv ++ [F.recd.base.tmark]).Pairwise (· < ·) := by
    rw [hpivs,htm,List.pairwise_append]
    exact ⟨hsort,by simp,fun a ha b hb => List.mem_singleton.mp hb ▸ hlt a ha⟩
  obtain ⟨hgap,hi,hj⟩ := stopGap_of_pairwise hpw hlinks
  rw [htm] at hj
  obtain ⟨hi',_⟩ := S4c.stopped_data L₀ x w hstp
  let k : Fin x.t := ⟨i,hi'⟩
  obtain ⟨a,b,ha,hb,hde⟩ := menu hd Q ε h x w k (j-i)
  change D4.stopped L₀ x w (i,i+(j-i)) = _ at hde
  rw [Nat.add_sub_of_le hi.le] at hde
  rw [hde] at hstp
  rcases List.mem_cons.mp hstp with rfl | hr'
  · rw [ha] at het; cases het
  rcases List.mem_append.mp hr' with hz | hz
  · obtain ⟨n,hn,rfl⟩ := List.mem_map.mp hz
    change CTerm.u4E (j-i) n = CTerm.u4E g r at het
    obtain ⟨rfl,rfl⟩ := CTerm.u4E.inj het
    refine ⟨k,rfl,?_,⟨by omega,by omega⟩,List.mem_range.mp hn⟩
    exact hgap
  rw [List.mem_singleton.mp hz,hb] at het
  cases het
end Records

section Factoring
open SC.Words
local notation "cs₀" => (D8.placements L₀ p x w)
local notation "T₀" => (Fin (x.t+1))

def numerical (e : P7.Entry d) : Prop :=
  e.2.1.ch = .stop ∧ ∃ g j, e.2.1.term = .u4E g j

def rowCost (e : P7.Entry d) : ℝ :=
  Real.exp (r₀ * e.2.1.kappa) * ‖unitFixedRow L₀ p x w hd η e‖

def gapCost (s : ℝ) (e : P7.Entry d) : ℝ :=
  (Real.exp r₀ * ((d : ℝ) - 1)) *
    (Real.exp (-(s₀ * D5.stopGap e.1.base e.2.1.pos / 2)) / s *
      Real.exp (r₀ - s₀ / 2) ^ (e.2.1.kappa - 1))

local notation "u₁" => (rowCost hd Q ε h p x w η)
local notation "u₂" => (gapCost hd ε h s₁)

theorem numerical_discount (hr : 1 ≤ p.R) (ha : 0 < α)
    {c : List (Part d x.t)} (hc : c ∈ cs₀)
    {e : P7.Entry d} (he : e ∈ P7.ordered x c) (hn : numerical e) :
    ∃ i : Fin x.t, e.2.1.pos = i.val ∧ e.2.2.rid = i.val * (d+5) ∧
      1 ≤ D5.stopGap e.1.base i.val ∧
      Real.exp (-D₁ i.castSucc) * u₁ e ≤ u₂ e := by
  obtain ⟨hch,g,j,ht⟩ := hn
  obtain ⟨i,hi,hg,hl,_⟩ := numerical_row hd Q ε h p x w hr hc he hch ht
  have hp : e.2.1.pos = i.val := by rw [hi]; rfl
  have hid : e.2.2.rid = i.val * (d+5) := by rw [hi]; rfl
  refine ⟨i,hp,hid,hg.symm ▸ hl.1,?_⟩
  have hk : e.2.1.kappa = 1+j := by
    rw [hi]
    change 0 + 0 + (1+j) + 0 + 0 = 1+j
    omega
  rw [gapCost,hp,hg,hk,Nat.add_sub_cancel_left]
  have hn := normalized_level hd Q ε h p x w (Score.view hd Q ε h p x η) i g j s₀ s₁
    (localScale_pos hd Q ε h p x w η β α a ha) hl r₀
  have hd' : (2:ℝ) ≤ d := by exact_mod_cast hd
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hn
    (mul_nonneg (Real.exp_pos _).le (by linarith)))
  rw [rowCost,hk,Nat.cast_add,Nat.cast_one,mul_add,mul_one,Real.exp_add,charge,
    Fin.snoc_castSucc,Real.exp_neg,Real.exp_log (price_pos ..),
    show e = (e.1,inc x w i g j) from Prod.ext rfl hi,
    fixed_eq hd Q ε h p x w η i g j e.1 hg,norm_mul]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (Envelope.multiplier_norm_le hd x w _) (norm_nonneg _))
    (by positivity)) (inv_nonneg.mpr (price_pos ..).le)).trans_eq ?_
  rw [div_eq_mul_inv]
  ac_rfl

/-- Exact replacement of the numerical stop factors at their issuers.
All other rows keep their original cost. Each numerical row retains geometric
decay both in the gap and in its level. -/
theorem normalize_rows (hr : 1 ≤ p.R) (ha : 0 < α)
    {c : List (Part d x.t)} (hc : c ∈ cs₀) :
    Real.exp (-(∑ i ∈ Fibre.footprint L₀ c, D₁ i)) *
        (∏ o : P7.Occ x c, u₁ ((P7.ordered x c).get o)) ≤
      ∏ o : P7.Occ x c, if numerical ((P7.ordered x c).get o) then
          min (u₁ ((P7.ordered x c).get o)) (u₂ ((P7.ordered x c).get o))
        else u₁ ((P7.ordered x c).get o) := by
  let b := fun o : P7.Occ x c => (P7.ordered x c).get o
  let S := univ.filter (fun o => numerical (b o))
  have he (o : P7.Occ x c) (ho : o ∈ S) :=
    numerical_discount hd Q ε h p x w η a β α hr ha hc
      (List.get_mem _ o) (mem_filter.mp ho).2
  let k : P7.Occ x c → T₀ := fun o =>
    if h : o ∈ S then (he o h).choose.castSucc else Fin.last x.t
  have hk (o) (ho : o ∈ S) : k o ∈ Fibre.footprint L₀ c ∧
      (b o).2.2.rid = (k o).val * (d+5) ∧ Real.exp (-D₁ (k o)) * u₁ (b o) ≤ u₂ (b o) := by
    rw [show k o = (he o ho).choose.castSucc from dif_pos ho]
    obtain ⟨hs,hh,_,hb⟩ := (he o ho).choose_spec
    exact ⟨pos_mem hd Q ε h p x w hr hc (List.get_mem _ o) hs,hh,hb⟩
  have hin : Set.InjOn k S := by
    intro i hi j hj hkj
    have hn : ((P7.ordered x c).map fun e => e.2.2.rid).Nodup := P7.distinct_rids L₀ p x w hc
    apply Fin.ext
    apply (hn.getElem_inj_iff (i := i.val) (j := j.val)
      (hi := by simpa only [List.length_map] using i.isLt)
      (hj := by simpa only [List.length_map] using j.isLt)).mp
    simp only [List.getElem_map]
    exact (hk i hi).2.1.trans (by rw [hkj]; exact (hk j hj).2.1.symm)
  have hsub : S.image k ⊆ Fibre.footprint L₀ c := image_subset_iff.mpr (fun o ho => (hk o ho).1)
  let H := fun o => if numerical (b o) then D₁ (k o) else 0
  have ht : ∑ o, H o ≤ ∑ i ∈ Fibre.footprint L₀ c, D₁ i := by
    refine le_trans (le_of_eq ?_) (sum_le_sum_of_subset_of_nonneg hsub
      (fun _ _ _ => charge_nn ..))
    rw [sum_image hin]
    unfold S
    rw [sum_filter]
  have hn (o) : 0 ≤ u₁ (b o) := mul_nonneg (Real.exp_pos _).le (norm_nonneg _)
  refine (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg ht))
    (prod_nonneg (fun o _ => hn o))).trans ?_
  rw [← sum_neg_distrib,Real.exp_sum,← prod_mul_distrib]
  refine prod_le_prod₀ (fun o _ => mul_nonneg (Real.exp_pos _).le (hn o)) fun o ho => ?_
  change Real.exp (-H o) * u₁ (b o) ≤ if numerical (b o) then min (u₁ (b o)) (u₂ (b o)) else u₁ (b o)
  by_cases hno : numerical (b o)
  · rw [if_pos hno]
    refine le_min (mul_le_of_le_one_left (hn o) (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ?_))) ?_
    · simp only [H,if_pos hno]
      exact charge_nn ..
    simpa only [H,if_pos hno] using (hk o (mem_filter.mpr ⟨ho,hno⟩)).2.2
  simp [H,hno]

end Factoring

section Activity

local notation "q₃" => (Score.view hd Q ε h p x η)
local notation "N₃" => (SCStops.Ng (D0.stopSlope hd) (D4.firstLevel L₀))
local notation "X₃" => (upper hd Q ε h p x w q₃)
local notation "A₃" => (reserve hd Q ε h p x β α)
local notation "F₃" => (enriched hd Q ε h p x A₃)
local notation "E₃" => (scoreEOf hd Q ε h p x F₃ w η a)
local notation "χ₃" => (KBDTol.χ (D0.tolerance hd ε h))
local notation "U₃" => (rowCost hd Q ε h p x w η)

/-- The error factor in (B21) for the levels at and above the shifted
cutoff. It is common to all choices at the same issuing time. -/
def highFactor (s : ℝ) (i : Fin x.t) : ℝ := min 1 (s * Real.sqrt (X₃ i))

theorem highFactor_sq_compatible (hc : ShiftCaps hd) (hf : Funding hd Q ε h β α)
    (hw : (x.P.bareRun w).isSome) (hy : η.1 ∈ indepSets x.P.G x.P.S)
    (hl : legal hd Q ε h p x q₃) (hs : Compatible hd Q ε h p x η) (ht : 1 ≤ x.t) :
    ∑ i, highFactor hd Q ε h p x w η s₁ i ^ 2 ≤ χ₃ * E₃ / 16 := by
  rw [scale_compatible hd Q ε h p x w η a β α hc hf.2.1 hw hy hs]
  refine le_trans ?_ (upper_compatible hd Q ε h p x η w a β α hc hf hw hy hl hs ht)
  rw [Finset.mul_sum]
  refine sum_le_sum fun i _ => ?_
  have hn := mul_nonneg hf.2.1.1.le (Real.sqrt_nonneg (X₃ i))
  refine (pow_le_pow_left₀ (le_min zero_le_one hn) (min_le_right _ _) 2).trans_eq ?_
  rw [mul_pow,Real.sq_sqrt (upper_nn ..)]

theorem highFactor_sq (hc : ShiftCaps hd) (hf : Funding hd Q ε h β α)
    (hw : (x.P.bareRun w).isSome) (hy : SampleGood hd Q ε h p x η) (ht : 1 ≤ x.t) :
    ∑ i, highFactor hd Q ε h p x w η s₁ i ^ 2 ≤ χ₃ * E₃ / 16 := by
  exact highFactor_sq_compatible hd Q ε h p x w η a β α hc hf hw hy.1 ⟨hy.2.1,hy.2.2.1⟩
    (compatible_status hd Q ε h p x η hy.2.2.2) ht

lemma high_level_le (i : Fin x.t) (g j : ℕ) (hg : 1 ≤ g ∧ g ≤ x.t + 1) (hj : N₃ g ≤ j) :
    Real.exp (s₀ * ((g:ℝ) + j) / 2) * ‖increment hd Q ε h p x w q₃ i g j‖ ≤
      Real.sqrt (X₃ i) := by
  let R := depth hd Q ε h p x w q₃ i
  let t (k n : ℕ) := Real.exp (s₀ * ((k:ℝ) + n)) * ‖increment hd Q ε h p x w q₃ i k n‖ ^ 2
  have ht (k n) : 0 ≤ t k n := mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
  by_cases hr : j < R
  · apply Real.le_sqrt_of_sq_le
    rw [mul_pow, sq (Real.exp _), ← Real.exp_add, add_halves]
    refine le_trans ?_ (single_le_sum
      (f := fun k => ∑ n ∈ Ico (N₃ k) R, t k n)
      (fun _ _ => sum_nonneg fun _ _ => ht _ _) (mem_Icc.mpr hg))
    exact single_le_sum (f := t g) (fun _ _ => ht _ _) (mem_Ico.mpr ⟨hj,hr⟩)
  rw [show increment hd Q ε h p x w q₃ i g j = 0 from if_neg hr,norm_zero,mul_zero]
  exact Real.sqrt_nonneg _


/-- A high error keeps its factor even when it is the only error
in a placement. The smaller of the original cost and the geometric
price therefore vanishes wherever the high error score vanishes. -/
theorem high_min_le {s : ℝ} (hs : 0 < s)
    (e : P7.Entry d) (i : Fin x.t) (g j : ℕ) (he : e.2 = inc x w i g j)
    (hg : D5.stopGap e.1.base i.val = g) (hl : 1 ≤ g ∧ g ≤ x.t + 1) (hj : N₃ g ≤ j) :
    min (U₃ e) (gapCost hd ε h s e) ≤
      gapCost hd ε h s e * highFactor hd Q ε h p x w η s i := by
  have hd' : (2:ℝ) ≤ d := by exact_mod_cast hd
  have hd'' : 0 ≤ (d:ℝ) - 1 := by linarith
  have hp : 0 ≤ gapCost hd ε h s e := by unfold gapCost; positivity
  rw [highFactor,mul_min_of_nonneg _ _ hp,mul_one]
  refine le_min (min_le_right _ _) ((min_le_left _ _).trans ?_)
  have hk : e.2.1.kappa = 1+j := by
    rw [he]
    change 0 + 0 + (1+j) + 0 + 0 = 1+j
    omega
  have pos : e.2.1.pos = i.val := by rw [he]; rfl
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (high_level_le hd Q ε h p x w η i g j hl hj) hs.le) hp)
  rw [gapCost,pos,hg,hk,Nat.add_sub_cancel_left,rowCost,hk,Nat.cast_add,Nat.cast_one,
    mul_add,mul_one, Real.exp_add,show e = (e.1,inc x w i g j) from Prod.ext rfl he,
    fixed_eq hd Q ε h p x w η i g j e.1 hg,norm_mul]
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (Envelope.multiplier_norm_le hd x w _) (norm_nonneg _))
    (by positivity)).trans_eq ?_
  have ht : Real.exp (r₀ * j) =
      Real.exp (-(s₀ * g / 2)) * Real.exp (r₀ - s₀ / 2) ^ j *
        Real.exp (s₀ * ((g:ℝ) + j) / 2) := by
    rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  rw [ht]
  field_simp

end Activity

section Normalized
open SC.Words
local notation "cs₀" => (D8.placements L₀ p x w)
local notation "T₀" => (Fin (x.t+1))
local notation "S₂" => (V2CX.sites hd Q ε h p x w)
local notation "O₂" => (CutOptComp hd Q ε h p x w)
local notation "G₂" => (Comp hd Q ε h p x w)
local notation "δ₂" => (δK hd ε h)

/-- Remove the individual radius tilts after pricing the rows.
The original z-grade is retained in the outer factors. -/
def rowsBound (s : ℝ) (c : List (Part d x.t)) : ℝ :=
  ∏ o : P7.Occ x c, let e := (P7.ordered x c).get o
    Real.exp (-(r₀ * e.2.1.kappa)) *
      (if numerical e then min (rowCost hd Q ε h p x w η e) (gapCost hd ε h s e)
        else rowCost hd Q ε h p x w η e)

local notation "R₁" => (rowsBound hd Q ε h p x w η s₁)

theorem product_discount (hr : 1 ≤ p.R) (ha : 0 < α) {c : List (Part d x.t)}
    (hc : c ∈ cs₀) :
    Real.exp (-(∑ i ∈ Fibre.footprint L₀ c, D₁ i)) *
      ‖unitFixedProduct L₀ p x w c hd η‖ ≤ R₁ c := by
  let b := fun o : P7.Occ x c => (P7.ordered x c).get o
  let f := fun o => Real.exp (-(r₀ * (b o).2.1.kappa))
  have he : ‖unitFixedProduct L₀ p x w c hd η‖ =
      (∏ o, f o) * (∏ o, rowCost hd Q ε h p x w η (b o)) := by
    rw [unitFixedProduct,norm_prod,← prod_mul_distrib]
    refine prod_congr rfl fun o _ => ?_
    unfold f rowCost b
    rw [← mul_assoc,← Real.exp_add,neg_add_cancel,Real.exp_zero,one_mul]
  rw [he,mul_left_comm,rowsBound,prod_mul_distrib]
  exact mul_le_mul_of_nonneg_left (normalize_rows hd Q ε h p x w η a β α hr ha hc)
    (prod_nonneg fun _ _ => (Real.exp_pos _).le)

/-- No deletion of repeated-output tests, order factors, matrix
declarations or base costs in the normalized optional comparison. -/
def gasCost (s : ℝ) (γ : O₂) : ℝ :=
  let c := γ.1.1.2
  Real.exp (δ₂ * (S₂ γ).card) *
    (r₀ ^ degTotal (D8.uGrade c) * Real.exp (L₀).K.ν ^ D8.zGrade c *
      (‖Readers.outer L₀ p x w c η a‖ *
        (‖(if (P7.Matrix.darts x (P7.matrixRows x c)).Nodup then (1:ℂ) else 0)‖ *
          rowsBound hd Q ε h p x w η s c) *
        ‖Copies.scalar Q L₀ p x.P w (firstOrder Q x.t) c‖))

local notation "H₂" => (siteCharge hd Q ε h p x w η a β α)

theorem gasCost_le (hr : 1 ≤ p.R) (ha : 0 < α) (γ : O₂) :
    Split.discounted S₂ (atRadius hd Q ε h p x w η a) δ₂ H₂ γ ≤
      gasCost hd Q ε h p x w η a s₁ γ := by
  have he : (∑ l ∈ S₂ γ, H₂ l) = ∑ l ∈ Fibre.footprint L₀ γ.1.1.2, D₁ l := by
    rw [V2CX.sites,footprint'_eq_union,sum_union (by simp [Finset.disjoint_left]),
      sum_image Sum.inl_injective.injOn,sum_image Sum.inr_injective.injOn]
    simp [siteCharge]
  have hpl : γ.1.1.2 ∈ cs₀ := by
    rw [← P21.Occurrence.placed_map]
    exact List.mem_map_of_mem γ.1.2
  have hp := product_discount hd Q ε h p x w η a β α hr ha hpl
  have ht := D0.tube_pos hd ε h
  rw [Split.discounted,he,atRadius,cutOptW,rawExact,unitStoppedRows,
    optional_reader_free hd Q ε h p x w γ η,prod_empty,mul_one,gasCost]
  simp only [mon,Pi.one_apply,one_pow,one_mul,norm_mul]
  rw [mul_left_comm, mul_left_comm (Real.exp (-_)), ← mul_assoc (Real.exp (-_)),
    mul_left_comm (Real.exp (-_)),mul_left_comm (Real.exp (-_))]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hp (norm_nonneg _)) (norm_nonneg _)) (norm_nonneg _))
        (by positivity)) (Real.exp_pos _).le

variable (v : ℂ)
/-- Matrix readers are evaluated with the full delivery list, as for
the original weight. -/
def readerCost (c : List (Part d x.t)) : ℝ :=
  ‖∏ j ∈ P7.activeReaders L₀ p x w c hd (P7.Matrix.env L₀ p x η (P7.Matrix.initial L₀ p x)),
    ∑ B ∈ (D8.roots L₀ x (P7.reader x w c hd j)).powerset,
      (D8.stoppedProb L₀ x (P7.reader x w c hd j) (P7.deliveries x w c) B : ℂ) *
        unitChange L₀ p x η (P7.reader x w c hd j) B v‖

def componentCost (s : ℝ) (γ : G₂) : ℝ :=
  let c := (cs₀).get γ.1
  r₀ ^ P4cx.degree hd Q ε h p x w γ *
    (P4cx.outside hd Q ε h p x w η a γ *
      (rowsBound hd Q ε h p x w η s c * readerCost hd Q ε h p x w η v c)) *
        altCore.cperm hd ε h ^ (sigC hd Q ε h p x w γ).card

theorem componentCost_le (hr : 1 ≤ p.R) (ha : 0 < α) (γ : G₂) :
    mass hd Q ε h p x v w η a D₁ γ ≤ componentCost hd Q ε h p x w η a v s₁ γ := by
  have hp := product_discount hd Q ε h p x w η a β α hr ha (List.get_mem cs₀ γ.1)
  rw [mass,P4cx.cost,unitStoppedRows,norm_mul,← mul_assoc (Real.exp (-_)),
    mul_left_comm (Real.exp (-_)),mul_left_comm (Real.exp (-_)),← mul_assoc (Real.exp (-_))]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hp (norm_nonneg _)) (P4cx.outside_nonneg ..))
    (pow_nonneg (D0.tube_pos hd ε h).le _)) (pow_nonneg (altCore.cperm_pos hd ε h).le _)

end Normalized

section Sums
local notation "O₂" => (CutOptComp hd Q ε h p x w)
local notation "G₂" => (Comp hd Q ε h p x w)
local notation "F₂" => (V2CX.sites hd Q ε h p x w)
local notation "χ₂" => (KBDTol.χ (D0.tolerance hd ε h))
local notation "R₂" => (atRadius hd Q ε h p x w η a)
local notation "C₂" => (predOptComps hd Q ε h p x w)
local notation "T₂" => (Fin (x.t+1))
local notation "H₂" => (siteCharge hd Q ε h p x w η a β α)
local notation "E₂" => (scoreEOf hd Q ε h p x
  (enriched hd Q ε h p x (reserve hd Q ε h p x β α)) w η a)
local notation "δ₂" => (δK hd ε h)

/-- Group alternatives sharing an issuer before summing the logarithms.
The predictable term is left signed in the gas argument. -/
def GasSum : Prop :=
  ∃ k : O₂ → Site' x, (∀ γ, k γ ∈ F₂ γ) ∧
    SCCube.b20C δ₂ * predictableSq hd Q ε h p x w η a +
      ∑ i, Real.log (1 + ∑ γ ∈ (univ \ C₂).filter (fun c => k c = i),
        gasCost hd Q ε h p x w η a s₁ γ) ≤ χ₂ * E₂ / 16

private theorem log_add_one_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    Real.log (1 + a) ≤ Real.log (1 + b) :=
  Real.log_le_log (add_pos_of_pos_of_nonneg one_pos ha) (add_le_add le_rfl hab)

attribute [local irreducible] D0.tube D0.variation D0.envelope D0.tolerance localScale in
theorem after_gasSum (hr : 1 ≤ p.R) (ha : 0 < α) (ho : GasSum hd Q ε h p x w η a β α) :
    GasAfterStops hd Q ε h p x w η a β α := by
  obtain ⟨k,hk,hb⟩ := ho
  refine ⟨0,fun _ => le_rfl,k,hk,?_⟩
  simp only [Pi.zero_apply,sum_const_zero,add_zero]
  refine le_trans ?_ hb
  refine add_le_add le_rfl (sum_le_sum fun i _ => log_add_one_mono ?_
    (sum_le_sum fun γ _ => gasCost_le hd Q ε h p x w η a β α hr ha γ))
  exact sum_nonneg fun γ _ => Split.discounted_nn F₂ R₂ δ₂
    (atRadius_nn hd Q ε h p x w η a) H₂ γ

variable (v : ℂ)
local notation "Y₂" => (componentCost hd Q ε h p x w η a v s₁)
local notation "A₂" => (marksC hd Q ε h p x w)
local notation "B₂" => (singlesC hd Q ε h p x w)
local notation "U₂" => (restSet hd Q ε h p x w)

def markedCost (j : Fin x.t) : ℝ :=
  ∑ γ : G₂, if j ∈ A₂ γ then 2 ^ ((A₂ γ).card - 1) * Y₂ γ else 0

def freeCost (k : G₂ → T₂) (i : T₂) : ℝ :=
  ∑ γ ∈ (U₂).filter (fun γ => k γ = i), if B₂ γ = ∅ then Y₂ γ else 0

/-- Joint R2 and R5 with the same replacement of every numerical stop
row as in the optional estimate. The degree-one permanent bill is
already handled by the packing theorem. -/
def JointSum : Prop :=
  ∃ k : G₂ → T₂, (∀ γ, k γ ∈ fp hd Q ε h p x w γ.1) ∧
    4 * (∑ i, Real.log (1 + freeCost hd Q ε h p x w η a β α v k i)) +
      (∑ j, Real.log (1 + markedCost hd Q ε h p x w η a β α v j ^ 2)) ≤
        7 * (χ₂ * E₂) / 8 + 2 * Real.log (D0.base0 hd ε h)

attribute [local irreducible] D0.tube D0.variation D0.envelope D0.tolerance localScale in
theorem after_jointSum (hr : 1 ≤ p.R) (ha : 0 < α)
    (hj : JointSum hd Q ε h p x w η a β α v) :
    JointAfterStops hd Q ε h p x v w η a β α := by
  obtain ⟨k,hk,hb⟩ := hj
  refine ⟨0,fun _ => le_rfl,k,hk,?_⟩
  simp only [Pi.zero_apply,sum_const_zero,add_zero,zero_add,← mul_assoc (2:ℝ),
    show (2:ℝ)*2 = 4 by norm_num]
  have hle := componentCost_le hd Q ε h p x w η a β α v hr ha
  refine le_trans ?_ hb
  refine add_le_add (mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => ?_) (by norm_num))
    (sum_le_sum fun j _ => ?_)
  · refine log_add_one_mono (unmarkedAt_nn ..) ?_
    exact sum_le_sum fun γ _ => by split <;> [exact hle γ; exact le_rfl]
  · refine log_add_one_mono (sq_nonneg _) (pow_le_pow_left₀ ?_ ?_ _)
    · exact sum_nonneg fun γ _ => ite_nonneg
        (mul_nonneg (by positivity) (mass_nn ..)) le_rfl
    · exact sum_le_sum fun γ _ => by
        split
        · exact mul_le_mul_of_nonneg_left (hle γ) (by positivity)
        exact le_rfl

end Sums

section Estimates
local notation "W₁" => (Word d x.t)
local notation "H₁" => (D6.Sample L₀ p x)
local notation "A₁" => (D7.Cover L₀ p x)

/-- Two finite sums, both at the same funded scale. The gas sum is
needed only on free words. The joint sum still sees the interpolation
parameter, with no dependence on the integration order. -/
def RowEstimates : Prop :=
  ∀ b : W₁, x.P.live b → maskBare x.P x.n x.T b ≠ 0 →
    ∀ y : H₁, y.1 ∈ indepSets x.P.G x.P.S → ∀ A : A₁,
      (FreeSite (L₀).block.g x b → GasSum hd Q ε h p x b y A β α) ∧
      (∀ v ∈ InterpLog.tube (L₀).K.rv, JointSum hd Q ε h p x b y A β α v)

theorem prices_of_rows (hr : 1 ≤ p.R) (ha : 0 < α)
    (he : RowEstimates hd Q ε h p x β α) :
    GasPrices hd Q ε h p x β α ∧ ComponentPrices hd Q ε h p x β α := by
  constructor
  · intro b hb hm hfree y hy A
    exact after_gasSum hd Q ε h p x b y A β α hr ha ((he b hb hm y hy A).1 hfree)
  · intro v hv b hb hm y hy A
    exact after_jointSum hd Q ε h p x b y A β α v hr ha ((he b hb hm y hy A).2 v hv)

theorem norm_of_rows (hx : OK (L₀).K ε p x) (h3 : P16K2.T3 hd ε h)
    (hc : PolicyCaps hd ε h) (hl : DeficitTest hd Q ε h p x)
    (hf : Funding hd Q ε h β α) (he : RowEstimates hd Q ε h p x β α) :
    NormCoreInterior hd Q ε h p x := by
  obtain ⟨ho,hj⟩ := prices_of_rows hd Q ε h p x β α hx.1 hf.2.1.1 he
  exact normCoreInterior_of_funding_cx hd Q ε h p x hx h3 hc hl β α hf ho hj

/-- On a farm preceding the scalar revisions, expose exactly the two
shift projections, the forecast projection and T3. After the revisions
these are D0.markLoss_le_shiftedMarkCap, D0.shiftedSlope_le,
D0.tube_le_forecastCap and D0.tube_le_sig_load. -/
theorem norm_of_calibrated_rows (hx : OK (L₀).K ε p x) (h3 : P16K2.T3 hd ε h)
    (hcap : D0.tube hd ε h ≤ Issuer.cap hd ε h)
    (hm : D0.markLoss hd ≤ altAgy.ShiftedN15.δcapSh hd)
    (hn : ⌈4 * altAgy.ShiftedN15.Cg_sh hd / altAgy.ShiftedN15.κ_sh hd⌉₊ + 1 ≤
      D0.stopSlope hd)
    (he : ∀ β α, Funding hd Q ε h β α → RowEstimates hd Q ε h p x β α) :
    NormCoreInterior hd Q ε h p x := by
  have hs := Truth.Split.shiftCaps hd hm hn
  obtain ⟨β,α,hf⟩ := funding_exists hd Q ε h hs
  exact norm_of_rows hd Q ε h p x β α hx h3 (policyCaps_of_cap hd ε h hcap)
    (deficit_of_cap hd Q ε h p x hx hcap) hf (he β α hf)

end Estimates

section Buckets
local notation "G₄" => (Comp hd Q ε h p x w)
local notation "O₄" => (CutOptComp hd Q ε h p x w)
local notation "χ₄" => (KBDTol.χ (D0.tolerance hd ε h))
local notation "t₄" => (1 + KBDTol.ξ30 (D0.tolerance hd ε h))
local notation "F₄" => (enriched hd Q ε h p x (reserve hd Q ε h p x β α))
local notation "E₄" => (scoreEOf hd Q ε h p x F₄ w η a)
local notation "B₄" => (χ₄ * E₄)
local notation "H₄" => (siteCharge hd Q ε h p x w η a β α)
local notation "Z₄" => (SCCube.b20C (δK hd ε h) * predictableSq hd Q ε h p x w η a)
local notation "Q₄" => (D0.tube hd ε h / Exists.choose (D0.activity hd ε h))

private lemma score_nn : 0 ≤ E₄ :=
  zero_le_one.trans (scoreB26_ge_one _ _ _ _
    (fun b _ _ A => enriched_nn hd Q ε h p x (reserve hd Q ε h p x β α) b A _)
    (obstacle_ge hd ε) w η a)

/-- The first alternative matches the predictable estimate using the
static score. The second prices the same load at the activity radius. -/
def PredictTest : Prop :=
  Z₄ ≤ χ₄ * scoreE hd Q ε h p x w η a / 128 ∨
    Budget.predictRef hd Q ε h p x w η a ≤ t₄ * E₄ / 16

theorem predict_of_test (hx : OK (L₀).K ε p x) (hw : x.P.live w) (h3 : P16K2.T3 hd ε h)
    (ht : PredictTest hd Q ε h p x w η a β α) : Z₄ ≤ B₄ / 64 := by
  rcases ht with hp | hp
  · have hh := mul_le_mul_of_nonneg_left
      (static_le_enriched hd Q ε h p x w η a (reserve hd Q ε h p x β α))
      (D0.tolerance_pos hd ε h).1.le
    linarith only [hp,hh]
  have he := score_nn hd Q ε h p x w η a β α
  have hh := Budget.predict_price hd Q ε h p x w η a F₄ hx hw h3 he hp
  linarith only [hh,mul_nonneg (D0.tolerance_pos hd ε h).1.le he]

/-- A separate reserve for matrix darts is allowed. Charge its full
cost alongside the regular mass. -/
def GasBuckets : Prop :=
  PredictTest hd Q ε h p x w η a β α ∧
  ∃ X : Site' x → ℝ, (∀ i, 0 ≤ X i) ∧
    Budget.singleLog hd Q ε h p x w η a (H₄ + X) ≤ B₄ / 400 ∧
    (∑ i, X i) + Q₄ ^ 2 * Budget.heavyRef hd Q ε h p x w η a (H₄ + X) ≤ 7 * B₄ / 160

theorem gas_buckets_of_activity (h3 : P16K2.T3 hd ε h)
    (hp : PredictTest hd Q ε h p x w η a β α)
    (hn : Budget.singleLog hd Q ε h p x w η a H₄ ≤ B₄ / 400)
    (hr : Budget.heavyRef hd Q ε h p x w η a H₄ ≤ 7 * t₄ * E₄) :
    GasBuckets hd Q ε h p x w η a β α := by
  refine ⟨hp,0,fun _ => le_rfl,?_,?_⟩
  · simpa only [add_zero] using hn
  simp only [Pi.zero_apply,sum_const_zero,zero_add,add_zero]
  have he := score_nn hd Q ε h p x w η a β α
  linarith only [mul_le_mul_of_nonneg_left hr (sq_nonneg Q₄),
    mul_le_mul_of_nonneg_right (Budget.rate hd ε h h3) he]

theorem after_gas_buckets (hx : OK (L₀).K ε p x) (hw : x.P.live w) (h3 : P16K2.T3 hd ε h)
    (ho : GasBuckets hd Q ε h p x w η a β α) :
    GasAfterStops hd Q ε h p x w η a β α := by
  obtain ⟨hp,X,hX,hn,hr⟩ := ho
  choose k hk using V2CX.occupied hd Q ε h p x w
  refine ⟨X,hX,k,hk,?_⟩
  have h₁ := predict_of_test hd Q ε h p x w η a β α hx hw h3 hp
  have h₂ := (Budget.grouped_le hd Q ε h p x w η a (H₄ + X) k).trans
    (Budget.error_shrink hd Q ε h p x w η a (H₄ + X) hx hw)
  have he := mul_nonneg (D0.tolerance_pos hd ε h).1.le (score_nn hd Q ε h p x w η a β α)
  linarith only [h₁,h₂,he,hn,hr]

variable (v : ℂ)
local notation "n₄" => (P4cx.degree hd Q ε h p x w)
local notation "m₄" => (marksC hd Q ε h p x w)
local notation "u₄" => (Budget.unpaid hd Q ε h p x w)
local notation "M₄" => (mass hd Q ε h p x v w η a)
local notation "j₄" => (Budget.joint m₄ u₄)

/-- First-power estimates are needed only on the exceptional family
chosen here. The complement retains the grouped logarithms. -/
def JointBuckets : Prop :=
  ∃ X : Fin (x.t+1) → ℝ, (∀ i, 0 ≤ X i) ∧ ∃ S : Finset G₄,
    (∑ γ ∈ S, 4 ^ n₄ γ * M₄ (D₁ + X) γ) ≤ B₄ / 16 ∧
    ∃ b : G₄ → Fin (x.t+1), (∀ c, b c ∈ fp hd Q ε h p x w c.1) ∧
      2 * (∑ i, X i) + j₄ b (M₄ (D₁ + X)) (univ \ S) ≤
        B₄ / 2 + 2 * Real.log (D0.base0 hd ε h)

theorem joint_buckets_of_activity (hx : OK (L₀).K ε p x) (hw : x.P.live w)
    (h3 : P16K2.T3 hd ε h) (X : Fin (x.t+1) → ℝ) (hX : ∀ i, 0 ≤ X i)
    (S : Finset G₄) (hfirst : Budget.FirstCovered hd Q ε h p x w S)
    (hcharge : (∑ γ ∈ S, 4 ^ n₄ γ * M₄ (D₁ + X) γ) ≤ B₄ / 16)
    (hsite : (∑ i, X i) ≤ 3 * B₄ / 16 + Real.log (D0.base0 hd ε h))
    (hr : Budget.regular hd Q ε h p x w η a v (D₁ + X) S ≤ 20 * t₄ * E₄) :
    JointBuckets hd Q ε h p x w η a β α v := by
  let b := Packing.lastSite hd Q ε h p x w
  refine ⟨X,hX,S,hcharge,b,Packing.lastSite_mem hd Q ε h p x w,?_⟩
  have hj := (Budget.joint_at_activity hd Q ε h p x w η a v (D₁ + X) S hx hw hfirst b).trans
    (mul_le_mul_of_nonneg_left hr (sq_nonneg _))
  have he := score_nn hd Q ε h p x w η a β α
  linarith only [hj,hsite,mul_le_mul_of_nonneg_right (Budget.rate hd ε h h3) he]

theorem after_joint_buckets (hx : OK (L₀).K ε p x) (hw : x.P.live w)
    (hj : JointBuckets hd Q ε h p x w η a β α v) :
    JointAfterStops hd Q ε h p x v w η a β α := by
  obtain ⟨X,hX,S,hcharge,b,hb,hreg⟩ := hj
  refine ⟨X,hX,b,hb,?_⟩
  have hh := Budget.joint_bound hd Q ε h p x w η a v (D₁ + X) S hx hw b
  linarith only [hh,hcharge,hreg]

def BucketEstimates : Prop :=
  ∀ b : Word d x.t, x.P.live b → maskBare x.P x.n x.T b ≠ 0 →
    ∀ y : D6.Sample L₀ p x, y.1 ∈ indepSets x.P.G x.P.S → ∀ A : D7.Cover L₀ p x,
      (FreeSite (L₀).block.g x b → GasBuckets hd Q ε h p x b y A β α) ∧
      (∀ v ∈ InterpLog.tube (L₀).K.rv, JointBuckets hd Q ε h p x b y A β α v)

theorem norm_of_buckets (hx : OK (L₀).K ε p x) (h3 : P16K2.T3 hd ε h)
    (hcap : D0.tube hd ε h ≤ Issuer.cap hd ε h)
    (hf : Funding hd Q ε h β α) (he : BucketEstimates hd Q ε h p x β α) :
    NormCoreInterior hd Q ε h p x := by
  refine normCoreInterior_of_funding_cx hd Q ε h p x hx h3 (policyCaps_of_cap hd ε h hcap)
    (deficit_of_cap hd Q ε h p x hx hcap) β α hf ?_ ?_
  · intro b hb hm hfree y hy A
    exact after_gas_buckets hd Q ε h p x b y A β α hx hb h3 ((he b hb hm y hy A).1 hfree)
  · intro v hv b hb hm y hy A
    exact after_joint_buckets hd Q ε h p x b y A β α v hx hb ((he b hb hm y hy A).2 v hv)

/-- The null redraw extension allows us to restrict every component
estimate to the conditional spin support, even though NormAt has no
restriction on the second spin. -/
def LegalEstimates : Prop :=
  ∀ b : Word d x.t, x.P.live b → maskBare x.P x.n x.T b ≠ 0 →
    ∀ y : D6.Sample L₀ p x, y.1 ∈ indepSets x.P.G x.P.S →
    legal hd Q ε h p x (Score.view hd Q ε h p x y) → ∀ A : D7.Cover L₀ p x,
      (FreeSite (L₀).block.g x b → GasBuckets hd Q ε h p x b y A β α) ∧
      (∀ v ∈ InterpLog.tube (L₀).K.rv, JointBuckets hd Q ε h p x b y A β α v)

theorem norm_of_legal_buckets (hx : OK (L₀).K ε p x) (h3 : P16K2.T3 hd ε h)
    (hcap : D0.tube hd ε h ≤ Issuer.cap hd ε h)
    (hf : Funding hd Q ε h β α) (he : LegalEstimates hd Q ε h p x β α) :
    NormCoreInterior hd Q ε h p x := by
  intro ht hn _ u _ hu z _ hz v hv
  have ht' : 1 ≤ x.t := by omega
  let g := reserve hd Q ε h p x β α
  let f := enriched hd Q ε h p x g
  let r := if Free hd Q ε h x then rPred hd Q ε h p x else 0
  have hnn := enriched_nn hd Q ε h p x g
  refine Redraw.extend_core hd Q ε h p x u z v f r hx ht hn hnn
    (enriched_paid hd Q ε h p x g ht') ?_
  intro b hb hm y hy hl A t
  obtain ⟨ho,hj⟩ := he b hb hm y hy hl A
  refine normAt_of_pieces hd Q ε h p x f r u z v b y A t hx ht hn hb hm hy ?_ ?_
    (required_of_prices hd Q ε h p x f u z v b y A t hx hb h3 hu hz
      (static_le_enriched hd Q ε h p x b y A g)
      (funded_joint hd Q ε h p x v b y A β α hf ht' hb
        (after_joint_buckets hd Q ε h p x b y A β α v hx hb (hj v hv))))
  · by_cases hfree : FreeSite (L₀).block.g x b
    · exact gas_of_grouped hd Q ε h p x f u z v b y A t hx hb hu hz
        (funded_gas hd Q ε h p x b y A β α hf ht' hb
          (after_gas_buckets hd Q ε h p x b y A β α hx hb h3 (ho hfree)))
    exact gas_of_prices hd Q ε h p x f u z v b y A t hx hb hu hz
      (dense hd Q ε h p x f u z v b y A t hnn hfree).1
  unfold r
  split
  next hfree =>
    obtain ⟨c,_,_,hcf⟩ := hfree
    have ht'' : (L₀).block.g + 1 < x.t := by
      have := room_of_free x c hcf
      omega
    exact forecast_of_deficit hd Q ε h p x u z v b y A t g hx (policyCaps_of_cap hd ε h hcap)
      ht'' hb hm hu hz (deficit_of_cap hd Q ε h p x hx hcap ht'' u hu z hz v hv b hb hm y hy A t)
  next hfree =>
    exact (dense hd Q ε h p x f u z v b y A t hnn (fun h => hfree ⟨b,hb,hm,h⟩)).2

theorem norm_of_legal_estimates (hx : OK (L₀).K ε p x) (h3 : P16K2.T3 hd ε h)
    (hcap : D0.tube hd ε h ≤ Issuer.cap hd ε h)
    (hm : D0.markLoss hd ≤ altAgy.ShiftedN15.δcapSh hd)
    (hn : ⌈4 * altAgy.ShiftedN15.Cg_sh hd / altAgy.ShiftedN15.κ_sh hd⌉₊ + 1 ≤
      D0.stopSlope hd)
    (he : ∀ β α, Funding hd Q ε h β α → LegalEstimates hd Q ε h p x β α) :
    NormCoreInterior hd Q ε h p x := by
  obtain ⟨β,α,hf⟩ := funding_exists hd Q ε h (Truth.Split.shiftCaps hd hm hn)
  exact norm_of_legal_buckets hd Q ε h p x β α hx h3 hcap hf (he β α hf)

end Buckets

namespace Pair

local notation "D₅" => (fee hd Q ε h p x α w η)
local notation "H₅" => (Sum.elim D₅ (fun _ : D8.Dart x => (0 : ℝ)))
local notation "χ₅" => (KBDTol.χ (D0.tolerance hd ε h))
local notation "T₅" => (correction hd Q ε h p x β)
local notation "R₅" => (both hd Q ε h p x β)
local notation "F₅" => (enriched hd Q ε h p x R₅)
local notation "E₅" => (scoreEOf hd Q ε h p x F₅ w η a)
local notation "B₅" => (χ₅ * E₅)

def Optional : Prop :=
  ∃ X : Site' x → ℝ, (∀ i, 0 ≤ X i) ∧
    ∃ k : CutOptComp hd Q ε h p x w → Site' x, (∀ c, k c ∈ V2CX.sites hd Q ε h p x w c) ∧
      SCCube.b20C (δK hd ε h) * predictableSq hd Q ε h p x w η a + (∑ i, X i) +
        ∑ i, Real.log (1 + errorsAt hd Q ε h p x w η a (H₅ + X) k i) ≤ B₅ / 16

def Joint (v : ℂ) : Prop :=
  ∃ X : Fin (x.t+1) → ℝ, (∀ i, 0 ≤ X i) ∧
    ∃ b : Comp hd Q ε h p x w → Fin (x.t+1), (∀ c, b c ∈ fp hd Q ε h p x w c.1) ∧
      2 * ((∑ i, X i) + 2 * ∑ i, extra hd Q ε h p x v w η a (D₅ + X) b i) +
        (∑ j, Real.log (1 + markedAt hd Q ε h p x v w η a (D₅ + X) j ^ 2)) ≤
          7 * B₅ / 8 + 2 * Real.log (D0.base0 hd ε h)

theorem optional_prices (hp : (∑ i, D₅ i) ≤ B₅ / 16)
    (ho : Optional hd Q ε h p x w η a β α) :
    GroupedPrices hd Q ε h p x F₅ w η a := by
  obtain ⟨X,hX,k,hk,hs⟩ := ho
  have hn (i : Site' x) : 0 ≤ H₅ i := by
    cases i with
    | inl j => exact fee_nn hd Q ε h p x α w η j
    | inr j => exact le_rfl
  refine ⟨H₅ + X,fun i => add_nonneg (hn i) (hX i),k,hk,?_⟩
  have he : ∑ i, (H₅ + X) i = (∑ i, D₅ i) + ∑ i, X i := by
    rw [show ∑ i, (H₅ + X) i = (∑ i, H₅ i) + ∑ i, X i from sum_add_distrib]
    simp only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,sum_const_zero,add_zero]
  rw [he]
  linarith only [hs,hp]

theorem joint_prices (v : ℂ) (hp : (∑ i, D₅ i) ≤ B₅ / 16)
    (hj : Joint hd Q ε h p x w η a β α v) :
    JointPrices hd Q ε h p x F₅ v w η a := by
  obtain ⟨X,hX,b,hb,hs⟩ := hj
  refine ⟨D₅ + X,fun i => add_nonneg (fee_nn hd Q ε h p x α w η i) (hX i),b,hb,?_⟩
  rw [show ∑ i, (D₅ + X) i = (∑ i, D₅ i) + ∑ i, X i from sum_add_distrib]
  linarith only [hs,hp]

def Estimates : Prop :=
  ∀ b : Word d x.t, x.P.live b → maskBare x.P x.n x.T b ≠ 0 →
    ∀ y : D6.Sample L₀ p x, y.1 ∈ indepSets x.P.G x.P.S →
    legal hd Q ε h p x (Score.view hd Q ε h p x y) → ∀ A : D7.Cover L₀ p x,
      (FreeSite (L₀).block.g x b → Optional hd Q ε h p x b y A β α) ∧
      (∀ v ∈ InterpLog.tube (L₀).K.rv, Joint hd Q ε h p x b y A β α v)

/-- A single choice of calibration suffices for both estimates. -/
theorem norm_at_scale (hx : OK (L₀).K ε p x) (h3 : P16K2.T3 hd ε h)
    (hcap : D0.tube hd ε h ≤ Issuer.cap hd ε h) (hc : ShiftCaps hd)
    {b s : ℝ} (hb : 0 < b) (hs : Calibrated hd Q ε h (b / 2) s)
    (hp : 1 ≤ x.t → Paid hd Q ε h p x (correction hd Q ε h p x b))
    (he' : Estimates hd Q ε h p x b s) :
    NormCoreInterior hd Q ε h p x := by
  intro ht hn _ u _ hu z _ hz v hv
  have ht' : 1 ≤ x.t := by omega
  let g := both hd Q ε h p x b
  let f := enriched hd Q ε h p x g
  let r := if Free hd Q ε h x then rPred hd Q ε h p x else 0
  have hnn := enriched_nn hd Q ε h p x g
  refine Redraw.extend_core hd Q ε h p x u z v f r hx ht hn hnn
    (enriched_paid hd Q ε h p x g ht') ?_
  intro c hw hm y hy hl A t
  obtain ⟨ho,hj⟩ := he' c hw hm y hy hl A
  have hb' := fee_budget hd Q ε h p x b s c y A hc hb.le (hp ht') hs
    (x.P.sdl_bareLive_of_live c hw) hy
  refine normAt_of_pieces hd Q ε h p x f r u z v c y A t hx ht hn hw hm hy ?_ ?_
    (required_of_prices hd Q ε h p x f u z v c y A t hx hw h3 hu hz
      (static_le_enriched hd Q ε h p x c y A g)
      (joint_prices hd Q ε h p x c y A b s v hb' (hj v hv)))
  · by_cases hfree : FreeSite (L₀).block.g x c
    · exact gas_of_grouped hd Q ε h p x f u z v c y A t hx hw hu hz
        (optional_prices hd Q ε h p x c y A b s hb' (ho hfree))
    exact gas_of_prices hd Q ε h p x f u z v c y A t hx hw hu hz
      (dense hd Q ε h p x f u z v c y A t hnn hfree).1
  unfold r
  split
  next hfree =>
    obtain ⟨b',_,_,hcf⟩ := hfree
    have ht'' : (L₀).block.g + 1 < x.t := by
      have := room_of_free x b' hcf
      omega
    exact forecast_of_deficit hd Q ε h p x u z v c y A t g hx (policyCaps_of_cap hd ε h hcap)
      ht'' hw hm hu hz (deficit_of_cap hd Q ε h p x hx hcap ht'' u hu z hz v hv c hw hm y hy A t)
  next hfree =>
    exact (dense hd Q ε h p x f u z v c y A t hnn (fun h => hfree ⟨c,hw,hm,h⟩)).2


/-- Assembly with a common two-marginal score. The rate can be chosen
before the instance. The prices at supported sites have uniform gap
decay, and a gate mismatch only affects its own issuer. -/
theorem norm_of_estimates (hx : OK (L₀).K ε p x) (h3 : P16K2.T3 hd ε h)
    (hcap : D0.tube hd ε h ≤ Issuer.cap hd ε h) (hc : ShiftCaps hd)
    (he : ∀ b s, 0 < b → Calibrated hd Q ε h (b / 2) s →
      (∀ (p' : Par) (y : Instc d), 1 ≤ y.t →
        Paid hd Q ε h p' y (correction hd Q ε h p' y b)) →
      Estimates hd Q ε h p x b s) :
    NormCoreInterior hd Q ε h p x := by
  obtain ⟨b,hb,hp⟩ := correction_exists hd Q ε h hc
  obtain ⟨s,hs⟩ := calibrate hd Q ε h (b/2) (by positivity)
  exact norm_at_scale hd Q ε h p x hx h3 hcap hc hb hs (hp p x) (he b s hb hs hp)

local notation "U₅" => (u4EOptComps hd Q ε h p x w)
local notation "C₅" => (shortOrMultiOptComps hd Q ε h p x w)
local notation "q₅" => (D0.tube hd ε h / Exists.choose (D0.activity hd ε h))
local notation "t₅" => (1 + KBDTol.ξ30 (D0.tolerance hd ε h))
local notation "M₅" => (Split.discounted (V2CX.sites hd Q ε h p x w)
  (atRadius hd Q ε h p x w η a) (δK hd ε h))

/-- Only the U4E and short/multiple families remain here. In
particular, the first-order price is independent of the extra discount. -/
def heavyLog (H : Site' x → ℝ) : ℝ :=
  (∑ c ∈ U₅, Real.log (1 + M₅ H c)) + ∑ c ∈ C₅, Real.log (1 + M₅ H c)

def Heavy : Prop :=
  ∃ X : Site' x → ℝ, (∀ i, 0 ≤ X i) ∧
    (∑ i, X i) + heavyLog hd Q ε h p x w η a (H₅ + X) ≤ 15 * B₅ / 256

lemma split_error (H : Site' x → ℝ) :
    errorLog hd Q ε h p x w η a H =
      Budget.singleLog hd Q ε h p x w η a H + heavyLog hd Q ε h p x w η a H := by
  have hp := optComp_sum_partition hd Q ε h p x w (fun c => Real.log (1 + M₅ H c))
  rw [← sum_sdiff (subset_univ (predOptComps hd Q ε h p x w))] at hp
  unfold errorLog Budget.singleLog heavyLog
  linarith only [hp]

lemma score_nonneg : 0 ≤ E₅ :=
  zero_le_one.trans (scoreB26_ge_one _ _ _ _
    (fun b _ _ A => enriched_nn hd Q ε h p x R₅ b A _)
    (obstacle_ge hd ε) w η a)

theorem heavy_of_activity (hx : OK (L₀).K ε p x) (hw : x.P.live w)
    (h3 : P16K2.T3 hd ε h)
    (X : Site' x → ℝ) (hX : ∀ i, 0 ≤ X i) (hc : (∑ i, X i) ≤ B₅ / 128)
    (hr : Budget.heavyRef hd Q ε h p x w η a (H₅ + X) ≤ 8 * t₅ * E₅) :
    Heavy hd Q ε h p x w η a β α := by
  refine ⟨X,hX,?_⟩
  have hq := Budget.error_shrink hd Q ε h p x w η a (H₅ + X) hx hw
  rw [split_error] at hq
  have he := score_nonneg hd Q ε h p x w η a β
  linarith only [hc,hq,mul_le_mul_of_nonneg_left hr (sq_nonneg q₅),
    mul_le_mul_of_nonneg_right (Budget.rate hd ε h h3) he,
    mul_nonneg (D0.tolerance_pos hd ε h).1.le he]

theorem optional_of_heavy (hx : OK (L₀).K ε p x) (hw : x.P.live w)
    (hcap : r₀ ≤ Issuer.cap hd ε h) (hpred : r₀ ≤ Predictable.cap hd ε h)
    (hfree : FreeSite (L₀).block.g x w) (hh : Heavy hd Q ε h p x w η a β α) :
    Optional hd Q ε h p x w η a β α := by
  obtain ⟨X,hX,hr⟩ := hh
  choose k hk using V2CX.occupied hd Q ε h p x w
  refine ⟨X,hX,k,hk,?_⟩
  have ht : (L₀).block.g + 1 < x.t := by
    have := room_of_free x w hfree
    omega
  have hn (i : Site' x) : 0 ≤ H₅ i := by
    cases i with
    | inl j => exact fee_nn hd Q ε h p x α w η j
    | inr j => exact le_rfl
  have hp := Terminal.first_order hd Q ε h p x w η a (H₅ + X) R₅ hcap hpred hx ht hw
    (fun i => add_nonneg (hn i) (hX i))
  have he := Budget.grouped_le hd Q ε h p x w η a (H₅ + X) k
  rw [split_error] at he
  linarith only [hr,hp,he]

/-- Exceptional components such as initial walls can be paid once at
first power. The remaining regular family uses the two retained powers
of the activity ratio. The fee is already paid outside this test. -/
theorem joint_of_activity (v : ℂ) (hx : OK (L₀).K ε p x) (hw : x.P.live w)
    (h3 : P16K2.T3 hd ε h) (X : Fin (x.t+1) → ℝ) (hX : ∀ i, 0 ≤ X i)
    (S : Finset (Comp hd Q ε h p x w)) (hfirst : Budget.FirstCovered hd Q ε h p x w S)
    (hc : (∑ i, X i) ≤ 3 * B₅ / 16 + Real.log (D0.base0 hd ε h))
    (he : (∑ c ∈ S, 4 ^ P4cx.degree hd Q ε h p x w c *
      mass hd Q ε h p x v w η a (D₅ + X) c) ≤ B₅ / 16)
    (hr : Budget.regular hd Q ε h p x w η a v (D₅ + X) S ≤ 20 * t₅ * E₅) :
    Joint hd Q ε h p x w η a β α v := by
  let b := Packing.lastSite hd Q ε h p x w
  refine ⟨X,hX,b,Packing.lastSite_mem hd Q ε h p x w,?_⟩
  have hq := (Budget.joint_at_activity hd Q ε h p x w η a v (D₅ + X) S hx hw hfirst b).trans
    (mul_le_mul_of_nonneg_left hr (sq_nonneg _))
  have hj := Budget.joint_bound hd Q ε h p x w η a v (D₅ + X) S hx hw b
  have hn := score_nonneg hd Q ε h p x w η a β
  linarith only [hj,hq,hc,he,mul_le_mul_of_nonneg_right (Budget.rate hd ε h h3) hn]

def HeavyAndJoint : Prop :=
  ∀ b : Word d x.t, x.P.live b → maskBare x.P x.n x.T b ≠ 0 →
    ∀ y : D6.Sample L₀ p x, y.1 ∈ indepSets x.P.G x.P.S →
    legal hd Q ε h p x (Score.view hd Q ε h p x y) → ∀ A : D7.Cover L₀ p x,
      (FreeSite (L₀).block.g x b → Heavy hd Q ε h p x b y A β α) ∧
      (∀ v ∈ InterpLog.tube (L₀).K.rv, Joint hd Q ε h p x b y A β α v)

theorem norm_of_heavy_and_joint (hx : OK (L₀).K ε p x) (h3 : P16K2.T3 hd ε h)
    (hcap : r₀ ≤ Issuer.cap hd ε h) (hpred : r₀ ≤ Predictable.cap hd ε h)
    (hc : ShiftCaps hd)
    (he : ∀ b s, 0 < b → Calibrated hd Q ε h (b / 2) s →
      (∀ (p' : Par) (y : Instc d), 1 ≤ y.t →
        Paid hd Q ε h p' y (correction hd Q ε h p' y b)) →
      HeavyAndJoint hd Q ε h p x b s) :
    NormCoreInterior hd Q ε h p x := by
  refine norm_of_estimates hd Q ε h p x hx h3 hcap hc ?_
  intro b s hb hs hp c hw hm y hy hl A
  obtain ⟨hh,hj⟩ := he b s hb hs hp c hw hm y hy hl A
  exact ⟨fun hf => optional_of_heavy hd Q ε h p x c y A b s hx hw hcap hpred hf (hh hf),hj⟩

theorem heavy_of_space (hr : 1 ≤ p.R)
    (hspace : (P3acx.space x w (L₀).block.g).card < 2 * ((L₀).block.g + 1)) :
    Heavy hd Q ε h p x w η a β α := by
  refine ⟨0,fun _ => le_rfl,?_⟩
  simp only [heavyLog, P3acx.links_empty hd Q ε h p x w hr hspace,
    P3acx.short_empty hd Q ε h p x w hr hspace, Pi.zero_apply, sum_const_zero, sum_empty, add_zero]
  have hn := score_nonneg hd Q ε h p x w η a β
  have hc := (D0.tolerance_pos hd ε h).1
  positivity

theorem heavy_short (hr : 1 ≤ p.R) (ht : x.t < 3 * ((L₀).block.g + 1)) :
    Heavy hd Q ε h p x w η a β α :=
  heavy_of_space hd Q ε h p x w η a β α hr (P3acx.space_small hd Q ε h x w 2 (by decide) ht)

local notation "O₆" => (Dual.optional hd Q ε h p x w η a H₅)
local notation "R₆" => (Dual.required hd Q ε h p x w η a)

theorem heavy_iff :
    Heavy hd Q ε h p x w η a β α ↔
      ∀ P, (O₆).Feasible P → (O₆).value P ≤ 15 * B₅ / 256 := by
  rw [← Dual.Gas.budget_iff]
  simp_rw [Dual.optional_price]
  rfl

theorem joint_iff (v : ℂ) :
    Joint hd Q ε h p x w η a β α v ↔
      ∃ b : Comp hd Q ε h p x w → Fin (x.t+1), (∀ c, b c ∈ fp hd Q ε h p x w c.1) ∧
        ∀ P, (R₆ v D₅ b).Feasible P →
          (R₆ v D₅ b).value P ≤ 7 * B₅ / 8 + 2 * Real.log (D0.base0 hd ε h) := by
  simp_rw [← Dual.Gas.budget_iff, Dual.required_price]
  constructor
  · rintro ⟨X,hX,b,hb,hb'⟩
    exact ⟨b,hb,X,hX,hb'⟩
  rintro ⟨b,hb,X,hX,hb'⟩
  exact ⟨X,hX,b,hb,hb'⟩


/-- The two finite inequalities after fixing a single scale. Optional rows
only need to be checked on words with room for at least two pads. -/
def PackingTests : Prop :=
  ∀ w : Word d x.t, x.P.live w → maskBare x.P x.n x.T w ≠ 0 →
    ∀ η : D6.Sample L₀ p x, η.1 ∈ indepSets x.P.G x.P.S →
      legal hd Q ε h p x (Score.view hd Q ε h p x η) → ∀ a : D7.Cover L₀ p x,
      let D := fee hd Q ε h p x α w η
      let H := Sum.elim D (fun _ : D8.Dart x => (0 : ℝ))
      let B := χ₅ * scoreEOf hd Q ε h p x F₅ w η a
      let A := Dual.optional hd Q ε h p x w η a H
      (FreeSite (L₀).block.g x w → 2 * ((L₀).block.g + 1) ≤ (P3acx.space x w (L₀).block.g).card →
        ∀ P, A.Feasible P → A.value P ≤ 15 * B / 256) ∧
      (∀ v ∈ InterpLog.tube (L₀).K.rv,
        ∃ b : Comp hd Q ε h p x w → Fin (x.t+1), (∀ c, b c ∈ fp hd Q ε h p x w c.1) ∧
          let R := Dual.required hd Q ε h p x w η a v D b
          ∀ P, R.Feasible P → R.value P ≤ 7 * B / 8 + 2 * Real.log (D0.base0 hd ε h))

theorem packing_iff (hr : 1 ≤ p.R) :
    PackingTests hd Q ε h p x β α ↔ HeavyAndJoint hd Q ε h p x β α := by
  constructor
  · intro he c hw hm y hy hl A
    obtain ⟨ho,hj⟩ := he c hw hm y hy hl A
    refine ⟨fun hf => ?_,fun z hz => (joint_iff hd Q ε h p x c y A β α z).mpr (hj z hz)⟩
    rcases lt_or_ge (P3acx.space x c (L₀).block.g).card (2 * ((L₀).block.g + 1)) with hs | hs
    · exact heavy_of_space hd Q ε h p x c y A β α hr hs
    exact (heavy_iff hd Q ε h p x c y A β α).mpr (ho hf hs)
  intro he c hw hm y hy hl A
  obtain ⟨ho,hj⟩ := he c hw hm y hy hl A
  exact ⟨fun hf _ => (heavy_iff hd Q ε h p x c y A β α).mp (ho hf),
    fun z hz => (joint_iff hd Q ε h p x c y A β α z).mp (hj z hz)⟩

theorem norm_of_packing (hx : OK (L₀).K ε p x) (h3 : P16K2.T3 hd ε h)
    (hcap : r₀ ≤ Issuer.cap hd ε h) (hpred : r₀ ≤ Predictable.cap hd ε h)
    (hc : ShiftCaps hd) (hb : 0 < β) (hs : Calibrated hd Q ε h (β / 2) α)
    (hp : 1 ≤ x.t → Paid hd Q ε h p x T₅)
    (he : PackingTests hd Q ε h p x β α) :
    NormCoreInterior hd Q ε h p x := by
  refine norm_at_scale hd Q ε h p x hx h3 hcap hc hb hs hp ?_
  intro c hw hm y hy hl A
  obtain ⟨hh,hj⟩ := (packing_iff hd Q ε h p x β α hx.1).mp he c hw hm y hy hl A
  exact ⟨fun hf => optional_of_heavy hd Q ε h p x c y A β α hx hw hcap hpred hf (hh hf),hj⟩

end Pair
end CritFPTAS.CA1V2J.P16.P16K3.NormCX.Stop
end
