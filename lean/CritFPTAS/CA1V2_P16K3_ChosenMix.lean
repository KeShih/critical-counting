import CritFPTAS.CA1V2_P16K3_RequiredMix
import CritFPTAS.CA1V2_P16K3_Chosen

/-!
The archived records only enter through the sum over time sites.
For the realized components the time and matrix sites are charged separately.
The required input is the paired charge for one signature, after deletion.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.Multi
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words SCProb Predict P16 P16K P16K2 P16K2S
open Classical altAgy altAgy.W2 P16K.P3acx P16K.V2CX NormCX P16K2Skeptic.DartCX
open Principal Principal.Mixed

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

section Charges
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

variable (S : ∀ w : Word d x.t, Finset (CutOptComp hd Q ε h p x w))
local notation "Z₁" => (Mixed.selected hd Q ε h p x S)

/-- The signature estimate can exploit cancellations among placements
before using a positive price system. -/
theorem kbd_of_charges (hS : ∀ w, S w ⊆ shortOrMultiOptComps hd Q ε h p x w)
    (hf : Predict.Nonneg hd Q ε h p x eu)
    (hstatic : ∀ w η a, scoreE hd Q ε h p x w η a ≤ 2 * E₀ w η a)
    (hpaid : 1 ≤ x.t → Paid hd Q ε h p x eu)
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
      ∀ η : H₀, SG η → ∀ a : A₀,
      ∀ u : U3, (∀ j, ‖u j‖ ≤ (L₀).K.ρu) → ∀ z : ℂ, ‖z‖ ≤ Real.exp (L₀).K.ν →
      ∀ θ (ℓ : ℝ), (Z₁ w η a u z).re ≤ ℓ + (τ₀).χ * E₀ w η a / 8 + 1/4 →
      (∀ Y : Finset (Site' x), ‖optionalS hd Q ε h p x w η a u z v θ (univ \ Y)‖ ≤
        Real.exp ((Z₁ w η a u z).re + (τ₀).χ * E₀ w η a / 8) * Real.exp (δ₀ * Y.card)) →
      ∀ D : Witness.Sig (permBare x.P w), Copies.charge hd Q ε h p x w η a u z v θ D ≤
        2 * Real.exp (2 * ℓ + 2 * (τ₀).χ * E₀ w η a)) :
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
    exact joint ht' hn' v hv w hw hmask η hy a u hu z hz θ _
      ((hpolicy η a v).2 w hw hmask hy)
      (gas ht' hn' w hw hmask η hy a u hu z hz v θ) σ
  · exact kbd_zero_mask hd Q ε h p x hx fun w hw => by_contra fun he => hm ⟨w, hw, he⟩

end Charges

variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d) (hx : OK (plan hd Q ε h).K ε p x)
local notation "L₀" => (plan hd Q ε h)
local notation "χ₀" => (KBDTol.χ (D0.tolerance hd ε h))
local notation "δ₀" => (δK hd ε h)
local notation "f₀" => (Stop.jointUnits hd Q ε h p x (shifted_mark hd) (shifted_slope hd))
local notation "E₀" => (scoreEOf hd Q ε h p x f₀)
local notation "W₀" => (Word d x.t)
local notation "H₀" => (D6.Sample L₀ p x)
local notation "A₀" => (D7.Cover L₀ p x)
local notation "D₀" => (discard hd Q ε h p x)
local notation "M₀" => (Signal.divisor hd Q ε h p x)
local notation "C₀" => (Inward.selected hd Q ε h p x Arrow.wired)
local notation "r₀" => (issueRate hd ε h)

variable (q : ℝ)

def commonRate : ℝ :=
  min r₀ (min (χ₀ / (64 * (1 + 2 / (q - 1)^2))) (χ₀ / (64 * SCCube.b20C δ₀)))

def timeRate : ℝ :=
  min (commonRate hd ε h q / 2) (r₀ / ((D0.gap d (D0.small hd ε) : ℝ) + 1)^2)

theorem commonRate_pos : 0 < commonRate hd ε h q := by
  have hχ : 0 < χ₀ := (D0.tolerance_pos hd ε h).1
  have hc := P16K2.b20C_pos _ (δK_pos hd ε h)
  unfold commonRate
  refine lt_min (issueRate_pos hd ε h) (lt_min ?_ ?_) <;> positivity

theorem timeRate_pos : 0 < timeRate hd ε h q := by
  have hR := commonRate_pos hd ε h q
  have hr := issueRate_pos hd ε h
  unfold timeRate
  positivity

def timeSq (w : W₀) (η : H₀) (G : Finset (Finset (CanonPart d x.t))) : ℝ :=
  ∑ i, Arrow.psiLoad hd Q ε h x G (Arrow.major hd Q ε h p x w η (M₀ w η)) q (Sum.inl i) ^ 2

def dartSq (w : W₀) (η : H₀) : ℝ :=
  ∑ i, Arrow.psiLoad hd Q ε h x (blocks hd Q ε h p x w)
    (Arrow.major hd Q ε h p x w η (M₀ w η)) q (Sum.inr i) ^ 2

local notation "T₁" => (timeSq hd Q ε h p x q)
local notation "V₁" => (actual hd Q ε h p x q)
local notation "R₁" => (commonRate hd ε h q)
local notation "R₂" => (timeRate hd ε h q)
local notation "Z₁" => (Mixed.selected hd Q ε h p x (retained hd Q ε h p x D₀))

/- Empty permanent obstacles only need a bound on time sites. -/
include hx in
theorem empty_time_le (hq : 1 ≤ q) (w : W₀) (η : H₀) (a : A₀) :
    (∑ i : Fin (x.t+1), Inward.load hd Q ε h p x Arrow.wired w η a i.val ^ 2) ≤
      (((L₀).block.g : ℝ)+1)^2 * T₁ w η (Inward.archived L₀ p x w) := by
  refine (Inward.squares_le hd Q ε h p x Arrow.wired hx.1 w η a).trans
    (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
  unfold Inward.timeSquare timeSq
  refine sum_le_sum fun i _ => pow_le_pow_left₀ ?_ ?_ 2
  · have := D0.tube_pos hd ε h
    exact sum_nonneg fun _ _ => by unfold Inward.rawCost; positivity
  · have hm := Signal.divisor_pos hd Q ε h p x w η
    refine Arrow.charge_at hd Q ε h x (Inward.archived L₀ p x w)
      (Arrow.major hd Q ε h p x w η (M₀ w η)) q _ _
      (fun z : Inward.Tag d x.t => Arrow.records L₀ p z.2)
      (Arrow.major_nonneg hd Q ε h p x w η _ hm) hq ?_ (Sum.inl i) ?_ ?_ ?_
    · exact fun _ hz _ hz' => Inward.records_inj hd Q ε h p x w hx
        (mem_filter.mp hz).1 (mem_filter.mp hz').1
    · exact fun z hz => mem_image.mpr
        ⟨z,mem_filter.mpr ⟨(mem_filter.mp hz).1,(mem_filter.mp hz).2.1⟩,rfl⟩
    · intro z hz
      rw [Arrow.extended_union]
      exact Arrow.footprint_inl L₀ x _ i (mem_filter.mp hz).2.2
    · intro z hz
      have hs := (mem_filter.mp hz).1
      have hz' := (Inward.mem_universe L₀ p x w z).mp hs
      have hn := Inward.records_nodup hd Q ε h p x w hx z hs
      rw [Arrow.major_clean hd Q ε h p x w η _ z.2 hn hz'.unmarked]
      exact Arrow.raw_le_radial hd Q ε h p x w η a _ hn hz'.terminal
        (Inward.raw_le hd Q ε h p x w η a hx.1 hz')

/-- The constants are chosen before the instance, including the loss
for changing from a time-site square to the issuing-site square. -/
theorem rates {T D Z E : ℝ} (hE : 0 ≤ E) (hZ : Z ≤ 2 * E)
    (ht : T ≤ R₂ * E) (hdart : D ≤ R₁ / 4 * Z) :
    T + D ≤ r₀ * E ∧
    (1 + 2 / (q - 1)^2) * (T + D) ≤ χ₀ * E / 64 ∧
    SCCube.b20C δ₀ * (T + D) ≤ χ₀ * E / 64 := by
  have hR : 0 < R₁ := commonRate_pos hd ε h q
  have ht' := ht.trans
    (mul_le_mul_of_nonneg_right (show R₂ ≤ R₁ / 2 from min_le_left _ _) hE)
  have hd' := hdart.trans (mul_le_mul_of_nonneg_left hZ (by positivity))
  have htd : T + D ≤ R₁ * E := (add_le_add ht' hd').trans_eq (by ring)
  have bound (c : ℝ) (hc : 0 < c) (hr : R₁ ≤ χ₀ / (64 * c)) :
      c * (T + D) ≤ χ₀ * E / 64 := by
    have he := (le_div_iff₀ (by positivity : (0 : ℝ) < 64 * c)).mp hr
    have hc' : c * R₁ ≤ χ₀ / 64 := by linarith only [he]
    refine (mul_le_mul_of_nonneg_left htd hc.le).trans ?_
    rw [← mul_assoc]
    exact (mul_le_mul_of_nonneg_right hc' hE).trans_eq (by ring)
  unfold commonRate at *
  exact ⟨htd.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hE),
    bound _ (by positivity) ((min_le_right _ _).trans (min_le_left _ _)),
    bound _ (P16K2.b20C_pos _ (δK_pos hd ε h)) ((min_le_right _ _).trans (min_le_right _ _))⟩

include hx in
theorem body_chosen (hq : 1 < q)
    (time : (L₀).block.g + 1 < x.t → x.t < x.P.S.card →
      ∀ w : W₀, Good x w → ∀ η : H₀, SampleGood hd Q ε h p x η → ∀ a : A₀,
        T₁ w η (blocks hd Q ε h p x w) ≤ R₂ * E₀ w η a ∧
        T₁ w η (Inward.archived L₀ p x w) ≤ R₂ * E₀ w η a)
    (dart : (L₀).block.g + 1 < x.t → x.t < x.P.S.card →
      ∀ w : W₀, x.P.live w → ∀ η : H₀, SampleGood hd Q ε h p x η →
        dartSq hd Q ε h p x q w η ≤ R₁ / 4 * graphZ x w)
    (joint : (L₀).block.g < x.t → x.t < x.P.S.card →
      ∀ v ∈ InterpLog.tube (L₀).K.rv,
      ∀ w : W₀, x.P.live w → maskBare x.P x.n x.T w ≠ 0 →
      ∀ η : H₀, SampleGood hd Q ε h p x η → ∀ a : A₀,
      ∀ u : U3, (∀ j, ‖u j‖ ≤ (L₀).K.ρu) → ∀ z : ℂ, ‖z‖ ≤ Real.exp (L₀).K.ν →
      ∀ θ (ℓ : ℝ), (Z₁ w η a u z).re ≤ ℓ + χ₀ * E₀ w η a / 8 + 1/4 →
      (∀ Y : Finset (Site' x), ‖optionalS hd Q ε h p x w η a u z v θ (univ \ Y)‖ ≤
        Real.exp ((Z₁ w η a u z).re + χ₀ * E₀ w η a / 8) * Real.exp (δ₀ * Y.card)) →
      ∀ D : Witness.Sig (permBare x.P w), Copies.charge hd Q ε h p x w η a u z v θ D ≤
        2 * Real.exp (2 * ℓ + 2 * χ₀ * E₀ w η a)) :
    KBDBody hd x.P Q (make hd Q ε h p x).kit.model.base.phiAt
      (L₀).K.ρu (L₀).K.ν (L₀).K.rv (L₀).K.CB x.n x.T := by
  have hn := Stop.jointUnits_nonneg hd Q ε h p x (shifted_mark hd) (shifted_slope hd)
  have hs := Stop.static_le_jointUnits hd Q ε h p x (shifted_mark hd) (shifted_slope hd)
  have hp := Stop.jointUnits_paid hd Q ε h p x (shifted_mark hd) (shifted_slope hd)
  have hE (w : W₀) (η : H₀) (a : A₀) : 0 ≤ E₀ w η a :=
    nonneg_of_mul_nonneg_right ((P4R.scoreE_nonneg hd Q ε h p x w η a).trans (hs w η a))
      (by norm_num : (0 : ℝ) < 2)
  have present (ht : (L₀).block.g + 1 < x.t) (hc : x.t < x.P.S.card)
      (w : W₀) (hw : x.P.live w) (hm : maskBare x.P x.n x.T w ≠ 0)
      (η : H₀) (hy : SampleGood hd Q ε h p x η) (a : A₀) :
      V₁ w η ≤ r₀ * E₀ w η a ∧
      (1 + 2 / (q - 1)^2) * V₁ w η ≤ χ₀ * E₀ w η a / 64 ∧
      SCCube.b20C δ₀ * V₁ w η ≤ χ₀ * E₀ w η a / 64 := by
    have hb := x.P.sdl_bareLive_of_live w hw
    have hZ : graphZ x w ≤ scoreE hd Q ε h p x w η a :=
      altAgyR2.zN5_le_scoreB26 hd Q ε h p x w hb η a
    rw [actual,Arrow.psi,Fintype.sum_sum_type]
    exact rates hd ε h q (hE w η a) (hZ.trans (hs w η a))
      (time ht hc w ⟨hb,hm⟩ η hy a).1 (dart ht hc w hw η hy)
  refine kbd_of_charges hd Q ε h p x f₀ (retained hd Q ε h p x D₀)
    (retained_subset hd Q ε h p x D₀) hn hs hp (NormCX.forecast_caps_twice hd ε h) hx
    ?_ ?_ joint
  · intro _ hc hr u _ hu z _ hz η hy a
    obtain ⟨y,_,_,hy'⟩ := hr
    have hl := space_le x y ((by decide : 1 ≤ 2).trans (Inward.padded hd Q ε h))
    have ht : (L₀).block.g + 1 < x.t := by omega
    rw [selected_eq]
    refine Inward.residual hd Q ε h p x Arrow.wired f₀ hx wired_invariant hn u hu z hz η a ?_ ?_
    · intro w hw
      refine (empty_time_le hd Q ε h p x hx q hq.le w η a).trans ?_
      refine (mul_le_mul_of_nonneg_left (time ht hc w hw η hy a).2 (sq_nonneg _)).trans ?_
      have hrt : R₂ ≤ r₀ / (((L₀).block.g : ℝ) + 1)^2 := min_le_right _ _
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right ((le_div_iff₀' (by positivity)).mp hrt) (hE w η a)
    · intro w hw hm
      exact (actual_le hd Q ε h p x hx q hq.le w η a).trans (present ht hc w hw hm η hy a).1
  · intro _ hc w hw hm η hy a
    refine deletions hd Q ε h p x f₀ D₀ w η a hn hx hw (hs w η a) ?_
    intro hf
    have := room_of_free x w hf
    obtain ⟨_,h₁,h₂⟩ := present (by omega) hc w hw hm η hy a
    exact tests_of_psi hd Q ε h p x w η a q hx hw hy hf hq h₁ h₂


/-- Quantify the tilt before the quadrature and all instance data. -/
theorem kbdGoal_of_chosen (inputs : ∀ {d : ℕ} (hd : 2 ≤ d) (ε : ℝ) (h : 0 < ε),
    ∃ q : ℝ, 1 < q ∧ ∀ {m : ℕ} (Q : Quadrature d m) (p : Par) (x : Instc d),
      let L := plan hd Q ε h
      let f := Stop.jointUnits hd Q ε h p x (shifted_mark hd) (shifted_slope hd)
      let E := scoreEOf hd Q ε h p x f
      let S := retained hd Q ε h p x (discard hd Q ε h p x)
      let Z := Mixed.selected hd Q ε h p x S
      let χ := KBDTol.χ (D0.tolerance hd ε h)
      OK L.K ε p x →
      (L.block.g + 1 < x.t → x.t < x.P.S.card →
       ∀ w : Word d x.t, Good x w → ∀ η, SampleGood hd Q ε h p x η → ∀ a,
         timeSq hd Q ε h p x q w η (blocks hd Q ε h p x w) ≤ timeRate hd ε h q * E w η a ∧
         timeSq hd Q ε h p x q w η (Inward.archived L p x w) ≤ timeRate hd ε h q * E w η a) ∧
      (L.block.g + 1 < x.t → x.t < x.P.S.card →
       ∀ w : Word d x.t, x.P.live w → ∀ η, SampleGood hd Q ε h p x η →
         dartSq hd Q ε h p x q w η ≤ commonRate hd ε h q / 4 * graphZ x w) ∧
      (L.block.g < x.t → x.t < x.P.S.card →
       ∀ v ∈ InterpLog.tube L.K.rv,
       ∀ w : Word d x.t, x.P.live w → maskBare x.P x.n x.T w ≠ 0 →
       ∀ η, SampleGood hd Q ε h p x η → ∀ a,
       ∀ u : U3, (∀ j, ‖u j‖ ≤ L.K.ρu) → ∀ z : ℂ, ‖z‖ ≤ Real.exp L.K.ν →
       ∀ θ (ℓ : ℝ), (Z w η a u z).re ≤ ℓ + χ * E w η a / 8 + 1/4 →
       (∀ Y : Finset (Site' x), ‖optionalS hd Q ε h p x w η a u z v θ (univ \ Y)‖ ≤
         Real.exp ((Z w η a u z).re + χ * E w η a / 8) * Real.exp (δK hd ε h * Y.card)) →
       ∀ D : Witness.Sig (permBare x.P w), Copies.charge hd Q ε h p x w η a u z v θ D ≤
         2 * Real.exp (2 * ℓ + 2 * χ * E w η a))) : KbdGoal := by
  intro d m hd Q ε h p x hx
  obtain ⟨q,hq,hi⟩ := inputs hd ε h
  obtain ⟨time,dart,joint⟩ := hi Q p x hx
  exact body_chosen hd Q ε h p x hx q hq time dart joint

end CritFPTAS.CA1V2J.P16.P16K3.Multi
end
