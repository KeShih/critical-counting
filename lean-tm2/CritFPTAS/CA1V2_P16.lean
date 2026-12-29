import CritFPTAS.CA1V2_P16_Forecast
import CritFPTAS.CA1V2_P16_Quiet
import CritFPTAS.CA1V2_P16_Envelope

/-!
# P16. Conditional square for the D8 occurrence sum

The short horizon, exhausted horizon, empty mask, zero cost and zero
input cases are unconditional. In the remaining regime it suffices
to prove the one-copy estimates in Interior. In that estimate the
sum inside each coefficient is signed and taken over the actual
placement indices. The support in the two copies need not identify
individual placements, histories, or row reads.

* P16_Joint proves posterior Jensen and stationarity under joint
  resampling of orders and priorities at fixed bare slots.
* P16_Copies, P16_Slices and P16_Ties expand the Gram form, restrict
  it to common supports and charge removal of a marked component.
* P16_Marks and P16_Activity bound the simultaneous W9 and free
  priority costs by the intrinsic side powers of an occurrence.
* P16_Predict, P16_Price and P16_Point implement the predictable
  variation test and the specialization of B25 to one point.
* P16_Moment normalizes proposed scores to meet the exponential
  moment bound. P16_Baseline prices the directional forecast.
  P16_Rows constructs a score for both spins directly from P15
  and bounds the windows and the baseline with the same score.
  P16_Static extracts a static forecast occurrence from the
  averaged D8 coefficient and groups all reads of each D6 row.
* P16_Live restricts the signed coefficient estimate to live paths.
  P16_Readers combines the low polynomial and its remainder on a
  placement with matching phases. P16_Sparse selects a common
  tail sample and a supported sparse mask at each reader.
* P16_Connected, P16_Fibre and P16_Quiet recover the directional
  background from signed restrictions and apply B20. P16_Transport
  gives B24 on these coefficients. P16_Peel and P16_Loads reduce
  the budget to two numerical inequalities on these same sums.
* P16_Unmarked eliminates the pins from the signed background.
  P16_Drift and P16_Forecast give a prefix forecast for this sum.
-/
noncomputable section
namespace CritFPTAS.CA1V2J.P16
open AH SCB25 ReadoutAsm CA2 Predict
set_option maxHeartbeats 600000
set_option maxRecDepth 4096

variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
    (p : Par) (x : Instc d)
local notation "L₀" => (plan hd Q ε h)
local notation "M₀" => (make hd Q ε h p x)

def Interior : Prop :=
  (L₀).block.g < x.t → x.t < x.P.S.card →
  (∃ w : Word d x.t, x.P.live w ∧ maskBare x.P x.n x.T w ≠ 0) →
  ∀ u : U3, u ≠ 0 → (∀ j, ‖u j‖ ≤ (L₀).K.ρu) →
  ∀ z : ℂ, z ≠ 0 → ‖z‖ ≤ Real.exp (L₀).K.ν →
  ∀ v ∈ InterpLog.tube (L₀).K.rv,
  ∃ (f : Units hd Q ε h p x) (r : Input hd Q ε h p x),
    LiveCopy hd Q ε h p x (adjust hd Q ε h p x f) r u z v

theorem kbd_of_interior (hx : OK (L₀).K ε p x) (hi : Interior hd Q ε h p x) :
    KBDBody hd x.P Q (M₀).kit.model.base.phiAt
      (L₀).K.ρu (L₀).K.ν (L₀).K.rv (L₀).K.CB x.n x.T := by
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
    obtain ⟨f,r,hs⟩ := hi (lt_of_not_ge ht) (lt_of_not_ge hn) hm u hu' hu z hz' hz v hv
    exact square_of_live hd Q ε h p x hx hu hz hv _ r (adjust_nonneg hd Q ε h p x f)
      (adjust_paid hd Q ε h p x f) hs
  · exact kbd_zero_mask hd Q ε h p x hx fun w hw => by_contra fun he => hm ⟨w,hw,he⟩

local notation "H₀" => (D6.Sample L₀ p x)
local notation "A₀" => (D7.Cover L₀ p x)
local notation "K₀" => (D6.Grid L₀ p x)
local notation "X₀" => (D6.hidden x L₀ p)
local notation "τ₀" => (D0.tolerance hd ε h)
local notation "C₀" => (D0.obstacle hd ε)

/-- The remaining estimates on signed activities. The activity loss
δ may depend on the sample. The common forecast only sees a prefix
and the D6 view. -/
def InteriorLoads : Prop :=
  (L₀).block.g < x.t → x.t < x.P.S.card →
  (∃ w : Word d x.t, x.P.live w ∧ maskBare x.P x.n x.T w ≠ 0) →
  ∀ u : U3, u ≠ 0 → (∀ j, ‖u j‖ ≤ (L₀).K.ρu) →
  ∀ z : ℂ, z ≠ 0 → ‖z‖ ≤ Real.exp (L₀).K.ν →
  ∀ v ∈ InterpLog.tube (L₀).K.rv,
  ∃ (f : Units hd Q ε h p x) (r : Input hd Q ε h p x),
    let g := adjust hd Q ε h p x f
    ∀ w, x.P.live w → maskBare x.P x.n x.T w ≠ 0 →
    ∀ (η : H₀) (a : A₀) (θ : Fin x.t → Fin m), ∃ δ : ℝ, 0 < δ ∧
      Fibre.Loads hd Q ε h p x w η a u z v θ δ
        (linear (play hd Q ε h p x g r (Score.view hd Q ε h p x η) a u z v) w)
        ((τ₀).χ * scoreB26 K₀ x.P X₀ (pay hd Q ε h p x g) C₀ w η a)

theorem kbd_of_loads (hx : OK (L₀).K ε p x) (hl : InteriorLoads hd Q ε h p x) :
    KBDBody hd x.P Q (M₀).kit.model.base.phiAt
      (L₀).K.ρu (L₀).K.ν (L₀).K.rv (L₀).K.CB x.n x.T := by
  apply kbd_of_interior hd Q ε h p x hx
  intro ht hn hm u hu hu' z hz hz' v hv
  obtain ⟨f,r,hr⟩ := hl ht hn hm u hu hu' z hz hz' v hv
  refine ⟨f,r,?_⟩
  intro w hw hmask η a θ D
  obtain ⟨δ,hδ,hb⟩ := hr w hw hmask η a θ
  exact Fibre.budget hd Q ε h p x w η a u z v θ δ hx hw hδ hb D

/-- The pointwise estimate using the prefix forecast. All occurrences
are summed before computing the dispersion of the directional term.
The first condition is tested on every bare continuation. -/
theorem square_of_forecast (hx : OK (L₀).K ε p x) (ht : 0 < x.t)
    {u : U3} (hu : ∀ i, ‖u i‖ ≤ (L₀).K.ρu)
    {z : ℂ} (hz : ‖z‖ ≤ Real.exp (L₀).K.ν) {v : ℂ} (hv : v ∈ InterpLog.tube (L₀).K.rv)
    (f : Units hd Q ε h p x)
    (hc : ∀ q a w, Good x w →
      changes (potential hd Q ε h p x q a u z v) w ≤
        allowance hd Q ε h p x (adjust hd Q ε h p x f) q a w)
    (hb : ∀ w, x.P.live w → maskBare x.P x.n x.T w ≠ 0 →
      ∀ (η : H₀) (a : A₀) (θ : Fin x.t → Fin m), ∃ δ : ℝ, 0 < δ ∧
        let q := Score.view hd Q ε h p x η
        let A := Fibre.optional hd Q ε h p x w η a u z v θ
        let R := Fibre.optional hd Q ε h p x w (reference hd Q ε h p x q) a u z v θ
        let J := Fibre.joint hd Q ε h p x w η a u z v θ δ
        let loss := (τ₀).χ * scoreB26 K₀ x.P X₀
          (pay hd Q ε h p x (adjust hd Q ε h p x f)) C₀ w η a
        Connected.exponent A δ - Connected.signed R +
            driftSum (potential hd Q ε h p x q a u z v) w + Real.log (J ∅) ≤
          loss / 2 + Real.log (D0.base0 hd ε h) ∧
        (∑ j, Copies.weight (Incident.charge J) j ^ 2) ≤ loss) :
    SquareBound hd Q ε h p x u z v := by
  apply square_of_live hd Q ε h p x hx hu hz hv _ (propose hd Q ε h p x)
    (adjust_nonneg hd Q ε h p x f) (adjust_paid hd Q ε h p x f)
  intro w hw hm η a θ D
  obtain ⟨δ,hδ,hh⟩ := hb w hw hm η a θ
  apply Fibre.budget hd Q ε h p x w η a u z v θ δ hx hw hδ _ D
  exact estimated hd Q ε h p x (adjust hd Q ε h p x f) ht w
    ⟨x.P.sdl_bareLive_of_live w hw,hm⟩ η a u z v θ δ _ (hc _ a) hh


/-- The physical price uses only the D6 observables at the actual
sample, together with the obstacle count. -/
def physicalPrice (w : Word d x.t) (η : H₀) :=
  Rows.scale hd ε h * max (bslSumW x.t (bs L₀ p x w (point hd Q ε h p x η)))
    (winSumW x.t (2 * D0.small hd ε) (env L₀ p x w (point hd Q ε h p x η)) /
      Rows.windowPrice hd ε) + C₀ * (1 + SCB26.rObs x.P x.t w)

/-- A specialization with no score or variation hypothesis. At
each prefix, a multiplier on the physical directional baseline
can depend on all the cover and joint spin data. -/
theorem square_of_physical (hx : OK (L₀).K ε p x)
    {u : U3} (hu : ∀ i, ‖u i‖ ≤ (L₀).K.ρu)
    {z : ℂ} (hz : ‖z‖ ≤ Real.exp (L₀).K.ν) {v : ℂ} (hv : v ∈ InterpLog.tube (L₀).K.rv)
    (c : Input hd Q ε h p x) {r : ℝ} (hr : 0 ≤ r)
    (hprice : d * r^2 ≤ (τ₀).ξ * Rows.scale hd ε h)
    (hc : ∀ q a l k, ‖c q a u z v l k‖ ≤ r)
    (hb : ∀ w, x.P.live w → maskBare x.P x.n x.T w ≠ 0 →
      ∀ (η : H₀) (a : A₀) (θ : Fin x.t → Fin m), ∃ δ : ℝ, 0 < δ ∧
        Fibre.Loads hd Q ε h p x w η a u z v θ δ
          (linear (scaled hd Q ε h p x c (Score.view hd Q ε h p x η) a u z v) w)
          ((τ₀).χ * physicalPrice hd Q ε h p x w η)) :
    SquareBound hd Q ε h p x u z v := by
  have ht : 1 ≤ x.t := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,ht⟩ := hx
    exact ht
  apply square_of_live hd Q ε h p x hx hu hz hv (Rows.both hd Q ε h p x)
    (scaled hd Q ε h p x c) (Rows.nonneg hd Q ε h p x) (Rows.paid hd Q ε h p x ht)
  intro w hw hm η a θ D
  obtain ⟨δ,hδ,hh⟩ := hb w hw hm η a θ
  have hg : Good x w := ⟨x.P.sdl_bareLive_of_live w hw,hm⟩
  have he := linear_eq _ _ w fun _ hj => Rows.unguarded hd Q ε h p x hx η a u z v c
    hr hprice (hc _ a) w hg hj
  rw [he]
  refine Fibre.budget hd Q ε h p x w η a u z v θ δ hx hw hδ ?_ D
  have hL := mul_le_mul_of_nonneg_left
    (add_le_add (Rows.observables hd Q ε h p x w hg.1 η a)
      (le_refl (C₀ * (1 + SCB26.rObs x.P x.t w)))) (D0.tolerance_pos hd ε h).1.le
  exact ⟨hh.1.trans (add_le_add (add_le_add le_rfl (div_le_div_of_nonneg_right hL
    (by norm_num : (0 : ℝ) ≤ 2))) le_rfl), hh.2.trans hL⟩

/-- With no directional predictor, the interior estimate is exactly the
optional transport and marked-envelope bounds at the physical price. -/
def ZeroLoads (u : U3) (z v : ℂ) : Prop :=
  ∀ w, x.P.live w → maskBare x.P x.n x.T w ≠ 0 →
  ∀ (η : H₀) (a : A₀) (θ : Fin x.t → Fin m), ∃ δ : ℝ, 0 < δ ∧
    Fibre.Loads hd Q ε h p x w η a u z v θ δ 0
      ((τ₀).χ * physicalPrice hd Q ε h p x w η)

theorem square_of_zero_loads (hx : OK (L₀).K ε p x)
    {u : U3} (hu : ∀ i, ‖u i‖ ≤ (L₀).K.ρu)
    {z : ℂ} (hz : ‖z‖ ≤ Real.exp (L₀).K.ν) {v : ℂ} (hv : v ∈ InterpLog.tube (L₀).K.rv)
    (hl : ZeroLoads hd Q ε h p x u z v) : SquareBound hd Q ε h p x u z v := by
  let c : Input hd Q ε h p x := fun _ _ _ _ _ _ _ => 0
  apply square_of_physical hd Q ε h p x hx hu hz hv c (le_refl 0)
    (by simpa using (mul_nonneg (D0.tolerance_pos hd ε h).2.2.2.1.le
      (Rows.scale_pos hd ε h).le)) (fun _ _ _ _ => by simp [c])
  intro w hw hm η a θ
  obtain ⟨δ,hδ,hb⟩ := hl w hw hm η a θ
  refine ⟨δ,hδ,?_⟩
  have he : linear (scaled hd Q ε h p x c (Score.view hd Q ε h p x η) a u z v) w = 0 := by
    unfold linear SCProb.pathSum
    generalize (wordToList w).reverse = l
    induction l <;> simp [SCProb.revSum, *, ReL, frozen, linIncB, scaled, c]
  rwa [he]

def ZeroInterior : Prop :=
  (L₀).block.g < x.t → x.t < x.P.S.card →
  (∃ w : Word d x.t, x.P.live w ∧ maskBare x.P x.n x.T w ≠ 0) →
  ∀ u : U3, u ≠ 0 → (∀ j, ‖u j‖ ≤ (L₀).K.ρu) →
  ∀ z : ℂ, z ≠ 0 → ‖z‖ ≤ Real.exp (L₀).K.ν →
  ∀ v ∈ InterpLog.tube (L₀).K.rv, ZeroLoads hd Q ε h p x u z v

theorem kbd_of_zero_loads (hx : OK (L₀).K ε p x) (hl : ZeroInterior hd Q ε h p x) :
    KBDBody hd x.P Q (M₀).kit.model.base.phiAt
      (L₀).K.ρu (L₀).K.ν (L₀).K.rv (L₀).K.CB x.n x.T := by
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
    exact square_of_zero_loads hd Q ε h p x hx hu hz hv
      (hl (lt_of_not_ge ht) (lt_of_not_ge hn) hm u hu' hu z hz' hz v hv)
  · exact kbd_zero_mask hd Q ε h p x hx fun w hw => by_contra fun he => hm ⟨w,hw,he⟩

/-- The exact `out.kbd` projection at `ca1`. -/
def KbdGoal : Prop :=
  ∀ {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
    (p : Par) (x : Instc d), OK (plan hd Q ε h).K ε p x →
    let D := make hd Q ε h p x
    let L := plan hd Q ε h
    KBDBody hd x.P Q D.kit.model.base.phiAt L.K.ρu L.K.ν L.K.rv L.K.CB x.n x.T

theorem kbdGoal_of_zeroInterior
    (hl : ∀ {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
      (p : Par) (x : Instc d), OK (plan hd Q ε h).K ε p x → ZeroInterior hd Q ε h p x) :
    KbdGoal :=
  fun hd Q ε h p x hx => kbd_of_zero_loads hd Q ε h p x hx (hl hd Q ε h p x hx)

end CritFPTAS.CA1V2J.P16
end
