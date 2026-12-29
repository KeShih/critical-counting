import CritFPTAS.CA1V2I
import CritFPTAS.CA1V2_P16K3_I
import CritFPTAS.CA1V2_P16K2_P4cS_cx
import CritFPTAS.CA1V2_P16K_v2_cx_Markers

/-!
# Normalized interior for P16, component interfaces

The three estimates on one common nonnegative Paid score are Gas, Forecast and
Required. Gas bounds all deletions at the marker exponent. Forecast must use a
single policy on each original Score.view. Required charges the disjoint time
sites once, before separating the unmarked and marked loads.
See reports/P16K3-plan.md §3 and combination.md:32–50,94–103.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3
open Finset MeasureTheory AH SCB25 ReadoutAsm CA2 SC.Phi SCProb Predict P16 P16K P16K2 P16K2S
open Classical altAgy altAgy.W2 P16K.P3acx

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 400000
set_option maxRecDepth 4096

namespace NormCX

variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par)
  (x : Instc d)
local notation "L₀" => (plan hd Q ε h)
local notation "H₀" => (D6.Sample L₀ p x)
local notation "A₀" => (D7.Cover L₀ p x)
local notation "τ₀" => (D0.tolerance hd ε h)
local notation "δ₀" => (δK hd ε h)
local notation "B₀" => (D0.base0 hd ε h)
local notation "U₀" => (Predict.Units hd Q ε h p x)
local notation "I₀" => (Predict.Input hd Q ε h p x)
local notation "W₀" => (Word d x.t)

variable (f : Predict.Units hd Q ε h p x) (r : Predict.Input hd Q ε h p x) (u : U3) (z v : ℂ)
  (w : Word d x.t) (η : D6.Sample (plan hd Q ε h) p x) (a : D7.Cover (plan hd Q ε h) p x) (θ : Fin x.t → Fin m)
local notation "E₀" => (scoreEOf hd Q ε h p x f w η a)
local notation "ℓ₀" => (linear (play hd Q ε h p x f r (Score.view hd Q ε h p x η) a u z v) w)
local notation "C₀" => (predOptComps hd Q ε h p x w)
local notation "b₀" => (cutOptW hd Q ε h p x w η a u z v θ)
local notation "P₀" => (Complex.re (∑ c ∈ C₀, b₀ c))
local notation "Z₀" => (optionalS hd Q ε h p x w η a u z v θ)
local notation "M₀" => (SitePayment.markedLoad hd Q ε h p x w η a u z v θ)
local notation "A₁" => (SitePayment.emptyLoad hd Q ε h p x w η a u z v θ)

/-- The full optional gas evaluated after restoration of the error weights. -/
def Gas : Prop :=
  ∀ Y : Finset (Site' x), ‖Z₀ (univ \ Y)‖ ≤
    Real.exp (P₀ + (τ₀).χ * E₀ / 8) * Real.exp (δ₀ * Y.card)

/-- The signed linear term on the original view (combination.md §2.1). -/
def Forecast : Prop :=
  P₀ ≤ ℓ₀ + (τ₀).χ * E₀ / 8

/-- The remaining three quarters of the exponent, with the full signature allowance. -/
def Required : Prop :=
  ∃ H : Fin (x.t+1) → ℝ, (∀ i, 0 ≤ H i) ∧
    2 * ((∑ i, H i) + A₁ H) + (∑ j, Real.log (1 + M₀ H j ^ 2)) ≤
      3 * ((τ₀).χ * E₀) / 2 + 2 * Real.log B₀

/-- Connected.estimate with a deletion estimate supplied by the marker argument. -/
theorem cost_of_delete {ι : Type} [Fintype ι] [DecidableEq ι]
    (Z A : Finset ι → ℂ) (hZ : Z ∅ = 1) {b δ : ℝ}
    (hz : ∀ Y : Finset ι, ‖Z (univ \ Y)‖ ≤ Real.exp b * Real.exp (δ * Y.card)) :
    ‖A univ‖ ≤ Real.exp b * Connected.cost Z A δ := by
  rw [Connected.separate Z A hZ univ, powerset_univ, Connected.cost, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun Y _ => ?_)
  rw [norm_mul, mul_left_comm (Real.exp _)]
  exact mul_le_mul_of_nonneg_left (hz Y) (norm_nonneg _)

/-- Required components use the same global time discount for every class. -/
theorem signed_of_delete (hx : OK (L₀).K ε p x) (hw : x.P.live w) {b : ℝ}
    (hg : ∀ Y : Finset (Site' x), ‖Z₀ (univ \ Y)‖ ≤
      Real.exp b * Real.exp (δ₀ * Y.card))
    (H : Fin (x.t + 1) → ℝ) (D : Witness.Sig (permBare x.P w)) (k : Copies.Key d x.t) :
    ‖Copies.normalized hd Q ε h p x w η a u z v θ D k‖ ≤
      Real.exp (b + ∑ j, H j) *
        (Connected.cost Z₀ (SitePayment.scaled hd Q ε h p x w η a u z v θ H D k) δ₀ /
          Witness.wt (permBare x.P w) B₀ (KBDTol.ρ τ₀) D) := by
  have hZ := optionalS_empty hd Q ε h p x w η a u z v θ hx hw
  have hp := Witness.price (permBare x.P w) (zero_lt_one.trans_le (D0.base0_ge hd ε h))
    (D0.tolerance_pos hd ε h).2.2.2.2.1 D
  rw [SitePayment.cost_scaled hd Q ε h p x w η a u z v θ H hZ, Real.exp_add,
    mul_div_assoc, mul_assoc, ← mul_assoc (Real.exp (∑ j, H j)), ← Real.exp_add,
    add_neg_cancel, Real.exp_zero, one_mul, Copies.normalized, norm_div, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hp, ← restrictS_univ, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (cost_of_delete Z₀
    (restrictS hd Q ε h p x w η a u z v θ D k) hZ hg) hp.le

theorem normAt_of_pieces (hx : OK (L₀).K ε p x)
    (ht : (L₀).block.g < x.t) (hn : x.t < x.P.S.card) (hw : x.P.live w)
    (hm : maskBare x.P x.n x.T w ≠ 0) (hη : η.1 ∈ indepSets x.P.G x.P.S)
    (hg : Gas hd Q ε h p x f u z v w η a θ)
    (hf : Forecast hd Q ε h p x f r u z v w η a θ)
    (hr : Required hd Q ε h p x f u z v w η a θ) :
    NormAt hd Q ε h p x f r u z v w η a θ := by
  obtain ⟨H,hH,hj⟩ := hr
  let S := SitePayment.system hd Q ε h p x w η a u z v θ H hH hx ht hn hw hm hη
  refine ⟨Site' x, inferInstance, inferInstance, Z₀, SitePayment.scaled hd Q ε h p x w η a u z v θ H,
    δ₀, (P₀ + (τ₀).χ * E₀ / 8) + ∑ j, H j, S,
    signed_of_delete hd Q ε h p x u z v w η a θ hx hw hg H, ?_⟩
  change 2 * (P₀ + (τ₀).χ * E₀ / 8 + (∑ j, H j) + A₁ H) +
    (∑ j, Real.log (1 + M₀ H j ^ 2)) ≤ 2 * (ℓ₀ + (τ₀).χ * E₀ + Real.log B₀)
  unfold Forecast at hf
  linarith only [hf, hj]

/-- The score and policy precede all words. -/
def Tests : Prop :=
  ∀ w : W₀, x.P.live w → maskBare x.P x.n x.T w ≠ 0 →
  ∀ η : H₀, η.1 ∈ indepSets x.P.G x.P.S →
  ∀ (a : A₀) (θ : Fin x.t → Fin m),
    Gas hd Q ε h p x f u z v w η a θ ∧ Forecast hd Q ε h p x f r u z v w η a θ ∧
      Required hd Q ε h p x f u z v w η a θ

def InteriorTests : Prop :=
  (L₀).block.g < x.t → x.t < x.P.S.card →
  (∃ w : W₀, x.P.live w ∧ maskBare x.P x.n x.T w ≠ 0) →
  ∀ u : U3, u ≠ 0 → (∀ j, ‖u j‖ ≤ (L₀).K.ρu) →
  ∀ z : ℂ, z ≠ 0 → ‖z‖ ≤ Real.exp (L₀).K.ν →
  ∀ v ∈ InterpLog.tube (L₀).K.rv,
  ∃ f : U₀, Nonneg hd Q ε h p x f ∧ Paid hd Q ε h p x f ∧
    ∃ r : I₀, Tests hd Q ε h p x f r u z v

theorem normCore_of_tests (hx : OK (L₀).K ε p x)
    (htests : InteriorTests hd Q ε h p x) : NormCoreInterior hd Q ε h p x := by
  intro ht hn he u hu hu' z hz hz' v hv
  obtain ⟨f,hf,hp,r,htest⟩ := htests ht hn he u hu hu' z hz hz' v hv
  refine ⟨f,hf,hp,r,fun w hw hm η hη a θ => ?_⟩
  obtain ⟨hg,hl,hr⟩ := htest w hw hm η hη a θ
  exact normAt_of_pieces hd Q ε h p x f r u z v w η a θ hx ht hn hw hm hη hg hl hr

end NormCX
end CritFPTAS.CA1V2J.P16.P16K3
end
