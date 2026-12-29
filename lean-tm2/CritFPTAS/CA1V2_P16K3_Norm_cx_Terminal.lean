import CritFPTAS.CA1V2I
import CritFPTAS.CA1V2_P16K3_Norm_cx_Predictable
import CritFPTAS.CA1V2_P16K3_Norm_cx_Transfer

/-!
# First-order terms in the normalized optional gas

Use the forecast cap to pay the singleton error after tilting all
footprints. The two estimates together use less than 1/256 of the
enlarged budget. They apply before choosing the normalization, including
when additional discounts on matrix darts are present.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.NormCX.Terminal
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SCProb Predict P16 P16K P16K2 P16K2S
open altAgy altAgy.W2 P16K.P3acx
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 4096

variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d) (w : Word d x.t)
  (η : D6.Sample (plan hd Q ε h) p x) (a : D7.Cover (plan hd Q ε h) p x)
local notation "L₀" => (plan hd Q ε h)
local notation "δ₀" => (δK hd ε h)
local notation "ρ₀" => (D0.tube hd ε h)
local notation "χ₀" => (KBDTol.χ (D0.tolerance hd ε h))
local notation "F₀" => (V2CX.sites hd Q ε h p x w)
local notation "R₀" => (atRadius hd Q ε h p x w η a)
local notation "C₀" => (n16EOptComps hd Q ε h p x w)
local notation "E₀" => (scoreE hd Q ε h p x w η a)
local notation "Z₀" => (SCCube.b20C δ₀ * predictableSq hd Q ε h p x w η a)

theorem weighted (hcap : ρ₀ ≤ Issuer.cap hd ε h)
    (hx : OK (L₀).K ε p x) (ht : (L₀).block.g + 1 < x.t) (hw : x.P.live w) :
    (∑ γ ∈ C₀, Real.exp (δ₀ * (F₀ γ).card) * R₀ γ) ≤ price hd ε h * ρ₀ * E₀ := by
  have hδ : δ₀ ≤ 2 * D0.small hd ε :=
    le_trans (min_le_right _ _) (by linarith only [D0.small_pos hd h])
  have hz : ‖(Real.exp (L₀).K.ν : ℂ)‖ ≤ Real.exp (L₀).K.ν := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  have hu := Predictable.uRad_le hd ε h
  simp_rw [Predictable.atRadius_eq hd Q ε h p x w η a]
  exact n16EOptComps_sum_of_slot hd Q ε h δ₀ (series hd ε h) (series_nn hd ε h)
    p x hx ht w hw η a hu hz 0 (firstOrder Q x.t)
    (slot_le hd Q ε h δ₀ hδ p x hx.1 ht w η a hu hz (tube_base hd ε h hcap))

variable (H : Site' x → ℝ)
local notation "N₀" => (Budget.singleLog hd Q ε h p x w η a H)

theorem single_static (hcap : ρ₀ ≤ Issuer.cap hd ε h)
    (hx : OK (L₀).K ε p x) (ht : (L₀).block.g + 1 < x.t) (hw : x.P.live w)
    (hH : ∀ i, 0 ≤ H i) :
    N₀ ≤ χ₀ * E₀ / 1600 := by
  have hr := atRadius_nn hd Q ε h p x w η a
  have hs := P4R.scoreE_nonneg hd Q ε h p x w η a
  have hc := mul_le_mul_of_nonneg_right (price_cap hd ε h hcap) hs
  refine le_trans ?_ ((weighted hd Q ε h p x w η a hcap hx ht hw).trans (by linarith only [hc]))
  refine sum_le_sum fun c _ => (Budget.log_le (Split.discounted_nn F₀ R₀ δ₀ hr H c)).trans ?_
  exact mul_le_of_le_one_left (mul_nonneg (Real.exp_pos _).le (hr c))
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sum_nonneg fun i _ => hH i)))

variable (g : Predict.Units hd Q ε h p x)
local notation "B₀" => (χ₀ * scoreEOf hd Q ε h p x (enriched hd Q ε h p x g) w η a)

theorem first_order (hcap : ρ₀ ≤ Issuer.cap hd ε h) (hpred : ρ₀ ≤ Predictable.cap hd ε h)
    (hx : OK (L₀).K ε p x) (ht : (L₀).block.g + 1 < x.t) (hw : x.P.live w)
    (hH : ∀ i, 0 ≤ H i) :
    Z₀ + N₀ ≤ B₀ / 256 := by
  have hp := Predictable.calibrated hd Q ε h p x w η a hcap hpred hx ht hw
  have hn := single_static hd Q ε h p x w η a H hcap hx ht hw hH
  have hχ := (D0.tolerance_pos hd ε h).1.le
  have hs := mul_le_mul_of_nonneg_left (static_le_enriched hd Q ε h p x w η a g) hχ
  have he := mul_nonneg hχ (P4R.scoreE_nonneg hd Q ε h p x w η a)
  linarith only [hp,hn,hs,he]

end CritFPTAS.CA1V2J.P16.P16K3.NormCX.Terminal
end
