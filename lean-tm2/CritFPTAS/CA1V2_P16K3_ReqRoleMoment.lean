import CritFPTAS.CA1V2_P16K3_ReqConstants
import CritFPTAS.CA1V2_P16K3_ReqRoleTree
import CritFPTAS.CA1V2_P16K3_ReqRoleMeasured

/-! Combining the measured diagrams with tree fees. The same conversion of
energy works for the sum of squares and for a single partnered path. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.ReqRole.Fibre
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words P16 P16K
open SCGen D0.Time ArrowForest ReqLand P16K2Skeptic.DartCX altAgy altAgy.W2
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 4096
variable {d m k : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
    (p : Par) (x : Instc d) (w : Word d x.t)
    (η : D6.Sample (plan hd Q ε h) p x) (a : D7.Cover (plan hd Q ε h) p x)
    (ht : 1 ≤ x.t) (hw : (x.P.bareRun w).isSome)
    {U : Finset (D4.Inc d)} (hU : ∀ q ∈ U, q.1.pos < x.t) (hfix : ∀ q ∈ U, core q = q)
    {P : ReqSeries.Rates} {B : ℝ} (hp : ReqSeries.Ready P)
    (hb : P.β = D0.beta hd ε) (hB : 0 ≤ B)
    {C : Fin (k+1) → Mode.Coupon} {r : Fin (k+1)}
local notation "L₀" => (plan hd Q ε h)
local notation "β₀" => (D0.beta hd ε)
local notation "ν₀" => (D0.tube hd ε h)
local notation "K₀" => (geomPrice hd ε h)
local notation "u₀" => (Stop.jointUnits hd Q ε h p x (shifted_mark hd) (shifted_slope hd))
local notation "E₀" => (scoreEOf hd Q ε h p x u₀ w η a)
local notation "V₀" => (ReqFine.vtx hd Q ε h p x w η)
local notation "ρ₀" => (ReqFine.μ hd ε h)
local notation "piv" => (Mode.Pool.pivot x U hU)
local notation "A₀" => (D0.Req.Cgeom hd ε h)
set_option quotPrecheck false
local notation "M₀" => (fun i => (C i).M)
local notation "W₀" => (∏ i, (C i).M.treeFee P ν₀ B)
local notation "D₀" => (fun (μ : Fin (k+1) → ↥U → ℝ) ℓ => ArrowForest.cost (diagram L₀ x w C r μ V₀) ℓ)
local notation "T₀" => (∏ i, (B * (A₀ * ReqLedger.loss P.β)) *
    ReqSeries.price P ν₀ (C i).M.code)

attribute [local irreducible] D0.tube D0.beta scoreEOf D0.Req.Cgeom D0.Time.reqScale D0.Time.geomPrice D0.Time.g10Price
include ht hw hU hfix hp hb hB

theorem paid_sites (he : 0 ≤ E₀) (S : Fin (x.t+1) → Finset (Fin (k+1) → ↥U))
    (hs : ∀ j, ∀ ℓ ∈ S j, ∃ u, Sample L₀ x w C r False u (fun i => (ℓ i).val))
    (e : Fin x.t ↪ ℕ) (hshift : ∀ j, ∀ ℓ ∈ S j, e (piv (ℓ 0)) = j.val)
    (z : Fin (x.t+1) → ℝ) (hz : ∀ j, 0 ≤ z j)
    (hproj : ∀ j, ∀ μ : Fin (k+1) → ↥U → ℝ,
      (∀ ℓ ∈ S j, ∀ i, 0 ≤ μ i (ℓ i) ∧ ρ₀ (ℓ i).val = μ i (ℓ i)) →
      z j ≤ W₀ * ∑ ℓ ∈ S j, D₀ μ ℓ) :
    ∑ j, z j ^ 2 ≤ T₀^2 * E₀ := by
  obtain ⟨μ,hμ,hg⟩ := measured_g5 hd Q ε h p x w η a ht hw hU hfix S hs e
    ⟨Fin.val,Fin.val_injective⟩ hshift
  have hr := reqScale_ge hd ε h
  obtain ⟨ha,hk,_⟩ := D0.Req.Cgeom_bound hd ε h hr
  have hν := (D0.tube_pos hd ε h).le
  have hx : 64 * P.β ≤ 95 * β₀ := by rw [← hb]; linarith only [hp.hβ]
  refine le_trans (b := W₀^2 * ∑ j, (∑ ℓ ∈ S j, D₀ μ ℓ)^2) ?_
    (Mode.treeFee_g5 (ι := Fin (k+1)) M₀ hp hν hB hx (zero_le_one.trans ha) he
      (Fintype.card_ne_zero) ?_)
  · rw [mul_sum]
    exact sum_le_sum fun j _ => (pow_le_pow_left₀ (hz j)
      (hproj j μ (hμ j)) 2).trans_eq (mul_pow _ _ _)
  · rw [Fintype.card_fin]
    refine (hg.trans (D0.Req.scaled_site (geomPrice_pos hd ε h).le hr hk
      (Nat.succ_ne_zero k) he)).trans ?_
    have hpoly : 1 ≤ (1 + 2 * ∑ i, ((C i).M.m : ℝ))^2 :=
      one_le_pow₀ (le_add_of_nonneg_right (by positivity))
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀
      (mul_nonneg (pow_nonneg (zero_le_one.trans ha) _) (Real.exp_pos _).le)
      (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right
        (pow_nonneg (zero_le_one.trans ha) _) hpoly) (Real.exp_pos _).le) _) he

theorem paid_pairs (he : 0 ≤ E₀) (S : Finset (Fin (k+1) → ↥U))
    (hs : ∀ ℓ ∈ S, ∃ u, Sample L₀ x w C r True u (fun i => (ℓ i).val))
    (z : ℝ)
    (hproj : ∀ μ : Fin (k+1) → ↥U → ℝ,
      (∀ ℓ ∈ S, ∀ i, 0 ≤ μ i (ℓ i) ∧ ρ₀ (ℓ i).val = μ i (ℓ i)) →
      z ≤ W₀ * ∑ ℓ ∈ S, D₀ μ ℓ) :
    z ≤ T₀ * E₀ := by
  obtain ⟨μ,hμ,hg⟩ := measured_g10 hd Q ε h p x w η a ht hw hU hfix S hs
  have hr := reqScale_ge hd ε h
  obtain ⟨ha,_,hk⟩ := D0.Req.Cgeom_bound hd ε h hr
  have hk : g10Price hd ε h * reqScale hd ε h ≤ A₀ := by
    unfold g10Price
    exact hk
  have hν := (D0.tube_pos hd ε h).le
  have hx : 64 * P.β ≤ 64 * β₀ := by rw [hb]
  refine (hproj μ hμ).trans (Mode.treeFee_g10 (ι := Fin (k+1)) M₀ hp hν hB hx
    (zero_le_one.trans ha) he (Fintype.card_ne_zero) ?_)
  rw [Fintype.card_fin]
  exact hg.trans (D0.Req.scaled_pair (zero_le_one.trans (g10Price_ge hd ε h))
    hr hk (Nat.succ_ne_zero k) he (by positivity) (Real.exp_pos _).le)

end CritFPTAS.CA1V2J.P16.P16K3.ReqRole.Fibre
end
