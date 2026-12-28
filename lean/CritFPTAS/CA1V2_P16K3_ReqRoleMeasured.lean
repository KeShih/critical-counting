import CritFPTAS.CA1V2_P16K3_ReqRoleBounds
import CritFPTAS.CA1V2_P16K3_ReqRoleMeasure
import CritFPTAS.CA1V2_P16K3_JointUnits
import CritFPTAS.CA1V2_P16_alt_agyR2_Demand

/-! Measurements on represented paths. The weight on every represented
coordinate is exact, so projection and all geometric estimates use one
and the same diagram. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.ReqRole.Fibre
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words P16 P16K
open SCGen D0.Time ArrowForest ReqLand P16K2Skeptic.DartCX altAgy altAgy.W2
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 4096

variable {d m k : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
    (p : Par) (x : Instc d) (w : Word d x.t)
    (η : D6.Sample (plan hd Q ε h) p x) (a : D7.Cover (plan hd Q ε h) p x)
    (ht : 1 ≤ x.t) (hw : (x.P.bareRun w).isSome)
    {U : Finset (D4.Inc d)} (hU : ∀ q ∈ U, q.1.pos < x.t) (hfix : ∀ q ∈ U, core q = q)
    {C : Fin (k+1) → Mode.Coupon} {r : Fin (k+1)} {need : Prop}
local notation "L₀" => (plan hd Q ε h)
local notation "M₀" => (fun i => Mode.m (Mode.Coupon.M (C i)))
local notation "β₀" => (D0.beta hd ε)
local notation "K₀" => (geomPrice hd ε h)
local notation "u₀" => (Stop.jointUnits hd Q ε h p x (shifted_mark hd) (shifted_slope hd))
local notation "E₀" => (scoreEOf hd Q ε h p x u₀ w η a)
local notation "E₁" => (reqScale hd ε h * E₀)
local notation "V₀" => (ReqFine.vtx hd Q ε h p x w η)
local notation "ρ₀" => (ReqFine.μ hd ε h)
local notation "piv" => (Mode.Pool.pivot x U hU)

include hw in
theorem graph_le_scaled : graphZ x w ≤ 2 * E₁ := by
  have hZE : graphZ x w ≤ 2 * E₀ :=
    (altAgyR2.zN5_le_scoreB26 hd Q ε h p x w hw η a).trans
      (Stop.static_le_jointUnits hd Q ε h p x (shifted_mark hd) (shifted_slope hd) w η a)
  have hE : 0 ≤ E₀ := by linarith only [hZE,graphZ_nn hd x w]
  exact hZE.trans (mul_le_mul_of_nonneg_left
    (le_mul_of_one_le_left hE (reqScale_ge hd ε h)) (by norm_num))

include ht hw hU hfix

theorem measure_labels (A : Finset (Fin (k+1) → ↥U))
    (hs : ∀ ℓ ∈ A, ∃ u, Sample L₀ x w C r need u (fun i => (ℓ i).val)) :
    ∃ μ : Fin (k+1) → ↥U → ℝ, (∀ i, (C i).M.Menu L₀ x w piv Subtype.val (μ i)) ∧
      (∀ ℓ ∈ A, ∀ i, 0 ≤ μ i (ℓ i) ∧ ρ₀ (ℓ i).val = μ i (ℓ i)) ∧
      ((C (Fin.last k)).M.ch = .fore →
        ∑ z, μ (Fin.last k) z * (V₀ z.val)^2 ≤ foreSq hd ε h * E₁) := by
  obtain ⟨μ,hm,he,hf⟩ := Mode.Pool.measure_menu hd Q ε h p x w η a ht hU hfix hw
    (fun i => (C i).M) A (fun ℓ hℓ i => by
      obtain ⟨u,hu⟩ := hs ℓ hℓ
      exact ⟨hu.live i,hu.shape i⟩)
  exact ⟨μ,hm,fun ℓ hℓ i => ⟨(hm i).nn _,(he ℓ hℓ i).symm⟩,hf (Fin.last k)⟩

include a in
theorem measured_g6 (S : Finset (Fin (k+1) → ↥U))
    (hs : ∀ ℓ ∈ S, ∃ u, Sample L₀ x w C 0 need u (fun i => (ℓ i).val))
    (hk : 1 ≤ k) (z : ↥U) (hz : ∀ ℓ ∈ S, ℓ 0 = z) :
    ∃ μ : Fin (k+1) → ↥U → ℝ,
      (∀ ℓ ∈ S, ∀ i, 0 ≤ μ i (ℓ i) ∧ ρ₀ (ℓ i).val = μ i (ℓ i)) ∧
      ∑ ℓ ∈ S, cost (diagram L₀ x w C 0 μ V₀) ℓ ≤
        ρ₀ z.val * (K₀ ^ k * Real.exp (-(64 * β₀) * (∑ i ∈ univ.erase 0, (M₀ i:ℝ)))) := by
  obtain ⟨μ,hm,he,_⟩ := measure_labels hd Q ε h p x w η a ht hw hU hfix S hs
  refine ⟨μ,he,?_⟩
  rcases S.eq_empty_or_nonempty with hS|⟨ℓ,hℓ⟩
  · rw [hS,sum_empty]
    exact mul_nonneg (ReqFine.μ_nn ..)
      (mul_nonneg (pow_nonneg (geomPrice_pos hd ε h).le _) (Real.exp_pos _).le)
  have hμ := (he ℓ hℓ 0).2
  rw [hz ℓ hℓ] at hμ
  rw [hμ]
  exact labels_g6_full hd Q ε h hw hm (ReqFine.vtx_nn hd Q ε h p x w η) S hs hk z hz

include a in
theorem measured_g6_pin (S : Finset (Fin (k+1) → ↥U))
    (hs : ∀ ℓ ∈ S, ∃ u, Sample L₀ x w C 0 need u (fun i => (ℓ i).val))
    (hk : 1 ≤ k) (z : ↥U) :
    ∃ μ : Fin (k+1) → ↥U → ℝ,
      (∀ ℓ ∈ S, ∀ i, 0 ≤ μ i (ℓ i) ∧ ρ₀ (ℓ i).val = μ i (ℓ i)) ∧
      ∑ ℓ ∈ S, cost ((diagram L₀ x w C 0 μ V₀).pin 0 z) ℓ ≤
        K₀ ^ k * Real.exp (-(64 * β₀) * (∑ i ∈ univ.erase 0, (M₀ i:ℝ))) := by
  obtain ⟨μ,hm,he,_⟩ := measure_labels hd Q ε h p x w η a ht hw hU hfix S hs
  exact ⟨μ,he,labels_g6 hd Q ε h hw hm (ReqFine.vtx_nn hd Q ε h p x w η) S hs hk z⟩

theorem measured_g5 {X : Type*} [Fintype X] (S : X → Finset (Fin (k+1) → ↥U))
    (hs : ∀ j, ∀ ℓ ∈ S j, ∃ u, Sample L₀ x w C r need u (fun i => (ℓ i).val))
    (e : Fin x.t ↪ ℕ) (idx : X ↪ ℕ)
    (hshift : ∀ j, ∀ ℓ ∈ S j, e (piv (ℓ 0)) = idx j) :
    ∃ μ : Fin (k+1) → ↥U → ℝ,
      (∀ j, ∀ ℓ ∈ S j, ∀ i, 0 ≤ μ i (ℓ i) ∧ ρ₀ (ℓ i).val = μ i (ℓ i)) ∧
      ∑ j, (∑ ℓ ∈ S j, cost (diagram L₀ x w C r μ V₀) ℓ)^2 ≤
        (K₀ ^ (k+1) * Real.exp (-(95 * β₀) * (∑ i, (M₀ i:ℝ))))^2 * E₁ := by
  obtain ⟨μ,hm,he,hf⟩ := measure_labels hd Q ε h p x w η a ht hw hU hfix
    (C := C) (r := r) (need := need) (univ.biUnion S) (fun ℓ hℓ => by
      obtain ⟨j,_,hj⟩ := mem_biUnion.mp hℓ
      exact hs j ℓ hj)
  refine ⟨μ,fun j ℓ hℓ => he ℓ (mem_biUnion.mpr ⟨j,mem_univ j,hℓ⟩),?_⟩
  exact labels_g5 hd Q ε h hw hm (ReqFine.vtx_nn hd Q ε h p x w η)
    (graph_le_scaled hd Q ε h p x w η a hw) hf S hs e idx hshift

theorem measured_g10 (S : Finset (Fin (k+1) → ↥U))
    (hs : ∀ ℓ ∈ S, ∃ u, Sample L₀ x w C r True u (fun i => (ℓ i).val)) :
    ∃ μ : Fin (k+1) → ↥U → ℝ,
      (∀ ℓ ∈ S, ∀ i, 0 ≤ μ i (ℓ i) ∧ ρ₀ (ℓ i).val = μ i (ℓ i)) ∧
      ∑ ℓ ∈ S, cost (diagram L₀ x w C r μ V₀) ℓ ≤
        g10Price hd ε h ^ (k+1) * (1+2*(∑ i, (M₀ i:ℝ)))^4 *
          Real.exp (-(64 * β₀) * (∑ i, (M₀ i:ℝ))) * E₁ := by
  obtain ⟨μ,hm,he,hf⟩ := measure_labels hd Q ε h p x w η a ht hw hU hfix S hs
  exact ⟨μ,he,labels_g10 hd Q ε h hw hm (ReqFine.vtx_nn hd Q ε h p x w η)
    (graph_le_scaled hd Q ε h p x w η a hw) hf S hs⟩

end CritFPTAS.CA1V2J.P16.P16K3.ReqRole.Fibre
end
