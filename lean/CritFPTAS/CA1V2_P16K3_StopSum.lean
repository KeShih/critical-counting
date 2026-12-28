import CritFPTAS.CA1V2_P16K3_StopLevel
import CritFPTAS.CA1V2_P16K3_StopCharge

/-! U4 at high levels, summed in the numerical depth and paid by the
positive marker at the issuing site. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.Stop
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi ConcreteD SCLevels SCLevelsN1518
open altAgy altAgy.ShiftedN15 altAgyR2
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 4096

variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d) (w : Word d x.t)
local notation "L₀" => (plan hd Q ε h)
variable (η : D6.Sample (plan hd Q ε h) p x)
local notation "Y₀" => (P7.Matrix.env L₀ p x η (P7.Matrix.initial L₀ p x))
local notation "s₀" => (D6.Draw.status (D6.observed x L₀ p η))
local notation "q₀" => (Prod.fst η, Prod.fst (Prod.snd η))
local notation "X₀" => (shSys hd Q ε h x 0 x.t w s₀)
local notation "A₀" => (D6.actual x w L₀ s₀)
local notation "B₀" => (D6.auxiliary x w L₀ s₀)
variable (i : (auxSrc hd Q ε h x w (D6.observed x (plan hd Q ε h) p η).status).ι)
local notation "κ₀" => (κ_sh_in hd)
local notation "κ₁" => (κ₁_sh hd)
local notation "N₀" => (Nst_sh hd ε)
local notation "K₀" => (SCStops.cKap κ₀ κ₁)
local notation "R₀" => (SCStops.Sys.R X₀ i)
local notation "D₁" => (SCStops.Sys.hiSq X₀ 0 (M_sh hd) N₀ κ₁ i q₀)

lemma gap_sq_le {g : ℕ} (hg : 1 ≤ g) (hgt : g ≤ x.t + 1) :
    ∑ r ∈ Ico (SCStops.Ng (M_sh hd) N₀ g) R₀,
       Real.exp (κ₁ * r) * (X₀).Lsc i g r q₀ ^ 2 ≤ D₁ := by
  have hk : g - 1 ∈ (X₀).sizes :=
    mem_image.mpr ⟨(i,⟨g-1,by omega⟩), mem_univ _, rfl⟩
  have heq : SCStops.gOf 0 (g-1) = g := by unfold SCStops.gOf; omega
  have hle := single_le_sum (f := fun k : ℕ =>
      ∑ r ∈ Ico (SCStops.Ng (M_sh hd) N₀ (SCStops.gOf 0 k)) R₀,
        Real.exp (κ₁ * r) * (X₀).Lsc i (SCStops.gOf 0 k) r q₀ ^ 2)
    (fun k _ => sum_nonneg fun r _ => mul_nonneg (Real.exp_pos _).le (sq_nonneg _)) hk
  rw [heq] at hle
  exact hle

lemma gap_sum_le (hδ : D0.markLoss hd ≤ δcapSh hd) {g : ℕ} (hg : 1 ≤ g) (hgt : g ≤ x.t + 1) :
    ∑ r ∈ Ico (SCStops.Ng (M_sh hd) N₀ g) R₀,
       Real.exp (κ₀ * r) * (X₀).Lsc i g r q₀ ≤ K₀ * Real.sqrt D₁ := by
  have hn (r : ℕ) : 0 ≤ (X₀).Lsc i g r q₀ :=
    mul_nonneg (sum_nonneg fun _ _ => abs_nonneg _) (abs_nonneg _)
  exact (SCStops.wcs_exp _ _ hn (two_κ_in_lt_κ₁ hd hδ)).trans
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (gap_sq_le hd Q ε h p x w η i hg hgt))
      (SCStops.cKap_nonneg _ _))

variable (I : IRec2 d) (b : RowD)
local notation "g₀" => (D5.stopGap I.base b.pos)
local notation "E₁" => (correction hd Q ε h p x w η i I b)
local notation "N₁" => (SCStops.Ng (M_sh hd) N₀ g₀)
local notation "C₀" => (C_u6 hd ε h * thetaR2 hd ε ^ g₀)

theorem sum_high_le (hδ : D0.markLoss hd ≤ δcapSh hd)
    (ht : 1 ≤ x.t) (hw : (x.P.bareRun w).isSome)
    (hs : SampleGood hd Q ε h p x η) {a : D6.Label d} (ha : D6.physical x w i.1 = some a)
    (hlong : (B₀).short i.1 = false) (hc : b.ch = .stop) (hg : 1 ≤ g₀) (hgt : g₀ ≤ x.t + 1) :
    ∑ r ∈ Ico N₁ R₀, Real.exp (κ₀ * r) * ‖E₁ r‖ ≤
      C₀ * (K₀ * Real.sqrt D₁) := by
  have hp : 0 ≤ C₀ := mul_nonneg (C_u6_nonneg hd ε h) (pow_nonneg (thetaR2_pos hd ε).le _)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (gap_sum_le hd Q ε h p x w η i hδ hg hgt) hp)
  rw [mul_sum]
  refine sum_le_sum fun r hr => ?_
  rw [mul_left_comm C₀]
  exact mul_le_mul_of_nonneg_left
    (high_le hd Q ε h p x w η i I b ht hw hs ha hlong hc r (mem_Ico.mp hr).1) (Real.exp_pos _).le

variable {β : Type} [Fintype β] [DecidableEq β]
  (issue : (auxSrc hd Q ε h x w (D6.observed x (plan hd Q ε h) p η).status).ι → β) (α : ℝ)
local notation "H₁" => (siteBound issue (highCharge hd Q ε h p x w η) α)

theorem sum_high_marker (hα : 0 ≤ α) (hδ : D0.markLoss hd ≤ δcapSh hd)
    (ht : 1 ≤ x.t) (hw : (x.P.bareRun w).isSome)
    (hs : SampleGood hd Q ε h p x η) {a : D6.Label d} (ha : D6.physical x w i.1 = some a)
    (hlong : (B₀).short i.1 = false) (hc : b.ch = .stop) (hg : 1 ≤ g₀) (hgt : g₀ ≤ x.t + 1) :
    α * (∑ r ∈ Ico N₁ R₀, Real.exp (κ₀ * r) * ‖E₁ r‖) ≤
      C₀ * K₀ * (Real.exp (D0.small hd ε * (i.1.len : ℝ) / 2) * H₁ (issue i)) := by
  have hp : 0 ≤ C₀ * K₀ := mul_nonneg
    (mul_nonneg (C_u6_nonneg hd ε h) (pow_nonneg (thetaR2_pos hd ε).le _))
    (SCStops.cKap_nonneg _ _)
  refine (mul_le_mul_of_nonneg_left
    (sum_high_le hd Q ε h p x w η i I b hδ ht hw hs ha hlong hc hg hgt) hα).trans ?_
  rw [← mul_assoc C₀ K₀, mul_left_comm α]
  exact mul_le_mul_of_nonneg_left (charge_dominates hd Q ε h p x w η issue α hα i) hp

end CritFPTAS.CA1V2J.P16.P16K3.Stop
end
