import CritFPTAS.CA1V2_P16K3_WallAnchor
import CritFPTAS.CA1V2_P16K3_ReqSkeleton
import CritFPTAS.CA1V2_P16K3_RunDecay

/-! The outer coefficient of one wall in an arbitrary placement. The
    obstacle terminal carries no demand and its volume equals that of
    the shell, even if there are stopped rows in front of the wall. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.ReqWall

open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words P16 altAgy
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 4096

variable {d m : ℕ}

theorem wall_units {L : Plan d} {p : Par} {x : Instc d} {w : Word d x.t}
    (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    {c : List (Part d x.t)} (hc : c ∈ D8.placements L p x w)
    {I : Part d x.t} (hi : I ∈ c) (hk : I.recd.base.tkind = .wall) :
    P25.Volume.units I.hist I.recd ≤ 4 * (I.recd.base.last + 1 - I.recd.base.first) := by
  obtain ⟨hdec,r,ha,bs,hbs,b,hb,hist,hf,hl,_⟩ := block_of_placed hc hi
  obtain ⟨j,e,z,ht⟩ := is_obstacle hdec hi hk
  have hsh : P25.Volume.units I.hist I.recd =
      P25.Volume.units I.hist (ReqScalar.shell I.recd) := by
    unfold P25.Volume.units
    rw [ht]
    rfl
  have har : r ∈ P3.layer L p x w (CA1V2J.rounds L p x (permanents x.P w)) := ha
  rw [hsh,hf,hl]
  exact ReqScalar.extent_bound hr hg har hbs hb hdec hi hist

variable (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
    (p : Par) (x : Instc d) (w : Word d x.t)

local notation "L₀" => (plan hd Q ε h)
local notation "K₀" => (D6.Grid L₀ p x)
local notation "s₀" => (D0.small hd ε)

theorem wall_outer (Y : Ω L₀ p x) (hr : 1 ≤ p.R)
    {c : List (Part d x.t)} (hc : c ∈ D8.placements L₀ p x w)
    {I : Part d x.t} (hi : I ∈ c) (hk : I.recd.base.tkind = .wall) :
    ‖D9.replay L₀ p x w Y false I * D8.coverFactor L₀ p x w Y I‖ ≤
      (3 * replayUnit d) ^ degTotal I.intrinsic *
        Real.exp (s₀ * ((I.recd.base.last + 1 - I.recd.base.first : ℕ) : ℝ) / 2 -
          2 * s₀ * WallRun.time I.hist) := by
  let n := I.recd.base.last + 1 - I.recd.base.first
  have hg : 2 ≤ (L₀).block.g := le_trans (by decide : 2 ≤ 6) (le_max_left _ _)
  have he := Outer.eps_pos hd Q ε h p x
  have hdmd : Outer.demands L₀ x w I = 0 := by
    obtain ⟨j,e,z,ht⟩ := is_obstacle (block_of_placed hc hi).1 hi hk
    rw [Outer.service,ht]
  have hu : P25.Volume.units I.hist I.recd ≤ 4 * n := wall_units hr hg hc hi hk
  have hvol : Outer.volume L₀ x w I ≤ P25.Volume.units I.hist I.recd *
      P25.Volume.cap d (L₀).block.Dc := by
    refine le_trans ?_ (P25.Volume.declarations_bound L₀ x w hd (Nat.succ_pos _) I.hist I.recd)
    unfold Outer.volume tags D4.tagSets
    rw [List.map_map]
    exact List.sum_le_sum fun _ _ => card_le_card sdiff_subset
  have htag : ((P25.Volume.cap d (L₀).block.Dc * (D0.roles d + 1) : ℕ) : ℝ) =
      (L₀).Ctag := by
    change ((P25.Volume.cap d (D0.disp d s₀) * (D0.roles d + 1) : ℕ) : ℝ) =
      D0.tagPrice d s₀
    simp [P25.Volume.cap,D0.tagPrice]
  have hv : (Outer.volume L₀ x w I : ℝ) ≤ (L₀).Ctag * n := by
    rw [← htag,← Nat.cast_mul,Nat.cast_le]
    refine hvol.trans ?_
    rw [mul_comm (P25.Volume.units _ _),mul_assoc]
    exact Nat.mul_le_mul_left _ (hu.trans (Nat.mul_le_mul_right _ (by unfold D0.roles; omega)))
  have hp : (K₀).ε0 * (L₀).Ctag = s₀ / 2 := by
    have ht : 0 < (L₀).Ctag := D0.tagPrice_pos hd _
    change s₀ / (2 * (L₀).Ctag) * (L₀).Ctag = _
    field_simp
  have hcost : (K₀).ε0 * Outer.volume L₀ x w I ≤ s₀ * n / 2 := by
    refine (mul_le_mul_of_nonneg_left hv he.le).trans ?_
    rw [← mul_assoc,hp]
    exact le_of_eq (by ring)
  have hθ : thetaW d ≤ Real.exp (-(2 * s₀)) := by
    have ha : D0.early hd ε ≤ (1 - thetaW d * Real.sqrt d) / 64 :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    have hd' : (1 : ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
    have ht := le_mul_of_one_le_right (thetaW_pos hd).le (Real.one_le_sqrt.mpr hd')
    refine le_trans ?_ (Real.add_one_le_exp (-(2 * s₀)))
    linarith only [D0.small_le_early hd h,ha,ht,D0.small_pos hd h]
  have h₁ := Outer.bound L₀ p x w he Y [I]
  simp only [List.map_singleton,List.prod_singleton] at h₁
  have h₂ := WallRun.outer_price_le hd Q ε h p x w hr hc hi Y.1.1
  dsimp only at h₂
  rw [hdmd,pow_zero,one_mul] at h₂
  refine (h₁.trans h₂).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_
    (pow_nonneg (mul_nonneg (by norm_num) (replayUnit_pos d).le) _)
  refine (mul_le_mul (pow_le_pow_left₀ (thetaW_pos hd).le hθ (WallRun.time I.hist))
    (Real.exp_le_exp.mpr hcost) (Real.exp_pos _).le (pow_nonneg (Real.exp_pos _).le _)).trans ?_
  rw [← Real.exp_nat_mul,← Real.exp_add]
  exact le_of_eq (congrArg Real.exp (by dsimp only [n]; ring))


end CritFPTAS.CA1V2J.P16.P16K3.ReqWall
end
