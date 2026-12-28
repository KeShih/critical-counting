import CritFPTAS.CA1V2_P16K3_ReqFineZ4
import CritFPTAS.CA1V2_P16K3_ReqArm
import CritFPTAS.CA1V2_P16K3_MatZPrice

/-! The first envelope has the same length parameter on a scalar demand
as on a matrix row. Erasing the destination retains the two legs. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.ReqFine
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words SC.Proj SCShort P16 P16K
open scoped Classical
open altAgy altAgy.W2 altAgyR2 ReqRead P7K
open private ReqRead.z_req from CritFPTAS.CA1V2_P16K3_ReqArm
open private MatJoint.zTraj from CritFPTAS.CA1V2_P16K3_MatZPrice
set_option autoImplicit false
set_option maxHeartbeats 680000
set_option maxRecDepth 4096

variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d) (w : Word d x.t)
local notation "β₀" => (D0.beta hd ε)
local notation "σ₀" => (D0.small hd ε / 65536)
local notation "e₀" => (epsZ8 hd ε)
local notation "ρ₀" => (ReqRead.rate hd ε h)
local notation "C₀" => (((d:ℝ)-1) * Cz4All hd ε h)
local notation "B₀" => (base hd ε h)
local notation "W₀" => (ReqRead.edgeCap hd Q ε h p x w)
local notation "M₀" => MatJoint.length

variable {L : Plan d} {wd j : ℕ} {name : Option (TieName d)} {s : Fin d} {u : D4.Inc d}

theorem traj_le (q : D4.Inc d) (hu : u ∈ D4.atSlot L x w wd j name s)
    (he : S3w.Same u q) : q.1.traj ≤ 2 * M₀ q.1 := by
  obtain ⟨ht,hl,_⟩ := Arms.atSlot x w L wd j name s hu
  rw [he.traj, he.row MatJoint.length (fun _ => rfl)]
  exact MatJoint.zTraj u.1 ht hl

theorem demand_length (q : D4.Inc d) (hu : u ∈ D4.atSlot L x w wd j name s)
    (he : S3w.Same u q) (hc : D4.demand q.1) : M₀ q.1 = armIndex q.1 := by
  have hcu : D4.demand u.1 := by
    simp only [D4.demand,he.ch] at hc
    exact hc
  obtain ⟨_,_,hl,_⟩ := S1.C1c.atSlot_demand hu hcu
  have hleg : D4.testLeg q.1 = D4.mainLeg q.1 := by simp [D4.testLeg,he.legs,hl]
  have hm : (D4.mainLeg q.1).length - 1 ≤ MatJoint.common q.1 := by
    unfold MatJoint.common
    rw [hleg,min_self]
    exact Nat.le_findGreatest le_rfl rfl
  have hs : MatJoint.common q.1 ≤ (D4.mainLeg q.1).length - 1 :=
    (Nat.findGreatest_le _).trans (min_le_left _ _)
  unfold MatJoint.length armIndex
  rw [hleg]
  omega

private theorem raw_small (I : IRec2 d) (q : D4.Inc d)
    (hu : u ∈ D4.atSlot L x w wd j name s) (he : S3w.Same u q)
    (hc : D4.demand q.1 ∨ q.1.ch = .mat) :
    W₀ (I,q) ≤ C₀ * dpow (d-1) ((1 - e₀) * ((M₀ q.1-1:ℕ):ℝ)) := by
  rcases hc with hde | hmat
  · have ha : W₀ (I,q) ≤ z10RowBound hd Q ε h p x w (fun _ => ρ₀⁻¹) (I,q) := by
      by_cases hm : q.1.ch = .mat <;> simp [edgeCap,hm]
    unfold z10RowBound at ha
    dsimp only at ha
    cases hℓ : reqShortLabel hd Q ε h p x (P7.ask x w hd (I,q)) with
    | none =>
      rw [hℓ] at ha
      have hd' : (2:ℝ) ≤ d := by exact_mod_cast hd
      exact ha.trans (mul_nonneg (mul_nonneg (by linarith only [hd']) (Cz4All_nonneg hd ε h))
        (dpow_nonneg _ _))
    | some ℓ =>
      rw [hℓ] at ha
      have hM : M₀ q.1 = ℓ.m0 + 1 := (demand_length x w q hu he hde).trans
        (ReqRead.z_req hd Q ε h p x (P7.ask x w hd (I,q)) hde hℓ).1
      rw [hM, Nat.add_sub_cancel]
      exact ha.trans (min_le_left _ _)
  · have ha : W₀ (I,q) ≤ matUniform hd ε h q.1 := by
      simp [edgeCap,hmat]
    unfold matUniform at ha
    rwa [mul_assoc]

private theorem raw_radius (e : P7.Entry d) :
    W₀ e ≤ zRadius hd ε h e.2.1.rho * ρ₀⁻¹ := by
  have ha : W₀ e ≤ zRestricted hd Q ε h p x w e * ρ₀⁻¹ := by
    by_cases hm : e.2.1.ch = .mat <;> simp [edgeCap,hm]
  exact ha.trans (mul_le_mul_of_nonneg_right
    ((zRestricted_le hd Q ε h p x w e).trans (zEnvelope_le hd Q ε h p x w e))
    (inv_nonneg.mpr (rate_pos hd ε h).le))

theorem edge_raw (I : IRec2 d) (q : D4.Inc d)
    (hu : u ∈ D4.atSlot L x w wd j name s) (he : S3w.Same u q)
    (hc : D4.demand q.1 ∨ q.1.ch = .mat) :
    W₀ (I,q) ≤ B₀ * ((d:ℝ)⁻¹)^(M₀ q.1) *
      Real.exp (17 * β₀ * (M₀ q.1:ℝ) - 125 * σ₀ * (q.1.rho:ℝ)) :=
  interpolate hd ε h _ _ (raw_small hd Q ε h p x w I q hu he hc)
    (raw_radius hd Q ε h p x w (I,q))

end CritFPTAS.CA1V2J.P16.P16K3.ReqFine
