import CritFPTAS.CA1V2_P16K3_ReqFineRaw
import CritFPTAS.CA1V2_P16K3_ReqLive

/-! The radius envelope pays the support tilt of the actual Z4 row.
A nonzero change gives the window bound independently of the role. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.ReqFine
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words SC.Proj SCShort P16 P16K
open scoped Classical
open altAgy altAgy.W2 altAgyR2 ReqRead P7K
set_option autoImplicit false
set_option maxHeartbeats 680000
set_option maxRecDepth 4096

variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d) (w : Word d x.t)
local notation "β₀" => (D0.beta hd ε)
local notation "s₀" => (D0.small hd ε)
local notation "σ₀" => (D0.small hd ε / 65536)
local notation "ν₀" => (D0.tube hd ε h)
local notation "G₀" => (CgZ4 hd ε)
local notation "C₀" => (σ₀ * (17 * (CgZ4 hd ε:ℝ) + 19) + 2 * s₀)
local notation "W₀" => (ReqRead.edgeCap hd Q ε h p x w)
local notation "M₀" => MatJoint.length

def price : ℝ := base hd ε h * Real.exp C₀

theorem price_nn : 0 ≤ price hd ε h :=
  mul_nonneg (base_nn hd ε h) (Real.exp_pos _).le

include h in
private theorem rates : σ₀ + s₀ ≤ β₀ := by
  have hs := D0.small_pos hd h
  have he : s₀ * (64 * ((D0.cap hd ε:ℝ) + 1)) = β₀ :=
    div_mul_cancel₀ _ (by positivity)
  linarith only [hs,he,mul_nonneg hs.le (Nat.cast_nonneg (α:=ℝ) (D0.cap hd ε))]

include h in
private theorem budget (r : RowD) (τ : ℝ) (hτ : τ ≤ σ₀) (hz : r.term = .z4)
    (ht : r.traj ≤ 2 * M₀ r) (hw : r.suppWin.card ≤ G₀ + 2 * r.rho) :
    τ * ((r.kappa : ℝ) + 1) + 8 * σ₀ * ((r.suppWin.card : ℝ) + 2) +
        s₀ * (2 + (r.traj : ℝ)) +
        (17 * β₀ * (M₀ r:ℝ) - 125 * σ₀ * (r.rho:ℝ)) ≤
      C₀ + (19 * β₀ * (M₀ r:ℝ) - 8 * σ₀ * ((r.suppWin.card:ℝ) + r.rho)) := by
  have hA : (r.alt.map Prod.fst).getD 0 = r.suppWin.card := by
    cases ha : r.alt with
    | none => simp [RowD.suppWin,ha]
    | some pair =>
      obtain ⟨g,b⟩ := pair
      simp [RowD.suppWin,ha,Nat.card_Icc]
  have hK : r.kappa ≤ r.traj + r.suppWin.card + r.rho + 2 := by
    rw [← hA]
    cases ha : r.alt <;> simp [RowD.kappa,hz,ha] <;> omega
  have hs := D0.small_pos hd h
  have hs' : 0 < σ₀ := by positivity
  have hk : (r.kappa:ℝ) ≤ (r.traj:ℝ) + r.suppWin.card + r.rho + 2 := by exact_mod_cast hK
  have hg : (r.suppWin.card:ℝ) ≤ (G₀:ℝ) + 2 * r.rho := by exact_mod_cast hw
  have hm : (r.traj : ℝ) ≤ 2 * (M₀ r:ℝ) := by exact_mod_cast ht
  have htraj := mul_le_mul (rates hd ε h) hm (Nat.cast_nonneg _) (D0.beta_pos hd h).le
  linarith only [htraj, mul_le_mul_of_nonneg_right hτ
    (show 0 ≤ (r.kappa:ℝ) + 1 by positivity), mul_le_mul_of_nonneg_left hk hs'.le,
    mul_le_mul_of_nonneg_left hg hs'.le, mul_nonneg hs'.le (Nat.cast_nonneg (α:=ℝ) r.rho)]

variable {L : Plan d} {wd j : ℕ} {name : Option (TieName d)} {s : Fin d} {u : D4.Inc d}

theorem edge_paid_with (I : IRec2 d) (q : D4.Inc d)
    (hu : u ∈ D4.atSlot L x w wd j name s) (he : S3w.Same u q)
    (hc : D4.demand q.1 ∨ q.1.ch = .mat) (hz : q.1.term = .z4)
    (hw : q.1.suppWin.card ≤ G₀ + 2 * q.1.rho) (τ : ℝ) (hτ : τ ≤ σ₀) :
    Real.exp (τ * ((q.1.kappa : ℝ) + 1) + 8 * σ₀ * ((q.1.suppWin.card : ℝ) + 2) +
      s₀ * (2 + (q.1.traj : ℝ))) * W₀ (I,q) ≤
    price hd ε h * ((d:ℝ)⁻¹)^(M₀ q.1) *
      Real.exp (19 * β₀ * (M₀ q.1:ℝ) - 8 * σ₀ * ((q.1.suppWin.card:ℝ) + q.1.rho)) := by
  have hb := budget hd ε h q.1 τ hτ hz (traj_le x w q hu he) hw
  refine (mul_le_mul_of_nonneg_left (edge_raw hd Q ε h p x w I q hu he hc)
    (Real.exp_pos _).le).trans ?_
  rw [mul_left_comm (Real.exp _) (base .. * _),← Real.exp_add]
  refine (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hb)
    (mul_nonneg (base_nn hd ε h) (pow_nonneg (by positivity) _))).trans_eq ?_
  rw [Real.exp_add,price]
  exact (by ring)

theorem edge_paid (I : IRec2 d) (q : D4.Inc d)
    (hu : u ∈ D4.atSlot L x w wd j name s) (he : S3w.Same u q)
    (hc : D4.demand q.1 ∨ q.1.ch = .mat) (hz : q.1.term = .z4)
    (hw : q.1.suppWin.card ≤ G₀ + 2 * q.1.rho) :
    Real.exp (ν₀ * ((q.1.kappa : ℝ) + 1) + 8 * σ₀ * ((q.1.suppWin.card : ℝ) + 2) +
      s₀ * (2 + (q.1.traj : ℝ))) * W₀ (I,q) ≤
    price hd ε h * ((d:ℝ)⁻¹)^(M₀ q.1) *
      Real.exp (19 * β₀ * (M₀ q.1:ℝ) - 8 * σ₀ * ((q.1.suppWin.card:ℝ) + q.1.rho)) :=
  edge_paid_with hd Q ε h p x w I q hu he hc hz hw ν₀ (D0.tube_le_fine hd ε h)

theorem edge_live (I : IRec2 d) (q : D4.Inc d)
    (hu : u ∈ D4.atSlot L x w wd j name s) (he : S3w.Same u q)
    (hc : D4.demand q.1 ∨ q.1.ch = .mat) (hz : q.1.term = .z4)
    (η : D6.Sample (plan hd Q ε h) p x) (v : ℂ)
    (hne : ∃ B, unitChange (plan hd Q ε h) p x η (P7.ask x w hd (I,q)) B v ≠ 0) :
    Real.exp (ν₀ * ((q.1.kappa : ℝ) + 1) + 8 * σ₀ * ((q.1.suppWin.card : ℝ) + 2) +
      s₀ * (2 + (q.1.traj : ℝ))) * W₀ (I,q) ≤
    price hd ε h * ((d:ℝ)⁻¹)^(M₀ q.1) *
      Real.exp (19 * β₀ * (M₀ q.1:ℝ) - 8 * σ₀ * ((q.1.suppWin.card:ℝ) + q.1.rho)) := by
  refine edge_paid hd Q ε h p x w I q hu he hc hz ?_
  refine ReqRead.suppWin_le hd Q ε h p x w η v (I,q) ?_ hne
  change q.1.ch = .phys ∨ q.1.ch = .aux ∨ q.1.ch = .mat
  rcases hc with ha | ha
  · rcases of_decide_eq_true ha with ha | ha
    · exact Or.inl ha
    · exact Or.inr (Or.inl ha)
  · exact Or.inr (Or.inr ha)

end CritFPTAS.CA1V2J.P16.P16K3.ReqFine
