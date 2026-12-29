import CritFPTAS.CA1V2_P16K3_TermHigh
import CritFPTAS.CA1V2_P16K3_StopPrice

/-! The trajectory, switch, and low-query costs of a short physical terminal.
The slope of the query range is absorbed before summing arms. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.ShortForm
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words ConcreteD
open P16 altAgy altAgy.ShiftedN15 altAgyR2 SCStops
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 4096

def armRate (d R : ℕ) : ℝ :=
  ((d : ℝ)⁻¹) ^ R * Real.exp (ConcreteCA1.L.gammaT ^ 2 / 256 * Real.log d * (R : ℝ))

def altRate (d a : ℕ) : ℝ := Real.exp (-(cAlt d / 4 * (a : ℝ)))

theorem armRate_nn (d R : ℕ) : 0 ≤ armRate d R :=
  mul_nonneg (pow_nonneg (by positivity) _) (Real.exp_pos _).le

theorem altRate_pos (d a : ℕ) : 0 < altRate d a := Real.exp_pos _

variable {d : ℕ} (hd : 2 ≤ d) (ε : ℝ) (h : 0 < ε)
local notation "s₀" => (D0.small hd ε)
local notation "β₀" => (D0.beta hd ε)
local notation "τ₀" => (D0.tube hd ε h)
local notation "M₀" => (D0.stopSlope hd)
local notation "N₀" => (Nst_sh hd ε)
local notation "C₀" => (Terminal.commonCost hd ε h)
local notation "c₀" => (cAlt d)

def menuBase : ℝ := (d : ℝ) * C₀ * Real.exp (s₀ + τ₀ * (2 + 5 * (M₀ : ℝ) + N₀))

def queryPrice (R a : ℕ) : ℝ :=
  Real.exp (τ₀ * ((R + a + 2 + Ng M₀ N₀ (gOf 3 (R+a)) : ℕ) : ℝ))

def rowPrice (R a : ℕ) : ℝ :=
  C₀ * SC.Proj.dpow (d - 1)
    (ConcreteCA1.L.alphaK5T d s₀ * (1 - etaAlt) * ((R - 1 : ℕ) : ℝ)) *
    Real.exp (β₀ * R - c₀ / 2 * a)

theorem common_nn : 0 ≤ C₀ :=
  add_nonneg (mul_nonneg (outputConst_nonneg _) (C_altDiff_pos hd ε h).le)
    (mul_nonneg (C_u1_nonneg hd ε h) (cKap_nonneg _ _))

theorem menuBase_nn : 0 ≤ menuBase hd ε h :=
  mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (common_nn hd ε h)) (Real.exp_pos _).le

theorem queryPrice_pos (R a : ℕ) : 0 < queryPrice hd ε h R a := Real.exp_pos _

theorem rowPrice_nn (R a : ℕ) : 0 ≤ rowPrice hd ε h R a :=
  mul_nonneg (mul_nonneg (common_nn hd ε h) (SC.Proj.dpow_nonneg _ _)) (Real.exp_pos _).le

include h in
private theorem small_alt : s₀ ≤ c₀ / 32 := by
  unfold cAlt etaAlt
  linarith only [small_le_c1G7_log hd ε h]

private theorem query_rate : τ₀ * (1 + (M₀ : ℝ)) ≤ c₀ / 8 := by
  have hβ := Terminal.beta_alt hd ε h
  have hβ' : β₀ ≤ 3 * Real.log d := by
    have hl := ConcreteCA1.L.log_pos_of_two_le hd
    unfold cAlt at hβ
    linarith only [hβ, hl, mul_le_mul_of_nonneg_right etaAlt_lt_half.le hl.le]
  have hc : 0 < (D0.cap hd ε : ℝ) :=
    Nat.cast_pos.mpr ((show 0 < 97 by decide).trans_le (D0.cap_ge hd ε))
  have hs : s₀ * 64 ≤ D0.upperB hd ε := by
    unfold D0.small D0.upperB
    rw [div_mul_eq_mul_div]
    apply (div_le_div_iff₀ (by positivity) hc).mpr
    linarith only [mul_le_mul_of_nonneg_right hβ' hc.le, ConcreteCA1.L.log_pos_of_two_le hd]
  have hm := (mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg M₀)).trans
    (D0.upperB_lt hd h).le
  have ht := tube_le_small_div_16 hd ε h
  have hs' := small_alt hd ε h
  linarith only [hm, hβ, hs', ht, mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg M₀),
    cAlt_pos hd]

private theorem cover_rate (R a : ℕ) :
    Real.exp (s₀ / 2 * ((R+2 : ℕ) : ℝ)) * queryPrice hd ε h R a *
      Real.exp (β₀ * R - c₀ / 2 * a) * Real.exp (s₀ * a) ≤
    Real.exp (s₀ + τ₀ * (2 + 5 * (M₀ : ℝ) + N₀)) *
      Real.exp (2 * c₀ * R) * altRate d a := by
  have hc := cAlt_pos hd
  have hs := small_alt hd ε h
  have hq := query_rate hd ε h
  have hb := Terminal.beta_alt hd ε h
  have hR : s₀ / 2 + τ₀ * (1 + (M₀ : ℝ)) + β₀ ≤ 2 * c₀ := by linarith
  have ha : τ₀ * (1 + (M₀ : ℝ)) - c₀ / 2 + s₀ ≤ -(c₀ / 4) := by linarith
  unfold queryPrice Ng gOf altRate
  simp only [← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  push_cast
  linarith only [mul_le_mul_of_nonneg_right hR (Nat.cast_nonneg R),
    mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg a)]

include h in
private theorem arm_bound {r : ℕ} (hr1 : 1 ≤ r) :
    SC.Proj.dpow (d - 1)
      (ConcreteCA1.L.alphaK5T d s₀ * (1 - etaAlt) * ((r - 1 : ℕ) : ℝ)) *
      Real.exp (2 * c₀ * (r : ℝ)) ≤ (d : ℝ) * armRate d r := by
  unfold armRate
  rw [← mul_assoc]
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hd_eq : ((d - 1 + 1 : ℕ) : ℝ) = (d : ℝ) := by exact_mod_cast (show d - 1 + 1 = d by omega)
  have hl := ConcreteCA1.L.log_pos_of_two_le hd
  have hsm := small_le_c1G7_log hd ε h
  have hη_lt := etaAlt_lt_half
  have hη_pos := etaAlt_pos
  have hα_half := alphaK5T_ge_half hd ε h
  have hα_le1 : ConcreteCA1.L.alphaK5T d (D0.small hd ε) ≤ 1 := by
    unfold ConcreteCA1.L.alphaK5T
    have : 0 ≤ D0.small hd ε / (4 * Real.log d) := div_nonneg (D0.small_pos hd h).le (by positivity)
    linarith
  have hcoeff_le1 : ConcreteCA1.L.alphaK5T d (D0.small hd ε) * (1 - etaAlt) ≤ 1 :=
    mul_le_one₀ hα_le1 (by linarith) (by linarith)
  have hr_cast : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by rw [Nat.cast_sub hr1, Nat.cast_one]
  have hLHS : SC.Proj.dpow (d - 1) (ConcreteCA1.L.alphaK5T d (D0.small hd ε) * (1 - etaAlt) * ((r - 1 : ℕ) : ℝ)) =
      Real.exp (-(Real.log d * (ConcreteCA1.L.alphaK5T d (D0.small hd ε) * (1 - etaAlt) * ((r : ℝ) - 1)))) := by
    unfold SC.Proj.dpow
    rw [hd_eq, Real.rpow_def_of_pos hd0, hr_cast]; ring_nf
  have hRHS : (d : ℝ) * ((d : ℝ)⁻¹) ^ r = Real.exp (Real.log d - Real.log d * (r : ℝ)) := by
    rw [Real.exp_sub, Real.exp_log hd0, mul_comm (Real.log (d : ℝ)) (r : ℝ), Real.exp_nat_mul, Real.exp_log hd0, inv_pow, div_eq_mul_inv]
  rw [hLHS, hRHS, ← Real.exp_add, ← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have hloss : (1 - ConcreteCA1.L.alphaK5T d s₀ * (1 - etaAlt)) * Real.log d +
      2 * c₀ ≤ ConcreteCA1.L.gammaT ^ 2 / 256 * Real.log d := by
    have hα : (1 - ConcreteCA1.L.alphaK5T d s₀) * Real.log d = s₀ / 4 := by
      unfold ConcreteCA1.L.alphaK5T
      field_simp [hl.ne']
      ring
    have h2 : ConcreteCA1.L.alphaK5T d s₀ * etaAlt * Real.log d ≤ etaAlt * Real.log d :=
      mul_le_mul_of_nonneg_right (mul_le_of_le_one_left hη_pos.le hα_le1) hl.le
    simp only [cAlt, etaAlt, SCGeom.c1G7] at hsm h2 ⊢
    linarith only [hα, h2, hsm, D0.small_pos hd h]
  have hterm1 : Real.log d * (ConcreteCA1.L.alphaK5T d s₀ * (1 - etaAlt)) ≤ Real.log d :=
    mul_le_of_le_one_right hl.le hcoeff_le1
  linarith only [hterm1, mul_le_mul_of_nonneg_right hloss (Nat.cast_nonneg r)]

theorem menu_decay {R : ℕ} (hR : 1 ≤ R) (a : ℕ) :
    Real.exp (s₀ / 2 * ((R+2 : ℕ) : ℝ)) * queryPrice hd ε h R a *
      rowPrice hd ε h R a * Real.exp (s₀ * a) ≤
      menuBase hd ε h * armRate d R * altRate d a := by
  let D := SC.Proj.dpow (d - 1)
    (ConcreteCA1.L.alphaK5T d s₀ * (1 - etaAlt) * ((R - 1 : ℕ) : ℝ))
  have hD : 0 ≤ D := SC.Proj.dpow_nonneg _ _
  have hC := common_nn hd ε h
  let H := Real.exp (s₀ + τ₀ * (2 + 5 * (M₀ : ℝ) + N₀))
  refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left (cover_rate hd ε h R a)
    (mul_nonneg hC hD)).trans ?_)
  · unfold rowPrice
    dsimp only [D]
    ring
  refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left (arm_bound hd ε h hR)
    (mul_nonneg (mul_nonneg hC (show 0 ≤ H from (Real.exp_pos _).le))
      (altRate_pos d a).le)).trans_eq ?_)
  · dsimp only [D,H]
    ring
  · unfold menuBase
    dsimp only [H]
    ring

end CritFPTAS.CA1V2J.P16.P16K3.ShortForm
end
