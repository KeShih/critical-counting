import CritFPTAS.CA1V2_P16K3_ReqEdges

/-! Interpolation of the two Z4 envelopes before summing over radii.
The loss depends on the joint arm length and the retained radius
discount pays both the row and its alternative window. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.ReqFine
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words SC.Proj SCShort P16 P16K
open scoped Classical
open altAgy altAgy.W2 altAgyR2 ReqRead
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 4096

variable {d : ℕ} (hd : 2 ≤ d) (ε : ℝ) (h : 0 < ε)
local notation "L₀" => (Real.log d)
local notation "β₀" => (D0.beta hd ε)
local notation "s₀" => (D0.small hd ε)
local notation "σ₀" => (D0.small hd ε / 65536)
local notation "a₀" => (aZ2 hd ε)
local notation "e₀" => (epsZ8 hd ε)
local notation "ρ₀" => (ReqRead.rate hd ε h)
local notation "C₀" => (((d:ℝ)-1) * Cz4All hd ε h)
local notation "C₁" => (((d:ℝ)-1) * (CetaZ8 hd ε (CgZ4 hd ε) * Cz4All hd ε h) * ρ₀⁻¹)

def base : ℝ := max ((d:ℝ) * C₀) C₁
local notation "B₀" => (base hd ε h)

theorem base_nn : 0 ≤ B₀ := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  exact le_max_of_le_left (mul_nonneg (Nat.cast_nonneg _)
    (mul_nonneg (by linarith only [hd']) (Cz4All_nonneg hd ε h)))

include h in
private theorem radius_loss :
    125 * σ₀ ≤ (16 * β₀ / L₀) * (3 * a₀ / 4) := by
  have hl := ConcreteCA1.L.log_pos_of_two_le hd
  have hb := D0.beta_pos hd h
  have hc : 0 < (D0.cap hd ε : ℝ) := by
    exact_mod_cast lt_of_lt_of_le (by decide : 0 < 97) (D0.cap_ge hd ε)
  unfold D0.small aZ2
  field_simp
  linarith only [hc]

include h in
private theorem mix (M N : ℝ) (hM : 0 ≤ M) (hN : 0 ≤ N) :
    min (-L₀ * M + β₀ / 8 * M) (-(3 * a₀ / 4 * N)) ≤
      -L₀ * M + (17 * β₀ * M - 125 * σ₀ * N) := by
  let u := 16 * β₀ / L₀
  have hl := ConcreteCA1.L.log_pos_of_two_le hd
  have hb := D0.beta_pos hd h
  have hu : 0 < u := div_pos (by positivity) hl
  have hu' : u < 1 := (div_lt_iff₀ hl).mpr (by
    linarith only [hl,beta_le_tiny_log hd ε h])
  have he : u * L₀ = 16 * β₀ := div_mul_cancel₀ _ hl.ne'
  have h₁ : ((1-u) * (β₀ / 8) + u * L₀) * M ≤ 17 * β₀ * M := by
    refine mul_le_mul_of_nonneg_right ?_ hM
    rw [he]
    linarith only [hb,mul_pos hu hb]
  have h₂ : 125 * σ₀ * N ≤ u * (3 * a₀ / 4) * N :=
    mul_le_mul_of_nonneg_right (radius_loss hd ε h) hN
  rw [min_le_iff]
  by_contra! hk
  linarith only [mul_lt_mul_of_pos_left hk.1 (sub_pos.mpr hu'),
    mul_lt_mul_of_pos_left hk.2 hu,h₁,h₂]

include h in
private theorem short_pow (M : ℕ) :
    dpow (d-1) ((1 - e₀) * ((M-1:ℕ):ℝ)) ≤
      (d : ℝ) * Real.exp (-L₀ * (M:ℝ) + β₀ / 8 * (M:ℝ)) := by
  have hd' : 0 < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hl := ConcreteCA1.L.log_pos_of_two_le hd
  have hε : e₀ * L₀ ≤ β₀ / 8 := by
    have hs : e₀ ≤ decRate hd ε / 2 := min_le_left _ _
    refine (mul_le_mul_of_nonneg_right hs hl.le).trans_eq ?_
    unfold decRate
    field_simp
    ring
  have he : ((d-1+1:ℕ):ℝ) = d := by exact_mod_cast (by omega : d-1+1=d)
  have h₁ : (M:ℝ) ≤ ((M-1:ℕ):ℝ) + 1 := by exact_mod_cast (by omega : M ≤ M-1+1)
  have h₂ : ((M-1:ℕ):ℝ) ≤ (M:ℝ) := by exact_mod_cast Nat.sub_le M 1
  rw [dpow,he,Real.rpow_def_of_pos hd']
  refine le_trans ?_ (le_of_eq (congrArg
    (fun z : ℝ => z * Real.exp (-L₀ * (M:ℝ) + β₀ / 8 * (M:ℝ))) (Real.exp_log hd')))
  rw [← Real.exp_add, Real.exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left h₁ hl.le,
    mul_le_mul_of_nonneg_right hε (Nat.cast_nonneg (α := ℝ) (M-1)),
    mul_le_mul_of_nonneg_left h₂ (D0.beta_pos hd h).le]

theorem interpolate (M N : ℕ) {y : ℝ}
    (h₁ : y ≤ C₀ * dpow (d-1) ((1 - e₀) * ((M-1:ℕ):ℝ)))
    (h₂ : y ≤ zRadius hd ε h N * ρ₀⁻¹) :
    y ≤ B₀ * ((d:ℝ)⁻¹)^M * Real.exp (17 * β₀ * (M:ℝ) - 125 * σ₀ * (N:ℝ)) := by
  have hd' : (2:ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : 0 < (d:ℝ) := by linarith only [hd']
  have he : ((d:ℝ)⁻¹)^M = Real.exp (-L₀ * (M:ℝ)) := by
    rw [neg_mul,Real.exp_neg,mul_comm L₀,Real.exp_nat_mul,Real.exp_log hd0,inv_pow]
  rw [he,mul_assoc,← Real.exp_add]
  rcases min_le_iff.mp (mix hd ε h M N (Nat.cast_nonneg _) (Nat.cast_nonneg _)) with hA|hB
  · have hC : 0 ≤ C₀ := mul_nonneg (by linarith only [hd']) (Cz4All_nonneg hd ε h)
    refine (h₁.trans (mul_le_mul_of_nonneg_left (short_pow hd ε h M) hC)).trans ?_
    rw [← mul_assoc,mul_comm C₀]
    exact mul_le_mul (le_max_left _ _) (Real.exp_le_exp.mpr hA)
      (Real.exp_pos _).le (base_nn hd ε h)
  · unfold zRadius at h₂
    rw [mul_right_comm _ (Real.exp _)] at h₂
    exact h₂.trans (mul_le_mul (le_max_right _ _) (Real.exp_le_exp.mpr hB)
      (Real.exp_pos _).le (base_nn hd ε h))

end CritFPTAS.CA1V2J.P16.P16K3.ReqFine
