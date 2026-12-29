import CritFPTAS.CA1V2_P16K3_StopSparse
import CritFPTAS.CA1V2_P16K3_StopSum

/-! Constants for the U4 correction at small and moderate depths.
A fixed shift in the gap makes the U6 geometric threshold apply with
the same slope 4 used by the moderate-distance count. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.Stop
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi ConcreteD SCLevels SCLevelsN1518
open altAgy altAgy.ShiftedN15 altAgyR2
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

variable {d : ℕ} (hd : 2 ≤ d) (ε : ℝ) (h : 0 < ε)

def shift : ℕ := (D0.layout hd ε).Lblk + (D0.layout hd ε).bblk + 4
def cj : ℝ := ((tips (d-1) (D0.len d (D0.small hd ε))).card : ℝ)
def ce : ℝ := (|D0.proj5 hd ε| + C_u6 hd ε h) * (d : ℝ) ^ shift hd ε

lemma ce_nn : 0 ≤ ce hd ε h :=
  mul_nonneg (add_nonneg (abs_nonneg _) (C_u6_nonneg hd ε h))
    (pow_nonneg (Nat.cast_nonneg _) _)

lemma shift_bound (g : ℕ) :
    (|D0.proj5 hd ε| + C_u6 hd ε h) *
      ((d : ℝ)⁻¹ * Real.exp (D0.early hd ε)) ^ g ≤
    SCStops.Bm d (ce hd ε h) (D0.early hd ε) (g + shift hd ε) := by
  have hd0 : 0 < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hC := C_u6_nonneg hd ε h
  have he : ce hd ε h * ((d : ℝ)⁻¹) ^ (g + shift hd ε) =
      (|D0.proj5 hd ε| + C_u6 hd ε h) * ((d : ℝ)⁻¹) ^ g := by
    rw [ce, pow_add, mul_comm ((d : ℝ)⁻¹ ^ g), ← mul_assoc,
      mul_assoc (|D0.proj5 hd ε| + _), ← mul_pow, mul_inv_cancel₀ hd0.ne', one_pow, mul_one]
  rw [SCStops.Bm, he, mul_pow, ← mul_assoc, ← Real.exp_nat_mul]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [Real.exp_le_exp, mul_comm (g : ℝ)]
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.le_add_right _ _)) (D0.early_pos hd h).le

set_option linter.defProp false in
def countSparse :=
  ConcreteEU4.N.n9p_of_lvn9w hd
    (lv_n9w hd (k3iface_nonroot hd) (SCCutsPre.cut_markov hd))
    (ConcreteEU4.N.kl_lift_jointLaw2 hd) 4 (P15.Certs.certRows hd (D0.cap hd ε)).Cadm 4 3
    (D0.copies d) ConcreteCA1.L.CmT (D0.stopSlope hd) (cj hd ε) (D0.n9loss hd) le_rfl
    (by decide) (by decide) ((show 1 ≤ 4 by decide).trans (D0.stopSlope_ge hd))
    (Nat.cast_nonneg _) (D0.n9loss_pos hd) le_rfl

local notation "C₀" => (D0.stops hd ε h)
local notation "M₀" => (D0.stopSlope hd)
local notation "N₀" => (Nst_sh hd ε)
local notation "c₁" => (Real.log d / 8)
local notation "c₂" => (Real.log d / (64 * ConcreteCA1.L.CmT * (M₀ : ℝ)))
local notation "t₀" => ((1 / 2 : ℝ) - 1 / ((4 : ℕ) : ℝ))

lemma c1_le : c₁ ≤ c1N9 d t₀ (D0.n9loss hd) := by
  refine le_trans ?_ (c1N9_apriori hd (min_le_left _ _))
  push_cast
  linarith

lemma c2_le :
    c₂ ≤ c2N9 d t₀ ConcreteCA1.L.CmT (1 / (M₀ : ℝ)) (D0.n9loss hd) := by
  have hm := D0.stopSlope_pos hd
  have hM : 1 ≤ (M₀ : ℝ) := Nat.one_le_cast.mpr
    ((show 1 ≤ 4 by decide).trans (D0.stopSlope_ge hd))
  refine le_trans ?_ (c2N9_apriori hd (by decide) ((div_le_one hm).mpr hM)
    (by norm_num) (min_le_right _ _))
  have hc : (0 : ℝ) < ConcreteCA1.L.CmT := Nat.cast_pos.mpr (by decide)
  have hl := ConcreteCA1.L.log_pos_of_two_le hd
  field_simp
  linarith

set_option linter.defProp false in
/-- All choices are made before the graph, slot and environment. -/
def dyn (hδ : D0.markLoss hd ≤ δcapSh hd) (hM : M_sh hd = M₀) :=
  let h₀ := D0.stops_side hd h
  let h₁ := h₀.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  let hCG : 2 * Cg_sh hd ≤ (M₀ : ℝ) * κ_sh hd := by
    rw [← hM]
    linarith only [Cg_sh_nonneg hd, four_Cg_le_M_sh_κ hd hδ]
  SCStops.Sys.u5_dyn d 4 M₀ N₀ M₀ (ce hd ε h) (D0.early hd ε) (C₀).b (C₀).Crho
    (cj hd ε) (countSparse hd ε).choose c₁ c₂ (C15_sh hd 0) (Cg_sh hd) (κ_sh hd)
    hd (by decide) (D0.stopSlope_ge hd) h₀.1 (ce_nn hd ε h) (D0.early_pos hd h).le
    h₁.1 h₁.2.1 h₁.2.2.1 h₁.2.2.2.1 h₁.2.2.2.2.1 h₁.2.2.2.2.2.1
    (κ_sh_pos hd hδ) (Cg_sh_nonneg hd) hCG (D0.countRho hd ε).choose_spec.1
    (Nat.cast_nonneg _) (countSparse hd ε).choose_spec.1 (C15_sh_nonneg hd 0)

end CritFPTAS.CA1V2J.P16.P16K3.Stop
end
