import CriticalCounting.Walks.Prop31.Final.JMass
import CriticalCounting.Walks.Prop31.WordA.Cost

/-!
# Walks Prop 3.1, lane L18-J: removing the calibration multiplier; crude node bound

Paper (*Critical Ising and hard-core counting by compressing walks*, §9.2, tex 756–759):

> Fixing `χ, t` and a candidate site `y` first, (eq:join) bounds the sum over `p` by
> `P(G(x,y) + nδ)`, since the earlier word erasures are fixed. The extra exponential multiplier has
> bounded lifted norm.

and B3 §7 / L15 `JoinNode` ("uses of (eq:join) are [...] multiplied by bounded same-sign lifted
multipliers, which is allowed because `‖M U_p u‖ ≤ ‖M‖ ‖U_p u‖`").

## Main statements
* **`nrm2_nodeW_le_mul`**: at a node whose two compared angles are `InpOK` (in range),
  `‖(e^{h}(Y¹−Y⁰))~u‖² ≤ (64e⁵b²)² ‖(Y¹−Y⁰)~u‖²` (L6 `toE_lift_mul`, L16 `lift_expH_le`).
* `norm_calW_le`: `|e^{h(X)}(Y¹−Y⁰)| ≤ 2e³` for inputs in `[0,2]`, `0 ≤ κ₀ ≤ 1`, `b > 0`.
* **`nrm2_nodeW_crude`**: at every node, `‖(e^{h}(Y¹−Y⁰))~u‖² ≤ (8(m+1))^s (2e³)² ‖u‖²`
  (L6 `lift_crude`; used for the non-retained outer prefixes).

## Deviations
None.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset

namespace CriticalCounting.Walks.Prop31.Final

open CriticalCounting CriticalCounting.Walks.HardCore CriticalCounting.Walks.Prop31.Lift
  CriticalCounting.Walks.Prop31.Scale CriticalCounting.Walks.Prop31.Word
  CriticalCounting.Walks.Prop31.WordA CriticalCounting.Walks.Prop31.FC
  CriticalCounting.Walks.Prop31.Sec8.Holo

/-- The squared bound `(64 e⁵ b²)²` of the lifted calibration multiplier. -/
def calK (b : ℝ) : ℝ := (64 * Real.exp 5 * b ^ 2) ^ 2

lemma calK_nonneg (b : ℝ) : 0 ≤ calK b := sq_nonneg _

lemma one_le_calK {b : ℝ} (hb : 1 ≤ b) : 1 ≤ calK b := by
  unfold calK
  have h5 : 1 ≤ Real.exp 5 := Real.one_le_exp (by norm_num)
  have hb2 : 1 ≤ b ^ 2 := one_le_pow₀ hb
  have h1 : 1 ≤ 64 * Real.exp 5 * b ^ 2 := by nlinarith
  nlinarith

section Node

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] {Ω : ι → Type*}
  [∀ j, DecidableEq (Ω j)] [∀ j, Fintype (Ω j)]

/-- **The calibration multiplier removed** at an in-range node. -/
theorem nrm2_nodeW_le_mul {ρ : ∀ j, Ω j → ℝ} (hρ : ∀ j ω, 0 < ρ j ω) (s : ℕ) {α : ℝ}
    (hα : 0 < α) (sg : Sgn) (hd : 2 ≤ d) {κ₀ b γ : ℝ} (hκ : 0 ≤ κ₀) (hκ1 : κ₀ ≤ 1)
    (hb : 1 ≤ b) (hγ : γ ≤ 1 / (8 * b)) (v : V) (Wf : Asg Ω → Finset V) (y : Option V)
    (h0 : InpOK (simE hρ s hα sg) γ (inY0 G d s Wf y))
    (h1 : InpOK (simE hρ s hα sg) γ (inY1 G d s v Wf y)) (u : Asg Ω → ℂ) :
    nrm2 ρ s (lift ρ α s sg (nodeW G d κ₀ b v Wf y) u) ≤
      calK b * nrm2 ρ s (lift ρ α s sg
        (fun a => (angO G d ((Wf a).erase v) y : ℂ) - (angO G d (Wf a) y : ℂ)) u) := by
  set E : Asg Ω → ℂ := fun a => (Real.exp (1 * calH κ₀ b (angO G d (Wf a) y - yStar d)
    (angO G d ((Wf a).erase v) y - yStar d)) : ℂ) with hEdef
  set D : Asg Ω → ℂ := fun a => (angO G d ((Wf a).erase v) y : ℂ) - (angO G d (Wf a) y : ℂ)
    with hDdef
  have hW : nodeW G d κ₀ b v Wf y = fun a => E a * D a := by
    funext a
    simp only [nodeW, calW, hEdef, hDdef, one_mul]
    push_cast; ring
  have hE := lift_expH_le (simE hρ s hα sg) hd 1 hκ hκ1 hb hγ h0 h1
  rw [abs_one, mul_one] at hE
  have hEeq : (fun a : AsgS Ω s => E a.1) = fun a => (Real.exp (1 * calH κ₀ b
      (inY0 G d s Wf y a - yStar d) (inY1 G d s v Wf y a - yStar d)) : ℂ) := rfl
  have hK : 0 ≤ 64 * Real.exp 5 * b ^ 2 := by positivity
  have key : ‖toE ρ s (lift ρ α s sg (nodeW G d κ₀ b v Wf y) u)‖ ≤
      (64 * Real.exp 5 * b ^ 2) * ‖toE ρ s (lift ρ α s sg D u)‖ := by
    rw [hW, toE_lift_mul hρ s hα sg E D u, ← liftCLM_simE hρ s hα, hEeq]
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    exact mul_le_mul_of_nonneg_right hE (norm_nonneg _)
  rw [← norm_toE_sq s hρ, ← norm_toE_sq s hρ]
  unfold calK
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) key 2

/-- `|e^{h(X)}(Y¹ − Y⁰)| ≤ 2e³` for inputs in `[0, 2]`. -/
lemma abs_calW_le (hd : 2 ≤ d) {κ₀ b : ℝ} (hκ : 0 ≤ κ₀) (hκ1 : κ₀ ≤ 1) (hb : 0 < b)
    {Y0 Y1 : ℝ} (h0 : Y0 ∈ Set.Icc (0 : ℝ) 2) (h1 : Y1 ∈ Set.Icc (0 : ℝ) 2) :
    |calW d κ₀ b Y0 Y1| ≤ 2 * Real.exp 3 := by
  have hy0 := CriticalCounting.yStar_pos hd
  have hy2 := yStar_lt_two hd
  obtain ⟨a0, a2⟩ := h0
  obtain ⟨b0, b2⟩ := h1
  set X1 := Y0 - yStar d
  set X2 := Y1 - yStar d
  have hX1 : X1 ^ 2 ≤ 4 := by nlinarith
  have hX2 : X2 ^ 2 ≤ 4 := by nlinarith
  have hsq : Real.sqrt (1 + b ^ 2 * (X1 ^ 2 + X2 ^ 2)) ≤ 1 + 3 * b := by
    rw [show (1 + 3 * b) = Real.sqrt ((1 + 3 * b) ^ 2) from (Real.sqrt_sq (by linarith)).symm]
    refine Real.sqrt_le_sqrt ?_
    nlinarith
  have hH : calH κ₀ b X1 X2 ≤ 3 := by
    unfold calH
    have hkb : 0 ≤ κ₀ / b := div_nonneg hκ hb.le
    calc κ₀ / b * (Real.sqrt (1 + b ^ 2 * (X1 ^ 2 + X2 ^ 2)) - 1) ≤ κ₀ / b * (3 * b) :=
          mul_le_mul_of_nonneg_left (by linarith) hkb
      _ = 3 * κ₀ := by field_simp
      _ ≤ 3 := by linarith
  unfold calW
  rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  have hd' : |Y1 - Y0| ≤ 2 := abs_le.2 ⟨by linarith, by linarith⟩
  calc Real.exp (calH κ₀ b X1 X2) * |Y1 - Y0| ≤ Real.exp 3 * 2 :=
        mul_le_mul (Real.exp_le_exp.2 hH) hd' (abs_nonneg _) (Real.exp_pos _).le
    _ = 2 * Real.exp 3 := by ring

/-- **The crude bound at any node** (L6 `lift_crude`). -/
theorem nrm2_nodeW_crude {ρ : ∀ j, Ω j → ℝ} (hρ : ∀ j ω, 0 < ρ j ω)
    (hρ1 : ∀ j, ∑ ω, ρ j ω ≤ 1) {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) (s : ℕ) (sg : Sgn)
    (hd : 2 ≤ d) {κ₀ b : ℝ} (hκ : 0 ≤ κ₀) (hκ1 : κ₀ ≤ 1) (hb : 0 < b) (v : V)
    (Wf : Asg Ω → Finset V) (y : Option V) (u : Asg Ω → ℂ) :
    nrm2 ρ s (lift ρ α s sg (nodeW G d κ₀ b v Wf y) u) ≤
      (8 * ((Fintype.card ι : ℝ) + 1)) ^ s * (2 * Real.exp 3) ^ 2 * nrm2 ρ s u := by
  refine lift_crude hρ hρ1 hα hα1 s sg _ (by positivity) (fun a _ => ?_) u
  simp only [nodeW, Complex.norm_real, Real.norm_eq_abs]
  exact abs_calW_le hd hκ hκ1 hb (angO_mem hd _ _) (angO_mem hd _ _)

end Node

end CriticalCounting.Walks.Prop31.Final
