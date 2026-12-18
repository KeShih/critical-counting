import CriticalCounting.Walks.Prop31.WordA.HCal
import CriticalCounting.Walks.Prop31.WordA.Close
import CriticalCounting.Walks.Prop31.Join.ConvTanh

/-!
# Walks Prop 3.1, lane L16: node bounds `‖W̃u‖ ≲ ‖u‖` and `‖d̃u‖ ≲ ‖W̃u‖` (B4.2.1, B4.2.5)

Paper (*Critical Ising and hard-core counting by compressing walks*, §9.2):

> Use (eq:calibration) and denote the maximum of `‖W̃u‖` at the parent and its candidate children
> by `M_t`. [...] Then `‖(d̃_t + d̃_{ti})u‖ ⪯ b'_t` [...] since the conversion factors are bounded.

Blueprint B4.2.1 (`M_t ≤ C_M` from B4.0.1 and B4.0.2) and B4.2.5 (`‖s̃_t(j)u‖ ≤ C M_t`: the
log-vacancy change of a node is its calibrated difference times the bounded conversion factor
`c = e^{−h} m`, `m` the divided difference of `ℓ = −2 log cosh`).

## Main statements (L7's model `EuclideanSpace ℂ ι`, one similarity `Ψ`)
* `mdiv_lift`: `‖m̃‖ ≤ 2 + 2C_mγ` (L9 `mlift_close`; `C_m, γ_m` fixed, existential).
* **`lift_dLog_le`**: `‖(ℓ(Y¹) − ℓ(Y⁰))~ x‖ ≤ ‖m̃‖ · 64e⁵b² · ‖W̃ x‖` (pointwise identity
  `ℓ(Y¹) − ℓ(Y⁰) = m · e^{−h} · W` and the algebra homomorphism).
* On L6's `ℋ_s` (`nrm`, `toE`): **`nrm_nodeW_le`** (`‖W̃u‖ ≤ 320e⁵b²‖u‖`) and **`toE_nodeD_le`**
  (`‖d̃u‖ ≤ C_D ‖W̃u‖`) for a node whose two compared angles are `InpOK`.

## Deviations
Polynomial constants (`b²`) instead of fixed ones (R-B4a MINOR 2, R-B4b MINOR 3).
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset

namespace CriticalCounting.Walks.Prop31.WordA

open CriticalCounting CriticalCounting.Walks.Prop31.FC CriticalCounting.Walks.Prop31.Word
  CriticalCounting.Walks.Prop31.Lift CriticalCounting.Walks.Prop31.Sec8.Holo

universe u

/-! ### The divided difference of `ℓ` -/

/-- **`‖m̃‖ ≤ 2 + 2C_mγ`** for inputs in `[0,2]` within `γ ≤ γ_m` (L9). -/
theorem mdiv_lift : ∃ Cm > 0, ∃ γm > 0, ∀ {ι : Type u} [Fintype ι] [DecidableEq ι]
    (Ψ : EuclideanSpace ℂ ι ≃L[ℂ] EuclideanSpace ℂ ι) (Y0 Y1 : ι → ℝ) (γ : ℝ), 0 ≤ γ → γ ≤ γm →
    InpOK Ψ γ Y0 → InpOK Ψ γ Y1 →
    ‖liftCLM Ψ (fun a => ((Join.mDiv (Y0 a) (Y1 a) : ℝ) : ℂ))‖ ≤ 2 + 2 * Cm * γ := by
  obtain ⟨C, hC, γ₀, hγ₀, h⟩ := Join.mlift_close.{u} (A := 2) (by norm_num)
  refine ⟨C, hC, γ₀, hγ₀, fun {ι} _ _ Ψ Y0 Y1 γ hγ0 hγ h0 h1 => ?_⟩
  have hc := h Ψ Y0 Y1 γ hγ0 hγ h0.mem h1.mem h0.close h1.close
  have hD : ‖diagCLM (fun a => ((Join.mDiv (Y0 a) (Y1 a) : ℝ) : ℂ))‖ ≤ 2 :=
    norm_diagCLM_le (by norm_num) fun a => by
      rw [Complex.norm_real, Real.norm_eq_abs]; exact Join.abs_mDiv_le _ _
  calc ‖liftCLM Ψ (fun a => ((Join.mDiv (Y0 a) (Y1 a) : ℝ) : ℂ))‖
      = ‖diagCLM (fun a => ((Join.mDiv (Y0 a) (Y1 a) : ℝ) : ℂ)) +
          (liftCLM Ψ (fun a => ((Join.mDiv (Y0 a) (Y1 a) : ℝ) : ℂ)) -
            diagCLM (fun a => ((Join.mDiv (Y0 a) (Y1 a) : ℝ) : ℂ)))‖ := by rw [add_sub_cancel]
    _ ≤ _ := (norm_add_le _ _).trans (add_le_add hD hc)

/-! ### The log-vacancy change against the calibrated difference -/

section Pointwise

variable (d : ℕ)

/-- `ℓ(Y¹) − ℓ(Y⁰) = m(Y⁰,Y¹) · e^{−h} · W`. -/
lemma dLog_eq (κ₀ b Y0 Y1 : ℝ) :
    dLog Y0 Y1 = Join.mDiv Y0 Y1 *
      (Real.exp ((-1) * calH κ₀ b (Y0 - yStar d) (Y1 - yStar d)) * calW d κ₀ b Y0 Y1) := by
  unfold dLog calW
  rw [Join.ell_sub_eq]
  set c := calH κ₀ b (Y0 - yStar d) (Y1 - yStar d)
  have h : Real.exp ((-1) * c) * Real.exp c = 1 := by
    rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
  calc Join.mDiv Y0 Y1 * (Y1 - Y0)
      = Join.mDiv Y0 Y1 * ((Real.exp ((-1) * c) * Real.exp c) * (Y1 - Y0)) := by rw [h, one_mul]
    _ = _ := by ring

end Pointwise

section Lifted

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ℕ}

local notation "E" => EuclideanSpace ℂ ι

/-- **`‖d̃ x‖ ≤ ‖m̃‖ · 64e⁵b² · ‖W̃ x‖`.** -/
theorem lift_dLog_le (Ψ : E ≃L[ℂ] E) (hd : 2 ≤ d) {κ₀ b γ : ℝ} (hκ : 0 ≤ κ₀) (hκ1 : κ₀ ≤ 1)
    (hb : 1 ≤ b) (hγ : γ ≤ 1 / (8 * b)) {Y0 Y1 : ι → ℝ} (h0 : InpOK Ψ γ Y0) (h1 : InpOK Ψ γ Y1)
    {Cm : ℝ} (hm : ‖liftCLM Ψ (fun a => ((Join.mDiv (Y0 a) (Y1 a) : ℝ) : ℂ))‖ ≤ Cm) (x : E) :
    ‖liftCLM Ψ (fun a => (dLog (Y0 a) (Y1 a) : ℂ)) x‖ ≤
      Cm * (64 * Real.exp 5 * b ^ 2) *
        ‖liftCLM Ψ (fun a => (calW d κ₀ b (Y0 a) (Y1 a) : ℂ)) x‖ := by
  have hE := lift_expH_le Ψ hd (-1) hκ hκ1 hb hγ h0 h1
  rw [abs_neg, abs_one, mul_one] at hE
  have heq : (fun a => (dLog (Y0 a) (Y1 a) : ℂ)) = fun a =>
      ((Join.mDiv (Y0 a) (Y1 a) : ℝ) : ℂ) *
        ((Real.exp ((-1) * calH κ₀ b (Y0 a - yStar d) (Y1 a - yStar d)) : ℝ) : ℂ) *
          (calW d κ₀ b (Y0 a) (Y1 a) : ℂ) := by
    funext a
    rw [dLog_eq d κ₀ b]
    push_cast; ring
  rw [heq, liftCLM_mul, liftCLM_mul, ContinuousLinearMap.mul_apply, ContinuousLinearMap.mul_apply]
  have hm0 : 0 ≤ Cm := (norm_nonneg _).trans hm
  calc _ ≤ ‖liftCLM Ψ (fun a => ((Join.mDiv (Y0 a) (Y1 a) : ℝ) : ℂ))‖ *
        (‖liftCLM Ψ (fun a => ((Real.exp ((-1) * calH κ₀ b (Y0 a - yStar d)
          (Y1 a - yStar d)) : ℝ) : ℂ))‖ *
          ‖liftCLM Ψ (fun a => (calW d κ₀ b (Y0 a) (Y1 a) : ℂ)) x‖) := by
        refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
        exact mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
    _ ≤ Cm * ((64 * Real.exp 5 * b ^ 2) *
          ‖liftCLM Ψ (fun a => (calW d κ₀ b (Y0 a) (Y1 a) : ℂ)) x‖) := by
        gcongr
    _ = _ := by ring

end Lifted

/-! ### On L6's `ℋ_s` -/

section L6

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] {Ω : ι → Type*}
  [∀ j, DecidableEq (Ω j)] [∀ j, Fintype (Ω j)]

lemma nrm_eq_norm_toE {ρ : ∀ j, Ω j → ℝ} (hρ : ∀ j ω, 0 < ρ j ω) (s : ℕ) (w : Asg Ω → ℂ) :
    nrm ρ s w = ‖toE ρ s w‖ := by
  rw [nrm, ← norm_toE_sq s hρ, Real.sqrt_sq (norm_nonneg _)]

variable (G d) in
/-- The parent input `a ↦ Y⁰(a)` of a node (residual map `Wf`, site `y`) on `𝒜_s`. -/
def inY0 (s : ℕ) (Wf : Asg Ω → Finset V) (y : Option V) : AsgS Ω s → ℝ :=
  fun a => angO G d (Wf a.1) y

variable (G d) in
/-- The input `a ↦ Y¹(a)` (with `v` deleted). -/
def inY1 (s : ℕ) (v : V) (Wf : Asg Ω → Finset V) (y : Option V) : AsgS Ω s → ℝ :=
  fun a => angO G d ((Wf a.1).erase v) y

lemma toE_lift_nodeW {ρ : ∀ j, Ω j → ℝ} (hρ : ∀ j ω, 0 < ρ j ω) (s : ℕ) {α : ℝ}
    (hα : 0 < α) (sg : Sgn) (κ₀ b : ℝ) (v : V) (Wf : Asg Ω → Finset V) (y : Option V)
    (u : Asg Ω → ℂ) :
    toE ρ s (lift ρ α s sg (nodeW G d κ₀ b v Wf y) u) =
      liftCLM (simE hρ s hα sg) (fun a => (calW d κ₀ b (inY0 G d s Wf y a)
        (inY1 G d s v Wf y a) : ℂ)) (toE ρ s u) := by
  rw [← liftCLM_simE hρ s hα]
  rfl

lemma toE_lift_nodeD {ρ : ∀ j, Ω j → ℝ} (hρ : ∀ j ω, 0 < ρ j ω) (s : ℕ) {α : ℝ}
    (hα : 0 < α) (sg : Sgn) (v : V) (Wf : Asg Ω → Finset V) (y : Option V)
    (u : Asg Ω → ℂ) :
    toE ρ s (lift ρ α s sg (nodeD G d v Wf y) u) =
      liftCLM (simE hρ s hα sg) (fun a => (dLog (inY0 G d s Wf y a)
        (inY1 G d s v Wf y a) : ℂ)) (toE ρ s u) := by
  rw [← liftCLM_simE hρ s hα]
  rfl

/-- Node inputs take values in `[0, 2]`. -/
lemma angO_mem (hd : 2 ≤ d) (W : Finset V) (y : Option V) :
    angO G d W y ∈ Set.Icc (0 : ℝ) 2 := by
  rcases y with _ | z
  · simp only [angO]; exact ⟨le_rfl, by norm_num⟩
  · obtain ⟨h1, h2⟩ := Scale.hcAngle_mem (G := G) hd W z
    exact ⟨h1, h2.trans (Walks.HardCore.A0_lt_two hd).le⟩

/-- **`‖W̃u‖ ≤ 320e⁵b² ‖u‖`** at a node with `InpOK` inputs. -/
theorem nrm_nodeW_le {ρ : ∀ j, Ω j → ℝ} (hρ : ∀ j ω, 0 < ρ j ω) (s : ℕ) {α : ℝ}
    (hα : 0 < α) (sg : Sgn) (hd : 2 ≤ d) {κ₀ b γ : ℝ} (hκ : 0 ≤ κ₀) (hκ1 : κ₀ ≤ 1)
    (hb : 1 ≤ b) (hγ : γ ≤ 1 / (8 * b)) (v : V) (Wf : Asg Ω → Finset V) (y : Option V)
    (h0 : InpOK (simE hρ s hα sg) γ (inY0 G d s Wf y))
    (h1 : InpOK (simE hρ s hα sg) γ (inY1 G d s v Wf y)) (u : Asg Ω → ℂ) :
    nrm ρ s (lift ρ α s sg (nodeW G d κ₀ b v Wf y) u) ≤ 320 * Real.exp 5 * b ^ 2 * nrm ρ s u := by
  rw [nrm_eq_norm_toE hρ, nrm_eq_norm_toE hρ, toE_lift_nodeW hρ s hα sg]
  exact (ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul_of_nonneg_right (lift_calW_le _ hd hκ hκ1 hb hγ h0 h1) (norm_nonneg _))

/-- **`‖d̃u‖ ≤ C_m · 64e⁵b² · ‖W̃u‖`** at a node with `InpOK` inputs. -/
theorem toE_nodeD_le {ρ : ∀ j, Ω j → ℝ} (hρ : ∀ j ω, 0 < ρ j ω) (s : ℕ) {α : ℝ}
    (hα : 0 < α) (sg : Sgn) (hd : 2 ≤ d) {κ₀ b γ : ℝ} (hκ : 0 ≤ κ₀) (hκ1 : κ₀ ≤ 1)
    (hb : 1 ≤ b) (hγ : γ ≤ 1 / (8 * b)) (v : V) (Wf : Asg Ω → Finset V) (y : Option V)
    (h0 : InpOK (simE hρ s hα sg) γ (inY0 G d s Wf y))
    (h1 : InpOK (simE hρ s hα sg) γ (inY1 G d s v Wf y)) {Cm : ℝ}
    (hm : ‖liftCLM (simE hρ s hα sg) (fun a => ((Join.mDiv (inY0 G d s Wf y a)
      (inY1 G d s v Wf y a) : ℝ) : ℂ))‖ ≤ Cm) (u : Asg Ω → ℂ) :
    ‖toE ρ s (lift ρ α s sg (nodeD G d v Wf y) u)‖ ≤
      Cm * (64 * Real.exp 5 * b ^ 2) * nrm ρ s (lift ρ α s sg (nodeW G d κ₀ b v Wf y) u) := by
  rw [nrm_eq_norm_toE hρ, toE_lift_nodeD hρ s hα sg, toE_lift_nodeW hρ s hα sg]
  exact lift_dLog_le _ hd hκ hκ1 hb hγ h0 h1 hm _

end L6

end CriticalCounting.Walks.Prop31.WordA
