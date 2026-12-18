import CriticalCounting.Walks.Prop31.Lift.All

/-!
# Walks Prop 3.1, lane L18 (Final): normalising the input of (eq:one)

Paper (§6, Proposition 6.1, and B4 §0 "normalise `‖u‖ = 1`"): (eq:one) is homogeneous of degree
two in the input `u`, so it suffices to prove it for `‖u‖ = 1`.

## Main statements
* `oneWord_toE`: every summand of (eq:one) is `‖(F − F')(toE u)‖²` for continuous linear maps.
* `oneWord_smul`: `oneWord(c·u) = |c|² oneWord(u)`; `oneWord_zero_of`: `nrm2 u = 0 ⇒ oneWord(u) = 0`.
* **`oneWord_le_of_unit`**: if `oneWord(u) ≤ K` for every input with `nrm2 u = 1`, then
  `oneWord(u) ≤ K · nrm2 u` for every input.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset

namespace CriticalCounting.Walks.Prop31.Final

open CriticalCounting CriticalCounting.Walks.HardCore CriticalCounting.Walks.Prop31.Lift
  CriticalCounting.Walks.Prop31.FC

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Ω : ι → Type*}
  [∀ j, DecidableEq (Ω j)] [∀ j, Fintype (Ω j)] {V : Type*} [DecidableEq V]
  {St Pr : Type*} (A : Sys Ω V St Pr)

/-- One summand of (eq:one) through the isometry `toE`. -/
lemma nrm2_lift_sub_eq (hρ : ∀ j ω, 0 < A.ρ j ω) {α : ℝ} (hα : 0 < α) (s : ℕ) (σ : Sgn)
    (f g u : Asg Ω → ℂ) :
    nrm2 A.ρ s (fun a => lift A.ρ α s σ f u a - lift A.ρ α s σ g u a) =
      ‖(liftCLM (simE hρ s hα σ) (fun a : AsgS Ω s => f a.1) -
          liftCLM (simE hρ s hα σ) (fun a : AsgS Ω s => g a.1)) (toE A.ρ s u)‖ ^ 2 := by
  rw [← norm_toE_sq s hρ]
  congr 2
  change _ = liftCLM (simE hρ s hα σ) (fun a : AsgS Ω s => f a.1) (toE A.ρ s u) -
    liftCLM (simE hρ s hα σ) (fun a : AsgS Ω s => g a.1) (toE A.ρ s u)
  rw [liftCLM_simE hρ s hα, liftCLM_simE hρ s hα, ← toE_sub]
  rfl

/-- **Homogeneity of (eq:one).** -/
lemma oneWord_smul (hρ : ∀ j ω, 0 < A.ρ j ω) {α : ℝ} (hα : 0 < α) (s : ℕ) (σ : Sgn) (st : St)
    (D : Finset V) (c : ℂ) (u : Asg Ω → ℂ) :
    A.oneWord α s σ st D (c • u) = ‖c‖ ^ 2 * A.oneWord α s σ st D u := by
  have key : ∀ (f g : Asg Ω → ℂ), nrm2 A.ρ s (fun a => lift A.ρ α s σ f (c • u) a -
      lift A.ρ α s σ g (c • u) a) = ‖c‖ ^ 2 * nrm2 A.ρ s (fun a => lift A.ρ α s σ f u a -
      lift A.ρ α s σ g u a) := fun f g => by
    rw [nrm2_lift_sub_eq A hρ hα, nrm2_lift_sub_eq A hρ hα, toE_smul, map_smul, norm_smul,
      mul_pow]
  unfold Sys.oneWord
  simp only [key, mul_sum]
  refine sum_congr rfl fun p _ => sum_congr rfl fun j _ => sum_congr rfl fun ω _ => ?_
  ring

lemma nrm2_smul (s : ℕ) (c : ℂ) (u : Asg Ω → ℂ) :
    nrm2 A.ρ s (c • u) = ‖c‖ ^ 2 * nrm2 A.ρ s u := by
  unfold nrm2
  rw [mul_sum]
  refine sum_congr rfl fun a _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow]
  ring

/-- (eq:one) vanishes on inputs of norm `0`. -/
lemma oneWord_zero_of (hρ : ∀ j ω, 0 < A.ρ j ω) {α : ℝ} (hα : 0 < α) (s : ℕ) (σ : Sgn) (st : St)
    (D : Finset V) (u : Asg Ω → ℂ) (hu : nrm2 A.ρ s u = 0) :
    A.oneWord α s σ st D u = 0 := by
  have hE : toE A.ρ s u = 0 := by
    rw [← norm_toE_sq s hρ] at hu
    exact norm_eq_zero.1 (pow_eq_zero_iff (two_ne_zero) |>.1 hu)
  unfold Sys.oneWord
  refine sum_eq_zero fun p _ => ?_
  refine mul_eq_zero_of_right _ (sum_eq_zero fun j _ => sum_eq_zero fun ω _ => ?_)
  rw [nrm2_lift_sub_eq A hρ hα, hE, map_zero, norm_zero]
  ring

/-- **Reduction to unit inputs.** -/
theorem oneWord_le_of_unit (hρ : ∀ j ω, 0 < A.ρ j ω) {α : ℝ} (hα : 0 < α) (s : ℕ) (σ : Sgn)
    (st : St) (D : Finset V) {K : ℝ}
    (h : ∀ u : Asg Ω → ℂ, nrm2 A.ρ s u = 1 → A.oneWord α s σ st D u ≤ K)
    (u : Asg Ω → ℂ) : A.oneWord α s σ st D u ≤ K * nrm2 A.ρ s u := by
  have h0 := nrm2_nonneg hρ s u
  rcases h0.eq_or_lt with h0 | h0
  · rw [oneWord_zero_of A hρ hα s σ st D u h0.symm, ← h0, mul_zero]
  · set r : ℝ := √(nrm2 A.ρ s u) with hr
    have hr0 : 0 < r := Real.sqrt_pos.2 h0
    have hr2 : r ^ 2 = nrm2 A.ρ s u := Real.sq_sqrt h0.le
    set c : ℂ := ((r⁻¹ : ℝ) : ℂ)
    have hc : ‖c‖ ^ 2 = (nrm2 A.ρ s u)⁻¹ := by
      rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow, hr2]
    have hu1 : nrm2 A.ρ s (c • u) = 1 := by
      rw [nrm2_smul, hc, inv_mul_cancel₀ h0.ne']
    have h1 := h (c • u) hu1
    rw [oneWord_smul A hρ hα, hc] at h1
    have := mul_le_mul_of_nonneg_left h1 h0.le
    rwa [← mul_assoc, mul_inv_cancel₀ h0.ne', one_mul, mul_comm] at this

end CriticalCounting.Walks.Prop31.Final
