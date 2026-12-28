import CritFPTAS.SCCutsULDefs
import CritFPTAS.SCProbTilt

/-!
# CUTS-UL node `flip_cond_id` (proved leaf node)

Proves `FlipCondIdStmt` (`proof/cuts.md:149-151`): the single-spin conditional identity under a
tilted law `ν = SCProb.tilt μ g`, with `|p^ν − p^μ| ≤ min 1 |Δ_z g|` proved directly from
`Real.add_one_le_exp`.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset

namespace CritFPTAS.SCCutsUL.N

open CritFPTAS.SCCutsUL

/-- Elementary tilt-probability shift bound: `|a e^u / (a e^u + 1 - a) - a| ≤ min 1 |u|` for `a ∈ (0, 1)`. -/
private lemma abs_tilt_prob_sub_le {a u : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    |a * Real.exp u / (a * Real.exp u + (1 - a)) - a| ≤ min 1 |u| := by
  have h1a : 0 < 1 - a := by linarith
  have hexp : 0 < Real.exp u := Real.exp_pos u
  have hden : 0 < a * Real.exp u + (1 - a) := by positivity
  have hid : a * Real.exp u / (a * Real.exp u + (1 - a)) - a =
      a * (1 - a) * (Real.exp u - 1) / (a * Real.exp u + (1 - a)) := by
    field_simp
    ring
  refine le_min ?_ ?_
  · have hq0 : 0 ≤ a * Real.exp u / (a * Real.exp u + (1 - a)) := by positivity
    have hq1 : a * Real.exp u / (a * Real.exp u + (1 - a)) ≤ 1 := by
      rw [div_le_one hden]; linarith
    rw [abs_le]; constructor <;> linarith
  · rw [hid, abs_div, abs_of_pos hden, div_le_iff₀ hden]
    rcases le_total 0 u with hu | hu
    · have he1 : 1 ≤ Real.exp u := Real.one_le_exp hu
      have hnum_nn : 0 ≤ a * (1 - a) * (Real.exp u - 1) := by
        exact mul_nonneg (by positivity) (by linarith)
      rw [abs_of_nonneg hnum_nn, abs_of_nonneg hu]
      -- `a (1-a) (e^u - 1) ≤ a (e^u - 1) ≤ u * (a e^u) ≤ u * (a e^u + 1 - a)`
      have hsub : 1 - Real.exp (-u) ≤ u := by linarith [Real.add_one_le_exp (-u)]
      have hmul : Real.exp u - 1 ≤ u * Real.exp u := by
        have := mul_le_mul_of_nonneg_right hsub hexp.le
        rw [sub_mul, one_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero] at this
        linarith
      have h1 : a * (1 - a) * (Real.exp u - 1) ≤ a * (Real.exp u - 1) := by
        have : a * (1 - a) ≤ a := by nlinarith
        exact mul_le_mul_of_nonneg_right this (by linarith)
      have h2 : a * (Real.exp u - 1) ≤ u * (a * Real.exp u) := by
        have := mul_le_mul_of_nonneg_left hmul ha0.le
        linarith
      have h3 : u * (a * Real.exp u) ≤ u * (a * Real.exp u + (1 - a)) :=
        mul_le_mul_of_nonneg_left (by linarith) hu
      linarith
    · have he1 : Real.exp u ≤ 1 := Real.exp_le_one_iff.2 hu
      have hnum_np : a * (1 - a) * (Real.exp u - 1) ≤ 0 := by
        have h1 : 0 ≤ a * (1 - a) := by positivity
        nlinarith
      rw [abs_of_nonpos hnum_np, abs_of_nonpos hu]
      -- `a (1-a) (1 - e^u) ≤ (1-a) (-u) ≤ (-u) (a e^u + 1 - a)`
      have hsub : 1 - Real.exp u ≤ -u := by linarith [Real.add_one_le_exp u]
      have h1 : -(a * (1 - a) * (Real.exp u - 1)) = a * (1 - a) * (1 - Real.exp u) := by ring
      rw [h1]
      have h2 : a * (1 - a) * (1 - Real.exp u) ≤ (1 - a) * (1 - Real.exp u) := by
        have : a * (1 - a) ≤ 1 - a := by nlinarith
        exact mul_le_mul_of_nonneg_right this (by linarith)
      have h3 : (1 - a) * (1 - Real.exp u) ≤ (-u) * (1 - a) := by
        have := mul_le_mul_of_nonneg_left hsub h1a.le
        linarith
      have h4 : (-u) * (1 - a) ≤ (-u) * (a * Real.exp u + (1 - a)) :=
        mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (by linarith)
      linarith

/-- Single-spin conditional identity under tilt (`proof/cuts.md:149-151`). -/
theorem flip_cond_id_proof : FlipCondIdStmt := by
  intro Z _ _ μ hμ hμ1 g M c z homit
  set ν := SCProb.tilt μ g with hνdef
  have hZpos : 0 < ∑ σ, μ σ * Real.exp (g σ) := by
    obtain ⟨σ₀, hσ₀⟩ : ∃ σ₀, 0 < μ σ₀ := by
      by_contra hcon
      push Not at hcon
      have : ∑ σ, μ σ = 0 := Finset.sum_eq_zero fun σ _ => le_antisymm (hcon σ) (hμ σ)
      linarith
    exact lt_of_lt_of_le (mul_pos hσ₀ (Real.exp_pos _))
      (Finset.single_le_sum (fun σ _ => mul_nonneg (hμ σ) (Real.exp_pos _).le) (Finset.mem_univ σ₀))
  have hν_nn : ∀ σ, 0 ≤ ν σ := fun σ =>
    div_nonneg (mul_nonneg (hμ σ) (Real.exp_pos _).le) hZpos.le
  set T : (Z → Bool) → ℝ := fun σ => ν σ * (c σ * SCProb.hbRes μ z σ * M σ) with hTdef
  set H : (Z → Bool) → ℝ := fun σ => ν σ *
    (|c σ| * min 1 |SCCutsPre.flipDiff μ g z σ| * |M σ| +
      (1 / 4 : ℝ) * |c σ| * |SCCutsPre.flipDiff μ M z σ|) with hHdef
  have hH_nn : ∀ σ, 0 ≤ H σ := fun σ =>
    mul_nonneg (hν_nn σ) (add_nonneg (mul_nonneg (mul_nonneg (abs_nonneg _)
      (le_min zero_le_one (abs_nonneg _))) (abs_nonneg _)) (by positivity))
  -- Pairwise bound on `{σ[z↦true], σ[z↦false]}`
  have hkey : ∀ σ : Z → Bool,
      |T (Function.update σ z true) + T (Function.update σ z false)| ≤
        H (Function.update σ z true) + H (Function.update σ z false) := by
    intro σ
    set σ1 := Function.update σ z true with hσ1
    set σ0 := Function.update σ z false with hσ0
    set m1 := μ σ1 with hm1
    set m0 := μ σ0 with hm0
    set q1 := ν σ1 with hq1
    set q0 := ν σ0 with hq0
    have hm1_nn : 0 ≤ m1 := hμ σ1
    have hm0_nn : 0 ≤ m0 := hμ σ0
    have hq1_nn : 0 ≤ q1 := hν_nn σ1
    have hq0_nn : 0 ≤ q0 := hν_nn σ0
    have hD1 : SCProb.hbRes μ z σ1 = 1 - m1 / (m1 + m0) := by
      simp [SCProb.hbRes, hσ1, hσ0, Function.update_idem, hm1, hm0]
    have hD0 : SCProb.hbRes μ z σ0 = -(m1 / (m1 + m0)) := by
      simp [SCProb.hbRes, hσ1, hσ0, Function.update_idem, hm1, hm0]
    rcases hm1_nn.eq_or_lt with h1z | h1pos
    · -- `m1 = 0`: both `q1 = 0` and `hbRes μ z σ0 = 0`
      have hq1z : q1 = 0 := by simp [hq1, hνdef, SCProb.tilt, ← hm1, ← h1z]
      have hD0z : SCProb.hbRes μ z σ0 = 0 := by rw [hD0, ← h1z]; simp
      simp only [hTdef, ← hq1, hq1z, hD0z, zero_mul, mul_zero, add_zero, abs_zero]
      exact add_nonneg (hH_nn σ1) (hH_nn σ0)
    rcases hm0_nn.eq_or_lt with h0z | h0pos
    · -- `m0 = 0, m1 > 0`: both `q0 = 0` and `hbRes μ z σ1 = 0`
      have hq0z : q0 = 0 := by simp [hq0, hνdef, SCProb.tilt, ← hm0, ← h0z]
      have hD1z : SCProb.hbRes μ z σ1 = 0 := by
        rw [hD1, ← h0z, add_zero, div_self h1pos.ne', sub_self]
      simp only [hTdef, ← hq0, hq0z, hD1z, zero_mul, mul_zero, add_zero, abs_zero]
      exact add_nonneg (hH_nn σ1) (hH_nn σ0)
    -- Feasible flip: `m1 > 0` and `m0 > 0`
    have hq1_pos : 0 < q1 := div_pos (mul_pos h1pos (Real.exp_pos _)) hZpos
    have hq0_pos : 0 < q0 := div_pos (mul_pos h0pos (Real.exp_pos _)) hZpos
    have hQ_pos : 0 < q1 + q0 := add_pos hq1_pos hq0_pos
    have hMμ_pos : 0 < m1 + m0 := add_pos h1pos h0pos
    set pμ := m1 / (m1 + m0) with hpμ
    set pν := q1 / (q1 + q0) with hpν
    have hpμ0 : 0 < pμ := div_pos h1pos hMμ_pos
    have hpμ1 : pμ < 1 := (div_lt_one hMμ_pos).2 (by linarith)
    have hpν0 : 0 ≤ pν := div_nonneg hq1_pos.le hQ_pos.le
    have hpν1 : pν ≤ 1 := (div_le_one hQ_pos).2 (by linarith)
    have hcc : c σ1 = c σ0 := homit σ h1pos h0pos
    -- Exact algebraic identity: `T σ1 + T σ0 = c σ1 * ((pν - pμ)*(q1 M σ1 + q0 M σ0) + pν*(1-pν)*(q1+q0)*(M σ1 - M σ0))`
    have halg : T σ1 + T σ0 =
        c σ1 * ((pν - pμ) * (q1 * M σ1 + q0 * M σ0) +
          pν * (1 - pν) * (q1 + q0) * (M σ1 - M σ0)) := by
      simp only [hTdef, ← hq1, ← hq0, hD1, hD0, ← hcc, hpν]
      field_simp [hQ_pos.ne']
      ring
    -- Identify `pν = pμ e^u / (pμ e^u + 1 - pμ)` with `u = g σ1 - g σ0`
    have hpν_eq : pν = pμ * Real.exp (g σ1 - g σ0) / (pμ * Real.exp (g σ1 - g σ0) + (1 - pμ)) := by
      simp only [hpν, hq1, hq0, hνdef, SCProb.tilt, ← hm1, ← hm0, hpμ]
      rw [Real.exp_sub]
      have he0 : Real.exp (g σ0) ≠ 0 := (Real.exp_pos _).ne'
      have hden : m1 * Real.exp (g σ1) + m0 * Real.exp (g σ0) ≠ 0 :=
        (add_pos (mul_pos h1pos (Real.exp_pos _)) (mul_pos h0pos (Real.exp_pos _))).ne'
      field_simp [hZpos.ne', hMμ_pos.ne', he0, hden]
      rw [show m1 + m0 - m1 = m0 by ring, mul_comm (Real.exp (g σ0)) m0, div_self hden]
    have hshift : |pν - pμ| ≤ min 1 |g σ1 - g σ0| := by
      rw [hpν_eq]
      exact abs_tilt_prob_sub_le hpμ0 hpμ1
    have hvar : pν * (1 - pν) ≤ 1 / 4 := by nlinarith [sq_nonneg (pν - 1 / 2)]
    -- FlipDiff invariance at `σ1` and `σ0`
    have h1p : 0 < μ (Function.update σ z true) := by rwa [← hσ1, ← hm1]
    have h0p : 0 < μ (Function.update σ z false) := by rwa [← hσ0, ← hm0]
    have hfg1 : SCCutsPre.flipDiff μ g z σ1 = g σ1 - g σ0 := by
      simp [SCCutsPre.flipDiff, hσ1, hσ0, Function.update_idem, h1p, h0p]
    have hfg0 : SCCutsPre.flipDiff μ g z σ0 = g σ1 - g σ0 := by
      simp [SCCutsPre.flipDiff, hσ1, hσ0, Function.update_idem, h1p, h0p]
    have hfM1 : SCCutsPre.flipDiff μ M z σ1 = M σ1 - M σ0 := by
      simp [SCCutsPre.flipDiff, hσ1, hσ0, Function.update_idem, h1p, h0p]
    have hfM0 : SCCutsPre.flipDiff μ M z σ0 = M σ1 - M σ0 := by
      simp [SCCutsPre.flipDiff, hσ1, hσ0, Function.update_idem, h1p, h0p]
    have h1 : |T σ1 + T σ0| ≤
        |c σ1| * (min 1 |g σ1 - g σ0| * (q1 * |M σ1| + q0 * |M σ0|) +
          (1 / 4 : ℝ) * (q1 + q0) * |M σ1 - M σ0|) := by
      rw [halg, abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul]
        have hMabs : |q1 * M σ1 + q0 * M σ0| ≤ q1 * |M σ1| + q0 * |M σ0| := by
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_mul, abs_of_pos hq1_pos, abs_of_pos hq0_pos]
        exact mul_le_mul hshift hMabs (abs_nonneg _) (le_min zero_le_one (abs_nonneg _))
      · rw [abs_mul, abs_mul, abs_of_nonneg (mul_nonneg hpν0 (by linarith)),
          abs_of_pos hQ_pos]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hvar hQ_pos.le) (abs_nonneg _)
    have h2 : |c σ1| * (min 1 |g σ1 - g σ0| * (q1 * |M σ1| + q0 * |M σ0|) +
          (1 / 4 : ℝ) * (q1 + q0) * |M σ1 - M σ0|) = H σ1 + H σ0 := by
      simp only [hHdef, ← hq1, ← hq0, hfg1, hfg0, hfM1, hfM0, ← hcc]
      ring
    linarith
  -- Symmetrize over the flip involution `σ ↦ flipAt σ z`
  have hinv : Function.Involutive (fun σ : Z → Bool => SCProb.flipAt σ z) :=
    fun σ => SCProb.flipAt_flipAt σ z
  have hsym : ∀ F : (Z → Bool) → ℝ, ∑ σ, F σ = (∑ σ, (F σ + F (SCProb.flipAt σ z))) / 2 := by
    intro F
    have hc : ∑ σ, F (SCProb.flipAt σ z) = ∑ σ, F σ :=
      Fintype.sum_equiv (hinv.toPerm _) _ _ (fun _ => rfl)
    rw [Finset.sum_add_distrib, hc]; ring
  have hpair : ∀ σ : Z → Bool, |T σ + T (SCProb.flipAt σ z)| ≤ H σ + H (SCProb.flipAt σ z) := by
    intro σ
    cases hσz : σ z
    · have e1 : Function.update σ z false = σ := by rw [← hσz]; exact Function.update_eq_self z σ
      have e2 : SCProb.flipAt σ z = Function.update σ z true := by simp [SCProb.flipAt, hσz]
      have := hkey σ
      rw [e1] at this
      rw [e2, add_comm (T σ), add_comm (H σ)]; exact this
    · have e1 : Function.update σ z true = σ := by rw [← hσz]; exact Function.update_eq_self z σ
      have e2 : SCProb.flipAt σ z = Function.update σ z false := by simp [SCProb.flipAt, hσz]
      have := hkey σ
      rw [e1] at this
      rw [e2]; exact this
  calc |∑ σ, T σ| = |(∑ σ, (T σ + T (SCProb.flipAt σ z))) / 2| := by rw [← hsym]
    _ ≤ (∑ σ, |T σ + T (SCProb.flipAt σ z)|) / 2 := by
        rw [abs_div, abs_two]
        exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (by norm_num)
    _ ≤ (∑ σ, (H σ + H (SCProb.flipAt σ z))) / 2 :=
        div_le_div_of_nonneg_right (Finset.sum_le_sum fun σ _ => hpair σ) (by norm_num)
    _ = ∑ σ, H σ := (hsym H).symm

end CritFPTAS.SCCutsUL.N
