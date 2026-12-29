import CritFPTAS.SCCutsSparseStmts
import CritFPTAS.SCCutsPreN_p14_tilt
import CritFPTAS.SCLargeBasic

/-!
# CUTS-SPARSE node [Q-TILT]: PROVED

`theorem N.q_tilt_proof : QTiltStmt`, the frozen type of `N.q_tilt` (`SCCutsSparseNodes.lean:105`,
source `proof/cuts.md:258-268`). Imports only sorry-free modules (`SCCutsSparseStmts`, root
`SCCutsPreN_p14_tilt`, root `SCLargeBasic`).
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open Finset

namespace CritFPTAS.SCCutsSparse.N

open CritFPTAS.SCCutsSparse

/-! ### Elementary tilt-probability shift and single-spin conditional identity -/

/-- Tilt-probability shift bound: `|a e^u / (a e^u + 1 - a) - a| ≤ |u|` for `a ∈ (0, 1)`. -/
private lemma abs_tilt_prob_sub_le {a u : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    |a * Real.exp u / (a * Real.exp u + (1 - a)) - a| ≤ |u| := by
  have h1a : 0 < 1 - a := by linarith
  have hexp : 0 < Real.exp u := Real.exp_pos u
  have hden : 0 < a * Real.exp u + (1 - a) := by positivity
  have hid : a * Real.exp u / (a * Real.exp u + (1 - a)) - a =
      a * (1 - a) * (Real.exp u - 1) / (a * Real.exp u + (1 - a)) := by
    field_simp
    ring
  rw [hid, abs_div, abs_of_pos hden, div_le_iff₀ hden]
  rcases le_total 0 u with hu | hu
  · have he1 : 1 ≤ Real.exp u := Real.one_le_exp hu
    have hnum_nn : 0 ≤ a * (1 - a) * (Real.exp u - 1) := mul_nonneg (by positivity) (by linarith)
    rw [abs_of_nonneg hnum_nn, abs_of_nonneg hu]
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

/-- Single-spin conditional identity under tilt (`proof/cuts.md:149-151`, `proof/cuts.md:259`). -/
private lemma flip_cond_id {Z : Type} [Fintype Z] [DecidableEq Z]
    (μ : (Z → Bool) → ℝ) (hμ : ∀ σ, 0 ≤ μ σ) (hμ1 : ∑ σ, μ σ = 1)
    (g M c : (Z → Bool) → ℝ) (z : Z)
    (homit : ∀ σ, c (SCProb.flipAt σ z) = c σ) :
    |∑ σ, SCProb.tilt μ g σ * (c σ * SCProb.hbRes μ z σ * M σ)| ≤
      ∑ σ, SCProb.tilt μ g σ *
        (|c σ| * |SCCutsPre.flipDiff μ g z σ| * |M σ| +
          (1 / 4 : ℝ) * |c σ| * |SCCutsPre.flipDiff μ M z σ|) := by
  set ν := SCProb.tilt μ g with hνdef
  have hZpos : 0 < ∑ σ, μ σ * Real.exp (g σ) := SCLarge.sum_mu_exp_pos hμ hμ1 g
  have hν_nn : ∀ σ, 0 ≤ ν σ := fun σ =>
    div_nonneg (mul_nonneg (hμ σ) (Real.exp_pos _).le) hZpos.le
  set T : (Z → Bool) → ℝ := fun σ => ν σ * (c σ * SCProb.hbRes μ z σ * M σ) with hTdef
  set H : (Z → Bool) → ℝ := fun σ => ν σ *
    (|c σ| * |SCCutsPre.flipDiff μ g z σ| * |M σ| +
      (1 / 4 : ℝ) * |c σ| * |SCCutsPre.flipDiff μ M z σ|) with hHdef
  have hH_nn : ∀ σ, 0 ≤ H σ := fun σ =>
    mul_nonneg (hν_nn σ) (add_nonneg (by positivity) (by positivity))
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
    have hD1 : SCProb.hbRes μ z σ1 = 1 - m1 / (m1 + m0) := by
      simp [SCProb.hbRes, hσ1, hσ0, Function.update_idem, hm1, hm0]
    have hD0 : SCProb.hbRes μ z σ0 = -(m1 / (m1 + m0)) := by
      simp [SCProb.hbRes, hσ1, hσ0, Function.update_idem, hm1, hm0]
    rcases hm1_nn.eq_or_lt with h1z | h1pos
    · have hq1z : q1 = 0 := by simp [hq1, hνdef, SCProb.tilt, ← hm1, ← h1z]
      have hD0z : SCProb.hbRes μ z σ0 = 0 := by rw [hD0, ← h1z]; simp
      simp only [hTdef, ← hq1, hq1z, hD0z, zero_mul, mul_zero, add_zero, abs_zero]
      exact add_nonneg (hH_nn σ1) (hH_nn σ0)
    rcases hm0_nn.eq_or_lt with h0z | h0pos
    · have hq0z : q0 = 0 := by simp [hq0, hνdef, SCProb.tilt, ← hm0, ← h0z]
      have hD1z : SCProb.hbRes μ z σ1 = 0 := by
        rw [hD1, ← h0z, add_zero, div_self h1pos.ne', sub_self]
      simp only [hTdef, ← hq0, hq0z, hD1z, zero_mul, mul_zero, add_zero, abs_zero]
      exact add_nonneg (hH_nn σ1) (hH_nn σ0)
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
    have hcc : c σ1 = c σ0 := by
      have hf1 : SCProb.flipAt σ1 z = σ0 := by simp [SCProb.flipAt, hσ1, hσ0, Function.update_idem]
      rw [← hf1, homit σ1]
    have halg : T σ1 + T σ0 =
        c σ1 * ((pν - pμ) * (q1 * M σ1 + q0 * M σ0) +
          pν * (1 - pν) * (q1 + q0) * (M σ1 - M σ0)) := by
      simp only [hTdef, ← hq1, ← hq0, hD1, hD0, ← hcc, hpν]
      field_simp [hQ_pos.ne']
      ring
    have hpν_eq : pν = pμ * Real.exp (g σ1 - g σ0) / (pμ * Real.exp (g σ1 - g σ0) + (1 - pμ)) := by
      simp only [hpν, hq1, hq0, hνdef, SCProb.tilt, ← hm1, ← hm0, hpμ]
      rw [Real.exp_sub]
      have he0 : Real.exp (g σ0) ≠ 0 := (Real.exp_pos _).ne'
      have hden : m1 * Real.exp (g σ1) + m0 * Real.exp (g σ0) ≠ 0 :=
        (add_pos (mul_pos h1pos (Real.exp_pos _)) (mul_pos h0pos (Real.exp_pos _))).ne'
      field_simp [hZpos.ne', hMμ_pos.ne', he0, hden]
      rw [show m1 + m0 - m1 = m0 by ring, mul_comm (Real.exp (g σ0)) m0, div_self hden]
    have hshift : |pν - pμ| ≤ |g σ1 - g σ0| := by
      rw [hpν_eq]
      exact abs_tilt_prob_sub_le hpμ0 hpμ1
    have hvar : pν * (1 - pν) ≤ 1 / 4 := by nlinarith [sq_nonneg (pν - 1 / 2)]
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
        |c σ1| * (|g σ1 - g σ0| * (q1 * |M σ1| + q0 * |M σ0|) +
          (1 / 4 : ℝ) * (q1 + q0) * |M σ1 - M σ0|) := by
      rw [halg, abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul]
        have hMabs : |q1 * M σ1 + q0 * M σ0| ≤ q1 * |M σ1| + q0 * |M σ0| := by
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_mul, abs_of_pos hq1_pos, abs_of_pos hq0_pos]
        exact mul_le_mul hshift hMabs (abs_nonneg _) (abs_nonneg _)
      · rw [abs_mul, abs_mul, abs_of_nonneg (mul_nonneg hpν0 (by linarith)), abs_of_pos hQ_pos]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hvar hQ_pos.le) (abs_nonneg _)
    have h2 : |c σ1| * (|g σ1 - g σ0| * (q1 * |M σ1| + q0 * |M σ0|) +
          (1 / 4 : ℝ) * (q1 + q0) * |M σ1 - M σ0|) = H σ1 + H σ0 := by
      simp only [hHdef, ← hq1, ← hq0, hfg1, hfg0, hfM1, hfM0, ← hcc]
      ring
    linarith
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

/-! ### Geometric series and dyadic-ratio helpers -/

private lemma inv_sqrt_two_le : (Real.sqrt 2)⁻¹ ≤ (3 : ℝ) / 4 := by
  have h1 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  rw [inv_le_comm₀ h1 (by norm_num)]
  rw [show ((3 : ℝ) / 4)⁻¹ = 4 / 3 by norm_num]
  have hsq : (4 / 3 : ℝ) ^ 2 ≤ (Real.sqrt 2) ^ 2 := by
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  nlinarith [Real.sqrt_nonneg 2]

private lemma geom_sum_inv_sqrt_two (n : ℕ) :
    ∑ j ∈ Finset.range n, ((Real.sqrt 2)⁻¹) ^ j ≤ 4 := by
  have h1 : ∑ j ∈ Finset.range n, ((Real.sqrt 2)⁻¹) ^ j ≤
      ∑ j ∈ Finset.range n, ((3 : ℝ) / 4) ^ j :=
    Finset.sum_le_sum fun j _ => pow_le_pow_left₀ (by positivity) inv_sqrt_two_le j
  have h2 : ∑ j ∈ Finset.range n, ((3 : ℝ) / 4) ^ j =
      (1 - ((3 : ℝ) / 4) ^ n) / (1 - (3 : ℝ) / 4) := by
    have := geom_sum_eq (by norm_num : (3 : ℝ) / 4 ≠ 1) n
    rw [this]; ring
  have h3 : (1 - ((3 : ℝ) / 4) ^ n) / (1 - (3 : ℝ) / 4) ≤ 4 := by
    have hp : (0 : ℝ) ≤ ((3 : ℝ) / 4) ^ n := by positivity
    have e : (1 - ((3 : ℝ) / 4) ^ n) / (1 - (3 : ℝ) / 4) = 4 * (1 - ((3 : ℝ) / 4) ^ n) := by ring
    linarith
  exact h1.trans (h2 ▸ h3)

private lemma sum_ico_inv_sqrt_two_le (r M : ℕ) :
    ∑ m ∈ Finset.Ico r M, ((Real.sqrt 2)⁻¹) ^ (m - r) ≤ 4 := by
  rw [Finset.sum_Ico_eq_sum_range]
  simpa [Nat.add_sub_cancel_left] using geom_sum_inv_sqrt_two (M - r)

private lemma sum_ico_sub_inv_sqrt_two_le (r m : ℕ) :
    ∑ j ∈ Finset.Ico r m, ((Real.sqrt 2)⁻¹) ^ (m - j) ≤ 4 := by
  by_cases hrm : r ≤ m
  · have hbij : ∑ j ∈ Finset.Ico r m, ((Real.sqrt 2)⁻¹) ^ (m - j) =
        ∑ l ∈ Finset.Ico 1 (m - r + 1), ((Real.sqrt 2)⁻¹) ^ l := by
      refine Finset.sum_nbij' (fun j => m - j) (fun l => m - l) ?_ ?_ ?_ ?_ ?_
      · intro j hj; simp only [Finset.mem_Ico] at hj ⊢; omega
      · intro l hl; simp only [Finset.mem_Ico] at hl ⊢; omega
      · intro j hj; simp only [Finset.mem_Ico] at hj; omega
      · intro l hl; simp only [Finset.mem_Ico] at hl; omega
      · intro j _; rfl
    rw [hbij]
    have hsub : Finset.Ico 1 (m - r + 1) ⊆ Finset.range (m - r + 1) := by
      intro l hl; simp only [Finset.mem_Ico, Finset.mem_range] at hl ⊢; omega
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans
      (geom_sum_inv_sqrt_two (m - r + 1))
  · have hemp : Finset.Ico r m = ∅ := Finset.Ico_eq_empty (by omega)
    rw [hemp, Finset.sum_empty]
    norm_num

private lemma inv_two_pow_div_rho_pow {r m : ℕ} (hrm : r ≤ m) :
    ((2 : ℝ) ^ m)⁻¹ / ((Real.sqrt 2)⁻¹) ^ (m - r) =
      ((2 : ℝ) ^ r)⁻¹ * ((Real.sqrt 2)⁻¹) ^ (m - r) := by
  have hs2 : Real.sqrt 2 ^ 2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
  have h2pow : (2 : ℝ) ^ (m - r) = Real.sqrt 2 ^ (m - r) * Real.sqrt 2 ^ (m - r) := by
    rw [← mul_pow, ← sq, hs2]
  have hm : m = r + (m - r) := (Nat.add_sub_cancel' hrm).symm
  conv_lhs => rw [hm]
  rw [Nat.add_sub_cancel_left, pow_add, mul_inv, h2pow, inv_pow, div_inv_eq_mul]
  have hsne : Real.sqrt 2 ^ (m - r) ≠ 0 := by positivity
  field_simp [hsne]

/-! ### Log-MGF linear interpolation via MVT -/

private lemma logMGF_interp_le_on {Ω : Type*} [Fintype Ω] (μ : Ω → ℝ) (hμ : ∀ ω, 0 ≤ μ ω)
    (hμ1 : ∑ ω, μ ω = 1) (A B : Ω → ℝ) {t M_bd : ℝ} (ht : 0 < t)
    (hM : ∀ s ∈ Set.Icc (0 : ℝ) t,
      ∑ ω, SCProb.tilt μ (fun ω' => A ω' + s * B ω') ω * B ω ≤ M_bd) :
    Real.log (∑ ω, μ ω * Real.exp (A ω + t * B ω)) -
      Real.log (∑ ω, μ ω * Real.exp (A ω)) ≤ t * M_bd := by
  set Z : ℝ → ℝ := fun s => ∑ ω, μ ω * Real.exp (A ω + s * B ω) with hZ
  set Z' : ℝ → ℝ := fun s => ∑ ω, μ ω * Real.exp (A ω + s * B ω) * B ω with hZ'
  set ψ : ℝ → ℝ := fun s => Real.log (Z s) with hψ
  have hZpos : ∀ s, 0 < Z s := fun s => SCLarge.sum_mu_exp_pos hμ hμ1 (fun ω => A ω + s * B ω)
  have hZd : ∀ s, HasDerivAt Z (Z' s) s := fun s => by
    have h : ∀ ω ∈ (univ : Finset Ω),
        HasDerivAt (fun r => μ ω * Real.exp (A ω + r * B ω))
          (μ ω * Real.exp (A ω + s * B ω) * B ω) s := fun ω _ => by
      have h1 : HasDerivAt (fun r => A ω + r * B ω) (B ω) s := by
        simpa using ((hasDerivAt_id s).mul_const (B ω)).const_add (A ω)
      exact (h1.exp.const_mul (μ ω)).congr_deriv (by ring)
    exact HasDerivAt.fun_sum h
  have hψd : ∀ s, HasDerivAt ψ (Z' s / Z s) s := fun s => (hZd s).log (hZpos s).ne'
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope ψ (fun s => Z' s / Z s) ht
    (fun s _ => (hψd s).continuousAt.continuousWithinAt)
    (fun s _ => hψd s)
  have hψ0 : ψ 0 = Real.log (∑ ω, μ ω * Real.exp (A ω)) := by simp [hψ, hZ]
  have hψt : ψ t = Real.log (∑ ω, μ ω * Real.exp (A ω + t * B ω)) := by simp [hψ, hZ]
  have hderiv_eq : Z' ξ / Z ξ =
      ∑ ω, SCProb.tilt μ (fun ω' => A ω' + ξ * B ω') ω * B ω := by
    simp only [hZ', hZ, SCProb.tilt]
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun ω _ => by ring
  have hsub : ψ t - ψ 0 = t * (Z' ξ / Z ξ) := by
    have h1 : (ψ t - ψ 0) / t = Z' ξ / Z ξ := by simpa [sub_zero] using hslope.symm
    exact ((div_eq_iff ht.ne').1 h1).trans (mul_comm _ _)
  rw [← hψt, ← hψ0, hsub, hderiv_eq]
  exact mul_le_mul_of_nonneg_left (hM ξ ⟨hξ.1.le, hξ.2.le⟩) ht.le

/-! ### Tilted gradient bound by orientation from the higher `g` (`proof/cuts.md:260-264`) -/

private lemma grad_sq_tilt_le {Z : Type} [Fintype Z] [DecidableEq Z]
    {ι : Type} [Fintype ι] [DecidableEq ι]
    {cr C₁ t : ℝ} (hcr : 0 < cr) (hC₁ : 0 ≤ C₁) (ht : 0 ≤ t)
    (μ : (Z → Bool) → ℝ) (hμ : ∀ σ, 0 ≤ μ σ) (hμ1 : ∑ σ, μ σ = 1)
    (hfr : SCCutsPre.FlipRatio cr μ)
    (J : Finset ι) (k : ι → ℕ) (Q : ι → (Z → Bool) → ℝ)
    (hΓ : ∀ σ : Z → Bool, 0 < μ σ → ∀ (m : ℕ) (u : ι → ℝ) (v : Z → ℝ),
      ∑ i ∈ J.filter (fun i => k i = m), ∑ z,
          |u i| * |SCCutsPre.flipDiff μ (Q i) z σ| * |v z| ≤
        C₁ / Real.sqrt (2 ^ m) * Real.sqrt (∑ i ∈ J.filter (fun i => k i = m), u i ^ 2) *
          Real.sqrt (∑ z, v z ^ 2))
    (M r : ℕ) (α : ℕ → ℝ) (hα : ∀ m ∈ Finset.Ico r M, 0 ≤ α m ∧ α m ≤ t) :
    (2 : ℝ) ^ r *
      ∑ σ, SCProb.tilt μ
          (fun τ => ∑ m ∈ Finset.Ico r M, α m * ∑ i ∈ J.filter (fun i => k i = m), Q i τ ^ 2) σ *
        ∑ z, SCCutsPre.flipDiff μ
          (fun τ => ∑ m ∈ Finset.Ico r M, α m * ∑ i ∈ J.filter (fun i => k i = m), Q i τ ^ 2)
          z σ ^ 2 ≤
      16 * (1 + 1 / cr) * C₁ ^ 2 * t ^ 2 *
        ∑ m ∈ Finset.Ico r M, ((Real.sqrt 2)⁻¹) ^ (m - r) *
          ∑ σ, SCProb.tilt μ
              (fun τ => ∑ m' ∈ Finset.Ico r M,
                α m' * ∑ i ∈ J.filter (fun i => k i = m'), Q i τ ^ 2) σ *
            ∑ i ∈ J.filter (fun i => k i = m), Q i σ ^ 2 := by
  set D : ℕ → (Z → Bool) → ℝ := fun m τ => ∑ i ∈ J.filter (fun i => k i = m), Q i τ ^ 2 with hD
  set g : (Z → Bool) → ℝ := fun τ => ∑ m ∈ Finset.Ico r M, α m * D m τ with hg
  set w : (Z → Bool) → ℝ := fun σ => μ σ * Real.exp (g σ) with hw
  set Zg : ℝ := ∑ σ, μ σ * Real.exp (g σ) with hZg
  have hw0 : ∀ σ, 0 ≤ w σ := fun σ => mul_nonneg (hμ σ) (Real.exp_pos _).le
  have hZg_pos : 0 < Zg := SCLarge.sum_mu_exp_pos hμ hμ1 g
  set B : ℕ → Z → (Z → Bool) → ℝ := fun m z σ =>
    ∑ i ∈ J.filter (fun i => k i = m), |Q i σ| * |SCCutsPre.flipDiff μ (Q i) z σ| with hB
  have hB0 : ∀ m z σ, 0 ≤ B m z σ := fun m z σ =>
    Finset.sum_nonneg fun i _ => mul_nonneg (abs_nonneg _) (abs_nonneg _)
  set S : Z → (Z → Bool) → ℝ := fun z σ => (∑ m ∈ Finset.Ico r M, B m z σ) ^ 2 with hS
  have hS0 : ∀ z σ, 0 ≤ S z σ := fun z σ => sq_nonneg _
  -- Upper-end flip bound for `g`
  have up_bound : ∀ z σ, g (SCProb.flipAt σ z) ≤ g σ →
      SCCutsPre.flipDiff μ g z σ ^ 2 ≤ 4 * t ^ 2 * S z σ := by
    intro z σ hup
    by_cases hf : SCCutsPre.N.Feas μ z σ
    · rw [SCCutsPre.N.sq_flipDiff_feas μ g z σ hf]
      have hdiff : g σ - g (SCProb.flipAt σ z) ≤ 2 * t * ∑ m ∈ Finset.Ico r M, B m z σ := by
        have e : g σ - g (SCProb.flipAt σ z) =
            ∑ m ∈ Finset.Ico r M, α m * (D m σ - D m (SCProb.flipAt σ z)) := by
          simp only [hg, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun m _ => by ring
        rw [e, Finset.mul_sum]
        refine Finset.sum_le_sum fun m hm => ?_
        have hDm : D m σ - D m (SCProb.flipAt σ z) ≤ 2 * B m z σ := by
          simp only [hD, hB, ← Finset.sum_sub_distrib, Finset.mul_sum]
          refine Finset.sum_le_sum fun i _ => ?_
          rw [SCCutsPre.N.abs_flipDiff_feas μ (Q i) z σ hf]
          have := SCCutsPre.N.sq_sub_sq_le (Q i σ) (Q i (SCProb.flipAt σ z))
          linarith
        have h1 : α m * (D m σ - D m (SCProb.flipAt σ z)) ≤ α m * (2 * B m z σ) :=
          mul_le_mul_of_nonneg_left hDm (hα m hm).1
        have h2 : α m * (2 * B m z σ) ≤ t * (2 * B m z σ) :=
          mul_le_mul_of_nonneg_right (hα m hm).2 (by linarith [hB0 m z σ])
        linarith
      have h0 : 0 ≤ g σ - g (SCProb.flipAt σ z) := by linarith
      calc (g σ - g (SCProb.flipAt σ z)) ^ 2
          ≤ (2 * t * ∑ m ∈ Finset.Ico r M, B m z σ) ^ 2 := pow_le_pow_left₀ h0 hdiff 2
        _ = 4 * t ^ 2 * S z σ := by simp only [hS]; ring
    · rw [SCCutsPre.N.flipDiff_infeas μ g z σ hf]
      have := hS0 z σ
      nlinarith [sq_nonneg t]
  -- Lower-end mass bound via `FlipRatio`
  have low_mass : ∀ z σ, g (SCProb.flipAt σ z) ≤ g σ →
      w (SCProb.flipAt σ z) * SCCutsPre.flipDiff μ g z σ ^ 2 ≤
        (1 / cr) * w σ * SCCutsPre.flipDiff μ g z σ ^ 2 := by
    intro z σ hup
    by_cases hf : SCCutsPre.N.Feas μ z σ
    · refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      have hfl := SCCutsPre.N.flipRatio_at hfr z σ hf
      have hmu : μ (SCProb.flipAt σ z) ≤ (1 / cr) * μ σ := by
        rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hcr]; linarith
      have hex : Real.exp (g (SCProb.flipAt σ z)) ≤ Real.exp (g σ) := Real.exp_le_exp.2 hup
      calc w (SCProb.flipAt σ z) = μ (SCProb.flipAt σ z) * Real.exp (g (SCProb.flipAt σ z)) := rfl
        _ ≤ ((1 / cr) * μ σ) * Real.exp (g σ) :=
            mul_le_mul hmu hex (Real.exp_pos _).le (by have := hμ σ; positivity)
        _ = (1 / cr) * w σ := by simp only [hw]; ring
    · rw [SCCutsPre.N.flipDiff_infeas μ g z σ hf]; simp
  -- Per-site sum over `σ` by orientation
  have hsite : ∀ z, ∑ σ, w σ * SCCutsPre.flipDiff μ g z σ ^ 2 ≤
      (1 + 1 / cr) * (4 * t ^ 2) * ∑ σ, w σ * S z σ := by
    intro z
    have hinv : Function.Involutive (fun σ : Z → Bool => SCProb.flipAt σ z) :=
      fun σ => SCProb.flipAt_flipAt σ z
    set U : (Z → Bool) → Prop := fun σ => g (SCProb.flipAt σ z) ≤ g σ with hU
    have hsplit : ∑ σ, w σ * SCCutsPre.flipDiff μ g z σ ^ 2 =
        ∑ σ, (if U σ then w σ * SCCutsPre.flipDiff μ g z σ ^ 2 else 0) +
          ∑ σ, (if U σ then 0 else w σ * SCCutsPre.flipDiff μ g z σ ^ 2) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun σ _ => ?_
      split_ifs <;> ring
    have hmove : ∑ σ, (if U σ then 0 else w σ * SCCutsPre.flipDiff μ g z σ ^ 2) ≤
        ∑ σ, (if U σ then w (SCProb.flipAt σ z) * SCCutsPre.flipDiff μ g z σ ^ 2 else 0) := by
      have e : ∑ σ, (if U σ then 0 else w σ * SCCutsPre.flipDiff μ g z σ ^ 2) =
          ∑ σ, (if U (SCProb.flipAt σ z) then 0 else
            w (SCProb.flipAt σ z) * SCCutsPre.flipDiff μ g z (SCProb.flipAt σ z) ^ 2) :=
        (Fintype.sum_equiv (hinv.toPerm _) _ _ (fun _ => rfl)).symm
      rw [e]
      refine Finset.sum_le_sum fun σ _ => ?_
      rw [SCCutsPre.N.flipDiff_flip]
      by_cases h1 : U (SCProb.flipAt σ z)
      · rw [if_pos h1]
        split_ifs
        · exact mul_nonneg (hw0 _) (sq_nonneg _)
        · exact le_rfl
      · rw [if_neg h1]
        have h2 : U σ := by
          simp only [hU, SCProb.flipAt_flipAt] at h1 ⊢
          linarith
        rw [if_pos h2]
    rw [hsplit]
    calc ∑ σ, (if U σ then w σ * SCCutsPre.flipDiff μ g z σ ^ 2 else 0) +
          ∑ σ, (if U σ then 0 else w σ * SCCutsPre.flipDiff μ g z σ ^ 2)
        ≤ ∑ σ, (if U σ then w σ * SCCutsPre.flipDiff μ g z σ ^ 2 else 0) +
          ∑ σ, (if U σ then w (SCProb.flipAt σ z) * SCCutsPre.flipDiff μ g z σ ^ 2 else 0) :=
          add_le_add le_rfl hmove
      _ = ∑ σ, (if U σ then (w σ + w (SCProb.flipAt σ z)) * SCCutsPre.flipDiff μ g z σ ^ 2 else 0) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun σ _ => ?_
          split_ifs <;> ring
      _ ≤ ∑ σ, (1 + 1 / cr) * (4 * t ^ 2) * (w σ * S z σ) := by
          refine Finset.sum_le_sum fun σ _ => ?_
          split_ifs with hu
          · have h1 := up_bound z σ hu
            have h2 := low_mass z σ hu
            have hws := hw0 σ
            have : (w σ + w (SCProb.flipAt σ z)) * SCCutsPre.flipDiff μ g z σ ^ 2 ≤
                (1 + 1 / cr) * w σ * SCCutsPre.flipDiff μ g z σ ^ 2 := by nlinarith
            calc (w σ + w (SCProb.flipAt σ z)) * SCCutsPre.flipDiff μ g z σ ^ 2
                ≤ (1 + 1 / cr) * w σ * SCCutsPre.flipDiff μ g z σ ^ 2 := this
              _ ≤ (1 + 1 / cr) * w σ * (4 * t ^ 2 * S z σ) :=
                  mul_le_mul_of_nonneg_left h1 (by positivity)
              _ = (1 + 1 / cr) * (4 * t ^ 2) * (w σ * S z σ) := by ring
          · exact mul_nonneg (by positivity) (mul_nonneg (hw0 σ) (hS0 z σ))
      _ = (1 + 1 / cr) * (4 * t ^ 2) * ∑ σ, w σ * S z σ := by rw [Finset.mul_sum]
  -- Pointwise L² norm bound for `B m · σ` from `hΓ`
  have hBsq : ∀ σ, 0 < μ σ → ∀ m, ∑ z, B m z σ ^ 2 ≤ C₁ ^ 2 * ((2 : ℝ) ^ m)⁻¹ * D m σ := by
    intro σ hσ m
    have hD0 : 0 ≤ D m σ := Finset.sum_nonneg fun i _ => sq_nonneg _
    have hsum0 : 0 ≤ ∑ z, B m z σ ^ 2 := Finset.sum_nonneg fun z _ => sq_nonneg _
    rcases hsum0.eq_or_lt with hz | hpos
    · rw [← hz]; positivity
    · have hbil := hΓ σ hσ m (fun i => Q i σ) (fun z => B m z σ)
      have hlhs : ∑ i ∈ J.filter (fun i => k i = m), ∑ z,
            |Q i σ| * |SCCutsPre.flipDiff μ (Q i) z σ| * |B m z σ| = ∑ z, B m z σ ^ 2 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [abs_of_nonneg (hB0 m z σ), ← Finset.sum_mul, ← sq]
      rw [hlhs] at hbil
      have hsq_rt : Real.sqrt (∑ z, B m z σ ^ 2) * Real.sqrt (∑ z, B m z σ ^ 2) =
          ∑ z, B m z σ ^ 2 := Real.mul_self_sqrt hsum0
      have hrt : Real.sqrt (∑ z, B m z σ ^ 2) ≤ C₁ / Real.sqrt (2 ^ m) * Real.sqrt (D m σ) := by
        have hpos_rt : 0 < Real.sqrt (∑ z, B m z σ ^ 2) := Real.sqrt_pos.2 hpos
        nlinarith [hbil, hsq_rt]
      have hpow := pow_le_pow_left₀ (Real.sqrt_nonneg _) hrt 2
      rw [Real.sq_sqrt hsum0, mul_pow, div_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ m),
        Real.sq_sqrt hD0, div_eq_mul_inv] at hpow
      exact hpow
  -- Pointwise geometric Cauchy–Schwarz over scales `m ∈ Ico r M`
  have hSpt : ∀ σ, 0 < μ σ →
      ∑ z, S z σ ≤ 4 * C₁ ^ 2 * ((2 : ℝ) ^ r)⁻¹ *
        ∑ m ∈ Finset.Ico r M, ((Real.sqrt 2)⁻¹) ^ (m - r) * D m σ := by
    intro σ hσ
    set ρ : ℝ := (Real.sqrt 2)⁻¹ with hρ
    have hρpos : 0 < ρ := by positivity
    have hcs_z : ∀ z, S z σ ≤ 4 * ∑ m ∈ Finset.Ico r M, B m z σ ^ 2 / ρ ^ (m - r) := by
      intro z
      have heq : ∑ m ∈ Finset.Ico r M, B m z σ =
          ∑ m ∈ Finset.Ico r M, Real.sqrt (ρ ^ (m - r)) * (B m z σ / Real.sqrt (ρ ^ (m - r))) := by
        refine Finset.sum_congr rfl fun m _ => ?_
        have hrt_pos : 0 < Real.sqrt (ρ ^ (m - r)) := Real.sqrt_pos.2 (pow_pos hρpos _)
        field_simp [hrt_pos.ne']
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.Ico r M)
        (fun m => Real.sqrt (ρ ^ (m - r))) (fun m => B m z σ / Real.sqrt (ρ ^ (m - r)))
      rw [← heq] at hcs
      have hsq1 : ∑ m ∈ Finset.Ico r M, Real.sqrt (ρ ^ (m - r)) ^ 2 =
          ∑ m ∈ Finset.Ico r M, ρ ^ (m - r) :=
        Finset.sum_congr rfl fun m _ => Real.sq_sqrt (pow_nonneg hρpos.le _)
      have hsq2 : ∑ m ∈ Finset.Ico r M, (B m z σ / Real.sqrt (ρ ^ (m - r))) ^ 2 =
          ∑ m ∈ Finset.Ico r M, B m z σ ^ 2 / ρ ^ (m - r) :=
        Finset.sum_congr rfl fun m _ => by rw [div_pow, Real.sq_sqrt (pow_nonneg hρpos.le _)]
      rw [hsq1, hsq2] at hcs
      have hgeo : ∑ m ∈ Finset.Ico r M, ρ ^ (m - r) ≤ 4 := sum_ico_inv_sqrt_two_le r M
      have hnn : 0 ≤ ∑ m ∈ Finset.Ico r M, B m z σ ^ 2 / ρ ^ (m - r) :=
        Finset.sum_nonneg fun m _ => div_nonneg (sq_nonneg _) (pow_nonneg hρpos.le _)
      exact hcs.trans (mul_le_mul_of_nonneg_right hgeo hnn)
    calc ∑ z, S z σ
        ≤ ∑ z, 4 * ∑ m ∈ Finset.Ico r M, B m z σ ^ 2 / ρ ^ (m - r) :=
          Finset.sum_le_sum fun z _ => hcs_z z
      _ = 4 * ∑ m ∈ Finset.Ico r M, (∑ z, B m z σ ^ 2) / ρ ^ (m - r) := by
          rw [← Finset.mul_sum, Finset.sum_comm]
          congr 1
          exact Finset.sum_congr rfl fun m _ => (Finset.sum_div _ _ _).symm
      _ ≤ 4 * ∑ m ∈ Finset.Ico r M, (C₁ ^ 2 * ((2 : ℝ) ^ m)⁻¹ * D m σ) / ρ ^ (m - r) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m _ => ?_) (by norm_num)
          exact div_le_div_of_nonneg_right (hBsq σ hσ m) (pow_nonneg hρpos.le _)
      _ = 4 * C₁ ^ 2 * ((2 : ℝ) ^ r)⁻¹ * ∑ m ∈ Finset.Ico r M, ρ ^ (m - r) * D m σ := by
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun m hm => ?_
          have hrm : r ≤ m := (Finset.mem_Ico.1 hm).1
          have hratio := inv_two_pow_div_rho_pow hrm
          calc 4 * (C₁ ^ 2 * ((2 : ℝ) ^ m)⁻¹ * D m σ / ρ ^ (m - r))
              = 4 * C₁ ^ 2 * (((2 : ℝ) ^ m)⁻¹ / ρ ^ (m - r)) * D m σ := by ring
            _ = 4 * C₁ ^ 2 * (((2 : ℝ) ^ r)⁻¹ * ρ ^ (m - r)) * D m σ := by rw [hratio]
            _ = 4 * C₁ ^ 2 * ((2 : ℝ) ^ r)⁻¹ * (ρ ^ (m - r) * D m σ) := by ring
  -- Combine over `σ` and `z`, then normalize by `Zg` and multiply by `2^r`
  have hmain : ∑ σ, w σ * ∑ z, SCCutsPre.flipDiff μ g z σ ^ 2 ≤
      16 * (1 + 1 / cr) * C₁ ^ 2 * t ^ 2 * ((2 : ℝ) ^ r)⁻¹ *
        ∑ m ∈ Finset.Ico r M, ((Real.sqrt 2)⁻¹) ^ (m - r) * ∑ σ, w σ * D m σ := by
    calc ∑ σ, w σ * ∑ z, SCCutsPre.flipDiff μ g z σ ^ 2
        = ∑ z, ∑ σ, w σ * SCCutsPre.flipDiff μ g z σ ^ 2 := by
          simp only [Finset.mul_sum]; rw [Finset.sum_comm]
      _ ≤ ∑ z, (1 + 1 / cr) * (4 * t ^ 2) * ∑ σ, w σ * S z σ :=
          Finset.sum_le_sum fun z _ => hsite z
      _ = (1 + 1 / cr) * (4 * t ^ 2) * ∑ σ, w σ * ∑ z, S z σ := by
          rw [← Finset.mul_sum]
          congr 1
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun σ _ => (Finset.mul_sum _ _ _).symm
      _ ≤ (1 + 1 / cr) * (4 * t ^ 2) *
            ∑ σ, w σ * (4 * C₁ ^ 2 * ((2 : ℝ) ^ r)⁻¹ *
              ∑ m ∈ Finset.Ico r M, ((Real.sqrt 2)⁻¹) ^ (m - r) * D m σ) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun σ _ => ?_) (by positivity)
          rcases (hμ σ).eq_or_lt with h0 | hpos
          · simp [hw, ← h0]
          · exact mul_le_mul_of_nonneg_left (hSpt σ hpos) (hw0 σ)
      _ = 16 * (1 + 1 / cr) * C₁ ^ 2 * t ^ 2 * ((2 : ℝ) ^ r)⁻¹ *
            ∑ m ∈ Finset.Ico r M, ((Real.sqrt 2)⁻¹) ^ (m - r) * ∑ σ, w σ * D m σ := by
          have hswap : ∑ σ, w σ * (4 * C₁ ^ 2 * ((2 : ℝ) ^ r)⁻¹ *
                ∑ m ∈ Finset.Ico r M, ((Real.sqrt 2)⁻¹) ^ (m - r) * D m σ) =
              4 * C₁ ^ 2 * ((2 : ℝ) ^ r)⁻¹ *
                ∑ m ∈ Finset.Ico r M, ((Real.sqrt 2)⁻¹) ^ (m - r) * ∑ σ, w σ * D m σ := by
            trans (4 * C₁ ^ 2 * ((2 : ℝ) ^ r)⁻¹ *
                ∑ σ, w σ * ∑ m ∈ Finset.Ico r M, ((Real.sqrt 2)⁻¹) ^ (m - r) * D m σ)
            · rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun σ _ => by ring
            · congr 1
              simp only [Finset.mul_sum]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun m _ => ?_
              exact Finset.sum_congr rfl fun σ _ => by ring
          rw [hswap]; ring
  have htilt : ∀ σ, SCProb.tilt μ g σ = w σ / Zg := fun _ => rfl
  simp only [htilt, div_mul_eq_mul_div, ← Finset.sum_div]
  have hrpos : (0 : ℝ) < (2 : ℝ) ^ r := by positivity
  calc (2 : ℝ) ^ r * ((∑ σ, w σ * ∑ z, SCCutsPre.flipDiff μ g z σ ^ 2) / Zg)
      ≤ (2 : ℝ) ^ r * ((16 * (1 + 1 / cr) * C₁ ^ 2 * t ^ 2 * ((2 : ℝ) ^ r)⁻¹ *
          ∑ m ∈ Finset.Ico r M, ((Real.sqrt 2)⁻¹) ^ (m - r) * ∑ σ, w σ * D m σ) / Zg) := by
        gcongr
    _ = 16 * (1 + 1 / cr) * C₁ ^ 2 * t ^ 2 *
          ∑ m ∈ Finset.Ico r M, ((Real.sqrt 2)⁻¹) ^ (m - r) * ((∑ σ, w σ * D m σ) / Zg) := by
        rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_div, Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ => ?_
        field_simp [hrpos.ne', hZg_pos.ne']

/-! ### Per-scale absorbed expectation bound (`proof/cuts.md:258-265`) -/

private lemma scale_mean_bound {Z : Type} [Fintype Z] [DecidableEq Z]
    {ι : Type} [Fintype ι] [DecidableEq ι]
    {cr C₁ C₂ C₃ c₁ t : ℝ} (hcr : 0 < cr) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hC₃ : 0 ≤ C₃)
    (ht : 0 ≤ t)
    (ht_abs : C₂ ^ 2 * (16 * (1 + 1 / cr) * C₁ ^ 2) * t ^ 2 ≤ 1 / 4)
    (μ : (Z → Bool) → ℝ) (hμ : ∀ σ, 0 ≤ μ σ) (hμ1 : ∑ σ, μ σ = 1)
    (hfr : SCCutsPre.FlipRatio cr μ)
    (J : Finset ι) (k : ι → ℕ) (Q : ι → (Z → Bool) → ℝ) (c : ι → Z → (Z → Bool) → ℝ)
    (hrep : ∀ i ∈ J, ∀ σ, 0 < μ σ → Q i σ = ∑ z, c i z σ * SCProb.hbRes μ z σ)
    (homit : ∀ i z σ, c i z (SCProb.flipAt σ z) = c i z σ)
    (hΓ : ∀ σ : Z → Bool, 0 < μ σ → ∀ (m : ℕ) (u : ι → ℝ) (v : Z → ℝ),
      ∑ i ∈ J.filter (fun i => k i = m), ∑ z,
          |u i| * |SCCutsPre.flipDiff μ (Q i) z σ| * |v z| ≤
        C₁ / Real.sqrt (2 ^ m) * Real.sqrt (∑ i ∈ J.filter (fun i => k i = m), u i ^ 2) *
          Real.sqrt (∑ z, v z ^ 2))
    (hc : ∀ σ : Z → Bool, 0 < μ σ → ∀ (m : ℕ) (u : ι → ℝ) (v : Z → ℝ),
      ∑ i ∈ J.filter (fun i => k i = m), ∑ z, |u i| * |c i z σ| * |v z| ≤
        C₂ * Real.sqrt (2 ^ m) * Real.sqrt (∑ i ∈ J.filter (fun i => k i = m), u i ^ 2) *
          Real.sqrt (∑ z, v z ^ 2))
    (hdiag : ∀ σ : Z → Bool, 0 < μ σ → ∀ m : ℕ,
      ∑ i ∈ J.filter (fun i => k i = m), ∑ z,
          |c i z σ| * |SCCutsPre.flipDiff μ (Q i) z σ| ≤
        C₃ * ((J.filter (fun i => k i = m)).card : ℝ) * Real.exp (-(c₁ * 2 ^ m)))
    (M r : ℕ) (hrM : r < M) (α : ℕ → ℝ) (hα : ∀ m ∈ Finset.Ico r M, 0 ≤ α m ∧ α m ≤ t) :
    let D : ℕ → (Z → Bool) → ℝ := fun m τ => ∑ i ∈ J.filter (fun i => k i = m), Q i τ ^ 2
    let g : (Z → Bool) → ℝ := fun τ => ∑ m ∈ Finset.Ico r M, α m * D m τ
    let ν := SCProb.tilt μ g
    ∑ σ, ν σ * D r σ ≤
      (1 / 2) * C₃ * ((J.filter (fun i => k i = r)).card : ℝ) * Real.exp (-(c₁ * 2 ^ r)) +
        (2 * (C₂ ^ 2 * (16 * (1 + 1 / cr) * C₁ ^ 2)) * t ^ 2) *
          ∑ m ∈ Finset.Ico (r + 1) M, ((Real.sqrt 2)⁻¹) ^ (m - r) * ∑ σ, ν σ * D m σ := by
  intro D g ν
  have hZg_pos : 0 < ∑ σ, μ σ * Real.exp (g σ) := SCLarge.sum_mu_exp_pos hμ hμ1 g
  have hν0 : ∀ σ, 0 ≤ ν σ := fun σ =>
    div_nonneg (mul_nonneg (hμ σ) (Real.exp_pos _).le) hZg_pos.le
  have hν1 : ∑ σ, ν σ = 1 := by
    simp only [ν, SCProb.tilt]; rw [← Finset.sum_div, div_self hZg_pos.ne']
  have hν_pos_imp : ∀ σ, 0 < ν σ → 0 < μ σ := fun σ hpos => by
    rcases (hμ σ).eq_or_lt with h0 | hlt
    · exfalso; have : ν σ = 0 := by simp [ν, SCProb.tilt, ← h0]
      linarith
    · exact hlt
  set Jr := J.filter (fun i => k i = r) with hJr
  set er : ℝ := ∑ σ, ν σ * D r σ with her
  set Gsq : (Z → Bool) → ℝ := fun σ => ∑ z, SCCutsPre.flipDiff μ g z σ ^ 2 with hGsq
  set EgG : ℝ := ∑ σ, ν σ * Gsq σ with hEgG
  have hD0 : ∀ m σ, 0 ≤ D m σ := fun m σ => Finset.sum_nonneg fun i _ => sq_nonneg _
  have her0 : 0 ≤ er := Finset.sum_nonneg fun σ _ => mul_nonneg (hν0 σ) (hD0 r σ)
  have hGsq0 : ∀ σ, 0 ≤ Gsq σ := fun σ => Finset.sum_nonneg fun z _ => sq_nonneg _
  have hEgG0 : 0 ≤ EgG := Finset.sum_nonneg fun σ _ => mul_nonneg (hν0 σ) (hGsq0 σ)
  -- Step A: Apply `hrep` and `flip_cond_id` to `er`
  have hdecomp : er = ∑ i ∈ Jr, ∑ z, ∑ σ, ν σ * (c i z σ * SCProb.hbRes μ z σ * Q i σ) := by
    have hswap : ∑ i ∈ Jr, ∑ z, ∑ σ, ν σ * (c i z σ * SCProb.hbRes μ z σ * Q i σ) =
        ∑ σ, ν σ * ∑ i ∈ Jr, Q i σ * ∑ z, c i z σ * SCProb.hbRes μ z σ := by
      calc ∑ i ∈ Jr, ∑ z, ∑ σ, ν σ * (c i z σ * SCProb.hbRes μ z σ * Q i σ)
          = ∑ i ∈ Jr, ∑ σ, ∑ z, ν σ * (c i z σ * SCProb.hbRes μ z σ * Q i σ) :=
            Finset.sum_congr rfl fun i _ => Finset.sum_comm
        _ = ∑ σ, ∑ i ∈ Jr, ∑ z, ν σ * (c i z σ * SCProb.hbRes μ z σ * Q i σ) := Finset.sum_comm
        _ = ∑ σ, ν σ * ∑ i ∈ Jr, Q i σ * ∑ z, c i z σ * SCProb.hbRes μ z σ := by
            refine Finset.sum_congr rfl fun σ _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum]
            exact Finset.sum_congr rfl fun z _ => by ring
    rw [hswap]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rcases (hν0 σ).eq_or_lt with h0 | hpos
    · rw [← h0]; simp
    · congr 1
      refine Finset.sum_congr rfl fun i hi => ?_
      have hiJ : i ∈ J := (Finset.mem_filter.1 hi).1
      rw [← hrep i hiJ σ (hν_pos_imp σ hpos), sq]
  have hstep1 : er ≤
      (∑ σ, ν σ * ∑ i ∈ Jr, ∑ z, |Q i σ| * |c i z σ| * |SCCutsPre.flipDiff μ g z σ|) +
      (1 / 4 : ℝ) * ∑ σ, ν σ * ∑ i ∈ Jr, ∑ z, |c i z σ| * |SCCutsPre.flipDiff μ (Q i) z σ| := by
    have h1 : er ≤ ∑ i ∈ Jr, ∑ z, ∑ σ, ν σ *
        (|c i z σ| * |SCCutsPre.flipDiff μ g z σ| * |Q i σ| +
          (1 / 4 : ℝ) * |c i z σ| * |SCCutsPre.flipDiff μ (Q i) z σ|) := by
      rw [hdecomp]
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun z _ => ?_
      exact (le_abs_self _).trans (flip_cond_id μ hμ hμ1 g (Q i) (c i z) z (homit i z))
    refine h1.trans (le_of_eq ?_)
    have hswap3 : ∀ F : ι → Z → (Z → Bool) → ℝ,
        ∑ i ∈ Jr, ∑ z, ∑ σ, ν σ * F i z σ = ∑ σ, ν σ * ∑ i ∈ Jr, ∑ z, F i z σ := by
      intro F
      calc ∑ i ∈ Jr, ∑ z, ∑ σ, ν σ * F i z σ
          = ∑ i ∈ Jr, ∑ σ, ∑ z, ν σ * F i z σ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ σ, ∑ i ∈ Jr, ∑ z, ν σ * F i z σ := Finset.sum_comm
        _ = ∑ σ, ν σ * ∑ i ∈ Jr, ∑ z, F i z σ := by
            refine Finset.sum_congr rfl fun σ _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
    rw [hswap3]
    simp only [Finset.sum_add_distrib, mul_add, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun i _ =>
        Finset.sum_congr rfl fun z _ => by ring
    · refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun i _ =>
        Finset.sum_congr rfl fun z _ => by ring
  -- Bound the diagonal term by `hdiag`
  have hdiag_bd : (1 / 4 : ℝ) * ∑ σ, ν σ * ∑ i ∈ Jr, ∑ z,
        |c i z σ| * |SCCutsPre.flipDiff μ (Q i) z σ| ≤
      (1 / 4 : ℝ) * (C₃ * (Jr.card : ℝ) * Real.exp (-(c₁ * 2 ^ r))) := by
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    calc ∑ σ, ν σ * ∑ i ∈ Jr, ∑ z, |c i z σ| * |SCCutsPre.flipDiff μ (Q i) z σ|
        ≤ ∑ σ, ν σ * (C₃ * (Jr.card : ℝ) * Real.exp (-(c₁ * 2 ^ r))) := by
          refine Finset.sum_le_sum fun σ _ => ?_
          rcases (hν0 σ).eq_or_lt with h0 | hpos
          · rw [← h0]; simp
          · exact mul_le_mul_of_nonneg_left (hdiag σ (hν_pos_imp σ hpos) r) hpos.le
      _ = C₃ * (Jr.card : ℝ) * Real.exp (-(c₁ * 2 ^ r)) := by
          rw [← Finset.sum_mul, hν1, one_mul]
  -- Bound the gradient term by `hc` and Cauchy–Schwarz over `σ`
  have hgrad_bd : ∑ σ, ν σ * ∑ i ∈ Jr, ∑ z, |Q i σ| * |c i z σ| * |SCCutsPre.flipDiff μ g z σ| ≤
      C₂ * Real.sqrt er * Real.sqrt ((2 : ℝ) ^ r * EgG) := by
    have hpt : ∑ σ, ν σ * ∑ i ∈ Jr, ∑ z, |Q i σ| * |c i z σ| * |SCCutsPre.flipDiff μ g z σ| ≤
        C₂ * Real.sqrt ((2 : ℝ) ^ r) * ∑ σ, ν σ * (Real.sqrt (D r σ) * Real.sqrt (Gsq σ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun σ _ => ?_
      rcases (hν0 σ).eq_or_lt with h0 | hpos
      · rw [← h0]; simp
      · have hbil := hc σ (hν_pos_imp σ hpos) r (fun i => Q i σ)
          (fun z => SCCutsPre.flipDiff μ g z σ)
        have h1 := mul_le_mul_of_nonneg_left hbil hpos.le
        linarith
    have hcs : ∑ σ, ν σ * (Real.sqrt (D r σ) * Real.sqrt (Gsq σ)) ≤
        Real.sqrt er * Real.sqrt EgG := by
      have heq : ∑ σ, ν σ * (Real.sqrt (D r σ) * Real.sqrt (Gsq σ)) =
          ∑ σ, (Real.sqrt (ν σ) * Real.sqrt (D r σ)) * (Real.sqrt (ν σ) * Real.sqrt (Gsq σ)) := by
        refine Finset.sum_congr rfl fun σ _ => ?_
        have hsq := Real.mul_self_sqrt (hν0 σ)
        calc ν σ * (Real.sqrt (D r σ) * Real.sqrt (Gsq σ))
            = (Real.sqrt (ν σ) * Real.sqrt (ν σ)) * (Real.sqrt (D r σ) * Real.sqrt (Gsq σ)) := by
              rw [hsq]
          _ = _ := by ring
      rw [heq]
      have h := Real.sum_mul_le_sqrt_mul_sqrt univ
        (fun σ => Real.sqrt (ν σ) * Real.sqrt (D r σ))
        (fun σ => Real.sqrt (ν σ) * Real.sqrt (Gsq σ))
      have hsq1 : ∑ σ, (Real.sqrt (ν σ) * Real.sqrt (D r σ)) ^ 2 = er := by
        refine Finset.sum_congr rfl fun σ _ => ?_
        rw [mul_pow, Real.sq_sqrt (hν0 σ), Real.sq_sqrt (hD0 r σ)]
      have hsq2 : ∑ σ, (Real.sqrt (ν σ) * Real.sqrt (Gsq σ)) ^ 2 = EgG := by
        refine Finset.sum_congr rfl fun σ _ => ?_
        rw [mul_pow, Real.sq_sqrt (hν0 σ), Real.sq_sqrt (hGsq0 σ)]
      rwa [hsq1, hsq2] at h
    calc ∑ σ, ν σ * ∑ i ∈ Jr, ∑ z, |Q i σ| * |c i z σ| * |SCCutsPre.flipDiff μ g z σ|
        ≤ C₂ * Real.sqrt ((2 : ℝ) ^ r) * (Real.sqrt er * Real.sqrt EgG) :=
          hpt.trans (mul_le_mul_of_nonneg_left hcs (by positivity))
      _ = C₂ * Real.sqrt er * Real.sqrt ((2 : ℝ) ^ r * EgG) := by
          rw [Real.sqrt_mul (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ r)]; ring
  -- Apply Young's inequality `C₂ √er √X ≤ er/4 + C₂² X` and `grad_sq_tilt_le`
  have hyoung : C₂ * Real.sqrt er * Real.sqrt ((2 : ℝ) ^ r * EgG) ≤
      (1 / 4 : ℝ) * er + C₂ ^ 2 * ((2 : ℝ) ^ r * EgG) := by
    have h1 := sq_nonneg (Real.sqrt er / 2 - C₂ * Real.sqrt ((2 : ℝ) ^ r * EgG))
    have h2 : Real.sqrt er ^ 2 = er := Real.sq_sqrt her0
    have h3 : Real.sqrt ((2 : ℝ) ^ r * EgG) ^ 2 = (2 : ℝ) ^ r * EgG :=
      Real.sq_sqrt (mul_nonneg (by positivity) hEgG0)
    nlinarith
  have hgrad_sq := grad_sq_tilt_le hcr hC₁ ht μ hμ hμ1 hfr J k Q hΓ M r α hα
  -- Split `m = r` from `Ico r M`
  have hIco : Finset.Ico r M = insert r (Finset.Ico (r + 1) M) := by
    ext m; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
  have hr_not : r ∉ Finset.Ico (r + 1) M := by simp
  have hsplit_sum :
      ∑ m ∈ Finset.Ico r M, ((Real.sqrt 2)⁻¹) ^ (m - r) * ∑ σ, ν σ * D m σ =
        er + ∑ m ∈ Finset.Ico (r + 1) M, ((Real.sqrt 2)⁻¹) ^ (m - r) * ∑ σ, ν σ * D m σ := by
    rw [hIco, Finset.sum_insert hr_not]
    simp [her]
  set K₂ : ℝ := C₂ ^ 2 * (16 * (1 + 1 / cr) * C₁ ^ 2) with hK₂
  have hC2_grad : C₂ ^ 2 * ((2 : ℝ) ^ r * EgG) ≤
      K₂ * t ^ 2 * (er + ∑ m ∈ Finset.Ico (r + 1) M, ((Real.sqrt 2)⁻¹) ^ (m - r) * ∑ σ, ν σ * D m σ) := by
    have h1 := mul_le_mul_of_nonneg_left hgrad_sq (sq_nonneg C₂)
    rw [hsplit_sum] at h1
    calc C₂ ^ 2 * ((2 : ℝ) ^ r * EgG)
        ≤ C₂ ^ 2 * (16 * (1 + 1 / cr) * C₁ ^ 2 * t ^ 2 *
            (er + ∑ m ∈ Finset.Ico (r + 1) M, ((Real.sqrt 2)⁻¹) ^ (m - r) * ∑ σ, ν σ * D m σ)) := h1
      _ = _ := by simp only [hK₂]; ring
  have hK2_er : K₂ * t ^ 2 * er ≤ (1 / 4 : ℝ) * er :=
    mul_le_mul_of_nonneg_right ht_abs her0
  linarith

/-! ### Main theorem [Q-TILT] (`proof/cuts.md:258-268`) -/

/-- **[Q-TILT]** (`SCCutsSparseNodes.lean:105`, `proof/cuts.md:258-268`). -/
theorem q_tilt_proof : QTiltStmt := by
  intro cr C₁ C₂ C₃ c₁ hcr hC₁ hC₂ hC₃ hc₁
  set K₁ : ℝ := 16 * (1 + 1 / cr) * C₁ ^ 2 with hK₁
  set K₂ : ℝ := C₂ ^ 2 * K₁ with hK₂
  have hK₁0 : 0 ≤ K₁ := by positivity
  have hK₂0 : 0 ≤ K₂ := by positivity
  set t : ℝ := 1 / (4 * Real.sqrt (K₂ + 1)) with htdef
  have ht_pos : 0 < t := by positivity
  have h16 : 16 * K₂ * t ^ 2 ≤ 1 := by
    have hsq : t ^ 2 = 1 / (16 * (K₂ + 1)) := by
      rw [htdef, div_pow, one_pow, mul_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ K₂ + 1)]
      norm_num
    rw [hsq]
    have hden : (0 : ℝ) < K₂ + 1 := by linarith
    have heq : 16 * K₂ * (1 / (16 * (K₂ + 1))) = K₂ / (K₂ + 1) := by field_simp
    rw [heq, div_le_one hden]
    linarith
  have ht_abs : K₂ * t ^ 2 ≤ 1 / 4 := by linarith
  set lam : ℝ := 2 * K₂ * t ^ 2 with hlamdef
  have hlam0 : 0 ≤ lam := by positivity
  have h4lam : 4 * lam ≤ 1 / 2 := by rw [hlamdef]; linarith
  refine ⟨t / 2, (t / 2) * C₃, by positivity, by positivity, ?_⟩
  intro Z _ _ μ hμ hμ1 hfr ι _ _ J k Q c hrep homit hΓ hc hdiag
  set M : ℕ := J.sup k + 1 with hMdef
  set D : ℕ → (Z → Bool) → ℝ := fun m σ => ∑ i ∈ J.filter (fun i => k i = m), Q i σ ^ 2 with hDdef
  set b : ℕ → ℝ := fun m =>
    ((J.filter (fun i => k i = m)).card : ℝ) * Real.exp (-(c₁ * 2 ^ m)) with hbdef
  set ρ : ℝ := (Real.sqrt 2)⁻¹ with hρdef
  have hρ0 : 0 ≤ ρ := by positivity
  have hD0 : ∀ m σ, 0 ≤ D m σ := fun m σ => Finset.sum_nonneg fun i _ => sq_nonneg _
  -- Partition `J` by `k i ∈ range M`
  have hmaps : ∀ i ∈ J, k i ∈ Finset.range M := fun i hi =>
    Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.le_sup (f := k) hi))
  have hsumD : ∀ σ, ∑ m ∈ Finset.range M, D m σ = ∑ i ∈ J, Q i σ ^ 2 := fun σ =>
    Finset.sum_fiberwise_of_maps_to hmaps _
  have hsumb : ∑ m ∈ Finset.range M, b m = ∑ i ∈ J, Real.exp (-(c₁ * 2 ^ k i)) := by
    have hfib := Finset.sum_fiberwise_of_maps_to hmaps (fun i => Real.exp (-(c₁ * 2 ^ k i)))
    rw [← hfib]
    refine Finset.sum_congr rfl fun m _ => ?_
    have e : ∑ i ∈ J.filter (fun i => k i = m), Real.exp (-(c₁ * 2 ^ k i)) =
        ∑ _i ∈ J.filter (fun i => k i = m), Real.exp (-(c₁ * 2 ^ m)) :=
      Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.1 hi).2]
    rw [e, Finset.sum_const, nsmul_eq_mul, hbdef]
  -- Scale-ordered coefficients `β r m` after introducing scales `≥ r`
  set β : ℕ → ℕ → ℝ := fun r m =>
    if r ≤ m ∧ m < M then t - t * lam * ∑ j ∈ Finset.Ico r m, ρ ^ (m - j) else 0 with hβdef
  have hβ_bounds : ∀ r m, r ≤ m → m < M → t / 2 ≤ β r m ∧ β r m ≤ t := by
    intro r m hrm hmM
    simp only [hβdef, hrm, hmM, and_self, ite_true]
    have hsum_nn : 0 ≤ ∑ j ∈ Finset.Ico r m, ρ ^ (m - j) :=
      Finset.sum_nonneg fun j _ => pow_nonneg hρ0 _
    have hsum_le : ∑ j ∈ Finset.Ico r m, ρ ^ (m - j) ≤ 4 := sum_ico_sub_inv_sqrt_two_le r m
    constructor
    · have h1 : t * lam * ∑ j ∈ Finset.Ico r m, ρ ^ (m - j) ≤ t * lam * 4 :=
        mul_le_mul_of_nonneg_left hsum_le (by positivity)
      have h2 : t * lam * 4 ≤ t * (1 / 2) := by
        have := mul_le_mul_of_nonneg_left h4lam ht_pos.le
        linarith
      linarith
    · have : 0 ≤ t * lam * ∑ j ∈ Finset.Ico r m, ρ ^ (m - j) := by positivity
      linarith
  have hβ_zero_lt : ∀ r m, m < r → β r m = 0 := fun r m hmr => by
    simp only [hβdef, if_neg (by omega : ¬ (r ≤ m ∧ m < M))]
  have hβ_step : ∀ r m, r < m → m < M → β r m = β (r + 1) m - t * lam * ρ ^ (m - r) := by
    intro r m hrm hmM
    have h1 : r ≤ m ∧ m < M := ⟨hrm.le, hmM⟩
    have h2 : r + 1 ≤ m ∧ m < M := ⟨by omega, hmM⟩
    simp only [hβdef, h1, h2, and_self, ite_true]
    have hIco : Finset.Ico r m = insert r (Finset.Ico (r + 1) m) := by
      ext j; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    have hr_not : r ∉ Finset.Ico (r + 1) m := by simp
    rw [hIco, Finset.sum_insert hr_not]
    ring
  have hβ_diag : ∀ r, r < M → β r r = t := fun r hrM => by
    simp only [hβdef, le_rfl, hrM, and_self, ite_true, Finset.Ico_self, Finset.sum_empty,
      mul_zero, sub_zero]
  -- Log-MGF along the backward sequence `r = M, M-1, ..., 0`
  set Φ : ℕ → ℝ := fun r =>
    SCPositive.logMGF μ (fun σ => ∑ m ∈ Finset.range M, β r m * D m σ) with hΦdef
  have hΦ_step : ∀ r ∈ Finset.range M, Φ r - Φ (r + 1) ≤ (t * C₃ / 2) * b r := by
    intro r hr
    have hrM : r < M := Finset.mem_range.1 hr
    set A : (Z → Bool) → ℝ := fun σ => ∑ m ∈ Finset.range M, β (r + 1) m * D m σ with hAdef
    set B : (Z → Bool) → ℝ := fun σ =>
      D r σ - lam * ∑ m ∈ Finset.Ico (r + 1) M, ρ ^ (m - r) * D m σ with hBdef
    -- Identify `A + s * B` as a scale-ordered tilt on `Ico r M`
    let α : ℝ → ℕ → ℝ := fun s m =>
      if m = r then s else β (r + 1) m - s * lam * ρ ^ (m - r)
    have hAB_eq : ∀ s σ, A σ + s * B σ = ∑ m ∈ Finset.Ico r M, α s m * D m σ := by
      intro s σ
      have hA_ico : A σ = ∑ m ∈ Finset.Ico (r + 1) M, β (r + 1) m * D m σ := by
        rw [hAdef]
        symm
        refine Finset.sum_subset (fun m hm => Finset.mem_range.2 (Finset.mem_Ico.1 hm).2) ?_
        intro m hm hm_not
        have hmr : m < r + 1 := by
          have hmM := Finset.mem_range.1 hm
          simp only [Finset.mem_Ico] at hm_not
          omega
        rw [hβ_zero_lt (r + 1) m hmr, zero_mul]
      have hIco : Finset.Ico r M = insert r (Finset.Ico (r + 1) M) := by
        ext m; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      have hr_not : r ∉ Finset.Ico (r + 1) M := by simp
      rw [hIco, Finset.sum_insert hr_not, hA_ico, hBdef]
      have hαr : α s r = s := by simp [α]
      rw [hαr]
      have hrest : ∑ m ∈ Finset.Ico (r + 1) M, α s m * D m σ =
          (∑ m ∈ Finset.Ico (r + 1) M, β (r + 1) m * D m σ) -
            s * (lam * ∑ m ∈ Finset.Ico (r + 1) M, ρ ^ (m - r) * D m σ) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun m hm => ?_
        have hmr : m ≠ r := by have := (Finset.mem_Ico.1 hm).1; omega
        simp only [α, if_neg hmr]
        ring
      rw [hrest]; ring
    have hAB_t : ∀ σ, A σ + t * B σ = ∑ m ∈ Finset.range M, β r m * D m σ := by
      intro σ
      rw [hAB_eq t σ]
      have hsub : Finset.Ico r M ⊆ Finset.range M := fun m hm =>
        Finset.mem_range.2 (Finset.mem_Ico.1 hm).2
      have hcongr : ∑ m ∈ Finset.Ico r M, α t m * D m σ = ∑ m ∈ Finset.Ico r M, β r m * D m σ := by
        refine Finset.sum_congr rfl fun m hm => ?_
        obtain ⟨hrm, hmM⟩ := Finset.mem_Ico.1 hm
        by_cases heq : m = r
        · rw [heq]; simp only [α, ite_true, hβ_diag r hrM]
        · have hlt : r < m := by omega
          simp only [α, if_neg heq, hβ_step r m hlt hmM]
      rw [hcongr]
      refine Finset.sum_subset hsub fun m hm hm_not => ?_
      have hmr : m < r := by
        have hmM := Finset.mem_range.1 hm
        simp only [Finset.mem_Ico] at hm_not
        omega
      rw [hβ_zero_lt r m hmr, zero_mul]
    -- Apply MVT on `[0, t]`
    have hM_bd : ∀ s ∈ Set.Icc (0 : ℝ) t,
        ∑ σ, SCProb.tilt μ (fun σ' => A σ' + s * B σ') σ * B σ ≤ (1 / 2) * C₃ * b r := by
      intro s hs
      have hα_bd : ∀ m ∈ Finset.Ico r M, 0 ≤ α s m ∧ α s m ≤ t := by
        intro m hm
        obtain ⟨hrm, hmM⟩ := Finset.mem_Ico.1 hm
        by_cases heq : m = r
        · subst heq; simpa [α] using hs
        · have hlt : r < m := by omega
          simp only [α, if_neg heq]
          obtain ⟨hlo_r, _⟩ := hβ_bounds r m hrm hmM
          obtain ⟨_, hhi_rp⟩ := hβ_bounds (r + 1) m (by omega) hmM
          have hst := hβ_step r m hlt hmM
          have h0 : 0 ≤ s * lam * ρ ^ (m - r) := by
            have := hs.1; positivity
          have h1 : s * lam * ρ ^ (m - r) ≤ t * lam * ρ ^ (m - r) := by
            have := hs.2
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right this hlam0)
              (pow_nonneg hρ0 _)
          constructor <;> linarith
      have hfun_eq : (fun σ' => A σ' + s * B σ') =
          (fun τ => ∑ m ∈ Finset.Ico r M, α s m * D m τ) := funext (hAB_eq s)
      rw [hfun_eq]
      have hsm := scale_mean_bound hcr hC₁ hC₂ hC₃ ht_pos.le ht_abs μ hμ hμ1 hfr J k Q c
        hrep homit hΓ hc hdiag M r hrM (α s) hα_bd
      set νs := SCProb.tilt μ (fun τ => ∑ m ∈ Finset.Ico r M, α s m * D m τ) with hνs
      have hB_exp : ∑ σ, νs σ * B σ =
          (∑ σ, νs σ * D r σ) -
            lam * ∑ m ∈ Finset.Ico (r + 1) M, ρ ^ (m - r) * ∑ σ, νs σ * D m σ := by
        simp only [hBdef, mul_sub, Finset.sum_sub_distrib]
        congr 1
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun m _ => ?_
        exact Finset.sum_congr rfl fun σ _ => by ring
      rw [hB_exp]
      have hsm' : ∑ σ, νs σ * D r σ ≤
          (1 / 2) * C₃ * b r +
            lam * ∑ m ∈ Finset.Ico (r + 1) M, ρ ^ (m - r) * ∑ σ, νs σ * D m σ := by
        simpa [hDdef, hbdef, hlamdef, hK₂, hK₁, hρdef, mul_assoc] using hsm
      linarith
    have hmv := logMGF_interp_le_on μ hμ hμ1 A B ht_pos hM_bd
    have hΦr : Φ r = Real.log (∑ σ, μ σ * Real.exp (A σ + t * B σ)) := by
      simp only [hΦdef, SCPositive.logMGF]
      refine congrArg Real.log ?_
      exact Finset.sum_congr rfl fun σ _ => by rw [hAB_t σ]
    have hΦrp : Φ (r + 1) = Real.log (∑ σ, μ σ * Real.exp (A σ)) := rfl
    rw [hΦr, hΦrp]
    calc Real.log (∑ σ, μ σ * Real.exp (A σ + t * B σ)) - Real.log (∑ σ, μ σ * Real.exp (A σ))
        ≤ t * ((1 / 2) * C₃ * b r) := hmv
      _ = (t * C₃ / 2) * b r := by ring
  -- Telescope from `r = M` down to `r = 0`
  have hΦM : Φ M = 0 := by
    have hzero : ∀ σ, ∑ m ∈ Finset.range M, β M m * D m σ = 0 := fun σ =>
      Finset.sum_eq_zero fun m hm => by
        rw [hβ_zero_lt M m (Finset.mem_range.1 hm), zero_mul]
    simp only [hΦdef, SCPositive.logMGF, hzero, Real.exp_zero, mul_one, hμ1, Real.log_one]
  have htele : Φ 0 ≤ (t * C₃ / 2) * ∑ m ∈ Finset.range M, b m := by
    have h1 := Finset.sum_le_sum hΦ_step
    rw [Finset.sum_range_sub' Φ M, hΦM, sub_zero, ← Finset.mul_sum] at h1
    exact h1
  -- Compare `t/2` with `β 0 m` using monotonicity of `logMGF`
  have hmono : SCPositive.logMGF μ (fun σ => (t / 2) * ∑ i ∈ J, Q i σ ^ 2) ≤ Φ 0 := by
    refine SCLarge.logE_mono hμ hμ1 fun σ => ?_
    rw [← hsumD σ, Finset.mul_sum]
    refine Finset.sum_le_sum fun m hm => ?_
    exact mul_le_mul_of_nonneg_right
      (hβ_bounds 0 m (Nat.zero_le m) (Finset.mem_range.1 hm)).1 (hD0 m σ)
  calc SCPositive.logMGF μ (fun σ => (t / 2) * ∑ i ∈ J, Q i σ ^ 2)
      ≤ Φ 0 := hmono
    _ ≤ (t * C₃ / 2) * ∑ m ∈ Finset.range M, b m := htele
    _ = (t / 2) * C₃ * ∑ i ∈ J, Real.exp (-(c₁ * 2 ^ k i)) := by rw [hsumb]; ring

/-- The proof has exactly the frozen type of the node `N.q_tilt`. -/
example : QTiltStmt = type_of% q_tilt_proof := rfl

end CritFPTAS.SCCutsSparse.N
