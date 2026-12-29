import CritFPTAS.SCShortDefs

/-!
# Proof of `z10_cases` (`SCShortN_z10_cases`, sorry-free)

Source: `proof/shortening.md:119–124`.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.SCShort

open Finset
open CritFPTAS.SC.Proj

/-- Proof of node `z10_cases` (`proof/shortening.md:119`). -/
theorem z10_cases_proof (n : ℕ) : Z10Stmt n := by
  intro hn a D1 τ1 C6 C8 ha hD1 hτ1 hC6 hC8 ε hε hετ
  have hd_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < n + 1 by omega)
  have hlog0 : 0 ≤ Real.log (n + 1 : ℕ) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ n + 1 by omega))
  have hD1_pos : 0 < D1 := lt_trans (by positivity) hD1
  set τ2 := min (τ1 / (2 * D1)) (a / 2)
  set C := max C6 C8
  have hτ2_pos : 0 < τ2 := lt_min (by positivity) (by positivity)
  have hC_nn : 0 ≤ C := le_trans hC6 (le_max_left _ _)
  refine ⟨τ2, C, hτ2_pos, hC_nn, ?_, ?_, ?_⟩
  · intro R m Dval Wx bstar hD0 hW0 hWb hD6 hD8
    split_ifs with hcase
    · have hτ2_le : τ2 ≤ τ1 / (2 * D1) := min_le_left _ _
      have h1 : τ2 * (R : ℝ) ≤ (τ1 / 2) * (m : ℝ) := by
        calc τ2 * (R : ℝ)
            ≤ (τ1 / (2 * D1)) * (R : ℝ) := mul_le_mul_of_nonneg_right hτ2_le (Nat.cast_nonneg _)
          _ ≤ (τ1 / (2 * D1)) * (D1 * (m : ℝ)) :=
              mul_le_mul_of_nonneg_left hcase (by positivity)
          _ = (τ1 / 2) * (m : ℝ) := by field_simp
      have hdpow : dpow n ((1 - ε) * (m : ℝ)) =
          dpow n (m : ℝ) * Real.exp (ε * Real.log (n + 1 : ℕ) * (m : ℝ)) := by
        unfold dpow
        rw [Real.rpow_def_of_pos hd_pos, Real.rpow_def_of_pos hd_pos, ← Real.exp_add]
        congr 1; ring
      have h2 : ε * Real.log (n + 1 : ℕ) * (m : ℝ) ≤ (τ1 / 2) * (m : ℝ) :=
        mul_le_mul_of_nonneg_right hετ (Nat.cast_nonneg _)
      calc Real.exp (τ2 * (R : ℝ)) * Dval
          ≤ Real.exp ((τ1 / 2) * (m : ℝ)) * (C6 * dpow n ((1 - ε) * (m : ℝ))) :=
            mul_le_mul (Real.exp_le_exp.mpr h1) hD6 hD0 (by positivity)
        _ = C6 * dpow n (m : ℝ) *
            (Real.exp ((τ1 / 2) * (m : ℝ)) * Real.exp (ε * Real.log (n + 1 : ℕ) * (m : ℝ))) := by
            rw [hdpow]; ring
        _ ≤ C6 * dpow n (m : ℝ) *
            (Real.exp ((τ1 / 2) * (m : ℝ)) * Real.exp ((τ1 / 2) * (m : ℝ))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h2) (by positivity))
              (mul_nonneg hC6 (by unfold dpow; positivity))
        _ = C6 * dpow n (m : ℝ) * Real.exp (τ1 * (m : ℝ)) * 1 := by
            rw [← Real.exp_add, mul_one]; congr 2; ring
        _ ≤ C * dpow n (m : ℝ) * Real.exp (τ1 * (m : ℝ)) * 1 := by
            have : 0 ≤ dpow n (m : ℝ) * Real.exp (τ1 * (m : ℝ)) := by unfold dpow; positivity
            nlinarith [le_max_left C6 C8]
    · push Not at hcase
      have hτ2_le : τ2 ≤ a / 2 := min_le_right _ _
      have hlog_le : Real.log (n + 1 : ℕ) * (m : ℝ) ≤ (a / 4) * (R : ℝ) := by
        have h4 : 4 * (Real.log (n + 1 : ℕ) + 1) < D1 * a := (div_lt_iff₀ ha).mp hD1
        have h5 : Real.log (n + 1 : ℕ) ≤ (a / 4) * D1 := by linarith
        calc Real.log (n + 1 : ℕ) * (m : ℝ)
            ≤ ((a / 4) * D1) * (m : ℝ) := mul_le_mul_of_nonneg_right h5 (Nat.cast_nonneg _)
          _ = (a / 4) * (D1 * (m : ℝ)) := by ring
          _ ≤ (a / 4) * (R : ℝ) := mul_le_mul_of_nonneg_left (le_of_lt hcase) (by positivity)
      have hdm : ((n + 1 : ℕ) : ℝ) ^ (m : ℝ) * dpow n (m : ℝ) = 1 := by
        unfold dpow
        rw [← Real.rpow_add hd_pos, add_neg_cancel, Real.rpow_zero]
      have hdm_le : ((n + 1 : ℕ) : ℝ) ^ (m : ℝ) ≤ Real.exp ((a / 4) * (R : ℝ)) := by
        rw [Real.rpow_def_of_pos hd_pos]
        exact Real.exp_le_exp.mpr (by linarith)
      have h1 : Real.exp (τ2 * (R : ℝ)) * Real.exp ((a / 4) * (R : ℝ)) *
          ((n + 1 : ℕ) : ℝ) ^ (m : ℝ) ≤ Real.exp (a * (R : ℝ)) := by
        have he1 : Real.exp (τ2 * (R : ℝ)) ≤ Real.exp ((a / 2) * (R : ℝ)) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hτ2_le (Nat.cast_nonneg _))
        calc Real.exp (τ2 * (R : ℝ)) * Real.exp ((a / 4) * (R : ℝ)) *
              ((n + 1 : ℕ) : ℝ) ^ (m : ℝ)
            ≤ Real.exp ((a / 2) * (R : ℝ)) * Real.exp ((a / 4) * (R : ℝ)) *
              Real.exp ((a / 4) * (R : ℝ)) :=
              mul_le_mul (mul_le_mul_of_nonneg_right he1 (by positivity)) hdm_le
                (by positivity) (by positivity)
          _ = Real.exp (a * (R : ℝ)) := by
              rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      have hb_nn : 0 ≤ bstar := le_trans (mul_nonneg (by positivity) hW0) hWb
      have hexp_τ1 : 1 ≤ Real.exp (τ1 * (m : ℝ)) := Real.one_le_exp (by positivity)
      calc Real.exp (τ2 * (R : ℝ)) * Dval
          ≤ Real.exp (τ2 * (R : ℝ)) * (C8 * Real.exp ((a / 4) * (R : ℝ)) * Wx) :=
            mul_le_mul_of_nonneg_left hD8 (by positivity)
        _ = C8 * dpow n (m : ℝ) *
            ((Real.exp (τ2 * (R : ℝ)) * Real.exp ((a / 4) * (R : ℝ)) *
              ((n + 1 : ℕ) : ℝ) ^ (m : ℝ)) * Wx) := by
            have hinv : dpow n (m : ℝ) * ((n + 1 : ℕ) : ℝ) ^ (m : ℝ) = 1 := by linarith
            calc Real.exp (τ2 * (R : ℝ)) * (C8 * Real.exp ((a / 4) * (R : ℝ)) * Wx)
                = C8 * (dpow n (m : ℝ) * ((n + 1 : ℕ) : ℝ) ^ (m : ℝ)) *
                  Real.exp (τ2 * (R : ℝ)) * Real.exp ((a / 4) * (R : ℝ)) * Wx := by
                  rw [hinv]; ring
              _ = _ := by ring
        _ ≤ C8 * dpow n (m : ℝ) * (Real.exp (a * (R : ℝ)) * Wx) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 hW0)
              (mul_nonneg hC8 (by unfold dpow; positivity))
        _ ≤ C8 * dpow n (m : ℝ) * bstar :=
            mul_le_mul_of_nonneg_left hWb (mul_nonneg hC8 (by unfold dpow; positivity))
        _ ≤ C * dpow n (m : ℝ) * Real.exp (τ1 * (m : ℝ)) * bstar := by
            have hC8le : C8 ≤ C := le_max_right _ _
            have hdp : 0 ≤ dpow n (m : ℝ) := by unfold dpow; positivity
            have hstep1 : C8 * dpow n (m : ℝ) * bstar ≤ C * dpow n (m : ℝ) * bstar :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC8le hdp) hb_nn
            have hstep2 : C * dpow n (m : ℝ) * bstar ≤
                C * dpow n (m : ℝ) * Real.exp (τ1 * (m : ℝ)) * bstar := by
              nlinarith [mul_nonneg (mul_nonneg hC_nn hdp) hb_nn]
            exact hstep1.trans hstep2
  · intro R Dval Wx bstar hD0 hW0 hWb hD8
    have hτ2_le : τ2 ≤ a / 2 := min_le_right _ _
    have h1 : Real.exp (τ2 * (R : ℝ)) * Real.exp ((a / 4) * (R : ℝ)) ≤ Real.exp (a * (R : ℝ)) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hR0 : 0 ≤ (R : ℝ) := Nat.cast_nonneg _
      have h2 : τ2 * (R : ℝ) ≤ (a / 2) * (R : ℝ) := mul_le_mul_of_nonneg_right hτ2_le hR0
      nlinarith
    have hb_nn : 0 ≤ bstar := le_trans (mul_nonneg (by positivity) hW0) hWb
    calc Real.exp (τ2 * (R : ℝ)) * Dval
        ≤ Real.exp (τ2 * (R : ℝ)) * (C8 * Real.exp ((a / 4) * (R : ℝ)) * Wx) :=
          mul_le_mul_of_nonneg_left hD8 (by positivity)
      _ = C8 * ((Real.exp (τ2 * (R : ℝ)) * Real.exp ((a / 4) * (R : ℝ))) * Wx) := by ring
      _ ≤ C8 * (Real.exp (a * (R : ℝ)) * Wx) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 hW0) hC8
      _ ≤ C8 * bstar := mul_le_mul_of_nonneg_left hWb hC8
      _ ≤ C * bstar := mul_le_mul_of_nonneg_right (le_max_right _ _) hb_nn
  · intro ν hν
    refine ⟨Real.exp (1 / (4 * ν)), Real.one_le_exp (by positivity), ?_⟩
    intro ι S b hb
    have hpt : ∀ i ∈ S, 1 + b i ≤ Real.exp (1 / (4 * ν)) * Real.exp (ν * b i ^ 2) := by
      intro i hi
      rw [← Real.exp_add]
      have h1 : 1 + b i ≤ Real.exp (b i) := by linarith [Real.add_one_le_exp (b i)]
      have h2 : b i ≤ 1 / (4 * ν) + ν * b i ^ 2 := by
        have hsq : 0 ≤ (b i - 1 / (2 * ν)) ^ 2 := sq_nonneg _
        have hmul : 0 ≤ ν * (b i - 1 / (2 * ν)) ^ 2 := mul_nonneg (le_of_lt hν) hsq
        have hexp : ν * (b i - 1 / (2 * ν)) ^ 2 = ν * b i ^ 2 - b i + 1 / (4 * ν) := by
          field_simp; ring
        linarith
      exact h1.trans (Real.exp_le_exp.mpr h2)
    calc ∏ i ∈ S, (1 + b i)
        ≤ ∏ i ∈ S, (Real.exp (1 / (4 * ν)) * Real.exp (ν * b i ^ 2)) :=
          Finset.prod_le_prod₀ (fun i hi => by linarith [hb i hi]) hpt
      _ = (∏ _i ∈ S, Real.exp (1 / (4 * ν))) * (∏ i ∈ S, Real.exp (ν * b i ^ 2)) :=
          Finset.prod_mul_distrib
      _ = Real.exp (1 / (4 * ν)) ^ S.card * Real.exp (∑ i ∈ S, ν * b i ^ 2) := by
          rw [Finset.prod_const, Real.exp_sum]
      _ = Real.exp (1 / (4 * ν)) ^ S.card * Real.exp (ν * ∑ i ∈ S, b i ^ 2) := by
          rw [← Finset.mul_sum]

end CritFPTAS.SCShort
