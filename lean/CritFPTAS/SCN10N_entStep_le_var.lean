import CritFPTAS.SCN10Defs

/-!
# SCN10 node proof: `entStep_le_var`

Proves the frozen node `SCN10Nodes.entStep_le_var` (`proof/levels.md:131`).
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace CritFPTAS.SCN10

open Finset CritFPTAS.SCClock

section Clock

variable {V : Type*} [DecidableEq V] {M : ClockData V}

private lemma xlogx_sub_le_aux {x m : ℝ} (hx : 0 ≤ x) (hm : 0 < m) :
    x * Real.log x - x * Real.log m ≤ x ^ 2 / m - x := by
  rcases hx.eq_or_lt with rfl | h
  · simp
  · have h1 : Real.log (x / m) ≤ x / m - 1 := Real.log_le_sub_one_of_pos (div_pos h hm)
    rw [Real.log_div h.ne' hm.ne'] at h1
    have h2 : x * (Real.log x - Real.log m) ≤ x * (x / m - 1) := mul_le_mul_of_nonneg_left h1 hx
    have h3 : x * (x / m - 1) = x ^ 2 / m - x := by field_simp
    linarith

/-- `proof/levels.md:131`: entropy of the next record is at most `stepVar / postE`. -/
theorem entStep_le_var_proof (hM : M.Valid) {A : Finset V} (hA : A ∈ indepSets M.G M.S) (k : ℕ)
    (g : Finset V → ℝ) (hg : ∀ I, 0 ≤ g I) :
    entStep M A k g ≤ stepVar M A k g / M.postE A k g := by
  set w : Finset V → ℝ := fun N => M.transProb A k N
  set x : Finset V → ℝ := fun N => M.postE (A ∪ N) (k + 1) g
  set m : ℝ := M.postE A k g
  have hw : ∀ N, 0 ≤ w N := ClockData.transProb_nonneg hM A k
  have hsum_w : ∑ N ∈ M.B.powerset, w N = 1 := ClockData.sum_transProb hM hA k
  have hx : ∀ N, 0 ≤ x N := fun N =>
    sum_nonneg fun I _ => mul_nonneg (ClockData.postLaw_nonneg hM (A ∪ N) (k + 1) I) (hg I)
  have hm_eq : m = ∑ N ∈ M.B.powerset, w N * x N := ClockData.postE_mix hM hA k g
  have hm0 : 0 ≤ m := sum_nonneg fun I _ => mul_nonneg (ClockData.postLaw_nonneg hM A k I) (hg I)
  rcases hm0.eq_or_lt with h0 | hm
  · have hm_zero : m = 0 := h0.symm
    have hsum0 : ∑ N ∈ M.B.powerset, w N * x N = 0 := hm_eq.symm.trans hm_zero
    have hwx : ∀ N ∈ M.B.powerset, w N * x N = 0 :=
      (sum_eq_zero_iff_of_nonneg fun N _ => mul_nonneg (hw N) (hx N)).mp hsum0
    have hent0 : entStep M A k g = 0 := by
      unfold entStep
      change (∑ N ∈ M.B.powerset, w N * (x N * Real.log (x N))) - m * Real.log m = 0
      rw [hm_zero, zero_mul, sub_zero]
      refine sum_eq_zero fun N hN => ?_
      rw [← mul_assoc, hwx N hN, zero_mul]
    rw [hent0]
    change (0 : ℝ) ≤ stepVar M A k g / m
    rw [hm_zero, div_zero]
  · have hent_rw :
        entStep M A k g = ∑ N ∈ M.B.powerset, w N * (x N * Real.log (x N) - x N * Real.log m) := by
      unfold entStep
      change (∑ N ∈ M.B.powerset, w N * (x N * Real.log (x N))) - m * Real.log m = _
      rw [hm_eq, sum_mul, ← sum_sub_distrib]
      refine sum_congr rfl fun N _ => by ring
    have hle :
        entStep M A k g ≤ ∑ N ∈ M.B.powerset, w N * (x N ^ 2 / m - x N) := by
      rw [hent_rw]
      exact sum_le_sum fun N _ => mul_le_mul_of_nonneg_left (xlogx_sub_le_aux (hx N) hm) (hw N)
    have hrhs :
        ∑ N ∈ M.B.powerset, w N * (x N ^ 2 / m - x N) = stepVar M A k g / m := by
      have hvar :
          stepVar M A k g = (∑ N ∈ M.B.powerset, w N * x N ^ 2) - m ^ 2 := by
        unfold stepVar
        change ∑ N ∈ M.B.powerset, w N * (x N - m) ^ 2 = _
        have hexp :
            ∑ N ∈ M.B.powerset, w N * (x N - m) ^ 2 =
              (∑ N ∈ M.B.powerset, w N * x N ^ 2) -
                2 * m * (∑ N ∈ M.B.powerset, w N * x N) +
                m ^ 2 * (∑ N ∈ M.B.powerset, w N) := by
          rw [mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
          refine sum_congr rfl fun N _ => by ring
        rw [hexp, ← hm_eq, hsum_w]
        ring
      have hlhs :
          ∑ N ∈ M.B.powerset, w N * (x N ^ 2 / m - x N) =
            (∑ N ∈ M.B.powerset, w N * x N ^ 2) / m - m := by
        rw [hm_eq, sum_div, ← sum_sub_distrib]
        refine sum_congr rfl fun N _ => by ring
      rw [hlhs, hvar, sub_div, sq, mul_div_cancel_right₀ _ hm.ne']
    exact hle.trans_eq hrhs

end Clock

end CritFPTAS.SCN10
