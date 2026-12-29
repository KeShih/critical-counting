import CritFPTAS.SCN10Defs

/-!
# SCN10 node proof: `hcEnt_nonneg`

Proves the frozen node `SCN10Nodes.hcEnt_nonneg` (`proof/levels.md:131`).
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace CritFPTAS.SCN10

open Finset CritFPTAS.SCClock

section ClockN10

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

private lemma sub_le_mul_log_sub {x m : ℝ} (hx : 0 ≤ x) (hm : 0 < m) :
    x - m ≤ x * Real.log x - x * Real.log m := by
  rcases hx.eq_or_lt with rfl | h
  · simp; linarith
  · have h1 : Real.log (m / x) ≤ m / x - 1 := Real.log_le_sub_one_of_pos (div_pos hm h)
    rw [Real.log_div hm.ne' h.ne'] at h1
    have h2 : x * (Real.log m - Real.log x) ≤ x * (m / x - 1) := mul_le_mul_of_nonneg_left h1 hx
    have h3 : x * (m / x - 1) = m - x := by field_simp
    linarith

/-- `proof/levels.md:131`: entropy `hcEnt` of a nonnegative function is nonnegative (Jensen). -/
theorem hcEnt_nonneg_proof {b : V → ℝ} (hb : ∀ v, 0 ≤ b v) (T : Finset V) (g : Finset V → ℝ)
    (hg : ∀ J ∈ indepSets G T, 0 ≤ g J) : 0 ≤ hcEnt G b T g := by
  set m := hcE G b T g with hm_def
  have hZ : 0 < Zw G b T := Zw_pos hb T
  have hm0 : 0 ≤ m := hcE_nonneg hb hg
  rcases hm0.eq_or_lt with h0 | hm
  · have hm_zero : m = 0 := h0.symm
    have hsum0 : ∑ J ∈ indepSets G T, (∏ v ∈ J, b v) * g J = 0 := by
      have : (∑ J ∈ indepSets G T, (∏ v ∈ J, b v) * g J) / Zw G b T = 0 := hm_zero
      exact (div_eq_zero_iff.mp this).resolve_right hZ.ne'
    have hterm0 : ∀ J ∈ indepSets G T, (∏ v ∈ J, b v) * g J = 0 :=
      (sum_eq_zero_iff_of_nonneg fun J hJ =>
        mul_nonneg (prod_nonneg fun v _ => hb v) (hg J hJ)).mp hsum0
    have hent0 : hcEnt G b T g = 0 := by
      unfold hcEnt
      rw [← hm_def, hm_zero, zero_mul, sub_zero]
      unfold hcE
      rw [div_eq_zero_iff]
      left
      refine sum_eq_zero fun J hJ => ?_
      rw [← mul_assoc, hterm0 J hJ, zero_mul]
    rw [hent0]
  · have hmono : hcE G b T (fun J => g J - m) ≤
        hcE G b T (fun J => g J * Real.log (g J) - g J * Real.log m) :=
      hcE_mono hb fun J hJ => sub_le_mul_log_sub (hg J hJ) hm
    have hlhs : hcE G b T (fun J => g J - m) = 0 := by
      unfold hcE
      have hsub : ∑ J ∈ indepSets G T, (∏ v ∈ J, b v) * (g J - m) =
          (∑ J ∈ indepSets G T, (∏ v ∈ J, b v) * g J) - Zw G b T * m := by
        unfold Zw
        rw [sum_mul, ← sum_sub_distrib]
        refine sum_congr rfl fun J _ => by ring
      rw [hsub, sub_div, mul_div_cancel_left₀ _ hZ.ne']
      exact sub_self m
    have hrhs : hcE G b T (fun J => g J * Real.log (g J) - g J * Real.log m) = hcEnt G b T g := by
      unfold hcEnt hcE
      have hsub :
          ∑ J ∈ indepSets G T, (∏ v ∈ J, b v) * (g J * Real.log (g J) - g J * Real.log m) =
            (∑ J ∈ indepSets G T, (∏ v ∈ J, b v) * (g J * Real.log (g J))) -
              (∑ J ∈ indepSets G T, (∏ v ∈ J, b v) * g J) * Real.log m := by
        rw [sum_mul, ← sum_sub_distrib]
        refine sum_congr rfl fun J _ => by ring
      rw [hsub, sub_div, mul_div_right_comm]
      rfl
    linarith

end ClockN10

end CritFPTAS.SCN10
