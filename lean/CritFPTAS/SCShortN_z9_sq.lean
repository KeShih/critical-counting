import CritFPTAS.SCShortDefs

/-!
# Proof of `z9_sq` (`SCShortN_z9_sq`, sorry-free)

Source: `proof/shortening.md:113–118`.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.SCShort

open Finset
open CritFPTAS.SC.Proj

/-- Proof of node `z9_sq` (`proof/shortening.md:113`). -/
theorem z9_sq_proof (n : ℕ) : Z9Stmt n := by
  intro hn a c8 C2 C6 C8 ha hc8 hC2 hC6 hC8 ε hε hεa
  set c' := min (a / 4) c8
  set C := (1 + C6) * C8 * max 1 C2
  have hc'_pos : 0 < c' := lt_min (by positivity) hc8
  have hC_nn : 0 ≤ C := by positivity
  have hd_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < n + 1 by omega)
  refine ⟨c', C, hc'_pos, hC_nn, ?_⟩
  intro ι α _ _ I R Wx bstar Ocard hO0 hWb hWsum labs m0 g Dsup hD hZ8
  have hrow_exp : ∀ i ∈ I,
      z9RowSum (n + 1) c' (R i) (labs i) (m0 i) (g i) (Dsup i) ≤
        (1 + C6) * C8 * (Real.exp (a * (R i : ℝ)) * Wx i) := by
    intro i hi
    have hWi : 0 ≤ Wx i := (hWb i hi).1
    have hsum_le : z9RowSum (n + 1) c' (R i) (labs i) (m0 i) (g i) (Dsup i) ≤
        (1 + C6) * Real.exp ((a / 2) * (R i : ℝ)) *
          z8Sum c8 (labs i) (m0 i) (g i) (Dsup i) := by
      unfold z9RowSum z8Sum
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun ℓ hℓ => ?_
      obtain ⟨hD0, hm0R, hD6⟩ := hD i hi ℓ hℓ
      have hfactor : ((n + 1 : ℕ) : ℝ) ^ (m0 i ℓ) * Dsup i ℓ ≤
          C6 * Real.exp ((a / 4) * (R i : ℝ)) := by
        have h1 : ((n + 1 : ℕ) : ℝ) ^ (m0 i ℓ) * Dsup i ℓ ≤
            ((n + 1 : ℕ) : ℝ) ^ (m0 i ℓ) * (C6 * dpow n ((1 - ε) * (m0 i ℓ : ℝ))) :=
          mul_le_mul_of_nonneg_left hD6 (by positivity)
        have h2 : ((n + 1 : ℕ) : ℝ) ^ (m0 i ℓ) * dpow n ((1 - ε) * (m0 i ℓ : ℝ)) =
            Real.exp (ε * Real.log (n + 1 : ℕ) * (m0 i ℓ : ℝ)) := by
          unfold dpow
          rw [← Real.rpow_natCast ((n + 1 : ℕ) : ℝ) (m0 i ℓ), ← Real.rpow_add hd_pos,
            Real.rpow_def_of_pos hd_pos]
          congr 1
          ring
        have h3 : ε * Real.log (n + 1 : ℕ) * (m0 i ℓ : ℝ) ≤ (a / 4) * (R i : ℝ) := by
          have hmR' : (m0 i ℓ : ℝ) ≤ 2 * (R i : ℝ) := by exact_mod_cast hm0R
          have hlog0 : 0 ≤ Real.log (n + 1 : ℕ) :=
            Real.log_nonneg (by exact_mod_cast (show 1 ≤ n + 1 by omega))
          have h4 : ε * Real.log (n + 1 : ℕ) * (m0 i ℓ : ℝ) ≤
              ε * Real.log (n + 1 : ℕ) * (2 * (R i : ℝ)) :=
            mul_le_mul_of_nonneg_left hmR' (mul_nonneg (le_of_lt hε) hlog0)
          have h5 : 2 * ε * Real.log (n + 1 : ℕ) * (R i : ℝ) ≤ (a / 4) * (R i : ℝ) :=
            mul_le_mul_of_nonneg_right hεa (Nat.cast_nonneg _)
          linarith
        calc ((n + 1 : ℕ) : ℝ) ^ (m0 i ℓ) * Dsup i ℓ
            ≤ C6 * (((n + 1 : ℕ) : ℝ) ^ (m0 i ℓ) * dpow n ((1 - ε) * (m0 i ℓ : ℝ))) := by linarith
          _ = C6 * Real.exp (ε * Real.log (n + 1 : ℕ) * (m0 i ℓ : ℝ)) := by rw [h2]
          _ ≤ C6 * Real.exp ((a / 4) * (R i : ℝ)) :=
              mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h3) hC6
      have h1plus : 1 + ((n + 1 : ℕ) : ℝ) ^ (m0 i ℓ) * Dsup i ℓ ≤
          (1 + C6) * Real.exp ((a / 4) * (R i : ℝ)) := by
        have hexp1 : 1 ≤ Real.exp ((a / 4) * (R i : ℝ)) := Real.one_le_exp (by positivity)
        linarith
      have hquad : Dsup i ℓ + ((n + 1 : ℕ) : ℝ) ^ (m0 i ℓ) * Dsup i ℓ ^ 2 ≤
          (1 + C6) * Real.exp ((a / 4) * (R i : ℝ)) * Dsup i ℓ := by
        have heq : Dsup i ℓ + ((n + 1 : ℕ) : ℝ) ^ (m0 i ℓ) * Dsup i ℓ ^ 2 =
            (1 + ((n + 1 : ℕ) : ℝ) ^ (m0 i ℓ) * Dsup i ℓ) * Dsup i ℓ := by ring
        rw [heq]
        exact mul_le_mul_of_nonneg_right h1plus hD0
      have hexp_c : Real.exp (c' * ((R i : ℝ) + (m0 i ℓ : ℝ) + (g i ℓ : ℝ))) ≤
          Real.exp ((a / 4) * (R i : ℝ)) * Real.exp (c8 * ((m0 i ℓ : ℝ) + (g i ℓ : ℝ))) := by
        rw [← Real.exp_add]
        apply Real.exp_le_exp.mpr
        have h1 : c' * (R i : ℝ) ≤ (a / 4) * (R i : ℝ) :=
          mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg _)
        have h2 : c' * ((m0 i ℓ : ℝ) + (g i ℓ : ℝ)) ≤ c8 * ((m0 i ℓ : ℝ) + (g i ℓ : ℝ)) :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
        linarith
      calc Real.exp (c' * ((R i : ℝ) + (m0 i ℓ : ℝ) + (g i ℓ : ℝ))) *
            (Dsup i ℓ + ((n + 1 : ℕ) : ℝ) ^ (m0 i ℓ) * Dsup i ℓ ^ 2)
          ≤ (Real.exp ((a / 4) * (R i : ℝ)) * Real.exp (c8 * ((m0 i ℓ : ℝ) + (g i ℓ : ℝ)))) *
            ((1 + C6) * Real.exp ((a / 4) * (R i : ℝ)) * Dsup i ℓ) :=
              mul_le_mul hexp_c hquad (by positivity) (by positivity)
        _ = (1 + C6) * (Real.exp ((a / 4) * (R i : ℝ)) * Real.exp ((a / 4) * (R i : ℝ))) *
            (Real.exp (c8 * ((m0 i ℓ : ℝ) + (g i ℓ : ℝ))) * Dsup i ℓ) := by ring
        _ = (1 + C6) * Real.exp ((a / 2) * (R i : ℝ)) *
            (Real.exp (c8 * ((m0 i ℓ : ℝ) + (g i ℓ : ℝ))) * Dsup i ℓ) := by
              rw [← Real.exp_add]; congr 3; ring
    have hZ8i := hZ8 i hi
    have hexp_le : Real.exp ((a / 2) * (R i : ℝ)) * Real.exp ((a / 4) * (R i : ℝ)) ≤
        Real.exp (a * (R i : ℝ)) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hR0 : 0 ≤ (R i : ℝ) := Nat.cast_nonneg _
      nlinarith
    calc z9RowSum (n + 1) c' (R i) (labs i) (m0 i) (g i) (Dsup i)
        ≤ (1 + C6) * Real.exp ((a / 2) * (R i : ℝ)) *
            (C8 * Real.exp ((a / 4) * (R i : ℝ)) * Wx i) :=
          hsum_le.trans (mul_le_mul_of_nonneg_left hZ8i (by positivity))
      _ = (1 + C6) * C8 *
            ((Real.exp ((a / 2) * (R i : ℝ)) * Real.exp ((a / 4) * (R i : ℝ))) * Wx i) := by ring
      _ ≤ (1 + C6) * C8 * (Real.exp (a * (R i : ℝ)) * Wx i) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hexp_le hWi) (by positivity)
  refine ⟨fun i hi => ?_, ?_⟩
  · have hb_ge : 0 ≤ bstar i :=
      le_trans (mul_nonneg (by positivity) (hWb i hi).1) (hWb i hi).2
    have h1 := (hrow_exp i hi).trans
      (mul_le_mul_of_nonneg_left (hWb i hi).2 (by positivity))
    have h2 : (1 + C6) * C8 ≤ C := by
      dsimp [C]
      have hle : (1 : ℝ) ≤ max 1 C2 := le_max_left _ _
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 + C6) hC8]
    exact h1.trans (mul_le_mul_of_nonneg_right h2 hb_ge)
  · calc ∑ i ∈ I, z9RowSum (n + 1) c' (R i) (labs i) (m0 i) (g i) (Dsup i)
        ≤ ∑ i ∈ I, (1 + C6) * C8 * (Real.exp (a * (R i : ℝ)) * Wx i) :=
          Finset.sum_le_sum hrow_exp
      _ = (1 + C6) * C8 * ∑ i ∈ I, Real.exp (a * (R i : ℝ)) * Wx i :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ (1 + C6) * C8 * (C2 * Ocard) :=
          mul_le_mul_of_nonneg_left hWsum (by positivity)
      _ = ((1 + C6) * C8 * C2) * Ocard := by ring
      _ ≤ C * Ocard :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (le_max_right 1 C2) (by positivity)) hO0

end CritFPTAS.SCShort
