import CriticalCounting.Walks.Prop31.Final.Consts

/-!
# Walks Prop 3.1, lane L18 (Final): the third term with the parameters of B4 §0

The main part of `thirdRHS_le` is `≤ cmain · L^{16+K₈} · S²` and its small part is `≤ 1` for
`L ≥` an explicit threshold (all `n`-dependence through `n + 2 ≤ e^L`).

## Main statements
`third_main_le`, `ctT`, `ktT`, `third_tiny_le`.
-/

noncomputable section

open Real

namespace CriticalCounting.Walks.Prop31.Final

open CriticalCounting.Walks.Prop31 CriticalCounting.HardCore.Walk

variable {d : ℕ}

/-- **The main part of the third term.** -/
lemma third_main_le {L M S Vb NJ Kb : ℝ} {R₀ K₈ : ℕ} {C₈ : ℝ} (hC₈ : 0 ≤ C₈) (hL : 1 ≤ L) (hS : 1 ≤ S)
    (hM0 : 0 ≤ M) (hM : M ≤ cM8 d C₈ * L ^ (8 + K₈))
    (hR1 : (R₀ : ℝ) + 1 ≤ cR1 d * L ^ 4) (hKb0 : 0 ≤ Kb) (hKb : Kb ≤ bubbleConst d * L)
    (hVS0 : 0 ≤ Vb + S) (hVS : Vb + S ≤ 6003 * L * S) (hNJ0 : 0 ≤ NJ) (hNJ : NJ ≤ 10 * L * S) :
    M * 1 * S * (((R₀ : ℝ) + 1) * Kb * (Vb + S)) +
        M * (3 * ((1 + 7) * L ^ 4 * ((R₀ + 1 : ℕ) : ℝ)) * S) +
        2 * (M * S * (((R₀ : ℝ) + 1) * Kb * NJ)) ≤
      cmain d C₈ * L ^ (16 + K₈) * S ^ 2 := by
  have hK := (Geom.bubbleConst_pos d).le
  have hcM : 0 ≤ cM8 d C₈ := by unfold cM8; positivity
  have hcR : 0 ≤ cR1 d := by
    by_contra h; push Not at h
    have : cR1 d * L ^ 4 < 0 := mul_neg_of_neg_of_pos h (by positivity)
    have : (0 : ℝ) ≤ (R₀ : ℝ) + 1 := by positivity
    linarith
  have hR0 : (0 : ℝ) ≤ (R₀ : ℝ) + 1 := by positivity
  have hcast : ((R₀ + 1 : ℕ) : ℝ) = (R₀ : ℝ) + 1 := by push_cast; ring
  rw [hcast]
  have hS0 : 0 ≤ S := by linarith
  have hL0 : 0 ≤ L := by linarith
  -- each factor
  have hMR : M * ((R₀ : ℝ) + 1) ≤ cM8 d C₈ * cR1 d * L ^ (12 + K₈) := by
    calc M * ((R₀ : ℝ) + 1) ≤ (cM8 d C₈ * L ^ (8 + K₈)) * (cR1 d * L ^ 4) :=
          mul_le_mul hM hR1 hR0 (mul_nonneg hcM (pow_nonneg (by linarith) _))
      _ = _ := by ring
  have hMR0 : 0 ≤ M * ((R₀ : ℝ) + 1) := mul_nonneg hM0 hR0
  have hKVS : Kb * (Vb + S) ≤ bubbleConst d * L * (6003 * L * S) :=
    mul_le_mul hKb hVS hVS0 (mul_nonneg hK hL0)
  have hKNJ : Kb * NJ ≤ bubbleConst d * L * (10 * L * S) :=
    mul_le_mul hKb hNJ hNJ0 (mul_nonneg hK hL0)
  have hL12 : L ^ (12 + K₈) * L ^ 2 ≤ L ^ (16 + K₈) := by
    rw [← pow_add]; exact pow_le_pow_right₀ hL (by omega)
  have hL16 : L ^ (12 + K₈) * L ^ 4 = L ^ (16 + K₈) := by
    rw [← pow_add]; congr 1; omega
  have t1 : M * 1 * S * (((R₀ : ℝ) + 1) * Kb * (Vb + S)) ≤
      cM8 d C₈ * cR1 d * (6003 * bubbleConst d) * L ^ (16 + K₈) * S ^ 2 := by
    have e : M * 1 * S * (((R₀ : ℝ) + 1) * Kb * (Vb + S)) = (M * ((R₀ : ℝ) + 1)) * (Kb * (Vb + S)) * S := by
      ring
    rw [e]
    calc (M * ((R₀ : ℝ) + 1)) * (Kb * (Vb + S)) * S
        ≤ (cM8 d C₈ * cR1 d * L ^ (12 + K₈)) * (bubbleConst d * L * (6003 * L * S)) * S := by
          gcongr
      _ = cM8 d C₈ * cR1 d * (6003 * bubbleConst d) * (L ^ (12 + K₈) * L ^ 2) * S ^ 2 := by ring
      _ ≤ _ := by
          have : 0 ≤ cM8 d C₈ * cR1 d * (6003 * bubbleConst d) := by positivity
          have := mul_le_mul_of_nonneg_left hL12 this
          nlinarith [sq_nonneg S]
  have t2 : M * (3 * ((1 + 7) * L ^ 4 * ((R₀ : ℝ) + 1)) * S) ≤
      cM8 d C₈ * cR1 d * 24 * L ^ (16 + K₈) * S ^ 2 := by
    have e : M * (3 * ((1 + 7) * L ^ 4 * ((R₀ : ℝ) + 1)) * S) =
        24 * (M * ((R₀ : ℝ) + 1)) * L ^ 4 * S := by ring
    rw [e]
    have hSS : S ≤ S ^ 2 := by nlinarith
    calc 24 * (M * ((R₀ : ℝ) + 1)) * L ^ 4 * S ≤ 24 * (cM8 d C₈ * cR1 d * L ^ (12 + K₈)) * L ^ 4 * S := by
          gcongr
      _ = cM8 d C₈ * cR1 d * 24 * (L ^ (12 + K₈) * L ^ 4) * S := by ring
      _ = cM8 d C₈ * cR1 d * 24 * L ^ (16 + K₈) * S := by rw [hL16]
      _ ≤ _ := by gcongr
  have t3 : 2 * (M * S * (((R₀ : ℝ) + 1) * Kb * NJ)) ≤
      cM8 d C₈ * cR1 d * (20 * bubbleConst d) * L ^ (16 + K₈) * S ^ 2 := by
    have e : 2 * (M * S * (((R₀ : ℝ) + 1) * Kb * NJ)) = 2 * (M * ((R₀ : ℝ) + 1)) * (Kb * NJ) * S := by
      ring
    rw [e]
    calc 2 * (M * ((R₀ : ℝ) + 1)) * (Kb * NJ) * S
        ≤ 2 * (cM8 d C₈ * cR1 d * L ^ (12 + K₈)) * (bubbleConst d * L * (10 * L * S)) * S := by
          gcongr
      _ = cM8 d C₈ * cR1 d * (20 * bubbleConst d) * (L ^ (12 + K₈) * L ^ 2) * S ^ 2 := by ring
      _ ≤ _ := by
          have : 0 ≤ cM8 d C₈ * cR1 d * (20 * bubbleConst d) := by positivity
          have := mul_le_mul_of_nonneg_left hL12 this
          nlinarith [sq_nonneg S]
  unfold cmain
  nlinarith

end CriticalCounting.Walks.Prop31.Final
