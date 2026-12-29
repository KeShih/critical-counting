import CritFPTAS.MSATabDefs

/-! Node `kOf_ge` (`MSATabNodes.lean`), proof. -/

namespace CritFPTAS.MSATab

open CritFPTAS.MSA (TabParams)

theorem kOf_ge_proof (tp : TabParams) (n : ℕ) {q : ℚ} (hq : 0 < q) :
    (tp.X : ℝ) * scaleL n (q : ℝ) + tp.Cv ≤ (kOf tp n q : ℝ) := by
  set m : ℕ := ⌈(2 * (n : ℚ) + 2) / q⌉₊ with hm
  set l : ℕ := Nat.clog 2 m with hl
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hpos : (0 : ℝ) < (2 * (n : ℝ) + 2) / (q : ℝ) := by positivity
  have h1 : (2 * (n : ℝ) + 2) / (q : ℝ) ≤ (m : ℝ) := by
    have h := Nat.le_ceil ((2 * (n : ℚ) + 2) / q)
    have h' := (Rat.cast_le (K := ℝ)).2 h
    push_cast at h'
    simpa [hm] using h'
  have h2 : (m : ℝ) ≤ (2 : ℝ) ^ l := by exact_mod_cast Nat.le_pow_clog (by norm_num) m
  have hL : scaleL n (q : ℝ) ≤ l * Real.log 2 := by
    unfold scaleL
    calc Real.log ((2 * (n : ℝ) + 2) / (q : ℝ)) ≤ Real.log ((2 : ℝ) ^ l) :=
          Real.log_le_log hpos (h1.trans h2)
      _ = l * Real.log 2 := by rw [Real.log_pow]
  have hlog2 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
  have hlog0 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hl0 : (0 : ℝ) ≤ l := Nat.cast_nonneg _
  have hL' : scaleL n (q : ℝ) ≤ (l : ℝ) + 1 := by nlinarith
  have hX : (tp.X : ℝ) * scaleL n (q : ℝ) ≤ (tp.X : ℝ) * ((l : ℝ) + 1) :=
    mul_le_mul_of_nonneg_left hL' (Nat.cast_nonneg _)
  unfold kOf
  rw [← hm, ← hl]
  push_cast
  linarith

end CritFPTAS.MSATab
