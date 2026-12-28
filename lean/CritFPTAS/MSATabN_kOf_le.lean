import CritFPTAS.MSATabDefs

/-! Node `kOf_le` (`MSATabNodes.lean`), proof. -/

namespace CritFPTAS.MSATab

open CritFPTAS.MSA (TabParams)

theorem kOf_le_proof (tp : TabParams) (n : ℕ) {q : ℚ} (hq : 0 < q) (hq2 : q < 1 / 2) :
    (kOf tp n q : ℝ) ≤ (5 * tp.X + tp.Cv : ℕ) * scaleL n (q : ℝ) := by
  set y : ℝ := (2 * (n : ℝ) + 2) / (q : ℝ) with hy
  set m : ℕ := ⌈(2 * (n : ℚ) + 2) / q⌉₊ with hm
  set l : ℕ := Nat.clog 2 m with hl
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hq2' : (q : ℝ) < 1 / 2 := by
    rw [show (1 / 2 : ℝ) = ((1 / 2 : ℚ) : ℝ) by norm_num]
    exact_mod_cast hq2
  have hy4 : 4 ≤ y := by
    rw [hy, le_div_iff₀ hq']
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith
  have hmy : (m : ℝ) < y + 1 := by
    have h := Nat.ceil_lt_add_one (show (0 : ℚ) ≤ (2 * (n : ℚ) + 2) / q by positivity)
    have h' := (Rat.cast_lt (K := ℝ)).2 h
    push_cast at h'
    simpa [hm, hy] using h'
  have hm1 : 1 < m := by
    have : (4 : ℚ) ≤ (2 * (n : ℚ) + 2) / q := by
      rw [le_div_iff₀ hq]
      have : (0 : ℚ) ≤ n := Nat.cast_nonneg n
      nlinarith
    have : (4 : ℚ) ≤ m := this.trans (Nat.le_ceil _)
    exact_mod_cast (show (1 : ℚ) < m by linarith)
  have hpow : (2 : ℝ) ^ (l - 1) < m := by
    have := Nat.pow_pred_clog_lt_self (by norm_num : 1 < 2) hm1
    exact_mod_cast this
  have hL1 : 1 ≤ scaleL n (q : ℝ) := AH.one_le_scaleL hq' hq2'
  have hlog2 : 0.6931471803 < Real.log 2 := Real.log_two_gt_d9
  -- `(l - 1) log 2 < log m ≤ log (2y) = log 2 + L`
  have hlogm : ((l - 1 : ℕ) : ℝ) * Real.log 2 < Real.log 2 + scaleL n (q : ℝ) := by
    have hmpos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
    have e1 : ((l - 1 : ℕ) : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ (l - 1)) := by
      rw [Real.log_pow]
    rw [e1]
    have h2y : (m : ℝ) ≤ 2 * y := by linarith
    calc Real.log ((2 : ℝ) ^ (l - 1)) < Real.log m := Real.log_lt_log (by positivity) hpow
      _ ≤ Real.log (2 * y) := Real.log_le_log hmpos h2y
      _ = Real.log 2 + scaleL n (q : ℝ) := by
          rw [Real.log_mul (by norm_num) (by linarith)]; rfl
  have hl' : (l : ℝ) ≤ ((l - 1 : ℕ) : ℝ) + 1 := by
    have : l ≤ (l - 1) + 1 := by omega
    exact_mod_cast this
  have hlb : (l : ℝ) + 1 ≤ 5 * scaleL n (q : ℝ) := by
    have h3 : ((l - 1 : ℕ) : ℝ) < 1 + scaleL n (q : ℝ) / Real.log 2 := by
      have hl2 : (0 : ℝ) < Real.log 2 := by linarith
      have e : Real.log 2 * (1 + scaleL n (q : ℝ) / Real.log 2) =
          Real.log 2 + scaleL n (q : ℝ) := by
        field_simp
      have h5 : ((l - 1 : ℕ) : ℝ) * Real.log 2 < (1 + scaleL n (q : ℝ) / Real.log 2) * Real.log 2 := by
        rw [mul_comm (1 + _), e]; exact hlogm
      exact lt_of_mul_lt_mul_right h5 hl2.le
    have h4 : scaleL n (q : ℝ) / Real.log 2 ≤ 2 * scaleL n (q : ℝ) := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    linarith
  unfold kOf
  rw [← hm, ← hl]
  push_cast
  have hX : (tp.X : ℝ) * ((l : ℝ) + 1) ≤ (tp.X : ℝ) * (5 * scaleL n (q : ℝ)) :=
    mul_le_mul_of_nonneg_left hlb (Nat.cast_nonneg _)
  have hC : (tp.Cv : ℝ) ≤ (tp.Cv : ℝ) * scaleL n (q : ℝ) :=
    le_mul_of_one_le_right (Nat.cast_nonneg _) hL1
  nlinarith

end CritFPTAS.MSATab
