import CritFPTAS.RD13LDefs

/-!
# RD13 node proof: `win_count` (`readout.md:50`)
-/

noncomputable section

namespace CritFPTAS.RD13L.N

open Finset Real CritFPTAS.RD13L

/-- A subinterval lies in at most `m+1` windows of length `m`; `Σ_m (m+1)e^{−b₀m} ≤ cWin e^{−b₀h/2}` (`readout.md:50`). -/
theorem win_count_proof : WinCountStmt := by
  intro b₀ hb₀ t s₀ h
  set q := Real.exp (-(b₀ / 2)) with hq
  have hq0 : 0 < q := Real.exp_pos _
  have hq1 : q < 1 := by
    have : Real.exp (-(b₀ / 2)) < Real.exp 0 := Real.exp_lt_exp.2 (by linarith)
    rwa [Real.exp_zero] at this
  have hqm : ∀ k : ℕ, Real.exp (-(b₀ / 2 * k)) = q ^ k := by
    intro k; rw [hq, ← Real.exp_nat_mul]; ring_nf
  have hexp : ∀ k : ℕ, Real.exp (-(b₀ * k)) = q ^ k * q ^ k := by
    intro k; rw [← hqm, ← Real.exp_add]; ring_nf
  have hpt : ∀ s m' : ℕ,
      Real.exp (-(b₀ * m')) * (if s ≤ s₀ ∧ s₀ + h ≤ s + m' then (1 : ℝ) else 0) ≤
        q ^ h * (q ^ m' * (if s ≤ s₀ ∧ s₀ ≤ s + m' then (1 : ℝ) else 0)) := by
    intro s m'
    by_cases hc : s ≤ s₀ ∧ s₀ + h ≤ s + m'
    · have hc' : s ≤ s₀ ∧ s₀ ≤ s + m' := ⟨hc.1, by omega⟩
      have hhm : h ≤ m' := by omega
      rw [if_pos hc, if_pos hc', hexp, mul_one, mul_one]
      have h1 : q ^ m' ≤ q ^ h := pow_le_pow_of_le_one hq0.le hq1.le hhm
      have h0 : 0 ≤ q ^ m' := pow_nonneg hq0.le _
      nlinarith
    · rw [if_neg hc, mul_zero]
      have : (0 : ℝ) ≤ if s ≤ s₀ ∧ s₀ ≤ s + m' then (1 : ℝ) else 0 := by split_ifs <;> norm_num
      positivity
  have hcount : ∀ m' : ℕ,
      ∑ s ∈ range (t + 1), (if s ≤ s₀ ∧ s₀ ≤ s + m' then (1 : ℝ) else 0) ≤ (m' : ℝ) + 1 := by
    intro m'
    rw [Finset.sum_boole]
    have hsub : (range (t + 1)).filter (fun s => s ≤ s₀ ∧ s₀ ≤ s + m') ⊆ Icc (s₀ - m') s₀ := by
      intro s hs
      rw [mem_filter] at hs
      rw [mem_Icc]; omega
    have hc := card_le_card hsub
    rw [Nat.card_Icc] at hc
    have : ((range (t + 1)).filter (fun s => s ≤ s₀ ∧ s₀ ≤ s + m')).card ≤ m' + 1 := by omega
    exact_mod_cast this
  have hHas : HasSum (fun k : ℕ => ((k : ℝ) + 1) * q ^ k) (1 / (1 - q) ^ 2) := by
    have hn : ‖q‖ < 1 := by rw [Real.norm_eq_abs, abs_of_pos hq0]; exact hq1
    have h3 := (hasSum_coe_mul_geometric_of_norm_lt_one hn).add (hasSum_geometric_of_lt_one hq0.le hq1)
    have h1q : (1 - q) ≠ 0 := by linarith
    have h4 : (fun k : ℕ => ((k : ℝ) + 1) * q ^ k) = fun k : ℕ => (k : ℝ) * q ^ k + q ^ k := by
      funext k; ring
    have hval : 1 / (1 - q) ^ 2 = q / (1 - q) ^ 2 + (1 - q)⁻¹ := by field_simp; ring
    rw [h4, hval]; exact h3
  have hgeo : ∑ m' ∈ Icc 1 (t + 1), ((m' : ℝ) + 1) * q ^ m' ≤ 1 / (1 - q) ^ 2 :=
    sum_le_hasSum _ (fun k _ => mul_nonneg (by positivity) (pow_nonneg hq0.le k)) hHas
  have hqh0 : 0 ≤ q ^ h := pow_nonneg hq0.le h
  calc ∑ s ∈ range (t + 1), ∑ m' ∈ Icc 1 (t + 1),
        Real.exp (-(b₀ * m')) * (if s ≤ s₀ ∧ s₀ + h ≤ s + m' then (1 : ℝ) else 0)
      ≤ ∑ s ∈ range (t + 1), ∑ m' ∈ Icc 1 (t + 1),
          q ^ h * (q ^ m' * (if s ≤ s₀ ∧ s₀ ≤ s + m' then (1 : ℝ) else 0)) :=
        sum_le_sum fun s _ => sum_le_sum fun m' _ => hpt s m'
    _ = q ^ h * ∑ m' ∈ Icc 1 (t + 1), q ^ m' *
          ∑ s ∈ range (t + 1), (if s ≤ s₀ ∧ s₀ ≤ s + m' then (1 : ℝ) else 0) := by
        rw [sum_comm, mul_sum]
        refine sum_congr rfl fun m' _ => ?_
        rw [mul_sum, mul_sum]
    _ ≤ q ^ h * ∑ m' ∈ Icc 1 (t + 1), ((m' : ℝ) + 1) * q ^ m' := by
        refine mul_le_mul_of_nonneg_left (sum_le_sum fun m' _ => ?_) hqh0
        have := hcount m'
        have h0 : 0 ≤ q ^ m' := pow_nonneg hq0.le _
        nlinarith
    _ ≤ q ^ h * (1 / (1 - q) ^ 2) := mul_le_mul_of_nonneg_left hgeo hqh0
    _ = cWin b₀ * Real.exp (-(b₀ / 2 * h)) := by rw [hqm, cWin]; ring

end CritFPTAS.RD13L.N
