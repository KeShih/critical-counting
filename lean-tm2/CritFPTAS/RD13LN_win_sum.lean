import CritFPTAS.RD13LDefs

/-!
# RD13 node proof: `win_sum` (`readout.md:50`), from `win_count`
-/

noncomputable section

namespace CritFPTAS.RD13L.N

open Finset Real CritFPTAS.RD13L

/-- The window sum of nonnegative row weights is at most `cWin` times the `e^{−b₀m_i/2}`-weighted sum (`readout.md:50`). -/
theorem win_sum_proof (hC : WinCountStmt) : WinSumStmt := by
  intro b₀ hb₀ t ι rows st len x hx
  set F : ℕ → ℕ → ι → ℝ := fun s m' i => x i * (Real.exp (-(b₀ * m')) *
      (if s ≤ st i ∧ st i + len i ≤ s + m' then (1 : ℝ) else 0)) with hF
  have e1 : ∀ s m' : ℕ, Real.exp (-(b₀ * m')) *
      ∑ i ∈ rows.filter (fun i => s ≤ st i ∧ st i + len i ≤ s + m'), x i =
      ∑ i ∈ rows, F s m' i := by
    intro s m'
    rw [sum_filter, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    simp only [hF]
    split_ifs <;> ring
  calc ∑ s ∈ range (t + 1), ∑ m' ∈ Icc 1 (t + 1), Real.exp (-(b₀ * m')) *
        ∑ i ∈ rows.filter (fun i => s ≤ st i ∧ st i + len i ≤ s + m'), x i
      = ∑ s ∈ range (t + 1), ∑ m' ∈ Icc 1 (t + 1), ∑ i ∈ rows, F s m' i :=
        sum_congr rfl fun s _ => sum_congr rfl fun m' _ => e1 s m'
    _ = ∑ s ∈ range (t + 1), ∑ i ∈ rows, ∑ m' ∈ Icc 1 (t + 1), F s m' i :=
        sum_congr rfl fun s _ => sum_comm
    _ = ∑ i ∈ rows, ∑ s ∈ range (t + 1), ∑ m' ∈ Icc 1 (t + 1), F s m' i := sum_comm
    _ ≤ ∑ i ∈ rows, cWin b₀ * (Real.exp (-(b₀ / 2 * len i)) * x i) := by
        refine sum_le_sum fun i hi => ?_
        have h := hC b₀ hb₀ t (st i) (len i)
        have e2 : ∑ s ∈ range (t + 1), ∑ m' ∈ Icc 1 (t + 1), F s m' i =
            x i * ∑ s ∈ range (t + 1), ∑ m' ∈ Icc 1 (t + 1), Real.exp (-(b₀ * m')) *
              (if s ≤ st i ∧ st i + len i ≤ s + m' then (1 : ℝ) else 0) := by
          rw [mul_sum]; refine sum_congr rfl fun s _ => ?_
          rw [mul_sum]
        rw [e2]
        calc x i * ∑ s ∈ range (t + 1), ∑ m' ∈ Icc 1 (t + 1), Real.exp (-(b₀ * m')) *
              (if s ≤ st i ∧ st i + len i ≤ s + m' then (1 : ℝ) else 0)
            ≤ x i * (cWin b₀ * Real.exp (-(b₀ / 2 * len i))) :=
              mul_le_mul_of_nonneg_left h (hx i hi)
          _ = cWin b₀ * (Real.exp (-(b₀ / 2 * len i)) * x i) := by ring
    _ = cWin b₀ * ∑ i ∈ rows, Real.exp (-(b₀ / 2 * len i)) * x i := by rw [mul_sum]

end CritFPTAS.RD13L.N
