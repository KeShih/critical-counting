import Ising64.GraphTime
import Ising64.TotalWork

/-! A uniform exponent for the zero-field Ising evaluator. The bit cost
has a separate linear term for the untruncated binary input. All constants
are selected before the size, graph, degree and edge weights. -/
namespace FPTASBoth.Ising.Explicit
open CriticalCounting.Walks.Ising CriticalCounting.Walks.Ising.Final
open CriticalCounting.Threshold.Spin.Fast

theorem time_by_scale :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (ε : ℚ), 0 < ε → ε ≤ 1 →
      (workBound (scale n (precision ε)):ℝ) ≤ C*(((n:ℝ)+3)/ε)^64 := by
  obtain ⟨C,hC,h⟩ := work_64
  refine ⟨C*34^64,by positivity,fun n ε hp he => ?_⟩
  have hX := scale_comparison hp he n
  have hh := h _ (scale_pos n (precision ε))
  refine hh.trans ?_
  rw [mul_assoc,← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hX 64) hC.le

theorem time_by_order :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (ε : ℚ), 1 ≤ n → 0 < ε → ε ≤ 1 →
      (workBound (scale n (precision ε)):ℝ) ≤ C*((n:ℝ)/ε)^64 := by
  obtain ⟨C,hC,h⟩ := time_by_scale
  refine ⟨C*4^64,by positivity,fun n ε hn hp he => (h n ε hp he).trans ?_⟩
  have hp' : (0:ℝ) < ε := by exact_mod_cast hp
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  rw [mul_assoc,← mul_pow,← mul_div_assoc]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right (by linarith) hp'.le) 64) hC.le

/-- A single evaluator with the same constant and exponent for all degree bounds.
The cost uses sequential access to long input fields, quadratic rational
arithmetic and immutable dense arrays with a bit-length address surcharge. -/
theorem bit_operations :
    ∃ C : ℝ, 0 < C ∧ ∀ {n Δ : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
      (β : Sym2 (Fin n) → ℚ) (ε : ℚ), 1 ≤ n → 3 ≤ Δ → G.maxDegree ≤ Δ →
      (∀ e ∈ G.edgeSet, ((Δ:ℚ)-2) / Δ ≤ β e ∧ β e ≤ (Δ:ℚ) / (Δ-2)) →
      0 < ε → ε ≤ 1 →
      let rows := (simpleEdges G).map (row β)
      let z := charged n rows ε
      0 < Paper.partition G β ∧
      |(z.val:ℝ) / Paper.partition G β - 1| ≤ (ε:ℝ) ∧
      (z.time:ℝ) ≤ 8*(inputBits n rows ε:ℝ) + C*((n:ℝ)/ε)^64 := by
  obtain ⟨C,hC,h⟩ := time_by_order
  refine ⟨C,hC,?_⟩
  intro n Δ G _ β ε hn hΔ hd hb hp he
  dsimp only
  have ha := accuracy G β ε hΔ hd hb hp he
  refine ⟨ha.1,by rw [charged_val]; exact ha.2,?_⟩
  have ht := Nat.cast_le (α := ℝ) |>.mpr (graph_time G β ε hΔ hd hb)
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at ht
  exact ht.trans (add_le_add le_rfl (h n ε hn hp he))

#print axioms bit_operations
end FPTASBoth.Ising.Explicit
