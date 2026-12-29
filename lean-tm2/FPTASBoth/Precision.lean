import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-! The machine receives a natural number in unary. The real number is only
a parameter of the accuracy statement. -/
namespace FPTASBoth

theorem precision_bounds {ε : ℝ} (hε : 0 < ε) :
    1 ≤ ⌈1 / ε⌉₊ ∧ 1 / (⌈1 / ε⌉₊ : ℝ) ≤ ε ∧ (⌈1 / ε⌉₊ : ℝ) < 1 / ε + 1 := by
  have hp : 0 < 1 / ε := one_div_pos.mpr hε
  have hi := one_div_le_one_div_of_le hp (Nat.le_ceil (1 / ε))
  rw [one_div_one_div] at hi
  exact ⟨Nat.ceil_pos.mpr hp,hi,Nat.ceil_lt_add_one hp.le⟩

#print axioms precision_bounds
end FPTASBoth
