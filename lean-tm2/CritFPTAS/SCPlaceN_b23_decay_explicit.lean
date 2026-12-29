import CritFPTAS.SCPlaceDefs

/-!
# Node proof `b23_decay_explicit` (`SCPlaceN_b23_decay_explicit`)

Proves `SCPlace.N.b23_decay_explicit` verbatim (`placement.md:67–70`).
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.SCPlace.N

open Real

/-- Sharp `(B23)` decay under `ε + c/(1-ω) ≤ min(ε', log d)` (`placement.md:67–70`). -/
theorem b23_decay_explicit_proof (d : ℕ) (ω CB ε ε' c : ℝ) (hd : 2 ≤ d) (hω0 : 0 ≤ ω) (hω1 : ω < 1)
    (hCB : 0 ≤ CB) (hc : 0 < c) (hcond : ε + c / (1 - ω) ≤ min ε' (Real.log d))
    (m m₀ h : ℕ) (hm0 : m₀ ≤ m) (hmh : (1 - ω) * (h : ℝ) - CB ≤ (m : ℝ)) :
    ((d : ℝ)⁻¹) ^ m * Real.exp (ε * (m : ℝ)) ≤
      Real.exp (c * CB / (1 - ω)) * ((d : ℝ)⁻¹) ^ m₀ *
        Real.exp (ε' * (m₀ : ℝ) - c * (h : ℝ)) := by
  have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have h1ω : 0 < 1 - ω := by linarith
  set r := c / (1 - ω) with hrdef
  have hrpos : 0 < r := div_pos hc h1ω
  have hr1 : r ≤ Real.log d - ε := by linarith [le_trans hcond (min_le_right ε' (Real.log d))]
  have hr2 : r ≤ ε' - ε := by linarith [le_trans hcond (min_le_left ε' (Real.log d))]
  have hm0' : (m₀ : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm0
  have hdiff0 : 0 ≤ (m : ℝ) - (m₀ : ℝ) := by linarith
  have hm0_nn : 0 ≤ (m₀ : ℝ) := Nat.cast_nonneg m₀
  have hstep1 : r * ((m : ℝ) - (m₀ : ℝ)) ≤ (Real.log d - ε) * ((m : ℝ) - (m₀ : ℝ)) :=
    mul_le_mul_of_nonneg_right hr1 hdiff0
  have hstep2 : r * (m₀ : ℝ) ≤ (ε' - ε) * (m₀ : ℝ) :=
    mul_le_mul_of_nonneg_right hr2 hm0_nn
  have hstep3 : c * (h : ℝ) - c * CB / (1 - ω) ≤ r * (m : ℝ) := by
    have hmul : r * ((1 - ω) * (h : ℝ) - CB) ≤ r * (m : ℝ) :=
      mul_le_mul_of_nonneg_left hmh hrpos.le
    have heq : r * ((1 - ω) * (h : ℝ) - CB) = c * (h : ℝ) - c * CB / (1 - ω) := by
      rw [hrdef]; field_simp [h1ω.ne']
    linarith
  have hpow : ∀ k : ℕ, ((d : ℝ)⁻¹) ^ k = Real.exp (-Real.log d * (k : ℝ)) := by
    intro k
    rw [inv_pow, ← Real.rpow_natCast, Real.rpow_def_of_pos hdpos, ← Real.exp_neg]
    congr 1; ring
  rw [hpow m, hpow m₀, ← Real.exp_add, mul_assoc, ← Real.exp_add, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  linarith

end CritFPTAS.SCPlace.N
