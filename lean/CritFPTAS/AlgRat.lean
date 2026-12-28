import CritFPTAS.Basic

/-!
# Rational parameters of the algorithm (`ALG-COMPUTABLE`)

The critical activity `λ_c = d^d/(d−1)^{d+1}` is rational for integer `d`. The algorithm works
with `lamcQ d : ℚ`, and `lamcQ_cast` ties it to the real `lamc d` of the specification.
-/

namespace CritFPTAS

/-- `λ_c` as a rational number. -/
def lamcQ (d : ℕ) : ℚ := (d : ℚ) ^ d / ((d : ℚ) - 1) ^ (d + 1)

theorem lamcQ_cast (d : ℕ) : ((lamcQ d : ℚ) : ℝ) = lamc d := by
  simp [lamcQ, lamc]

end CritFPTAS
