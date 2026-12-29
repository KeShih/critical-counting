import CritFPTAS.CoefficientRules
import CritFPTAS.RD12LDefs

/-!
# RD12 node `mono_l1`: proof (`RD12LN_mono_l1`, sorry-free)

Frozen statement: `RD12LNodes.lean` (`CritFPTAS.RD12L.N.mono_l1`); design log `reports/RD12-design.md` §4.
-/

namespace CritFPTAS.RD12L.N

open Finset CritFPTAS.Probe2A6A4

/-- A D7 static monomial is a monomial with coefficient `1` (`SCPhiPlace.lean:403`). -/
theorem d7Mono_eq (δ : ℕ × ℕ × ℕ) (cost β aux : ℕ) :
    d7Mono δ cost β aux = MvPolynomial.monomial (Finsupp.single 0 δ.1 + Finsupp.single 1 δ.2.1 +
      Finsupp.single 2 δ.2.2 + Finsupp.single 3 cost + Finsupp.single 4 β + Finsupp.single 5 aux) 1 := by
  simp only [d7Mono, SC.Phi.PhiIn.monoU, MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul,
    one_mul]

/-- N-MONO proof: `d7Mono` is `monomial μ 1` (`readout.md:7`). -/
theorem mono_l1_proof : L1D7MonoStmt := by
  intro δ cost β aux
  rw [d7Mono_eq]
  unfold AH.l1Norm
  rw [MvPolynomial.support_monomial, if_neg one_ne_zero, sum_singleton, CritFPTAS.CoefficientRules.coeff_monomial,
    if_pos rfl, norm_one]

end CritFPTAS.RD12L.N
