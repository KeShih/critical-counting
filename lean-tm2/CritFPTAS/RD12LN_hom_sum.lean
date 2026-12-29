import CritFPTAS.RD12LN_mono_l1

/-!
# RD12 node `hom_sum`: proof (`RD12LN_hom_sum`, sorry-free)

Frozen statement: `RD12LNodes.lean` (`CritFPTAS.RD12L.N.hom_sum`); design log `reports/RD12-design.md` §4.
-/

namespace CritFPTAS.RD12L.N

open Finset CritFPTAS.Probe2A6A4

/-- N-HOM proof: support of a sum of monomials (`readout.md:7, 33`). -/
theorem hom_sum_proof : HomSumStmt := by
  intro ι s cf δ cost β aux k hk μ hμ
  classical
  obtain ⟨i, hi, hμi⟩ := mem_biUnion.1 (MvPolynomial.support_sum hμ)
  have h2 : μ ∈ (d7Mono (δ i) (cost i) (β i) (aux i)).support := by
    rw [MvPolynomial.C_mul'] at hμi
    exact MvPolynomial.support_smul hμi
  rw [d7Mono_eq, MvPolynomial.support_monomial, if_neg one_ne_zero, mem_singleton] at h2
  subst h2
  obtain ⟨hδ, hβ, ha⟩ := hk i hi
  refine ⟨?_, ?_, ?_⟩
  · simp only [AH.uDeg, Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply]
    simp [← hδ]
  · simp [hβ]
  · simp [ha]

end CritFPTAS.RD12L.N
