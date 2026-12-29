import CritFPTAS.RD12LDefs

/-!
# RD12 node `l1_sum`: proof (`RD12LN_l1_sum`, sorry-free)

Frozen statement: `RD12LNodes.lean` (`CritFPTAS.RD12L.N.l1_sum`); design log `reports/RD12-design.md` §4.
-/

namespace CritFPTAS.RD12L.N

open Finset CritFPTAS.Probe2A6A4

/-- N-L1SUM proof: induction with the two-term triangle inequality (`readout.md:33`). -/
theorem l1_sum_proof : L1SumStmt := by
  intro ι s f
  classical
  induction s using Finset.induction_on with
  | empty => simp [AH.l1Norm]
  | insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha]
    refine le_trans ?_ (add_le_add le_rfl ih)
    -- triangle inequality for two polynomials
    unfold AH.l1Norm
    set p := f a
    set q := ∑ i ∈ s, f i
    calc ∑ μ ∈ (p + q).support, ‖AddMonoidAlgebra.coeff (p + q) μ‖
        ≤ ∑ μ ∈ p.support ∪ q.support, ‖AddMonoidAlgebra.coeff (p + q) μ‖ :=
          sum_le_sum_of_subset_of_nonneg MvPolynomial.support_add (fun _ _ _ => norm_nonneg _)
      _ ≤ ∑ μ ∈ p.support ∪ q.support, (‖AddMonoidAlgebra.coeff p μ‖ + ‖AddMonoidAlgebra.coeff q μ‖) := by
          refine sum_le_sum fun μ _ => ?_
          rw [MvPolynomial.coeff_add]; exact norm_add_le _ _
      _ = ∑ μ ∈ p.support ∪ q.support, ‖AddMonoidAlgebra.coeff p μ‖ +
            ∑ μ ∈ p.support ∪ q.support, ‖AddMonoidAlgebra.coeff q μ‖ := sum_add_distrib
      _ = ∑ μ ∈ p.support, ‖AddMonoidAlgebra.coeff p μ‖ + ∑ μ ∈ q.support, ‖AddMonoidAlgebra.coeff q μ‖ := by
          congr 1
          · refine (sum_subset subset_union_left fun μ _ hμ => ?_).symm
            rw [MvPolynomial.notMem_support_iff.1 hμ, norm_zero]
          · refine (sum_subset subset_union_right fun μ _ hμ => ?_).symm
            rw [MvPolynomial.notMem_support_iff.1 hμ, norm_zero]

end CritFPTAS.RD12L.N
