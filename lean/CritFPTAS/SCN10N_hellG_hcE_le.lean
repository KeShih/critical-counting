import CritFPTAS.SCN10Defs

/-!
# SCN10 node proof: `hellG_hcE_le`

Proves the frozen node `SCN10Nodes.hellG_hcE_le` (`proof/levels.md:141`).
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace CritFPTAS.SCN10

open Finset CritFPTAS.SCClock

section LowAct

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- `proof/levels.md:141`: `(√(Eφ²) − √(Eψ²))² ≤ E(φ − ψ)²` under the hard-core law. -/
theorem hellG_hcE_le_proof {b : V → ℝ} (hb : ∀ v, 0 ≤ b v) (T : Finset V) (φ ψ : Finset V → ℝ) :
    hellG (hcE G b T (fun J => φ J ^ 2)) (hcE G b T (fun J => ψ J ^ 2)) ≤
      hcE G b T (fun J => (φ J - ψ J) ^ 2) := by
  set a := hcE G b T (fun J => φ J ^ 2)
  set c := hcE G b T (fun J => ψ J ^ 2)
  set p := hcE G b T (fun J => φ J * ψ J)
  have ha : 0 ≤ a := hcE_nonneg hb fun J _ => sq_nonneg _
  have hc : 0 ≤ c := hcE_nonneg hb fun J _ => sq_nonneg _
  have hdiff : hcE G b T (fun J => (φ J - ψ J) ^ 2) = a + c - 2 * p := by
    unfold a c p hcE
    have hsum :
        ∑ J ∈ indepSets G T, (∏ v ∈ J, b v) * (φ J - ψ J) ^ 2 =
          (∑ J ∈ indepSets G T, (∏ v ∈ J, b v) * φ J ^ 2) +
            (∑ J ∈ indepSets G T, (∏ v ∈ J, b v) * ψ J ^ 2) -
            2 * (∑ J ∈ indepSets G T, (∏ v ∈ J, b v) * (φ J * ψ J)) := by
      rw [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
      refine sum_congr rfl fun J _ => by ring
    rw [hsum]
    ring
  have hsq : p ^ 2 ≤ a * c := by
    set w : Finset V → ℝ := fun J => ∏ v ∈ J, b v
    have hw : ∀ J, 0 ≤ w J := fun J => prod_nonneg fun v _ => hb v
    have hcs_sum :
        (∑ J ∈ indepSets G T, w J * (φ J * ψ J)) ^ 2 ≤
          (∑ J ∈ indepSets G T, w J * φ J ^ 2) * (∑ J ∈ indepSets G T, w J * ψ J ^ 2) :=
      sum_sq_le_sum_mul_sum_of_sq_le_mul (indepSets G T)
        (fun J _ => mul_nonneg (hw J) (sq_nonneg _))
        (fun J _ => mul_nonneg (hw J) (sq_nonneg _))
        (fun J _ => le_of_eq (by ring))
    unfold a c p hcE
    rw [div_pow, div_mul_div_comm, ← sq]
    exact div_le_div_of_nonneg_right hcs_sum (sq_nonneg _)
  have hcs : p ≤ Real.sqrt a * Real.sqrt c := by
    rw [← Real.sqrt_mul ha]
    exact Real.le_sqrt_of_sq_le hsq
  unfold hellG
  rw [hdiff]
  nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hc, hcs]

end LowAct

end CritFPTAS.SCN10
