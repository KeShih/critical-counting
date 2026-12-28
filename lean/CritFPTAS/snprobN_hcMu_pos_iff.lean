import CritFPTAS.SCProbDefs

/-!
# SCPROB node `hcMu_pos_iff` (TILT-HC, feasibility)

Node file of the parallel proving plan (`formalization/reports/SCPROB-design.md` §12): the frozen
statement `CritFPTAS.SCProb.hcMu_pos_iff` (`SCProbNodes.lean:151`), proved here as
`CritFPTAS.SCProb.N.hcMu_pos_iff` (plan convention §12.2) and, under the name requested by the
prover task, `CritFPTAS.SCProb.N.hcMu_pos_iff_proof`.  `may_assume`: none.

Proof: the normalizer `Σ_τ hcWeight G lam τ` is positive (every weight is `≥ 0` since `lam > 0`, and
the empty configuration has weight `1`), so `0 < hcMu G lam σ ↔ 0 < hcWeight G lam σ`
(`div_pos_iff_of_pos_right`); the weight is `∏_{σ_z = 1} λ_z > 0` (`Finset.prod_pos`) when
`occSet σ` is independent and `0` otherwise.

Reused: `CritFPTAS.SCProb.hcMu`, `hcWeight`, `occSet` (`SCProbDefs`), `CritFPTAS.IsIndep`
(`PartitionFunction`), Mathlib `div_pos_iff_of_pos_right`, `Finset.prod_pos`,
`Finset.prod_nonneg`, `Finset.single_le_sum`.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.SCProb.N

open Finset Real
open CritFPTAS.SCProb

section TiltHC

variable {Z : Type*} [Fintype Z] [DecidableEq Z]

/-- Every hard-core weight is nonnegative when the activities are positive. -/
private lemma hcMu_pos_iff_weight_nonneg (G : SimpleGraph Z) [DecidableRel G.Adj] (lam : Z → ℝ)
    (hlam : ∀ z, 0 < lam z) (τ : Z → Bool) : 0 ≤ hcWeight G lam τ := by
  unfold hcWeight
  split_ifs
  · exact Finset.prod_nonneg fun z _ => (hlam z).le
  · exact le_rfl

/-- The empty configuration has hard-core weight `1`. -/
private lemma hcMu_pos_iff_weight_empty (G : SimpleGraph Z) [DecidableRel G.Adj] (lam : Z → ℝ) :
    hcWeight G lam (fun _ => false) = 1 := by
  have hocc : occSet (fun _ : Z => false) = ∅ := by
    ext z
    simp [occSet]
  have hind : IsIndep G (∅ : Finset Z) := fun x hx => absurd hx (Finset.notMem_empty x)
  unfold hcWeight
  rw [hocc, if_pos hind, Finset.prod_empty]

/-- The hard-core normalizer is positive when the activities are positive. -/
private lemma hcMu_pos_iff_norm_pos (G : SimpleGraph Z) [DecidableRel G.Adj] (lam : Z → ℝ)
    (hlam : ∀ z, 0 < lam z) : 0 < ∑ τ, hcWeight G lam τ :=
  calc (0 : ℝ) < 1 := one_pos
    _ = hcWeight G lam (fun _ => false) := (hcMu_pos_iff_weight_empty G lam).symm
    _ ≤ ∑ τ, hcWeight G lam τ :=
      Finset.single_le_sum (fun τ _ => hcMu_pos_iff_weight_nonneg G lam hlam τ)
        (Finset.mem_univ _)

/-- **TILT-HC, feasibility**: with positive activities, the feasible configurations
(`0 < hcMu G lam σ`, TILT-CORE's convention) are exactly the independent ones.  Source (G6 S3):
"Fix a finite hard-core Gibbs measure μ" (design J8: feasible = positive mass). -/
theorem hcMu_pos_iff (G : SimpleGraph Z) [DecidableRel G.Adj] (lam : Z → ℝ)
    (hlam : ∀ z, 0 < lam z) (σ : Z → Bool) :
    0 < hcMu G lam σ ↔ IsIndep G (occSet σ) := by
  unfold hcMu
  rw [div_pos_iff_of_pos_right (hcMu_pos_iff_norm_pos G lam hlam)]
  unfold hcWeight
  split_ifs with h
  · exact ⟨fun _ => h, fun _ => Finset.prod_pos fun z _ => hlam z⟩
  · exact ⟨fun h' => absurd h' (lt_irrefl 0), fun h' => absurd h' h⟩

/-- `hcMu_pos_iff` under the name requested by the prover task (same frozen statement). -/
theorem hcMu_pos_iff_proof (G : SimpleGraph Z) [DecidableRel G.Adj] (lam : Z → ℝ)
    (hlam : ∀ z, 0 < lam z) (σ : Z → Bool) :
    0 < hcMu G lam σ ↔ IsIndep G (occSet σ) :=
  hcMu_pos_iff G lam hlam σ

end TiltHC

end CritFPTAS.SCProb.N
