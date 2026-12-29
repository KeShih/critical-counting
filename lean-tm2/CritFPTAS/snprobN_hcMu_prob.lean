import CritFPTAS.SCProbDefs

/-!
# snprob node `hcMu_prob` (TILT-HC, probability)

Frozen statement: `CritFPTAS.SCProb.hcMu_prob` (`SCProbNodes.lean:143`); `may_assume`: none.
Design: `formalization/reports/SCPROB-design.md` §12.

Proof: `hcWeight ≥ 0` (product of nonnegative activities, or `0`); the empty configuration has
weight `1` (its occupied set is `∅`, independent, empty product), so the normalizer is `≥ 1 > 0`
(`Finset.single_le_sum`); then `div_nonneg` and `Finset.sum_div` + `div_self`.

Reused: `CritFPTAS.IsIndep` (root, `PartitionFunction`), `CritFPTAS.SCProb.occSet`/`hcWeight`/`hcMu`
(`SCProbDefs`), Mathlib `Finset.prod_nonneg`, `Finset.single_le_sum`, `Finset.sum_div`,
`div_self`, `div_nonneg`.  The root `CritFPTAS.Z_pos` is for a uniform activity on `indepSets`, not
per-site activities on `Z → Bool`, so it is not used.
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace CritFPTAS.SCProb.N

open Finset

variable {Z : Type*} [Fintype Z] [DecidableEq Z]

/-- The unnormalized hard-core weight is nonnegative for nonnegative activities. -/
private lemma hcMu_prob_weight_nonneg (G : SimpleGraph Z) [DecidableRel G.Adj] (lam : Z → ℝ)
    (hlam : ∀ z, 0 ≤ lam z) (σ : Z → Bool) : 0 ≤ hcWeight G lam σ := by
  unfold hcWeight
  split_ifs
  · exact Finset.prod_nonneg fun z _ => hlam z
  · exact le_rfl

/-- The empty configuration has hard-core weight `1`. -/
private lemma hcMu_prob_weight_empty (G : SimpleGraph Z) [DecidableRel G.Adj] (lam : Z → ℝ) :
    hcWeight G lam (fun _ => false) = 1 := by
  have hocc : occSet (fun _ : Z => false) = ∅ := by
    ext z; simp [occSet]
  have hind : IsIndep G (occSet (fun _ : Z => false)) := by
    rw [hocc]; intro x hx; simp at hx
  unfold hcWeight
  rw [if_pos hind, hocc, Finset.prod_empty]

/-- The normalizer `Σ_τ hcWeight G lam τ` is positive for nonnegative activities. -/
private lemma hcMu_prob_norm_pos (G : SimpleGraph Z) [DecidableRel G.Adj] (lam : Z → ℝ)
    (hlam : ∀ z, 0 ≤ lam z) : 0 < ∑ τ, hcWeight G lam τ := by
  have h1 : hcWeight G lam (fun _ => false) ≤ ∑ τ, hcWeight G lam τ :=
    Finset.single_le_sum (fun τ _ => hcMu_prob_weight_nonneg G lam hlam τ)
      (Finset.mem_univ (fun _ : Z => false))
  rw [hcMu_prob_weight_empty] at h1
  linarith

/-- **TILT-HC, probability** (node `hcMu_prob`; statement verbatim from `SCProbNodes.lean:143`):
with nonnegative activities `hcMu G lam` is a probability on `Z → Bool` (the empty configuration
has weight `1`).  Source (statement review 2026-12-23, item 3): "add a scratch or library lemma
that for μ the normalized hard-core weight on `Z → Bool`, every feasible σ has `hbRes μ z σ = …`,
together with the transfer from `hcΩ G S` to `Z → Bool`". -/
theorem hcMu_prob (G : SimpleGraph Z) [DecidableRel G.Adj] (lam : Z → ℝ)
    (hlam : ∀ z, 0 ≤ lam z) :
    (∀ σ, 0 ≤ hcMu G lam σ) ∧ ∑ σ, hcMu G lam σ = 1 := by
  have hN := hcMu_prob_norm_pos G lam hlam
  refine ⟨fun σ => div_nonneg (hcMu_prob_weight_nonneg G lam hlam σ) hN.le, ?_⟩
  unfold hcMu
  rw [← Finset.sum_div, div_self hN.ne']

/-- Alias of `hcMu_prob` under the name requested by the round-1 task (`hcMu_prob_proof`). -/
theorem hcMu_prob_proof (G : SimpleGraph Z) [DecidableRel G.Adj] (lam : Z → ℝ)
    (hlam : ∀ z, 0 ≤ lam z) :
    (∀ σ, 0 ≤ hcMu G lam σ) ∧ ∑ σ, hcMu G lam σ = 1 :=
  hcMu_prob G lam hlam

end CritFPTAS.SCProb.N
