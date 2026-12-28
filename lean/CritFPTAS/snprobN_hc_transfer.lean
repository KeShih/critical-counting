import CritFPTAS.SCProbDefs

/-!
# snprob node `hc_transfer` (TILT-HC, transfer to independent sets)

Frozen statement: `CritFPTAS.SCProb.hc_transfer` (`SCProbNodes.lean:173`); `may_assume`: none.
Design: `formalization/reports/SCPROB-design.md` §12.

Proof: the map `σ ↦ occSet σ` is an equivalence `(Z → Bool) ≃ Finset Z` with inverse
`I ↦ fun z => decide (z ∈ I)` (`hc_transfer_occEquiv`), so by `Fintype.sum_equiv` the left side is
`Σ_{I : Finset Z} [IsIndep G I] (∏_{v∈I} λ_v) g(I)`.  A set outside `indepSets G S` is either not
independent (weight `0` by the `if`) or contains a site `v ∉ S` (weight `0` because `λ_v = 0`,
`Finset.prod_eq_zero`), so `Finset.sum_subset` restricts the sum to `indepSets G S`, on which the
`if` is true.

Reused: `CritFPTAS.IsIndep`, `CritFPTAS.indepSets` (root, `PartitionFunction`; the root membership
lemma `pf_mem_indepSets` is private, so it is re-proved here as `hc_transfer_mem_indepSets` by the
same one-line proof), `CritFPTAS.SCProb.occSet`/`hcWeight` (`SCProbDefs`); Mathlib
`Fintype.sum_equiv`, `Finset.sum_subset`, `Finset.sum_congr`, `Finset.prod_eq_zero`,
`Finset.not_subset`.  Negative search: no `(α → Bool) ≃ Finset α` equivalence in Mathlib (grep of
`→ Bool) ≃`, `Bool) ≃ Finset`), so the equivalence is written out (four lines).  The public
`SCAn.Poisson.mem_indepSets_iff` (`SCAnPoisson.lean:387`) is not in the root build yet, so it is not
imported.
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace CritFPTAS.SCProb.N

open Finset

variable {Z : Type*} [Fintype Z] [DecidableEq Z]

/-- Membership in `indepSets G S` (copy of the private root lemma `pf_mem_indepSets`). -/
private lemma hc_transfer_mem_indepSets (G : SimpleGraph Z) [DecidableRel G.Adj]
    {S I : Finset Z} : I ∈ indepSets G S ↔ I ⊆ S ∧ IsIndep G I := by
  unfold indepSets; simp

/-- The equivalence between configurations `Z → Bool` and occupied sets, `σ ↦ occSet σ`, with
inverse `I ↦ (z ↦ decide (z ∈ I))`. -/
private def hc_transfer_occEquiv : (Z → Bool) ≃ Finset Z where
  toFun := occSet
  invFun I z := decide (z ∈ I)
  left_inv σ := by funext z; simp [occSet]
  right_inv I := by ext z; simp [occSet]

/-- **TILT-HC, transfer** (node `hc_transfer`; statement verbatim from `SCProbNodes.lean:173`) from
configurations `Z → Bool` to independent sets of the free-site set `S`
(`CritFPTAS.indepSets G S`, the carrier of `SCAn.Poisson.hcΩ G S`; `∏_{v∈I} λ_v` is
`SCAn.Poisson.hcWt`): with activities vanishing off `S` (vacant pins),
`Σ_σ hcWeight(σ) g(occ σ) = Σ_{I ∈ indepSets G S} (∏_{v∈I} λ_v) g(I)`.  Source (statement review
2026-12-23, item 3): "together with the transfer from `hcΩ G S` to `Z → Bool`". -/
theorem hc_transfer (G : SimpleGraph Z) [DecidableRel G.Adj] (lam : Z → ℝ) (S : Finset Z)
    (hS : ∀ z, z ∉ S → lam z = 0) (g : Finset Z → ℝ) :
    ∑ σ, hcWeight G lam σ * g (occSet σ) = ∑ I ∈ indepSets G S, (∏ v ∈ I, lam v) * g I := by
  calc ∑ σ, hcWeight G lam σ * g (occSet σ)
      = ∑ I : Finset Z, (if IsIndep G I then ∏ v ∈ I, lam v else 0) * g I :=
        Fintype.sum_equiv hc_transfer_occEquiv _ _ (fun σ => rfl)
    _ = ∑ I ∈ indepSets G S, (if IsIndep G I then ∏ v ∈ I, lam v else 0) * g I := by
        refine (Finset.sum_subset (Finset.subset_univ _) ?_).symm
        intro I _ hI
        rw [hc_transfer_mem_indepSets] at hI
        by_cases hind : IsIndep G I
        · have hsub : ¬ I ⊆ S := fun h => hI ⟨h, hind⟩
          obtain ⟨v, hvI, hvS⟩ := Finset.not_subset.mp hsub
          rw [if_pos hind, Finset.prod_eq_zero hvI (hS v hvS), zero_mul]
        · rw [if_neg hind, zero_mul]
    _ = ∑ I ∈ indepSets G S, (∏ v ∈ I, lam v) * g I := by
        refine Finset.sum_congr rfl ?_
        intro I hI
        rw [if_pos ((hc_transfer_mem_indepSets G).mp hI).2]

/-- Alias of `hc_transfer` under the name requested by the round-1 task (`hc_transfer_proof`). -/
theorem hc_transfer_proof (G : SimpleGraph Z) [DecidableRel G.Adj] (lam : Z → ℝ) (S : Finset Z)
    (hS : ∀ z, z ∉ S → lam z = 0) (g : Finset Z → ℝ) :
    ∑ σ, hcWeight G lam σ * g (occSet σ) = ∑ I ∈ indepSets G S, (∏ v ∈ I, lam v) * g I :=
  hc_transfer G lam S hS g

end CritFPTAS.SCProb.N
