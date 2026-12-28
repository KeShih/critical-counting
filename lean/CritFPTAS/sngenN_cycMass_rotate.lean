import CritFPTAS.SCGenADLDefs

/-!
# SCGEN node `cycMass_rotate` (obligation `sngen`, ADL family, round 1 parallel proving)

Proof of the frozen statement `CritFPTAS.SCGen.cycMass_rotate` (`SCGenADL.lean:146`, node
**ADL-ROTATE**; `may_assume`: none).  Node-file convention of `reports/SCGEN-design.md` §12.2:
imports the sorry-free family module `CritFPTAS.SCGenADLDefs` only (never the template
`SCGenADL`), namespace `CritFPTAS.SCGen.N`, the family's `open`/`variable` lines.

Source (template docstring, quoted): "**ADL-ROTATE** (v1; review item 1, "at minimum add a
`cycMass_rotate` reindexing lemma"): listing the cycle from the next vertex does not change the
cyclic total, so any arrow can be made the retained arrow `m+1 → 0` of `cycMass_fwd`/`cycMass_bwd`."

Proof: write `r = finRotate (m+2)`.  Reindex the outer sum over labelings by the bijection
`ℓ ↦ ℓ ∘ r` (`Equiv.sum_comp` with `Equiv.arrowCongr r.symm (Equiv.refl Λ)`); the summand becomes
`∏_k F (r k)` with `F j = μ_j(ℓ_j) A_j(ℓ_j, ℓ_{r j})`, and the inner product is reindexed by
`Equiv.prod_comp r`.

Reused (exact names): `CritFPTAS.SCGen.cycMass` (SCGenADLDefs); Mathlib `Equiv.sum_comp`,
`Equiv.prod_comp`, `Equiv.arrowCongr`, `Equiv.refl`, `finRotate`, `Finset.sum_congr`.
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace CritFPTAS.SCGen.N

open Finset

variable {ι Λ : Type*} [Fintype ι] [DecidableEq ι] [Fintype Λ] [DecidableEq Λ]

/-- **ADL-ROTATE** (v1; review item 1, "at minimum add a `cycMass_rotate` reindexing lemma"):
listing the cycle from the next vertex does not change the cyclic total, so any arrow can be made
the retained arrow `m+1 → 0` of `cycMass_fwd`/`cycMass_bwd`.  (Proof of the frozen statement
`CritFPTAS.SCGen.cycMass_rotate`, `SCGenADL.lean:146`; type verbatim.) -/
theorem cycMass_rotate_proof {m : ℕ} (μ : Fin (m + 2) → Λ → ℝ) (A : Fin (m + 2) → Λ → Λ → ℝ) :
    cycMass (fun k => μ (finRotate (m + 2) k)) (fun k => A (finRotate (m + 2) k)) =
      cycMass μ A := by
  unfold cycMass
  -- the relabeling `ℓ ↦ ℓ ∘ finRotate (m+2)` of the outer sum
  let e : (Fin (m + 2) → Λ) ≃ (Fin (m + 2) → Λ) :=
    Equiv.arrowCongr (finRotate (m + 2)).symm (Equiv.refl Λ)
  have he : ∀ ℓ k, e ℓ k = ℓ (finRotate (m + 2) k) := fun _ _ => rfl
  rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  simp only [he]
  -- reindex the inner product by `finRotate (m+2)`
  exact Equiv.prod_comp (finRotate (m + 2))
    (fun j => μ j (ℓ j) * A j (ℓ j) (ℓ (finRotate (m + 2) j)))

/-- **ADL-ROTATE** (v1; review item 1, "at minimum add a `cycMass_rotate` reindexing lemma"):
listing the cycle from the next vertex does not change the cyclic total, so any arrow can be made
the retained arrow `m+1 → 0` of `cycMass_fwd`/`cycMass_bwd`.  (Node name of the §12.2
convention, used by the assembly `sngenFinal` as `N.cycMass_rotate`; type verbatim the frozen
statement.) -/
theorem cycMass_rotate {m : ℕ} (μ : Fin (m + 2) → Λ → ℝ) (A : Fin (m + 2) → Λ → Λ → ℝ) :
    cycMass (fun k => μ (finRotate (m + 2) k)) (fun k => A (finRotate (m + 2) k)) =
      cycMass μ A :=
  cycMass_rotate_proof μ A

end CritFPTAS.SCGen.N
