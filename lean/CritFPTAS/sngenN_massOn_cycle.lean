import CritFPTAS.SCGenADLDefs

/-!
# SCGEN node `massOn_cycle` (obligation `sngen`, ADL family, round 1 parallel proving)

Proof of the frozen statement `CritFPTAS.SCGen.massOn_cycle` (`SCGenADL.lean:110`, node
**ADL-REINDEX**; `may_assume`: none).  Node-file convention of `reports/SCGEN-design.md` §12.2:
imports the sorry-free family module `CritFPTAS.SCGenADLDefs` only (never the template
`SCGenADL`), namespace `CritFPTAS.SCGen.N`, the family's `open`/`variable` lines.

Source (template docstring, quoted): "**ADL-REINDEX** a cycle listed as `c : Fin (m+2) ↪ ι` with
`π (c k) = c (k+1)` has mass `cycMass`."  Geometry §3 (G5)/(G6): "A connected directed component
with one outgoing edge per vertex consists of a cycle with trees directed into it"; this node
identifies the mass of the cycle part (a `π`-closed set listed by `c`) with the cyclic total
`cycMass` used by `cycMass_fwd`, `cycMass_bwd`, `adl_component`, `adl_component_fix`.

Proof: `Finset.sum_nbij'` between `labelsOn ℓ₀ (univ.map c)` and `univ : Finset (Fin (m+2) → Λ)`
with `ℓ ↦ ℓ ∘ c` and `l ↦ Function.extend c l (fun _ => ℓ₀)` (inverse on `labelsOn` because a
labeling supported on the image of `c` is frozen at `ℓ₀` off it: `mem_labelsOn`); the product over
`univ.map c` is reindexed by `Finset.prod_map`, and `hc k` rewrites `ℓ (π (c k)) = ℓ (c (k+1))`.

Reused (exact names): `CritFPTAS.SCGen.Diagram.massOn`, `CritFPTAS.SCGen.Diagram.labelsOn`,
`CritFPTAS.SCGen.cycMass`, `CritFPTAS.SCGen.mem_labelsOn` (SCGenADLDefs); Mathlib
`Finset.sum_nbij'`, `Finset.prod_map`, `Finset.mem_map`, `Finset.prod_congr`,
`Function.Injective.extend_apply`, `Function.extend_apply'`, `Function.Embedding.injective`.
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace CritFPTAS.SCGen.N

open Finset

variable {ι Λ : Type*} [Fintype ι] [DecidableEq ι] [Fintype Λ] [DecidableEq Λ]

/-- **ADL-REINDEX** a cycle listed as `c : Fin (m+2) ↪ ι` with `π (c k) = c (k+1)` has mass
`cycMass`.  (Proof of the frozen statement `CritFPTAS.SCGen.massOn_cycle`, `SCGenADL.lean:110`;
type verbatim.) -/
theorem massOn_cycle_proof (D : Diagram ι Λ) (ℓ₀ : Λ) {m : ℕ} (c : Fin (m + 2) ↪ ι)
    (hc : ∀ k, D.π (c k) = c (finRotate (m + 2) k)) :
    D.massOn ℓ₀ (univ.map c) = cycMass (fun k => D.μ (c k)) (fun k => D.A (c k)) := by
  -- a vertex outside the image of `c` is not a value of `c`
  have hoff : ∀ u, u ∉ univ.map c → ¬∃ k, c k = u := fun u hu ⟨k, hk⟩ =>
    hu (mem_map.2 ⟨k, mem_univ k, hk⟩)
  unfold Diagram.massOn cycMass
  refine sum_nbij' (fun ℓ k => ℓ (c k)) (fun l => Function.extend c l (fun _ => ℓ₀))
    ?_ ?_ ?_ ?_ ?_
  · -- `ℓ ↦ ℓ ∘ c` lands in `univ`
    intro ℓ _
    exact mem_univ _
  · -- the extension by `ℓ₀` is supported on the image of `c`
    intro l _
    rw [mem_labelsOn]
    intro u hu
    exact Function.extend_apply' _ _ _ (hoff u hu)
  · -- left inverse on `labelsOn ℓ₀ (univ.map c)`
    intro ℓ hℓ
    funext u
    by_cases hu : u ∈ univ.map c
    · obtain ⟨k, -, rfl⟩ := mem_map.1 hu
      exact c.injective.extend_apply _ _ k
    · rw [Function.extend_apply' _ _ _ (hoff u hu)]
      exact ((mem_labelsOn.1 hℓ) u hu).symm
  · -- right inverse on `univ`
    intro l _
    funext k
    exact c.injective.extend_apply _ _ k
  · -- the summands agree: reindex the product over `univ.map c` and use `hc`
    intro ℓ _
    rw [prod_map]
    refine prod_congr rfl fun k _ => ?_
    rw [hc k]

/-- **ADL-REINDEX** a cycle listed as `c : Fin (m+2) ↪ ι` with `π (c k) = c (k+1)` has mass
`cycMass`.  (Node name of the §12.2 convention, used by the assembly `sngenFinal` as
`N.massOn_cycle`; type verbatim the frozen statement.) -/
theorem massOn_cycle (D : Diagram ι Λ) (ℓ₀ : Λ) {m : ℕ} (c : Fin (m + 2) ↪ ι)
    (hc : ∀ k, D.π (c k) = c (finRotate (m + 2) k)) :
    D.massOn ℓ₀ (univ.map c) = cycMass (fun k => D.μ (c k)) (fun k => D.A (c k)) :=
  massOn_cycle_proof D ℓ₀ c hc

end CritFPTAS.SCGen.N
