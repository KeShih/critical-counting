import CritFPTAS.SCB25Defs

/-!
# SC-B25 node `lin_b22_cancel` (`proof/combination.md:62`)
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.SCB25

open Finset

/-- Proof of node `lin_b22_cancel` (`proof/combination.md:62`). -/
theorem lin_b22_cancel_proof {𝒞 : Type*} [DecidableEq 𝒞] (Its Iso : Finset 𝒞) (hIso : Iso ⊆ Its)
    (a0 : 𝒞 → ℂ) (flip : 𝒞 → 𝒞)
    (hmem : ∀ C ∈ Its \ Iso, flip C ∈ Its \ Iso)
    (hinv : ∀ C ∈ Its \ Iso, flip (flip C) = C)
    (hne : ∀ C ∈ Its \ Iso, flip C ≠ C)
    (hneg : ∀ C ∈ Its \ Iso, a0 (flip C) = -a0 C) :
    B22CancelIface Its Iso a0 := by
  refine ⟨hIso, ?_⟩
  have hsplit : ∑ C ∈ Its, a0 C = ∑ C ∈ Iso, a0 C + ∑ C ∈ Its \ Iso, a0 C := by
    rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hIso]
  have hzero : ∑ C ∈ Its \ Iso, a0 C = 0 := by
    have hbij : ∑ C ∈ Its \ Iso, a0 (flip C) = ∑ C ∈ Its \ Iso, a0 C :=
      Finset.sum_nbij flip hmem
        (fun x hx y hy hxy => by rw [← hinv x hx, ← hinv y hy, hxy])
        (fun y hy => ⟨flip y, hmem y hy, hinv y hy⟩)
        (fun _ _ => rfl)
    have hsum : ∑ C ∈ Its \ Iso, a0 C + ∑ C ∈ Its \ Iso, a0 (flip C) = 0 := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_eq_zero fun C hC => by rw [hneg C hC, add_neg_cancel]
    rw [hbij] at hsum
    have h2 : (2 : ℂ) * ∑ C ∈ Its \ Iso, a0 C = 0 := by
      calc (2 : ℂ) * ∑ C ∈ Its \ Iso, a0 C = ∑ C ∈ Its \ Iso, a0 C + ∑ C ∈ Its \ Iso, a0 C := by ring
        _ = 0 := hsum
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
  rw [hsplit, hzero, add_zero]

end CritFPTAS.SCB25
