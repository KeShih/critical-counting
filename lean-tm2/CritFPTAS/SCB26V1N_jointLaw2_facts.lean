import CritFPTAS.SCB26V1Defs

/-!
# SC-B26 v1 node proof: `jointLaw2_facts`

Proves `SCB26.N.jointLaw2_facts` (`SCB26V1Nodes.lean:20`; `projection.md:175`, `d6phi3Defs.lean:122`).
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace CritFPTAS.SCB26.N

open Finset
open CritFPTAS.SCB26
open CritFPTAS.SC.Phi

/-- Node proof for `jointLaw2_facts` (`projection.md:175`, `d6phi3Defs.lean:122`). -/
theorem jointLaw2_facts_proof {d : ℕ} (hd : 2 ≤ d) : JointLawFactsStmt d := by
  intro V _ _ K P X τ
  classical
  have hsp0 : ∀ σ : Finset V, 0 ≤ Hid2.spinLaw P σ := fun σ => by
    unfold Hid2.spinLaw; split_ifs
    · exact (N2.gibbsW_pos P hd σ).le
    · exact le_rfl
  have hrow : ∀ σ : Finset V, ∑ σ', jointLaw2 K P X τ (σ, σ') = Hid2.spinLaw P σ := by
    intro σ
    show ∑ σ', Hid2.spinLaw P σ * Hid2.redrawK P (Hid2.act P K.hProm τ.2.2.1) σ σ' = _
    rw [← Finset.mul_sum]
    by_cases hσ : σ ∈ indepSets P.G P.S
    · rw [N2.redrawK_sum P hd _ hσ, mul_one]
    · have h0 : Hid2.spinLaw P σ = 0 := by unfold Hid2.spinLaw; rw [if_neg hσ]
      rw [h0, zero_mul]
  have hcol : ∀ σ' : Finset V, ∑ σ, jointLaw2 K P X τ (σ, σ') = Hid2.spinLaw P σ' := by
    intro σ'
    show ∑ σ, Hid2.spinLaw P σ * Hid2.redrawK P (Hid2.act P K.hProm τ.2.2.1) σ σ' = _
    exact sum_spin_redraw P hd _ σ'
  refine ⟨⟨fun p => mul_nonneg (hsp0 p.1) (N2.redrawK_nonneg P hd _ _ _), ?_⟩, hcol, hrow⟩
  rw [Fintype.sum_prod_type]
  simp_rw [hrow]
  unfold Hid2.spinLaw
  rw [Finset.sum_ite_mem, Finset.univ_inter]
  exact AH.sum_gibbsW P hd

end CritFPTAS.SCB26.N
