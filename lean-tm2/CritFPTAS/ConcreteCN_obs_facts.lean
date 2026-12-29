import CritFPTAS.ConcreteCDefs

/-!
# ConcreteC node `obs_facts` (proof, sorry-free)

`SCPhi3Valid.lean:91` (`PermOf`), `:110` (`ends_mem_PermOf`); `SCB25Defs.lean:118` (`missBare ⊆ [1, t−1]`);
`SCPhi2Place.lean:396` (`WF2`: `supp ⊆ range (t+1)`, so wall cores end by `t`).
-/

namespace CritFPTAS.ConcreteC.N

open Finset
open CritFPTAS.SC.Phi

variable {V : Type} [Fintype V] [DecidableEq V] {d t : ℕ}

/-- Proof of the node `obs_facts`. -/
theorem obs_facts_proof (K : PhiConst2) (hK : K.Ok) (Gn : UnivGen d) (P : DirectedProblem V d)
    (w : Word d t) (filt : IRec2 d → IRec2 d → Prop) (R : Finset (IRec2 d))
    (hg : GenTerm K Gn P w filt R) :
    let X := fgeom P w R
    (∀ k ∈ X.Obs, k ≤ X.N) ∧ (0 ∈ X.Obs ∧ X.N ∈ X.Obs) := by
  intro X
  have hg1 : 1 ≤ K.g := by
    have h6 : 6 ≤ K.g := hK.v1.1
    omega
  have hends := ends_mem_PermOf P.GS (SCB25.bareVtx P w) (SCB25.missBare P w) t
  refine ⟨?_, Or.inl hends.1, Or.inl hends.2⟩
  intro k hk
  rcases hk with hk | ⟨I, hI, -, -, h2⟩
  · have hk' : k ∈ SCB25.permBare P w := hk
    unfold SCB25.permBare PermOf at hk'
    simp only [mem_union, mem_insert, mem_singleton, mem_filter, mem_range] at hk'
    show k ≤ t
    rcases hk' with ((h | h) | hm) | ⟨hr, -⟩
    · omega
    · omega
    · unfold SCB25.missBare at hm
      simp only [mem_filter, mem_Icc] at hm
      omega
    · omega
  · obtain ⟨-, hwf⟩ := mem_univ2 (hg.univ I hI)
    obtain ⟨-, hf1, hfl, -, -, -, -, hsupp, -, -⟩ := hwf
    have hmem : I.base.last + K.g - 1 ∈ I.base.supp K.toV1 := by
      unfold IRec.supp IRec.pad
      apply mem_union_left
      apply mem_union_left
      unfold padIv ell0
      rw [mem_Icc]
      have : K.toV1.g = K.g := rfl
      rw [this]
      constructor <;> omega
    have hlt := mem_range.mp (hsupp hmem)
    have hl : I.base.last = I.base.term.e := rfl
    show k ≤ t
    omega

end CritFPTAS.ConcreteC.N
