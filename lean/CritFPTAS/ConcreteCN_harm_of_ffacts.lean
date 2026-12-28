import CritFPTAS.ConcreteCDefs

/-!
# ConcreteC node `harm_of_ffacts` (proof, sorry-free)

`SCHrelDefs.lean:131` (`IsArm`), `:189` (`NamedPrefix`), `:295` (`NamedPrefix.head`, NP1); FFacts
`i1a`, `i1c`.
-/

namespace CritFPTAS.ConcreteC.N

open CritFPTAS.SC.Phi
open CritFPTAS.SC.Phi.Filter (FGeom IsWalk)

variable {V : Type} [DecidableEq V]

/-- Proof of the node `harm_of_ffacts`. -/
theorem harm_of_ffacts_proof {X : FGeom V} {Dc G0 β : ℕ} (hX : X.FFacts Dc G0 β) {Λ : Type}
    (Nf : SC.Hrel.NamedPrefix X Λ) :
    ∀ ℓ, SC.Hrel.IsArm X (Nf.ipos ℓ) (Nf.pref ℓ) ∧ (Nf.pref ℓ).length = Nf.t + 1 := by
  intro ℓ
  refine ⟨?_, Nf.len ℓ⟩
  have hhead := Nf.head hX ℓ
  rcases Nf.onLeg ℓ with h | ⟨A, hA, hpre, hne⟩
  · refine ⟨hhead, ?_, ?_, ?_⟩
    · rw [h]; exact List.nodup_singleton _
    · rw [h]; exact List.isChain_singleton _
    · intro _
      rw [h]
      simp
  · obtain ⟨hnd, hw⟩ := hX.i1c _ A hA
    refine ⟨hhead, hnd.sublist hpre.sublist, hw.2.prefix hpre, ?_⟩
    intro hi heq
    apply hX.i1a _ A hA hi
    show A[1]? = some (X.v (Nf.ipos ℓ - 1))
    rw [← heq]
    obtain ⟨u, hu⟩ := hpre
    rw [← hu]
    rw [List.getElem?_append_left]
    by_contra hlt
    rw [not_lt] at hlt
    rw [List.getElem?_eq_none hlt] at heq
    simp at heq

end CritFPTAS.ConcreteC.N
