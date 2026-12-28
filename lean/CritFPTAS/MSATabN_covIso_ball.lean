import CritFPTAS.MSATabDefs

/-! Node `covIso_ball` (`MSATabNodes.lean`), proof: CA-B1 (`ballL_sub_final`) and the general
completeness invariant `ContactAsm.N.ballIter_complete` (`ContactAsmN_ballL.lean:88`), applied at
a covered dart (a covered dart is valid). -/

namespace CritFPTAS.MSATab

variable {V : Type} [DecidableEq V] {d : ℕ} [Fintype V]

theorem msatab_mem_ballL_iff (P : DirectedProblem V d) (r : ℕ) {p : Option V} {c : V}
    (hc : CovCtx P p c) (z : V) : z ∈ ContactAsm.ballL P r p c ↔ z ∈ P.gsBall r c := by
  refine ⟨ContactAsm.ballL_sub_final P r p c z, fun hz => ?_⟩
  have hv : ContactAsm.N.ValidD P (p, c) := ⟨hc.1, hc.2.1, fun y hy => (hc.2.2 y hy).2⟩
  obtain ⟨δ', hδ', h'⟩ := ContactAsm.N.ballIter_complete P r [(p, c)] (p, c)
    (List.mem_singleton_self _) hv z hz
  unfold ContactAsm.ballL
  rw [if_pos hc.1]
  exact List.mem_dedup.2 (List.mem_map.2 ⟨δ', hδ', h'⟩)

theorem covIso_ball_proof (P : DirectedProblem V d) (r : ℕ) :
    CovIso P (PublicTable.ballRead P r) (ContactAsm.ballReadQ P r) := by
  refine ⟨Equiv.refl _, fun t p c ℓ hc i => ?_⟩
  have hperm : ((P.gsBall r c).toList).Perm (ContactAsm.ballL P r p c) := by
    have h1 : (ContactAsm.ballL P r p c).Nodup := by
      unfold ContactAsm.ballL
      rw [if_pos hc.1]
      exact List.nodup_dedup _
    refine (List.perm_ext_iff_of_nodup (Finset.nodup_toList _) h1).2 fun z => ?_
    rw [Finset.mem_toList, msatab_mem_ballL_iff P r hc z]
  refine ⟨fun _ => (P.gsBall r c).toList, ?_, ?_⟩
  · simp only [PublicTable.ballRead, ContactAsm.ballReadQ, Finset.coe_singleton]
    refine ⟨fun _ _ => rfl, fun _ h₁ _ h₂ => ?_, fun x hx => ?_⟩
    · rw [Set.mem_singleton_iff.1 h₁, Set.mem_singleton_iff.1 h₂]
      exact fun _ => rfl
    · exact ⟨ContactAsm.ballL P r p c, rfl, (Set.mem_singleton_iff.1 hx).symm⟩
  · intro T hT
    simp only [ContactAsm.ballReadQ, Finset.mem_singleton] at hT
    subst hT
    refine ⟨?_, hperm⟩
    simp [PublicTable.ballRead, ContactAsm.ballReadQ]

end CritFPTAS.MSATab
