import CritFPTAS.MSATabDefs

/-! Node `covIso_dummy` (`MSATabNodes.lean`), proof. -/

namespace CritFPTAS.MSATab

variable {V : Type} [DecidableEq V] {d : ℕ}

/-- A trial agrees with itself. -/
theorem msatab_trialIso_refl (s : Finset (List V)) (law : List V → ℚ) :
    TrialIso s s law law :=
  ⟨id, Set.bijOn_id _, fun _ _ => ⟨rfl, List.Perm.refl _⟩⟩

/-- The terminal dart of a dummy block is covered. -/
theorem msatab_covCtx_dummyTarget (P : DirectedProblem V d) {p : Option V} {c x : V}
    {ℓ : Letter d} (h : AH.dummyTarget P p c ℓ = some x) : CovCtx P (some c) x := by
  unfold AH.dummyTarget at h
  rcases hs : P.slots c p (ℓ.1 ℓ.2) with _ | x'
  · rw [hs] at h; cases h
  · rw [hs] at h
    simp only at h
    split_ifs at h with hS
    cases h
    refine ⟨hS.2, fun h => absurd h (by simp), fun y hy => ?_⟩
    obtain rfl : c = y := Option.some.inj hy
    exact ⟨hS.1, (P.slot_adj _ _ _ _ hs).1.symm⟩

theorem covIso_dummy_proof (P : DirectedProblem V d) {𝔗 𝔗' : PublicTable V d}
    (h : CovIso P 𝔗 𝔗') : CovIso P (AH.dummyTable P 𝔗) (AH.dummyTable P 𝔗') := by
  obtain ⟨σ, h⟩ := h
  refine ⟨σ, fun t p c ℓ _ i => ?_⟩
  rcases hx : AH.dummyTarget P p c ℓ with _ | x
  · simp only [AH.dummyTable, hx]
    exact msatab_trialIso_refl _ _
  · simp only [AH.dummyTable, hx]
    exact h (t + 1) (some c) x ℓ (msatab_covCtx_dummyTarget P hx) i

end CritFPTAS.MSATab
