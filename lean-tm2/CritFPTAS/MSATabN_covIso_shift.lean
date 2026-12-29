import CritFPTAS.MSATabDefs
import CritFPTAS.citnN_centre_hs

/-! Node `covIso_shift` (`MSATabNodes.lean`), proof. -/

namespace CritFPTAS.MSATab

variable {V : Type} [DecidableEq V] {d : ℕ}

theorem msatab_sh_trialIso_refl (s : Finset (List V)) (law : List V → ℚ) :
    TrialIso s s law law :=
  ⟨id, Set.bijOn_id _, fun _ _ => ⟨rfl, List.Perm.refl _⟩⟩

theorem msatab_covCtx_shiftTarget (P : DirectedProblem V d) {p : Option V} {c u : V}
    {ℓ : Letter d} (h : P.shiftTarget p c ℓ = some u) : CovCtx P (some c) u := by
  unfold DirectedProblem.shiftTarget at h
  rcases hs : P.slots c p (ℓ.1 ℓ.2) with _ | u'
  · rw [hs] at h; cases h
  · rw [hs] at h
    simp only at h
    split_ifs at h with hS
    cases h
    refine ⟨hS.2, fun h => absurd h (by simp), fun y hy => ?_⟩
    obtain rfl : c = y := Option.some.inj hy
    exact ⟨hS.1, (P.slot_adj _ _ _ _ hs).1.symm⟩

theorem msatab_letterOfC_bijective (d : ℕ) : Function.Bijective (letterOfC d) := by
  have hinj : Function.Injective (letterOfC d) := by
    intro i j h
    unfold letterOfC at h
    have := (List.Nodup.get_inj_iff (CITN.N.centre_hs_lettersQ_nodup d)).1 h
    exact Fin.cast_injective _ this
  exact (Fintype.bijective_iff_injective_and_card _).2 ⟨hinj, by simp [nL]⟩

theorem covIso_shift_proof (P : DirectedProblem V d) {𝔗 𝔗' : PublicTable V d}
    (h : CovIso P 𝔗 𝔗') : CovIso P (PublicTable.shiftTable P 𝔗) (shiftTableC P 𝔗') := by
  obtain ⟨σ, h⟩ := h
  set E : Fin (nL d) ≃ Letter d := Equiv.ofBijective _ (msatab_letterOfC_bijective d) with hE
  set e : Fin (nL d) ≃ Fin (nL d) := E.trans (letterOf d).symm with he
  have hle : ∀ i, letterOf d (e i) = letterOfC d i := by
    intro i; simp [he, hE]
  set τσ : Fin (nL d * 𝔗'.k) ≃ Fin (nL d * 𝔗.k) :=
    finProdFinEquiv.symm.trans ((Equiv.prodCongr e σ).trans finProdFinEquiv) with hτ
  refine ⟨τσ, fun t p c ℓ _ i => ?_⟩
  change Fin (nL d * 𝔗'.k) at i
  have hx : finProdFinEquiv.symm (τσ i) =
      (e (finProdFinEquiv.symm i).1, σ (finProdFinEquiv.symm i).2) := by
    rw [hτ, Equiv.trans_apply, Equiv.trans_apply, Equiv.symm_apply_apply]
    rfl
  rcases hu : P.shiftTarget p c ℓ with _ | u
  · simp only [PublicTable.shiftTable, shiftTableC, hu]
    exact msatab_sh_trialIso_refl _ _
  · simp only [PublicTable.shiftTable, shiftTableC, hu]
    have key : ∀ x : Fin (nL d) × Fin 𝔗.k,
        x = (e (finProdFinEquiv.symm i).1, σ (finProdFinEquiv.symm i).2) →
        TrialIso (𝔗.supp x.2 (t + 1) (some c) u (letterOf d x.1))
          (𝔗'.supp (finProdFinEquiv.symm i).2 (t + 1) (some c) u
            (letterOfC d (finProdFinEquiv.symm i).1))
          (fun T => 𝔗.law x.2 (t + 1) (some c) u (letterOf d x.1) T)
          (fun T => 𝔗'.law (finProdFinEquiv.symm i).2 (t + 1) (some c) u
            (letterOfC d (finProdFinEquiv.symm i).1) T) := by
      rintro _ rfl
      simp only [hle]
      exact h (t + 1) (some c) u (letterOfC d (finProdFinEquiv.symm i).1)
        (msatab_covCtx_shiftTarget P hu) _
    exact key _ hx

end CritFPTAS.MSATab
