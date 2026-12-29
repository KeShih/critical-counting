import CritFPTAS.KIDDefs

/-!
# Node proof `lrun_integrate` (`KIDN_lrun_integrate`)

Proves `KIDNodes.lrun_integrate` verbatim (`words.md:104`, `SCWordsRun.lean:269`).
-/

noncomputable section

namespace CritFPTAS.SC.KID

open Finset
open CritFPTAS.SC.Phi

private lemma vac_prod {V : Type} [DecidableEq V] (xs : List V) (σ : Finset V) :
    (xs.map fun x => (Vals3.vacR σ x : ℂ)).prod =
      if Disjoint σ xs.toFinset then 1 else 0 := by
  induction xs generalizing σ with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons, List.prod_cons, List.toFinset_cons]
    simp only [Finset.disjoint_insert_right]
    by_cases hx : x ∈ σ
    · simp [Vals3.vacR, hx]
    · rw [show (Vals3.vacR σ x : ℂ) = 1 by simp [Vals3.vacR, hx], one_mul]
      simpa [hx] using ih σ

/-- Gibbs integration of a clean (W8) run via frozen `LRunIface` (`words.md:104`, `SCPhi3Vals.lean:64`). -/
theorem lrun_integrate_proof {V : Type} [DecidableEq V] {d : ℕ} (hd : 2 ≤ d)
    (hLRun : LRunIface.{0}) (P : DirectedProblem V d) (xs : List V)
    (hP : SC.Words.InducedPath P.G xs) (hxs : ∀ x ∈ xs, x ∈ P.S)
    (x0 x1 : V) (F : Finset V → ℂ)
    (hF_indep : ∀ σ, F σ = F (σ \ xs.toFinset))
    (hF_ends : ∀ σ, (x0 ∈ σ ∨ x1 ∈ σ) → F σ = 0) :
    ∑ σ ∈ indepSets P.G P.S,
        (AH.gibbsW P σ : ℂ) *
          ((xs.map fun x => (Vals3.vacR σ x : ℂ)).prod *
            (((SC.Words.sidePat P.G xs x0 x1 (σ \ xs.toFinset)).map (SC.Words.aFac d)).prod : ℂ) *
            F σ) =
      ∑ σ ∈ indepSets P.G P.S,
        (AH.gibbsW P σ : ℂ) *
          ((SC.Words.runRatio d (SC.Words.blockedPat P.G xs (σ \ xs.toFinset)) : ℂ) * F σ) := by
  classical
  have hmap : ∀ σ ∈ indepSets P.G P.S,
      σ \ xs.toFinset ∈ indepSets P.G (P.S \ xs.toFinset) := by
    intro σ hσ
    obtain ⟨hσS, hσi⟩ := Finset.mem_filter.mp hσ
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, ?_⟩
    · exact Finset.sdiff_subset_sdiff (Finset.mem_powerset.mp hσS) (Subset.rfl)
    · intro x hx y hy
      exact hσi x (Finset.sdiff_subset hx) y (Finset.sdiff_subset hy)
  rw [← Finset.sum_fiberwise_of_maps_to hmap
      (fun σ => (AH.gibbsW P σ : ℂ) *
        ((xs.map fun x => (Vals3.vacR σ x : ℂ)).prod *
          (((SC.Words.sidePat P.G xs x0 x1 (σ \ xs.toFinset)).map
            (SC.Words.aFac d)).prod : ℂ) * F σ)),
    ← Finset.sum_fiberwise_of_maps_to hmap
      (fun σ => (AH.gibbsW P σ : ℂ) *
        ((SC.Words.runRatio d (SC.Words.blockedPat P.G xs (σ \ xs.toFinset)) : ℂ) * F σ))]
  refine Finset.sum_congr rfl fun τ hτ => ?_
  have hτsub : τ ⊆ P.S \ xs.toFinset :=
    Finset.mem_powerset.mp (Finset.mem_filter.mp hτ).1
  have hτdis : Disjoint τ xs.toFinset :=
    Finset.disjoint_of_subset_left hτsub Finset.sdiff_disjoint
  have hτeq : τ \ xs.toFinset = τ := Finset.sdiff_eq_self_of_disjoint hτdis
  have hτmem : τ ∈ (indepSets P.G P.S).filter (fun σ => σ \ xs.toFinset = τ) := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, ?_⟩, hτeq⟩
    · exact hτsub.trans Finset.sdiff_subset
    · exact (Finset.mem_filter.mp hτ).2
  have hvac_sum :
      ∑ σ ∈ (indepSets P.G P.S).filter (fun σ => σ \ xs.toFinset = τ),
          (AH.gibbsW P σ : ℂ) * (xs.map fun x => (Vals3.vacR σ x : ℂ)).prod =
        (AH.gibbsW P τ : ℂ) := by
    calc
      _ = (AH.gibbsW P τ : ℂ) * (xs.map fun x => (Vals3.vacR τ x : ℂ)).prod :=
        Finset.sum_eq_single_of_mem τ hτmem (by
          intro σ hσ hne
          rw [vac_prod, if_neg, mul_zero]
          intro hdis
          apply hne
          rw [← (Finset.mem_filter.mp hσ).2]
          exact (Finset.sdiff_eq_self_of_disjoint hdis).symm)
      _ = (AH.gibbsW P τ : ℂ) := by rw [vac_prod, if_pos hτdis, mul_one]
  have hsumW :
      ∑ σ ∈ (indepSets P.G P.S).filter (fun σ => σ \ xs.toFinset = τ), AH.gibbsW P σ =
        AH.gibbsW P τ * SC.Words.pathZb d (SC.Words.blockedPat P.G xs τ) := by
    calc
      _ = (∑ σ ∈ (indepSets P.G P.S).filter (fun σ => σ \ xs.toFinset = τ),
          lamc d ^ σ.card) / Z P.G (lamc d) P.S := by
        simp only [AH.gibbsW]
        rw [Finset.sum_div]
      _ = SC.Words.condSum P.G (lamc d) P.S xs τ / Z P.G (lamc d) P.S := rfl
      _ = (lamc d ^ τ.card * SC.Words.pathZb d (SC.Words.blockedPat P.G xs τ)) /
          Z P.G (lamc d) P.S := by rw [hLRun P.G d P.S xs hP hxs τ hτ]
      _ = AH.gibbsW P τ * SC.Words.pathZb d (SC.Words.blockedPat P.G xs τ) := by
        unfold AH.gibbsW
        ring
  have hsumWC :
      ∑ σ ∈ (indepSets P.G P.S).filter (fun σ => σ \ xs.toFinset = τ),
          (AH.gibbsW P σ : ℂ) =
        (AH.gibbsW P τ : ℂ) *
          (SC.Words.pathZb d (SC.Words.blockedPat P.G xs τ) : ℂ) := by
    exact_mod_cast hsumW
  have hleft :
      (∑ σ ∈ (indepSets P.G P.S).filter (fun σ => σ \ xs.toFinset = τ),
        (AH.gibbsW P σ : ℂ) *
          ((xs.map fun x => (Vals3.vacR σ x : ℂ)).prod *
            (((SC.Words.sidePat P.G xs x0 x1 (σ \ xs.toFinset)).map
              (SC.Words.aFac d)).prod : ℂ) * F σ)) =
      ∑ σ ∈ (indepSets P.G P.S).filter (fun σ => σ \ xs.toFinset = τ),
        (AH.gibbsW P σ : ℂ) *
          ((xs.map fun x => (Vals3.vacR σ x : ℂ)).prod *
            (((SC.Words.sidePat P.G xs x0 x1 τ).map (SC.Words.aFac d)).prod : ℂ) * F τ) := by
    refine Finset.sum_congr rfl fun σ hσ => ?_
    rw [hF_indep σ, (Finset.mem_filter.mp hσ).2]
  have hright :
      (∑ σ ∈ (indepSets P.G P.S).filter (fun σ => σ \ xs.toFinset = τ),
        (AH.gibbsW P σ : ℂ) *
          ((SC.Words.runRatio d (SC.Words.blockedPat P.G xs (σ \ xs.toFinset)) : ℂ) * F σ)) =
      ∑ σ ∈ (indepSets P.G P.S).filter (fun σ => σ \ xs.toFinset = τ),
        (AH.gibbsW P σ : ℂ) *
          ((SC.Words.runRatio d (SC.Words.blockedPat P.G xs τ) : ℂ) * F τ) := by
    refine Finset.sum_congr rfl fun σ hσ => ?_
    rw [hF_indep σ, (Finset.mem_filter.mp hσ).2]
  rw [hleft, hright]
  by_cases hends : x0 ∈ τ ∨ x1 ∈ τ
  · rw [hF_ends τ hends]
    simp
  · push Not at hends
    have hpat : SC.Words.blockedPat P.G xs τ = SC.Words.sidePat P.G xs x0 x1 τ :=
      SC.Words.blockedPat_eq_sidePat P.G xs hends.1 hends.2
    have hrunR : SC.Words.runRatio d (SC.Words.blockedPat P.G xs τ) =
        ((SC.Words.sidePat P.G xs x0 x1 τ).map (SC.Words.aFac d)).prod /
          SC.Words.pathZb d (SC.Words.blockedPat P.G xs τ) := by
      unfold SC.Words.runRatio
      rw [hpat]
    have hrun : (SC.Words.runRatio d (SC.Words.blockedPat P.G xs τ) : ℂ) =
        (((SC.Words.sidePat P.G xs x0 x1 τ).map (SC.Words.aFac d)).prod : ℂ) /
          (SC.Words.pathZb d (SC.Words.blockedPat P.G xs τ) : ℂ) := by
      exact_mod_cast hrunR
    have hp : (SC.Words.pathZb d (SC.Words.blockedPat P.G xs τ) : ℂ) ≠ 0 := by
      exact_mod_cast (SC.Words.pathZb_pos hd (SC.Words.blockedPat P.G xs τ)).ne'
    calc
      _ = (∑ σ ∈ (indepSets P.G P.S).filter (fun σ => σ \ xs.toFinset = τ),
          (AH.gibbsW P σ : ℂ) * (xs.map fun x => (Vals3.vacR σ x : ℂ)).prod) *
          ((((SC.Words.sidePat P.G xs x0 x1 τ).map (SC.Words.aFac d)).prod : ℂ) * F τ) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun σ _ => ?_
        ring
      _ = (AH.gibbsW P τ : ℂ) *
          ((((SC.Words.sidePat P.G xs x0 x1 τ).map (SC.Words.aFac d)).prod : ℂ) * F τ) := by
        rw [hvac_sum]
      _ = ((AH.gibbsW P τ : ℂ) *
          (SC.Words.pathZb d (SC.Words.blockedPat P.G xs τ) : ℂ)) *
          ((SC.Words.runRatio d (SC.Words.blockedPat P.G xs τ) : ℂ) * F τ) := by
        rw [hrun]
        field_simp
      _ = (∑ σ ∈ (indepSets P.G P.S).filter (fun σ => σ \ xs.toFinset = τ),
          (AH.gibbsW P σ : ℂ)) *
          ((SC.Words.runRatio d (SC.Words.blockedPat P.G xs τ) : ℂ) * F τ) := by
        rw [hsumWC]
      _ = _ := by rw [Finset.sum_mul]

end CritFPTAS.SC.KID
