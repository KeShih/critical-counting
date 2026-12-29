import CritFPTAS.SCPlaceDefs

/-!
# Node proof `b22_del_meets_X` (`SCPlaceN_b22_del_meets_X`)

Proves `SCPlace.N.b22_del_meets_X` verbatim (`placement.md:31, 59`).
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.SCPlace.N

open Finset

/-- Deleted optional alternatives meet the wall-and-required exclusion set `X`, with additive card bound (`placement.md:31, 59`). -/
theorem b22_del_meets_X_proof {Opt Req : Type*} [Fintype Opt] [DecidableEq Opt]
    [Fintype Req] [DecidableEq Req] (U : Finset ℕ) (opt : Opt → BaseItem ℂ)
    (req : Req → BaseItem ℂ) (W : Finset ℕ)
    (hU : ∀ x : AltItem opt, (opt x.1.1).enlSupp x.1.2 ⊆ U)
    (hUW : W ⊆ U) (hUR : ∀ r σ, (req r).InternOK σ → (req r).enlSupp σ ⊆ U)
    (σR : ∀ r : Req, Fin (req r).nLab → Option (ℕ × Bool))
    (hσR : σR ∈ reqCompatChoices req W) :
    (∀ x ∈ delReqWall opt req W σR,
      ((altPlacementSys U opt hU).supp x ∩ liftU U (reqWallX req W σR)).Nonempty) ∧
    (liftU U (reqWallX req W σR)).card ≤ W.card + ∑ r : Req, ((req r).enlSupp (σR r)).card := by
  have hRok : ∀ r : Req, (req r).InternOK (σR r) := by
    intro r
    have hmem := (Finset.mem_filter.mp hσR).1
    have hr := (Fintype.mem_piFinset.mp hmem) r
    have hrf := Finset.mem_filter.mp hr
    exact ⟨Fintype.mem_piFinset.mp hrf.1, hrf.2⟩
  have hXU : reqWallX req W σR ⊆ U := by
    unfold reqWallX
    refine Finset.union_subset hUW ?_
    refine Finset.biUnion_subset.mpr fun r _ => hUR r (σR r) (hRok r)
  refine ⟨?_, ?_⟩
  · intro x hx
    show (liftU U ((opt x.1.1).enlSupp x.1.2) ∩ liftU U (reqWallX req W σR)).Nonempty
    rw [inter_liftU_nonempty (hU x) hXU]
    have hx' := (Finset.mem_filter.mp hx).2
    rcases hx' with hW | ⟨r, horig | hmr | hmo⟩
    · rw [Finset.not_disjoint_iff] at hW
      obtain ⟨a, haW, haf⟩ := hW
      exact ⟨a, mem_inter.mpr ⟨(opt x.1.1).forb_subset_enlSupp _ haf,
        mem_union_left _ haW⟩⟩
    · rw [Finset.not_disjoint_iff] at horig
      obtain ⟨a, ha1, ha2⟩ := horig
      exact ⟨a, mem_inter.mpr ⟨(opt x.1.1).origSupp_subset_enlSupp _ ha1,
        mem_union_right _ (mem_biUnion.mpr ⟨r, mem_univ r, (req r).origSupp_subset_enlSupp _ ha2⟩)⟩⟩
    · rw [Finset.not_disjoint_iff] at hmr
      obtain ⟨a, ha1, ha2⟩ := hmr
      exact ⟨a, mem_inter.mpr ⟨(opt x.1.1).forb_subset_enlSupp _ ha2,
        mem_union_right _ (mem_biUnion.mpr ⟨r, mem_univ r, (req r).marks_subset_enlSupp _ ha1⟩)⟩⟩
    · rw [Finset.not_disjoint_iff] at hmo
      obtain ⟨a, ha1, ha2⟩ := hmo
      exact ⟨a, mem_inter.mpr ⟨(opt x.1.1).marks_subset_enlSupp _ ha1,
        mem_union_right _ (mem_biUnion.mpr ⟨r, mem_univ r, (req r).forb_subset_enlSupp _ ha2⟩)⟩⟩
  · rw [card_liftU hXU]
    unfold reqWallX
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_biUnion_le _)

end CritFPTAS.SCPlace.N
