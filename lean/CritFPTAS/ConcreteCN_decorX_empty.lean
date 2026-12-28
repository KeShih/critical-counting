import CritFPTAS.ConcreteCDefs

/-!
# ConcreteC node `decorX_empty` (proof, sorry-free)

Non-vacuity, trivial side: the empty term has no rows, so every clause of `DecorX` holds.
-/

namespace CritFPTAS.ConcreteC.N

open CritFPTAS.SC.Phi

variable {V : Type} [Fintype V] [DecidableEq V] {d t : ℕ}

/-- Proof of the node `decorX_empty`. -/
theorem decorX_empty_proof (K : PhiConst2) (P : DirectedProblem V d) (w : Word d t) :
    DecorX K (fgeom P w (∅ : Finset (IRec2 d))) := by
  have hE : IsEmpty (fgeom P w (∅ : Finset (IRec2 d))).Row :=
    ⟨fun r => by
      have h := (show RowT (∅ : Finset (IRec2 d)) from r).2.1
      simp at h⟩
  exact
    { row_span := fun r => isEmptyElim r
      row_free := fun r => isEmptyElim r
      row_D := fun r => isEmptyElim r
      str_noleg := fun _ _ r => isEmptyElim r
      leg_head := fun r => isEmptyElim r
      leg_off_pred := fun r => isEmptyElim r
      main_end := fun r => isEmptyElim r
      leg_simple := fun r => isEmptyElim r
      side_off := fun r => isEmptyElim r
      succ_k4 := fun r => isEmptyElim r }

end CritFPTAS.ConcreteC.N
