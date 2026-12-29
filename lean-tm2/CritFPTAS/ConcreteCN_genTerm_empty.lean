import CritFPTAS.ConcreteCN_decorX_empty

/-!
# ConcreteC node `genTerm_empty` (proof, sorry-free)

Non-vacuity, trivial side (statement review v1 P4): the empty term on a bare run is a genuine term.
`ValidR3` at `R = ∅`: every clause is vacuous, and `rowsOf id ∅ = []` has no arrows
(`SCPhi2Place.lean:234`, root `convRows_of_noOut`).
-/

namespace CritFPTAS.ConcreteC.N

open CritFPTAS.SC.Phi

variable {V : Type} [Fintype V] [DecidableEq V] {d t : ℕ}

/-- Proof of the node `genTerm_empty`. -/
theorem genTerm_empty_proof (K : PhiConst2) (Gn : UnivGen d) (P : DirectedProblem V d)
    (w : Word d t) (filt : IRec2 d → IRec2 d → Prop) (hb : (P.bareRun w).isSome = true) :
    GenTerm K Gn P w filt (∅ : Finset (IRec2 d)) := by
  have hrows : rowsOf (id : IRec2 d → IRec2 d) (∅ : Finset (IRec2 d)) = [] := by
    unfold rowsOf
    simp
  refine ⟨hb, fun I hI => absurd hI (Finset.notMem_empty I), ⟨?_, ?_, ?_⟩,
    decorX_empty_proof K P w⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals first
      | (intro i hi; exact absurd hi (Finset.notMem_empty i))
      | (rw [hrows]; exact convRows_of_noOut fun x hx => absurd hx (List.not_mem_nil))
  · intro i hi
    exact absurd hi (Finset.notMem_empty i)
  · intro i hi
    exact absurd hi (Finset.notMem_empty i)

end CritFPTAS.ConcreteC.N
