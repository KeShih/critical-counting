import CritFPTAS.ConcreteCDefs

/-!
# ConcreteC node `d1_wall_fact` (proof, sorry-free)

R04 (D1) "Every wall span lies in Obs"; the definition of `fgeom0.Obs` (wall cores of the term).
-/

namespace CritFPTAS.ConcreteC.N

open CritFPTAS.SC.Phi

variable {V : Type} [Fintype V] [DecidableEq V] {d t : ℕ}

/-- Proof of the node `d1_wall_fact`. -/
theorem d1_wall_fact_proof (P : DirectedProblem V d) (w : Word d t) (R : Finset (IRec2 d)) :
    let X := fgeom P w R
    ∀ W k, X.kind W = OKind.wall → X.α W ≤ k → k ≤ X.ω W → k ∈ X.Obs := by
  intro X W k hk h1 h2
  obtain ⟨⟨I, j⟩, hI, hj⟩ := W
  change I ∈ R at hI
  change j ≤ I.base.str.length at hj
  change ownKind I j = OKind.wall at hk
  change (ownRec I j).s ≤ k at h1
  change k ≤ (ownRec I j).e at h2
  unfold ownKind at hk
  split_ifs at hk with hlt
  have hjl : j = I.base.str.length := by omega
  subst hjl
  have hrec : ownRec I I.base.str.length = I.base.term := by
    unfold ownRec
    simp
  rw [hrec] at h1 h2
  exact Or.inr ⟨I, hI, hk, h1, h2⟩

end CritFPTAS.ConcreteC.N
