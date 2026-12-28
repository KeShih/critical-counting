import CritFPTAS.ConcreteCDefs

/-!
# ConcreteC node `d3_facts` (proof, sorry-free)

R04 (D3); the row clauses of `DecorX`; `isD` is the owner kind `D` by definition of `fgeom0`.
-/

namespace CritFPTAS.ConcreteC.N

open CritFPTAS.SC.Phi

variable {V : Type} [Fintype V] [DecidableEq V] {d t : ℕ}

/-- Proof of the node `d3_facts`. -/
theorem d3_facts_proof (K : PhiConst2) (P : DirectedProblem V d) (w : Word d t)
    (R : Finset (IRec2 d)) (hD : DecorX K (fgeom P w R)) :
    let X := fgeom P w R
    (∀ r, X.α (X.owner r) ≤ X.pos r ∧ X.pos r ≤ X.ω (X.owner r)) ∧
      (∀ r, X.isFree (X.owner r)) ∧
      (∀ r, X.isD r → X.kind (X.owner r) = OKind.D ∧ X.pos r = X.μ (X.owner r)) ∧
      (∀ Ω W r, W ∈ X.strMem Ω → X.owner r = W → X.legs r = ∅) :=
  ⟨hD.row_span, hD.row_free, fun r hr => ⟨hr, hD.row_D r hr⟩, hD.str_noleg⟩

end CritFPTAS.ConcreteC.N
