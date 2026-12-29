import CritFPTAS.ConcreteCDefs

/-!
# ConcreteC node `path_facts` (proof, sorry-free)

`SCB25Final.lean:58` (`bare_path_props`: adjacency and injectivity of the bare path in `P.GS`).
-/

namespace CritFPTAS.ConcreteC.N

open CritFPTAS.SC.Phi

variable {V : Type} [Fintype V] [DecidableEq V] {d t : ℕ}

/-- Proof of the node `path_facts`. -/
theorem path_facts_proof (P : DirectedProblem V d) (w : Word d t) (R : Finset (IRec2 d))
    (hb : (P.bareRun w).isSome = true) :
    let X := fgeom P w R
    (∀ k, k < X.N → X.G.Adj (X.v k) (X.v (k + 1))) ∧
      (∀ k k', k ≤ X.N → k' ≤ X.N → X.v k = X.v k' → k = k') := by
  intro X
  obtain ⟨-, hadj, hinj, -⟩ := SCB25.bare_path_props P w hb
  exact ⟨fun k hk => hadj k hk, fun k k' hk hk' h => hinj k k' hk hk' h⟩

end CritFPTAS.ConcreteC.N
