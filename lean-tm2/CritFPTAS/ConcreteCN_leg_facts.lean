import CritFPTAS.ConcreteCDefs

/-!
# ConcreteC node `leg_facts` (proof, sorry-free)

R04 §2.1 (I1), (I3) and §5.1 table; the definitions of `fgeom0.main`, `succSlot`, `isD`.
-/

namespace CritFPTAS.ConcreteC.N

open CritFPTAS.SC.Phi
open CritFPTAS.SC.Phi.Filter (FGeom IsWalk)

variable {V : Type} [Fintype V] [DecidableEq V] {d t : ℕ}

/-- Proof of the node `leg_facts`. -/
theorem leg_facts_proof (K : PhiConst2) (P : DirectedProblem V d) (w : Word d t)
    (R : Finset (IRec2 d)) (hD : DecorX K (fgeom P w R)) :
    let X := fgeom P w R
    (∀ r A, A ∈ X.legs r → A.head? = some (X.v (X.pos r))) ∧
      (∀ r, X.main r ⊆ X.legs r) ∧
      (∀ r, X.succSlot r ⊆ X.legs r) ∧
      (∀ r A, A ∈ X.succSlot r → X.isD r) ∧
      (∀ r A, A ∈ X.legs r → 1 ≤ X.pos r → A[1]? ≠ some (X.v (X.pos r - 1))) ∧
      (∀ r A, A ∈ X.main r → A.getLast? ≠ some (X.v (X.pos r))) ∧
      (∀ r A, A ∈ X.legs r → A.Nodup ∧ IsWalk X.G A) ∧
      (∀ r A, A ∈ X.legs r → A ∉ X.succSlot r → A[1]? ≠ some (X.v (X.pos r + 1))) := by
  intro X
  refine ⟨hD.leg_head, ?_, ?_, ?_, hD.leg_off_pred, hD.main_end, hD.leg_simple, ?_⟩
  · intro r A hA
    have hA' : (rowOf r).legs.head?.map (List.map (vDec P)) = some A := hA.2
    change A ∈ (rowOf r).legs.map (List.map (vDec P))
    cases h : (rowOf r).legs with
    | nil => rw [h] at hA'; simp at hA'
    | cons a l =>
      rw [h] at hA'
      simp only [List.head?_cons, Option.map_some, Option.some.injEq] at hA'
      rw [← hA']
      simp
  · intro r A hA
    exact hA.1
  · intro r A hA
    exact hA.2.1
  · intro r A hA hns
    by_cases hd : X.isD r
    · intro h1
      exact hns ⟨hA, hd, h1⟩
    · exact hD.side_off r A hA hd

end CritFPTAS.ConcreteC.N
