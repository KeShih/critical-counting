import CritFPTAS.ConcreteCDefs

/-!
# ConcreteC node `d4_facts` (proof, sorry-free)

R04 F1 (D4*): the stop is at most every D4* candidate, by the definitions `stopCand`, `nextStop`,
`stopOf = nextStop` (`Nat.sInf_le`).
-/

namespace CritFPTAS.ConcreteC.N

open CritFPTAS.SC.Phi

variable {V : Type} [Fintype V] [DecidableEq V] {d t : ℕ}

/-- Proof of the node `d4_facts`. -/
theorem d4_facts_proof (P : DirectedProblem V d) (w : Word d t) (R : Finset (IRec2 d)) :
    let X := fgeom P w R
    (∀ r r', X.isD r → X.owner r' ≠ X.owner r → X.pos r < X.pos r' → X.stop r ≤ X.pos r') ∧
      (∀ r Ω, X.isD r → X.kind Ω ≠ OKind.D → X.pos r < X.α Ω → X.stop r + 1 ≤ X.α Ω) ∧
      (∀ r Ω, X.isD r → X.pos r < X.i₁ Ω → X.i₁ Ω ≤ X.μ Ω → X.stop r ≤ X.i₁ Ω) ∧
      (∀ r k, X.isD r → k ∈ X.Obs → X.pos r < k → X.stop r ≤ k) := by
  intro X
  have hle : ∀ r : X.Row, X.stop r ≤ nextStop (fgeom0 P w R) r := by
    intro r
    show stopOf P w R r ≤ _
    unfold stopOf
    exact le_rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro r r' _ hne hlt
    exact (hle r).trans (Nat.sInf_le (Or.inl ⟨r', hne, hlt, rfl⟩))
  · intro r Ω _ hk hlt
    have hpos : 1 ≤ X.α Ω := by omega
    have hmem : X.α Ω - 1 ∈ stopCand (fgeom0 P w R) r :=
      Or.inr (Or.inl ⟨Ω, hk, hlt, Nat.sub_add_cancel hpos⟩)
    have h := (hle r).trans (Nat.sInf_le hmem)
    omega
  · intro r Ω _ h1 h2
    exact (hle r).trans (Nat.sInf_le (Or.inr (Or.inr (Or.inl ⟨Ω, h1, h2, rfl⟩))))
  · intro r k _ hk hlt
    exact (hle r).trans (Nat.sInf_le (Or.inr (Or.inr (Or.inr ⟨hk, hlt⟩))))

end CritFPTAS.ConcreteC.N
