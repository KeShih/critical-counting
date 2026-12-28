import CritFPTAS.SCB25Defs

/-!
# SC-B25 node `lemmaS_d6` (`proof/words.md:15`; ported from `Probe3W3XGraph.lean` sha256 `575e192d…`)
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.SCB25

open Finset CritFPTAS.SC.Phi

/-- Proof of node `lemmaS_d6` (`proof/words.md:15`). -/
theorem lemmaS_d6_proof {V : Type} [Fintype V] [DecidableEq V] {d t : ℕ}
    (P : DirectedProblem V d) (w : Word d t) (hOK : BarePathOK P w)
    (s e : ℕ) (hs : 1 ≤ s) (hse : s ≤ e) (he : e + 1 ≤ t)
    (hc : ¬ cleanBare P w s e) :
    ∃ i ∈ permBare P w, s ≤ i ∧ i ≤ e := by
  obtain ⟨_, _, hinj, hmiss⟩ := hOK
  by_contra hno
  simp only [not_exists, not_and] at hno
  have key : ∀ i, s ≤ i → i ≤ e → i ∉ permBare P w := fun i h1 h2 hi => hno i hi h1 h2
  apply hc
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    rw [mem_Icc] at hi
    by_contra hdeg
    exact key i hi.1 hi.2 (mem_permBare_of_miss P w ((hmiss i (by omega) (by omega)).mpr hdeg))
  · intro i hi j hj hij hadj
    rw [mem_Icc] at hi hj
    exact key i hi.1 hi.2 (mem_permBare_of_ident P w (j := j) (by omega) (by omega)
      ⟨by omega, Or.inl ⟨Or.inl hij, hadj⟩⟩)
  · intro i hi j hj hij
    rw [mem_Icc] at hi hj
    rw [Finset.disjoint_left]
    intro x hxi hxj
    simp only [sidesBare, mem_filter, SimpleGraph.mem_neighborFinset] at hxi hxj
    refine key i hi.1 hi.2 (mem_permBare_of_ident P w (j := j) (by omega) (by omega)
      ⟨hij, Or.inr ⟨x, hxi.1, hxj.1, ?_⟩⟩)
    rintro (⟨-, h⟩ | ⟨-, h⟩)
    · exact hxi.2.2 h
    · exact hxj.2.2 h
  · intro i hi j hj hji
    rw [mem_Icc] at hi hj
    simp only [sidesBare, mem_filter, SimpleGraph.mem_neighborFinset] at hji
    obtain ⟨hadj, hne1, hne2⟩ := hji
    have hij : i ≠ j := by
      rintro rfl; exact P.GS.loopless.irrefl _ hadj
    have h1 : j ≠ i - 1 := by rintro rfl; exact hne1 rfl
    have h2 : j ≠ i + 1 := by rintro rfl; exact hne2 rfl
    exact key i hi.1 hi.2 (mem_permBare_of_ident P w (j := j) (by omega) (by omega)
      ⟨hij, Or.inl ⟨by omega, hadj⟩⟩)
  · intro i hi
    rw [mem_Icc] at hi
    constructor
    · intro hm
      simp only [sidesBare, mem_filter, SimpleGraph.mem_neighborFinset] at hm
      obtain ⟨hadj, hne1, -⟩ := hm
      have hne : i ≠ s := by rintro rfl; exact hne1 rfl
      exact key i hi.1 hi.2 (mem_permBare_of_ident P w (j := s - 1) (by omega) (by omega)
        ⟨by omega, Or.inl ⟨Or.inr (by omega), hadj⟩⟩)
    · intro hm
      simp only [sidesBare, mem_filter, SimpleGraph.mem_neighborFinset] at hm
      obtain ⟨hadj, -, hne2⟩ := hm
      have hne : i ≠ e := by rintro rfl; exact hne2 rfl
      exact key i hi.1 hi.2 (mem_permBare_of_ident P w (j := e + 1) (by omega) (by omega)
        ⟨by omega, Or.inl ⟨Or.inl (by omega), hadj⟩⟩)
  · intro h
    have := hinj (s - 1) (e + 1) (by omega) (by omega) h
    omega

end CritFPTAS.SCB25
