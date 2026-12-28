import CritFPTAS.CA1V2_Asm_Done

/-! A deterministic FPTAS for the hard-core partition function at the critical activity. -/

namespace CritFPTAS

open MSA MilestoneAAsm

/-- For each fixed degree bound Δ ≥ 3, the algorithm at the common activity λc(Δ) has
relative error at most ε. Its TimeM implementation returns the same rational number
and has cost polynomial in n + ⌈1/ε⌉. Both K and P depend only on Δ. -/
theorem hardcore_fptas {Δ : ℕ} (hΔ : 3 ≤ Δ) :
    ∃ (K : κA Δ) (P : Polynomial ℕ),
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        (∀ v, G.degree v ≤ Δ) → ∀ ε : ℚ, 0 < ε → ε ≤ 1 →
          let x := FPTASInput.ofGraph n G ⌈1 / ε⌉₊
          |(pureFixed Δ K x : ℝ) / Z G (lamc (Δ - 1)) Finset.univ - 1| ≤ ε ∧
          (mirrorFixed Δ K x).val = pureFixed Δ K x ∧
          (mirrorFixed Δ K x).time ≤ P.eval (n + ⌈1 / ε⌉₊) := by
  obtain ⟨K, P, h⟩ := CA1V2J.Asm.headline Δ hΔ
  refine ⟨K, P.comp MilestoneA.canonCube, ?_⟩
  intro n G _ hdeg ε hε hε'
  have hneighbors : ∀ v, (Finset.univ.filter (G.Adj v)).card ≤ Δ := by
    intro v
    rw [← G.neighborFinset_eq_filter, G.card_neighborFinset_eq_degree]
    exact hdeg v
  obtain ⟨herr, hval, _⟩ := h.relative_error n G hneighbors ε hε hε'
  exact ⟨herr, hval, h.time_le_poly_nm _ (FPTASInput.ofGraph_spec n G ⌈1 / ε⌉₊).1⟩

end CritFPTAS
