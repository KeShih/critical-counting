import CritFPTAS.SCN10Defs

/-!
# SCN10 node proof: `Phi_grid`

Proves the frozen node `SCN10Nodes.Phi_grid` (`proof/levels.md:133`).
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace CritFPTAS.SCN10

open Finset CritFPTAS.SCClock

section ClockN10

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- `proof/levels.md:133`: at grid step `ε = 1 - e^{-τ/j}`, `Phi` after `j` steps equals `resEnt`. -/
theorem Phi_grid_proof (S : Finset V) {lam τ : ℝ} (hl : 0 ≤ lam) (hτ : 0 ≤ τ) {j : ℕ} (hj : 0 < j)
    (g : Finset V → ℝ) :
    Phi (n10Clock G S lam (1 - Real.exp (-(τ / j)))) j g = resEnt G lam τ S g := by
  set ε := 1 - Real.exp (-(τ / j)) with hε_def
  set M := n10Clock G S lam ε with hM_def
  have hhit := gridT_hit hτ hj
  rw [← hε_def] at hhit
  obtain ⟨hgrid, hε0, _, hε1⟩ := hhit
  have hM : M.Valid := ⟨fun _ => hl, hε0, hε1.le⟩
  have hpow : (1 - ε) ^ j = Real.exp (-τ) := by
    rw [one_sub_pow_eq_exp_gridT hε1 j, hgrid]
  have hact : ∀ A : Finset V, ∀ v ∈ availS G S A, M.actK j v = lam * Real.exp (-τ) := by
    intro A v hv
    have hvS : v ∈ S := (mem_filter.mp hv).1
    rw [ClockData.actK_eq_exp hε1 j v]
    change (if v ∈ S then lam * Real.exp (-(gridT ε j)) else lam) = lam * Real.exp (-τ)
    rw [if_pos hvS, hgrid]
  have hmarg : ∀ A ∈ indepSets G S, M.margLaw A j = annLaw G lam τ S A := by
    intro A hA
    have hAS : A ⊆ S := (mem_indepSets.mp hA).1
    have hA' : A ⊆ M.B ∧ A ∈ indepSets M.G M.S := ⟨hAS, hA⟩
    unfold ClockData.margLaw annLaw
    rw [if_pos hA', if_pos hA]
    have h1 : (∏ v ∈ A, M.a v * (1 - (1 - M.ε) ^ j)) = (lam * (1 - Real.exp (-τ))) ^ A.card := by
      change (∏ _v ∈ A, lam * (1 - (1 - ε) ^ j)) = _
      rw [hpow, prod_const]
    have h2 : Zw M.G (M.actK j) (M.avail A) = Z G (lam * Real.exp (-τ)) (availS G S A) :=
      (Zw_congr (hact A)).trans (Zw_const _ _)
    have h3 : Zw M.G M.a M.S = Z G lam S := Zw_const lam S
    rw [h1, h2, h3]
  have hent : ∀ A ∈ indepSets G S,
      postEnt M A j g =
        hcEnt G (fun _ => lam * Real.exp (-τ)) (availS G S A) (fun J => g (A ∪ J)) := by
    intro A hA
    have hE : ∀ F : Finset V → ℝ,
        M.postE A j F =
          hcE G (fun _ => lam * Real.exp (-τ)) (availS G S A) (fun J => F (A ∪ J)) := by
      intro F
      rw [ClockData.postE_eq_hcE hM hA j F]
      exact hcE_congr (hact A) _
    unfold postEnt hcEnt
    rw [hE, hE]
  unfold Phi resEnt
  have hfilt : ∑ r ∈ M.recs j, M.recordProb r * postEnt M (annSet r) j g =
      ∑ r ∈ (M.recs j).filter (fun r => annSet r ∈ indepSets G S),
        M.recordProb r * postEnt M (annSet r) j g := by
    symm
    refine sum_subset (filter_subset _ _) fun r hr hnot => ?_
    have hnot' : annSet r ∉ indepSets G S := fun h => hnot (mem_filter.mpr ⟨hr, h⟩)
    have hp0 : M.recordProb r = 0 := by
      by_contra hne
      exact hnot' (ClockData.annSet_valid hM hne).1
    rw [hp0, zero_mul]
  rw [hfilt]
  rw [← sum_fiberwise_of_maps_to (t := indepSets G S) (g := annSet)
    (fun r hr => (mem_filter.mp hr).2)]
  refine sum_congr rfl fun A hA => ?_
  have hfib :
      ((M.recs j).filter (fun r => annSet r ∈ indepSets G S)).filter (fun r => annSet r = A) =
        (M.recs j).filter (fun r => annSet r = A) := by
    ext r
    simp only [mem_filter]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2 ▸ hA⟩, h.2⟩⟩
  rw [hfib]
  have hinner : ∑ r ∈ (M.recs j).filter (fun r => annSet r = A),
      M.recordProb r * postEnt M (annSet r) j g =
      (∑ r ∈ (M.recs j).filter (fun r => annSet r = A), M.recordProb r) * postEnt M A j g := by
    rw [sum_mul]
    refine sum_congr rfl fun r hr => ?_
    rw [(mem_filter.mp hr).2]
  rw [hinner, ClockData.margLaw_eq hM j A, hmarg A hA, hent A hA]

end ClockN10

end CritFPTAS.SCN10
