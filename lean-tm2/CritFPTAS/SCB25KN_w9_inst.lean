import CritFPTAS.SCB25KDefs

/-!
# SC-B25 K-layer node `w9_inst` (`combination.md:110`; SC-WORDS `w9_witness`)
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.SCB25

open Finset Real

/-- Proof of node `w9_inst` (`combination.md:110`). -/
theorem w9_inst_proof (hW9 : W9WitnessIface) {B0 ρ : ℝ} (hB0 : 0 ≤ B0) (hρ : 0 ≤ ρ) (cW g : ℕ)
    (Pi : Finset ℕ) {Dec : Type} [Fintype Dec] (wtD : Dec → ℝ) (kD rD : Dec → ℕ)
    (wcode : Dec → List ℕ)
    (hwt : ∀ D, wtD D ≤ B0 ^ (1 + kD D) * ρ ^ kD D)
    (hrD : ∀ D, rD D ≤ cW * (1 + kD D))
    (hcode : ∀ D, wcode D ∈ SC.Words.witnessLists g Pi (rD D))
    (hinj : ∀ D D', kD D = kD D' → rD D = rD D' → wcode D = wcode D' → D = D') :
    ∀ k r, ∑ D ∈ Finset.univ.filter (fun D => kD D = k ∧ rD D = r), wtD D ≤
      B0 ^ (1 + k) * ρ ^ k * ((SC.Words.witnessLists g Pi r).ncard : ℝ) := by
  classical
  intro k r
  set F := Finset.univ.filter (fun D => kD D = k ∧ rD D = r) with hF
  have hc0 : 0 ≤ B0 ^ (1 + k) * ρ ^ k := by positivity
  rcases F.eq_empty_or_nonempty with hE | ⟨D₀, hD₀⟩
  · rw [hE, Finset.sum_empty]
    exact mul_nonneg hc0 (Nat.cast_nonneg _)
  · have hD₀' := (Finset.mem_filter.1 hD₀).2
    have hrk : r ≤ cW * (1 + k) := by rw [← hD₀'.1, ← hD₀'.2]; exact hrD D₀
    obtain ⟨C, -, hC⟩ := hW9 (η := 1) one_pos cW
    have hfin := (hC g Pi k r hrk).1
    have hsum : ∑ D ∈ F, wtD D ≤ (F.card : ℝ) * (B0 ^ (1 + k) * ρ ^ k) := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_le_sum fun D hD => ?_
      have := (Finset.mem_filter.1 hD).2
      rw [← this.1]
      exact hwt D
    have hinjOn : Set.InjOn wcode (F : Set Dec) := by
      intro D hD D' hD' he
      have h1 := (Finset.mem_filter.1 hD).2
      have h2 := (Finset.mem_filter.1 hD').2
      exact hinj D D' (h1.1.trans h2.1.symm) (h1.2.trans h2.2.symm) he
    have hsub : ((F.image wcode : Finset (List ℕ)) : Set (List ℕ)) ⊆
        SC.Words.witnessLists g Pi r := by
      intro l hl
      obtain ⟨D, hD, rfl⟩ := Finset.mem_image.1 hl
      have := (Finset.mem_filter.1 hD).2
      rw [← this.2]
      exact hcode D
    have hcard : (F.card : ℝ) ≤ ((SC.Words.witnessLists g Pi r).ncard : ℝ) := by
      have h1 : (F.image wcode).card = F.card := Finset.card_image_of_injOn hinjOn
      have h2 := Set.ncard_le_ncard hsub hfin
      rw [Set.ncard_coe_finset, h1] at h2
      exact_mod_cast h2
    calc ∑ D ∈ F, wtD D ≤ (F.card : ℝ) * (B0 ^ (1 + k) * ρ ^ k) := hsum
      _ ≤ ((SC.Words.witnessLists g Pi r).ncard : ℝ) * (B0 ^ (1 + k) * ρ ^ k) :=
          mul_le_mul_of_nonneg_right hcard hc0
      _ = B0 ^ (1 + k) * ρ ^ k * ((SC.Words.witnessLists g Pi r).ncard : ℝ) := by ring

end CritFPTAS.SCB25
