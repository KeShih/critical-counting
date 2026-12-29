import CritFPTAS.SCB25Defs

/-!
# SC-B25 node `b28_of_b27_atomic` (`proof/combination.md:78`; ported from `Probe2A6A4B28.lean` sha256 `08c8f05d…`)
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.SCB25

open Finset

private theorem bj_le_dq {𝒞 : Type*} [DecidableEq 𝒞] (d : ℕ) (Its Rem : Finset 𝒞)
    (hRem : Rem ⊆ Its) (S : 𝒞 → Finset ℕ) (v : 𝒞 → ℝ) (hv : ∀ C ∈ Its, 0 ≤ v C)
    (last : 𝒞 → ℕ) (hlast : ∀ C ∈ Rem, last C ∈ S C) (lrem : 𝒞 → Fin d → ℂ)
    (henv : ∀ C ∈ Rem, ∑ x, ‖lrem C x‖ ≤ v C) (j : ℕ) :
    Bjs d Rem last lrem j ≤ d * load Its S v j := by
  unfold Bjs load lcoef
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg d)
  calc ∑ x : Fin d, ‖∑ C ∈ Rem.filter (fun C => last C = j), lrem C x‖
      ≤ ∑ x : Fin d, ∑ C ∈ Rem.filter (fun C => last C = j), ‖lrem C x‖ :=
        sum_le_sum fun x _ => norm_sum_le _ _
    _ = ∑ C ∈ Rem.filter (fun C => last C = j), ∑ x : Fin d, ‖lrem C x‖ := sum_comm
    _ ≤ ∑ C ∈ Rem.filter (fun C => last C = j), v C :=
        sum_le_sum fun C hC => henv C (mem_filter.1 hC).1
    _ ≤ ∑ C ∈ Its.filter (fun C => j ∈ S C), v C := by
        refine sum_le_sum_of_subset_of_nonneg (fun C hC => ?_) fun C hC _ => hv C
          (mem_filter.1 hC).1
        obtain ⟨hCR, hCj⟩ := mem_filter.1 hC
        exact mem_filter.2 ⟨hRem hCR, hCj ▸ hlast C hCR⟩

/-- Proof of node `b28_of_b27_atomic` (`proof/combination.md:78`). -/
theorem b28_of_b27_atomic_proof {𝒞 𝒯 : Type*} [DecidableEq 𝒞] (d : ℕ) (Its Rem : Finset 𝒞)
    (hRem : Rem ⊆ Its) (S : 𝒞 → Finset ℕ) (v : 𝒞 → ℝ) (hv : ∀ C ∈ Its, 0 ≤ v C)
    (last : 𝒞 → ℕ) (hlast : ∀ C ∈ Rem, last C ∈ S C) (Tm Trem : 𝒞 → Finset 𝒯)
    (hsub : ∀ C, Trem C ⊆ Tm C) (τv : 𝒯 → Fin d → ℂ)
    (henv : ∀ C ∈ Rem, ∑ x : Fin d, ∑ τ ∈ Tm C, ‖τv τ x‖ ≤ v C)
    (Sites : Finset ℕ) (hS : ∀ C ∈ Its, S C ⊆ Sites) {ξ E : ℝ}
    (hB27 : ∑ i ∈ Sites, load Its S v i ^ 2 ≤ ξ * E) (T : Finset ℕ) :
    ∑ j ∈ T, Bjs d Rem last (fun C x => ∑ τ ∈ Trem C, τv τ x) j ^ 2 ≤
      (d : ℝ) ^ 2 * (ξ * E) := by
  have henv' : ∀ C ∈ Rem, ∑ x : Fin d, ‖∑ τ ∈ Trem C, τv τ x‖ ≤ v C := fun C hC =>
    le_trans (sum_le_sum fun x _ => (norm_sum_le _ _).trans
      (sum_le_sum_of_subset_of_nonneg (hsub C) fun _ _ _ => norm_nonneg _)) (henv C hC)
  have h1 : ∀ j, Bjs d Rem last (fun C x => ∑ τ ∈ Trem C, τv τ x) j ^ 2 ≤
      (d : ℝ) ^ 2 * load Its S v j ^ 2 := fun j => by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (Bjs_nonneg _ _ _ _ _)
      (bj_le_dq d Its Rem hRem S v hv last hlast _ henv' j) 2
  have h2 : ∑ j ∈ T, load Its S v j ^ 2 ≤ ∑ i ∈ Sites, load Its S v i ^ 2 := by
    rw [← sum_filter_add_sum_filter_not T (fun j => j ∈ Sites)]
    have h0 : ∑ j ∈ T.filter (fun j => j ∉ Sites), load Its S v j ^ 2 = 0 :=
      sum_eq_zero fun j hj => by
        rw [load_eq_zero_of_not_mem Its S v Sites hS (mem_filter.1 hj).2]; ring
    rw [h0, add_zero]
    exact sum_le_sum_of_subset_of_nonneg (fun j hj => (mem_filter.1 hj).2)
      fun _ _ _ => sq_nonneg _
  calc ∑ j ∈ T, Bjs d Rem last (fun C x => ∑ τ ∈ Trem C, τv τ x) j ^ 2
      ≤ ∑ j ∈ T, (d : ℝ) ^ 2 * load Its S v j ^ 2 := sum_le_sum fun j _ => h1 j
    _ = (d : ℝ) ^ 2 * ∑ j ∈ T, load Its S v j ^ 2 := by rw [mul_sum]
    _ ≤ (d : ℝ) ^ 2 * ∑ i ∈ Sites, load Its S v i ^ 2 :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ ≤ (d : ℝ) ^ 2 * (ξ * E) := mul_le_mul_of_nonneg_left hB27 (by positivity)

end CritFPTAS.SCB25
