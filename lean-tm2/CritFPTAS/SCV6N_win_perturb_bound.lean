import CritFPTAS.SCV6Defs

/-!
# SC-V6 node `win_perturb_bound`: window product norm and perturbation bound (`proof/pivots.md:78`)
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace CritFPTAS
namespace SCV6
namespace N

open Finset AH

private lemma prod_sub_prod_norm_le :
    ∀ (n : ℕ) (M ε : ℝ), 1 ≤ M → 0 ≤ ε →
      ∀ (u v : Fin n → ℂ), (∀ r, ‖u r‖ ≤ M) → (∀ r, ‖v r‖ ≤ M) → (∀ r, ‖u r - v r‖ ≤ ε) →
        ‖∏ r : Fin n, u r - ∏ r : Fin n, v r‖ ≤ (n : ℝ) * M ^ (n - 1) * ε
  | 0, _, _, _, _, _, _, _, _, _ => by simp
  | n + 1, M, ε, hM1, hε, u, v, hu, hv, huv => by
    have hM0 : 0 ≤ M := by linarith
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
    have hsplit : u 0 * (∏ r : Fin n, u r.succ) - v 0 * (∏ r : Fin n, v r.succ) =
        (u 0 - v 0) * (∏ r : Fin n, u r.succ) +
        v 0 * (∏ r : Fin n, u r.succ - ∏ r : Fin n, v r.succ) := by ring
    rw [hsplit]
    have hpu : ‖∏ r : Fin n, u r.succ‖ ≤ M ^ n := by
      rw [norm_prod]
      calc ∏ r : Fin n, ‖u r.succ‖ ≤ ∏ _r : Fin n, M :=
            Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun r _ => hu r.succ)
        _ = M ^ n := by simp
    have hih := prod_sub_prod_norm_le n M ε hM1 hε (fun r => u r.succ) (fun r => v r.succ)
      (fun r => hu r.succ) (fun r => hv r.succ) (fun r => huv r.succ)
    have h1 : ‖(u 0 - v 0) * ∏ r : Fin n, u r.succ‖ ≤ ε * M ^ n := by
      rw [norm_mul]
      exact mul_le_mul (huv 0) hpu (norm_nonneg _) hε
    have h2 : ‖v 0 * (∏ r : Fin n, u r.succ - ∏ r : Fin n, v r.succ)‖ ≤
        M * ((n : ℝ) * M ^ (n - 1) * ε) := by
      rw [norm_mul]
      exact mul_le_mul (hv 0) hih (norm_nonneg _) hM0
    have h3 : M * ((n : ℝ) * M ^ (n - 1) * ε) ≤ (n : ℝ) * M ^ n * ε := by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp
      · have hpow : M * M ^ (n - 1) = M ^ n := by
          rw [← pow_succ', Nat.sub_add_cancel hn]
        exact le_of_eq (calc M * ((n : ℝ) * M ^ (n - 1) * ε)
            = (n : ℝ) * (M * M ^ (n - 1)) * ε := by ring
          _ = (n : ℝ) * M ^ n * ε := by rw [hpow])
    calc ‖(u 0 - v 0) * (∏ r : Fin n, u r.succ) +
            v 0 * (∏ r : Fin n, u r.succ - ∏ r : Fin n, v r.succ)‖
        ≤ ‖(u 0 - v 0) * ∏ r : Fin n, u r.succ‖ +
            ‖v 0 * (∏ r : Fin n, u r.succ - ∏ r : Fin n, v r.succ)‖ := norm_add_le _ _
      _ ≤ ε * M ^ n + (n : ℝ) * M ^ n * ε := add_le_add h1 (h2.trans h3)
      _ = ((n + 1 : ℕ) : ℝ) * M ^ ((n + 1) - 1) * ε := by push_cast; ring

/-- Window product norm and perturbation bound `|∏ x_r − ∏ b_r| ≤ R(1+ε)^{R−1}ε` (`proof/pivots.md:78`). -/
theorem win_perturb_bound_proof : WinPerturbBoundStmt := by
  intro R _hR ε hε x b hxb
  have hb1 : ∀ r : Fin R, ‖AH.b2c (b r)‖ ≤ 1 := fun r => by
    cases b r <;> simp [AH.b2c]
  have hx1 : ∀ r : Fin R, ‖x r‖ ≤ 1 + ε := fun r => by
    have h := norm_add_le (x r - AH.b2c (b r)) (AH.b2c (b r))
    rw [sub_add_cancel] at h
    linarith [hxb r, hb1 r]
  have hbM : ∀ r : Fin R, ‖AH.b2c (b r)‖ ≤ 1 + ε := fun r => by linarith [hb1 r]
  refine ⟨?_, prod_sub_prod_norm_le R (1 + ε) ε (by linarith) hε x (fun r => AH.b2c (b r))
    hx1 hbM hxb⟩
  rw [norm_prod]
  calc ∏ r : Fin R, ‖x r‖ ≤ ∏ _r : Fin R, (1 + ε) :=
        Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun r _ => hx1 r)
    _ = (1 + ε) ^ R := by simp

end N
end SCV6
end CritFPTAS
