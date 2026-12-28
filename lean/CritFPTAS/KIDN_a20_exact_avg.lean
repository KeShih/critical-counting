import CritFPTAS.KIDDefs

/-!
# Node proof `a20_exact_avg` (`KIDN_a20_exact_avg`)

Proves `KIDNodes.a20_exact_avg` verbatim (`cover.md:38–42`, `SCAnA20.lean`).
-/

noncomputable section

namespace CritFPTAS.SC.KID

open Finset
open CritFPTAS.SC.Phi

/-- Multi-tag `(A20)` grid expectation and exact arrow-count cancellation (`cover.md:38–42`, `SCAnA20.lean`). -/
theorem a20_exact_avg_proof : A20ExactStmt := by
  refine ⟨?_, ?_⟩
  · intro K hK Tag _ _ m n hmn
    have hC : 0 < SCAn.A20.a20C K.ε0 := SCAn.A20.a20C_pos hK.1.2.2.2.2
    have hprod :
        ∀ a : Tag → Fin (2 * K.M20 + 1) × Fin (2 * K.M20 + 1),
          ((∏ τ, SCAn.A20.a20Wt K.ε0 (SCAn.A20.a20C K.ε0) K.M20 (a τ) : ℝ) : ℂ) *
            ∏ τ, SCAn.A20.a20X (SCAn.A20.a20C K.ε0) K.M20 (a τ) ^ m τ *
              SCAn.A20.a20Y K.ε0 K.M20 (a τ) ^ n τ =
          ∏ τ, (SCAn.A20.a20Wt K.ε0 (SCAn.A20.a20C K.ε0) K.M20 (a τ) : ℂ) *
            (SCAn.A20.a20X (SCAn.A20.a20C K.ε0) K.M20 (a τ) ^ m τ *
              SCAn.A20.a20Y K.ε0 K.M20 (a τ) ^ n τ) := by
      intro a
      rw [Complex.ofReal_prod, ← Finset.prod_mul_distrib]
    simp_rw [hprod]
    rw [← Fintype.prod_sum (fun τ jk =>
      (SCAn.A20.a20Wt K.ε0 (SCAn.A20.a20C K.ε0) K.M20 jk : ℂ) *
        (SCAn.A20.a20X (SCAn.A20.a20C K.ε0) K.M20 jk ^ m τ *
          SCAn.A20.a20Y K.ε0 K.M20 jk ^ n τ))]
    refine Finset.prod_congr rfl fun τ _ => ?_
    have hm := SCAn.A20.a20_grid_moments K.ε0 (SCAn.A20.a20C K.ε0) hC K.M20
      (hmn τ).1 (hmn τ).2
    simpa [mul_assoc] using hm
  · intro m n
    unfold SCAn.A20.a20Mom
    by_cases hm0 : m = 0
    · simp [hm0]
    · by_cases h10 : m = 1 ∧ n = 0
      · simp [h10]
      · simp only [if_neg hm0, if_neg h10]
        have hge : 1 ≤ m + n - 1 := by omega
        have hne : ((m + n - 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        push_cast
        rw [← mul_pow, mul_inv_cancel₀ hne, one_pow]

end CritFPTAS.SC.KID
