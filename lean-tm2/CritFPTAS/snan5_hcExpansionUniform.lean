import CritFPTAS.SCAnPoisson

/-!
# snan5: HC-EXP-UNIF (`hc_poisson_expansion_uniform`), node proof

Obligation `snan`, round 1, node 5 (design log `formalization/reports/SCAN-design.md` §11.3).
Frozen statement: `CritFPTAS/SCAnAddStmt.lean`, `CritFPTAS.SCAn.Poisson.hc_poisson_expansion_uniform`.

This file proves the node theorem `hc_poisson_expansion_uniform_node` with exactly the signature
of the plan check (`scratch/snan/PlanCheck.lean`). Its only
assumption `hUNIF` is the frozen statement HC-UNIF (`hc_poissonConst_uniform`) at the same
`𝕜, Λ, k` and universe; the assembly `snanFinal.lean` discharges it by
`hc_poissonConst_uniform Λ k`.

Source, `words.md` §2, proof of (W4): "For fixed exterior of a block solve
`Σ_{v∈B}(I−P_v)g_B = (I−P_B)h` on its conditional mean-zero space, omitting pinned sites. The
operator is positive definite there by connectivity of flips, and the bounded blocks have finitely
many possible systems."

Proof: take the uniform constant `C` of HC-UNIF. On a system with activities in `Λ` (all positive)
(i) is `poisson_inv`, (ii) is `hc_poisson_expansion`, (iii) is `norm_poissonSolve_le` with the
uniform bound on `poissonConst`, and (iv) follows from (iii) since `gExt g J` is either a value of
`g` or `0`.

Reused (all from `CritFPTAS.SCAnPoisson`, proved): `poisson_inv`, `hcWt_pos`, `hcAgree_equiv`,
`hc_conn`, `hc_poisson_expansion`, `norm_poissonSolve_le`, `gExt`. Mathlib: `norm_le_pi_norm`,
`mul_le_mul_of_nonneg_right`, `mul_nonneg`, `norm_nonneg`.
-/

universe u

namespace CritFPTAS.SCAn.Poisson

open Finset

/-- **HC-EXP-UNIF node** (may assume HC-UNIF at the same `𝕜, Λ, k` and universe). Source,
`words.md` §2: "the bounded blocks have finitely many possible systems"; `projection.md` §1.1:
"Expand it as a sum of single-site centered residuals by inverting the sum of `I−P_z` on the
conditional mean-zero space as in (W4). … This gives the required omissions and bounded linear
maps on finitely many assignments." -/
theorem hc_poisson_expansion_uniform_node {𝕜 : Type*} [RCLike 𝕜] (Λ : Finset ℝ)
    (hΛ : ∀ a ∈ Λ, 0 < a) (k : ℕ)
    (hUNIF : ∃ C : ℝ, 0 ≤ C ∧ ∀ (V : Type u) [DecidableEq V] (G : SimpleGraph V)
      [DecidableRel G.Adj] (S : Finset V) (lam : V → ℝ), S.card ≤ k → (∀ v ∈ S, lam v ∈ Λ) →
        poissonConst (𝕜 := 𝕜) (hcWt G S lam) (hcAgree G S) S ≤ C) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (V : Type u) [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (S : Finset V) (lam : V → ℝ), S.card ≤ k → (∀ v ∈ S, lam v ∈ Λ) →
      ∀ W : hcΩ G S → 𝕜, ∑ I, (hcWt G S lam I : 𝕜) * W I = 0 →
        poissonOp (hcWt G S lam) (hcAgree G S) S
            (poissonSolve (hcWt G S lam) (hcAgree G S) S W) = W ∧
        (∀ I : hcΩ G S, W I = ∑ v ∈ S, (hcD G lam v I.1 : 𝕜) *
          (gExt G (poissonSolve (hcWt G S lam) (hcAgree G S) S W) (insert v (I.1.erase v)) -
            gExt G (poissonSolve (hcWt G S lam) (hcAgree G S) S W) (I.1.erase v))) ∧
        ‖poissonSolve (hcWt G S lam) (hcAgree G S) S W‖ ≤ C * ‖W‖ ∧
        ∀ J : Finset V, ‖gExt G (poissonSolve (hcWt G S lam) (hcAgree G S) S W) J‖ ≤ C * ‖W‖ := by
  obtain ⟨C, hC0, hC⟩ := hUNIF
  refine ⟨C, hC0, ?_⟩
  intro V _ G _ S lam hk hΛS W hW
  have hlam : ∀ v ∈ S, 0 < lam v := fun v hv => hΛ _ (hΛS v hv)
  -- (iii): the solver's operator norm is bounded by the uniform constant.
  have hiii : ‖poissonSolve (hcWt G S lam) (hcAgree G S) S W‖ ≤ C * ‖W‖ :=
    (norm_poissonSolve_le _ _ _ W).trans
      (mul_le_mul_of_nonneg_right (hC V G S lam hk hΛS) (norm_nonneg _))
  refine ⟨(poisson_inv (hcWt_pos G hlam) (fun v _ => hcAgree_equiv G S v) (hc_conn G S) W hW).1,
    fun I => hc_poisson_expansion G hlam W hW I, hiii, ?_⟩
  -- (iv): `gExt g J` is a value of `g` (feasible `J`) or `0`.
  intro J
  unfold gExt
  split_ifs with hJ
  · exact (norm_le_pi_norm _ _).trans hiii
  · rw [norm_zero]
    exact mul_nonneg hC0 (norm_nonneg _)

end CritFPTAS.SCAn.Poisson
