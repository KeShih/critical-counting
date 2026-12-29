import CritFPTAS.SCGenADLDefs
import Mathlib.Algebra.BigOperators.Fin

/-!
# SCGEN node `chain_fwd_le` (ADL v1 helper, one oriented chain)

Obligation `sngen`, generic shared node **ADL** = merge M-16, v1 helper **ADL-CHAIN-FWD**.
Frozen statement: `CritFPTAS.SCGen.chain_fwd_le` in the template `SCGenADL.lean` (v1).  This file
proves it, verbatim, as `CritFPTAS.SCGen.N.chain_fwd_le` (node-file convention of
`SCGEN-design.md` §12.2, used by the assembly `sngenFinal`) and re-exports it, verbatim, as
`CritFPTAS.SCGen.N.chain_fwd_le_proof` (the name of the round-1 prover task).  No `may_assume`.
Design log: `reports/SCGEN-design.md`.

Source (quoted, `proof/geometry.md` §3): "For fixed previous label the cost of summing the next
label is `C d^{−γ r_next}`".

Proof: induction on the chain length `n` (generalizing the start label `x`).  The step splits the
label tuple as `Fin.cons ℓ₀ u` (`Fin.consEquiv`, the pattern of `CritFPTAS.SCProbKernel.ex_eq_sum`),
peels the first factor (`Fin.prod_univ_succ`), applies the induction hypothesis to the shifted
chain started at `ℓ₀` (the bound is uniform in `ℓ₀`), and closes with the first step's bound.

Reused: Mathlib `Fin.consEquiv`, `Equiv.sum_comp`, `Fintype.sum_prod_type`, `Fin.prod_univ_succ`,
`Fin.cons_zero`, `Fin.cons_succ`, `Fin.succ_castSucc`, `Finset.mul_sum`, `Finset.sum_mul`.
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace CritFPTAS.SCGen.N

open Finset

variable {ι Λ : Type*} [Fintype ι] [DecidableEq ι] [Fintype Λ] [DecidableEq Λ]

/-- **ADL-CHAIN-FWD** (v1 helper; geometry §3 "For fixed previous label the cost of summing the
next label is `C d^{−γ r_next}`"): a chain `x → ℓ₀ → ℓ₁ → ⋯ → ℓ_{n−1}` with kernels `B_k` and
target measures `ν_k`, each step bounded by `b_k` after integrating its target label, has mass at
most `∏_k b_k`. -/
theorem chain_fwd_le {n : ℕ} (x : Λ) (B : Fin n → Λ → Λ → ℝ) (ν : Fin n → Λ → ℝ)
    (hB : ∀ k ℓ ℓ', 0 ≤ B k ℓ ℓ') (hν : ∀ k ℓ, 0 ≤ ν k ℓ) (b : Fin n → ℝ)
    (hb : ∀ k ℓ, ∑ ℓ', B k ℓ ℓ' * ν k ℓ' ≤ b k) :
    ∑ ℓ : Fin n → Λ,
        ∏ k, B k ((Fin.cons x ℓ : Fin (n + 1) → Λ) (Fin.castSucc k)) (ℓ k) * ν k (ℓ k) ≤
      ∏ k, b k := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    have hb0 : ∀ k, 0 ≤ b k := fun k =>
      le_trans (sum_nonneg fun ℓ' _ => mul_nonneg (hB k x ℓ') (hν k ℓ')) (hb k x)
    rw [← (Fin.consEquiv fun _ : Fin (n + 1) => Λ).sum_comp, Fintype.sum_prod_type]
    -- peel the first step
    have hstep : ∀ a : Λ,
        ∑ u : Fin n → Λ, ∏ k : Fin (n + 1),
            B k ((Fin.cons x ((Fin.consEquiv fun _ : Fin (n + 1) => Λ) (a, u)) :
              Fin (n + 2) → Λ) (Fin.castSucc k))
              (((Fin.consEquiv fun _ : Fin (n + 1) => Λ) (a, u)) k) *
            ν k (((Fin.consEquiv fun _ : Fin (n + 1) => Λ) (a, u)) k) =
          (B 0 x a * ν 0 a) *
            ∑ u : Fin n → Λ, ∏ k : Fin n,
              B k.succ ((Fin.cons a u : Fin (n + 1) → Λ) (Fin.castSucc k)) (u k) *
                ν k.succ (u k) := by
      intro a
      rw [mul_sum]
      refine sum_congr rfl fun u _ => ?_
      rw [Fin.prod_univ_succ]
      simp only [Fin.consEquiv_apply, Fin.castSucc_zero, Fin.cons_zero, ← Fin.succ_castSucc,
        Fin.cons_succ]
    simp only [hstep]
    have hih : ∀ a : Λ,
        ∑ u : Fin n → Λ, ∏ k : Fin n,
            B k.succ ((Fin.cons a u : Fin (n + 1) → Λ) (Fin.castSucc k)) (u k) * ν k.succ (u k) ≤
          ∏ k : Fin n, b k.succ :=
      fun a => ih a (fun k => B k.succ) (fun k => ν k.succ) (fun k => hB k.succ)
        (fun k => hν k.succ) (fun k => b k.succ) (fun k => hb k.succ)
    calc ∑ a : Λ, (B 0 x a * ν 0 a) *
            ∑ u : Fin n → Λ, ∏ k : Fin n,
              B k.succ ((Fin.cons a u : Fin (n + 1) → Λ) (Fin.castSucc k)) (u k) * ν k.succ (u k)
        ≤ ∑ a : Λ, (B 0 x a * ν 0 a) * ∏ k : Fin n, b k.succ :=
          sum_le_sum fun a _ =>
            mul_le_mul_of_nonneg_left (hih a) (mul_nonneg (hB 0 x a) (hν 0 a))
      _ = (∑ a : Λ, B 0 x a * ν 0 a) * ∏ k : Fin n, b k.succ := by rw [sum_mul]
      _ ≤ b 0 * ∏ k : Fin n, b k.succ :=
          mul_le_mul_of_nonneg_right (hb 0 x) (prod_nonneg fun k _ => hb0 k.succ)
      _ = ∏ k, b k := (Fin.prod_univ_succ b).symm

/-- **ADL-CHAIN-FWD** (the frozen statement `chain_fwd_le`, verbatim, under the name requested by
the round-1 prover task; alias of `N.chain_fwd_le`): geometry §3 "For fixed previous label
the cost of summing the next label is `C d^{−γ r_next}`". -/
theorem chain_fwd_le_proof {n : ℕ} (x : Λ) (B : Fin n → Λ → Λ → ℝ) (ν : Fin n → Λ → ℝ)
    (hB : ∀ k ℓ ℓ', 0 ≤ B k ℓ ℓ') (hν : ∀ k ℓ, 0 ≤ ν k ℓ) (b : Fin n → ℝ)
    (hb : ∀ k ℓ, ∑ ℓ', B k ℓ ℓ' * ν k ℓ' ≤ b k) :
    ∑ ℓ : Fin n → Λ,
        ∏ k, B k ((Fin.cons x ℓ : Fin (n + 1) → Λ) (Fin.castSucc k)) (ℓ k) * ν k (ℓ k) ≤
      ∏ k, b k :=
  chain_fwd_le x B ν hB hν b hb

end CritFPTAS.SCGen.N
