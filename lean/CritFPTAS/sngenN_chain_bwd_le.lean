import CritFPTAS.SCGenADLDefs
import Mathlib.Algebra.BigOperators.Fin

/-!
# sngen node `chain_bwd_le` (ADL-CHAIN-BWD, v1 helper)

Obligation `sngen`, generic node **ADL** (merge M-16); node file of the v1 template
`SCGenADL.lean:98` (`CritFPTAS.SCGen.chain_bwd_le`).  Design log: `reports/SCGEN-design.md` §12.

Source (quoted, `proof/geometry.md` §3 via the template docstring): "and in reverse order the input
bound is `C d^{−γ s_previous}`": a chain `ℓ₀ → ℓ₁ → ⋯ → ℓ_{n−1} → y` with source measures `ν_k`,
each step bounded by `a_k` after integrating its source label, has mass at most `∏_k a_k`.

Proof: induction on `n` generalizing `y, B, ν, a`, peeling the **last** label: split
`ℓ : Fin (n+1) → Λ` as `Fin.snoc ℓ' z` (`Fin.snocEquiv`, `Fintype.sum_prod_type`), split the
product by `Fin.prod_univ_castSucc`; the first `n` factors are the chain of length `n` ending at
`z` (`Fin.snoc_castSucc`, `Fin.succ_castSucc`), bounded by the induction hypothesis uniformly in
`z`; the last factor is `ν_n(z) B_n(z, y)` (`Fin.snoc_last`, `Fin.succ_last`), and its `z`-sum is at
most `a_n` by `ha`.  `0 ≤ a_k` follows from `ha k y` (the label `y : Λ` makes `Λ` nonempty).

Reused: Mathlib `Fin.snocEquiv`, `Equiv.sum_comp`, `Fintype.sum_prod_type`,
`Fin.prod_univ_castSucc`, `Fin.snoc_castSucc`, `Fin.snoc_last`, `Fin.succ_castSucc`,
`Fin.succ_last`, `Finset.sum_mul`, `Finset.prod_nonneg`; the step pattern of
`CritFPTAS.SCProbKernel.ex_eq_sum` (`(Fin.consEquiv _).sum_comp`, `Fintype.sum_prod_type`).
Fully proved; standard axioms only.
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace CritFPTAS.SCGen.N

open Finset

variable {ι Λ : Type*} [Fintype ι] [DecidableEq ι] [Fintype Λ] [DecidableEq Λ]

/-- Nonnegativity of the bound `a k`: it dominates a sum of nonnegative terms. -/
private theorem chain_bwd_le_a_nonneg {n : ℕ} (y : Λ) (B : Fin n → Λ → Λ → ℝ)
    (ν : Fin n → Λ → ℝ) (hB : ∀ k ℓ ℓ', 0 ≤ B k ℓ ℓ') (hν : ∀ k ℓ, 0 ≤ ν k ℓ) (a : Fin n → ℝ)
    (ha : ∀ k ℓ', ∑ ℓ, ν k ℓ * B k ℓ ℓ' ≤ a k) (k : Fin n) : 0 ≤ a k :=
  le_trans (Finset.sum_nonneg fun ℓ _ => mul_nonneg (hν k ℓ) (hB k ℓ y)) (ha k y)

/-- **ADL-CHAIN-BWD** (v1 helper; geometry §3 "and in reverse order the input bound is
`C d^{−γ s_previous}`"): a chain `ℓ₀ → ℓ₁ → ⋯ → ℓ_{n−1} → y` with source measures `ν_k`, each
step bounded by `a_k` after integrating its source label, has mass at most `∏_k a_k`. -/
theorem chain_bwd_le {n : ℕ} (y : Λ) (B : Fin n → Λ → Λ → ℝ) (ν : Fin n → Λ → ℝ)
    (hB : ∀ k ℓ ℓ', 0 ≤ B k ℓ ℓ') (hν : ∀ k ℓ, 0 ≤ ν k ℓ) (a : Fin n → ℝ)
    (ha : ∀ k ℓ', ∑ ℓ, ν k ℓ * B k ℓ ℓ' ≤ a k) :
    ∑ ℓ : Fin n → Λ,
        ∏ k, ν k (ℓ k) * B k (ℓ k) ((Fin.snoc ℓ y : Fin (n + 1) → Λ) (Fin.succ k)) ≤
      ∏ k, a k := by
  induction n generalizing y with
  | zero => simp
  | succ n ih =>
    -- split off the last label `z = ℓ (Fin.last n)`
    rw [← (Fin.snocEquiv fun _ : Fin (n + 1) => Λ).sum_comp, Fintype.sum_prod_type]
    -- the chain of length `n` ending at `z`
    have hstep : ∀ z : Λ, ∀ ℓ' : Fin n → Λ,
        (∏ k : Fin (n + 1),
            ν k ((Fin.snocEquiv fun _ : Fin (n + 1) => Λ) (z, ℓ') k) *
              B k ((Fin.snocEquiv fun _ : Fin (n + 1) => Λ) (z, ℓ') k)
                ((Fin.snoc ((Fin.snocEquiv fun _ : Fin (n + 1) => Λ) (z, ℓ')) y :
                    Fin (n + 2) → Λ) (Fin.succ k))) =
          (∏ k : Fin n, ν (Fin.castSucc k) (ℓ' k) *
              B (Fin.castSucc k) (ℓ' k) ((Fin.snoc ℓ' z : Fin (n + 1) → Λ) (Fin.succ k))) *
            (ν (Fin.last n) z * B (Fin.last n) z y) := by
      intro z ℓ'
      rw [Fin.prod_univ_castSucc]
      congr 1
      · refine Finset.prod_congr rfl fun k _ => ?_
        rw [Fin.succ_castSucc, Fin.snoc_castSucc]
        simp only [Fin.snocEquiv_apply, Fin.snoc_castSucc]
      · rw [Fin.succ_last, Fin.snoc_last]
        simp only [Fin.snocEquiv_apply, Fin.snoc_last]
    simp_rw [hstep]
    -- bound the inner chain by the induction hypothesis, uniformly in `z`
    have hIH : ∀ z : Λ,
        ∑ ℓ' : Fin n → Λ,
            (∏ k : Fin n, ν (Fin.castSucc k) (ℓ' k) *
                B (Fin.castSucc k) (ℓ' k) ((Fin.snoc ℓ' z : Fin (n + 1) → Λ) (Fin.succ k))) ≤
          ∏ k : Fin n, a (Fin.castSucc k) :=
      fun z => ih z (fun k => B (Fin.castSucc k)) (fun k => ν (Fin.castSucc k))
        (fun k => hB _) (fun k => hν _) (fun k => a (Fin.castSucc k)) (fun k => ha _)
    have hlast_nn : ∀ z : Λ, 0 ≤ ν (Fin.last n) z * B (Fin.last n) z y :=
      fun z => mul_nonneg (hν _ _) (hB _ _ _)
    have hprod_nn : 0 ≤ ∏ k : Fin n, a (Fin.castSucc k) :=
      Finset.prod_nonneg fun k _ => chain_bwd_le_a_nonneg y B ν hB hν a ha _
    calc ∑ z : Λ, ∑ ℓ' : Fin n → Λ,
            (∏ k : Fin n, ν (Fin.castSucc k) (ℓ' k) *
                B (Fin.castSucc k) (ℓ' k) ((Fin.snoc ℓ' z : Fin (n + 1) → Λ) (Fin.succ k))) *
              (ν (Fin.last n) z * B (Fin.last n) z y)
        = ∑ z : Λ, (∑ ℓ' : Fin n → Λ,
            (∏ k : Fin n, ν (Fin.castSucc k) (ℓ' k) *
                B (Fin.castSucc k) (ℓ' k) ((Fin.snoc ℓ' z : Fin (n + 1) → Λ) (Fin.succ k)))) *
              (ν (Fin.last n) z * B (Fin.last n) z y) := by
          simp_rw [Finset.sum_mul]
      _ ≤ ∑ z : Λ, (∏ k : Fin n, a (Fin.castSucc k)) *
              (ν (Fin.last n) z * B (Fin.last n) z y) :=
          Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_right (hIH z) (hlast_nn z)
      _ = (∏ k : Fin n, a (Fin.castSucc k)) *
              ∑ z : Λ, ν (Fin.last n) z * B (Fin.last n) z y := by
          rw [Finset.mul_sum]
      _ ≤ (∏ k : Fin n, a (Fin.castSucc k)) * a (Fin.last n) :=
          mul_le_mul_of_nonneg_left (ha (Fin.last n) y) hprod_nn
      _ = ∏ k : Fin (n + 1), a k := (Fin.prod_univ_castSucc a).symm

/-- The same statement under the name requested by the prover task (`chain_bwd_le_proof`); its
type is verbatim the frozen statement of `CritFPTAS.SCGen.chain_bwd_le`. -/
theorem chain_bwd_le_proof {n : ℕ} (y : Λ) (B : Fin n → Λ → Λ → ℝ) (ν : Fin n → Λ → ℝ)
    (hB : ∀ k ℓ ℓ', 0 ≤ B k ℓ ℓ') (hν : ∀ k ℓ, 0 ≤ ν k ℓ) (a : Fin n → ℝ)
    (ha : ∀ k ℓ', ∑ ℓ, ν k ℓ * B k ℓ ℓ' ≤ a k) :
    ∑ ℓ : Fin n → Λ,
        ∏ k, ν k (ℓ k) * B k (ℓ k) ((Fin.snoc ℓ y : Fin (n + 1) → Λ) (Fin.succ k)) ≤
      ∏ k, a k :=
  chain_bwd_le y B ν hB hν a ha

end CritFPTAS.SCGen.N
