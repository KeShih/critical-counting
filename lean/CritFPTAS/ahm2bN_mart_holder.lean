import CritFPTAS.AHRDMart

/-!
# ahm2b node `mart_holder` (MART-H): the instance map to the canonical SCPROB MART-H

Frozen statement: `AHRDNodes.lean:73` (`CritFPTAS.AH.mart_holder`, unchanged since v0); design
report `formalization/reports/AHM2-design.md` §10.2 (MART decision) and §11.

`may_assume`: **`CritFPTAS.SCProb.mart_seq_holder`** — a frozen statement of the parallel workstream
`snprob` (`SCProbNodes.lean:108`, sha256 of `SCProbNodes.lean` `5fae0e83…2b3e`), taken as the
explicit hypothesis `H_mart_seq_holder` and discharged in `ahm2bFinal.lean` by
`SCProb.mart_seq_holder` (coordinator decision 2026-12-23; no second MART proof in this workstream).
-/

namespace CritFPTAS.AH.N

open Finset

theorem mart_holder {α : Type*} [Fintype α]
    (H_mart_seq_holder : ∀ {n : ℕ} (κ : Fin n → (Fin n → α) → α → ℝ), (∀ j ω a, 0 ≤ κ j ω a) →
      (∀ j ω ω', (∀ i, i < j → ω i = ω' i) → κ j ω = κ j ω') →
      ∀ (Y A : Fin n → (Fin n → α) → ℝ), (∀ j ω, 0 ≤ Y j ω) →
      (∀ j ω ω', (∀ i, i ≤ j → ω i = ω' i) → Y j ω = Y j ω') →
      (∀ j ω ω', (∀ i, i < j → ω i = ω' i) → A j ω = A j ω') →
      (∀ j ω, ∑ a, κ j ω a * Y j (Function.update ω j a) ≤ Real.exp (A j ω)) →
      ∀ (Vf : (Fin n → α) → ℝ), (∀ ω, 0 ≤ Vf ω) → ∀ {r : ℝ}, 1 < r →
      ∑ ω, (∏ j, κ j ω (ω j)) * (Vf ω * ∏ j, Y j ω ^ (1 / r)) ≤
        (∑ ω, (∏ j, κ j ω (ω j)) * (Vf ω ^ (r / (r - 1)) *
          Real.exp (r / (r - 1) / r * ∑ j, A j ω))) ^ ((r - 1) / r))
    {n : ℕ} (K : SeqKer α n) (Y A : Fin n → (Fin n → α) → ℝ)
    (hY0 : ∀ j ω, 0 ≤ Y j ω)
    (hYp : ∀ j ω ω', (∀ i, i ≤ j → ω i = ω' i) → Y j ω = Y j ω')
    (hAp : ∀ j ω ω', (∀ i, i < j → ω i = ω' i) → A j ω = A j ω')
    (hstep : ∀ j ω, ∑ a, K.κ j ω a * Y j (Function.update ω j a) ≤ Real.exp (A j ω))
    (Vf : (Fin n → α) → ℝ) (hV : ∀ ω, 0 ≤ Vf ω) {r : ℝ} (hr : 1 < r) :
    ∑ ω, K.law ω * (Vf ω * ∏ j, Y j ω ^ (1 / r)) ≤
      (∑ ω, K.law ω * (Vf ω ^ (r / (r - 1)) *
        Real.exp (r / (r - 1) / r * ∑ j, A j ω))) ^ ((r - 1) / r) :=
  H_mart_seq_holder K.κ K.nonneg K.past Y A hY0 hYp hAp hstep Vf hV hr

end CritFPTAS.AH.N
