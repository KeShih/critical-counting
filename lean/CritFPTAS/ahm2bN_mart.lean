import CritFPTAS.AHRDMart

/-!
# ahm2b node `mart` (MART): the instance map to the canonical SCPROB MART

Frozen statement: `AHRDNodes.lean:60` (`CritFPTAS.AH.mart`, unchanged since v0); design report
`formalization/reports/AHM2-design.md` §10.2 (MART decision) and §11.

`may_assume`: **`CritFPTAS.SCProb.mart_seq`** — a frozen statement of the parallel workstream
`snprob` (`SCProbNodes.lean:95`, sha256 of `SCProbNodes.lean` `5fae0e83…2b3e`), the canonical MART on
finite sequential experiments (coordinator decision 2026-12-23: "the canonical martingale lemma
MART/AZUMA-W is the one in the parallel workstream snprob … derive AH.mart / mart_holder from the
SCProb one through a short instance map").  It is taken here as the explicit hypothesis
`H_mart_seq` (its statement mentions no SCProb definition), and discharged in `ahm2bFinal.lean` by
`SCProb.mart_seq` from `CritFPTAS.snprobFinal` (or the root, once SCPROB is spliced).  No second MART
proof is kept in this workstream.

Proof: `SeqKer.law ω` unfolds to `∏ j, K.κ j ω (ω j)`; `K.sum_le_one` is not used.
-/

namespace CritFPTAS.AH.N

open Finset

theorem mart {α : Type*} [Fintype α]
    (H_mart_seq : ∀ {n : ℕ} (κ : Fin n → (Fin n → α) → α → ℝ), (∀ j ω a, 0 ≤ κ j ω a) →
      (∀ j ω ω', (∀ i, i < j → ω i = ω' i) → κ j ω = κ j ω') →
      ∀ (Y A : Fin n → (Fin n → α) → ℝ), (∀ j ω, 0 ≤ Y j ω) →
      (∀ j ω ω', (∀ i, i ≤ j → ω i = ω' i) → Y j ω = Y j ω') →
      (∀ j ω ω', (∀ i, i < j → ω i = ω' i) → A j ω = A j ω') →
      (∀ j ω, ∑ a, κ j ω a * Y j (Function.update ω j a) ≤ Real.exp (A j ω)) →
      ∑ ω, (∏ j, κ j ω (ω j)) * ∏ j, (Y j ω * Real.exp (-A j ω)) ≤ 1)
    {n : ℕ} (K : SeqKer α n) (Y A : Fin n → (Fin n → α) → ℝ)
    (hY0 : ∀ j ω, 0 ≤ Y j ω)
    (hYp : ∀ j ω ω', (∀ i, i ≤ j → ω i = ω' i) → Y j ω = Y j ω')
    (hAp : ∀ j ω ω', (∀ i, i < j → ω i = ω' i) → A j ω = A j ω')
    (hstep : ∀ j ω, ∑ a, K.κ j ω a * Y j (Function.update ω j a) ≤ Real.exp (A j ω)) :
    ∑ ω, K.law ω * ∏ j, (Y j ω * Real.exp (-A j ω)) ≤ 1 :=
  H_mart_seq K.κ K.nonneg K.past Y A hY0 hYp hAp hstep

end CritFPTAS.AH.N
