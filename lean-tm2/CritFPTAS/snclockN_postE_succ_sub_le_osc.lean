import CritFPTAS.SCClockAPI

/-!
# snclock node `postE_succ_sub_le_osc` (DISC-OSC, posterior level; review item 5a)

Node file of the CLOCK-DISCRETE v1 plan (`reports/SCCLOCK-design.md` §10.2–10.3). The main
result `N.postE_succ_sub_le_osc` carries the frozen binders and conclusion of
`CritFPTAS.SCClock.ClockData.postE_succ_sub_le_osc` (`SCClockNodes.lean`) verbatim, followed by
the single `may_assume` hypothesis `H_hcE_disc_sub_le_osc`: the frozen statement of
`hcE_disc_sub_le_osc` with `G := M.G` and every other binder quantified (signature copied from
`scratch/snclock/PlanSigs.lean`). `N.postE_succ_sub_le_osc_proof` is the same statement under the
name requested by the prover task; the assembly (`snclockFinal.lean`, design log §10.4) uses
`N.postE_succ_sub_le_osc`.

Proof (template: `postMean_succ_sub_le`, `SCClockEst`): `postE_eq_hcE` turns both posterior
expectations into hard-core expectations on `S − N[A]` at activities `actK k`, `actK (k+1)`;
`actK_succ` writes `actK (k+1) = disc (actK k) B ε`; `unannOcc_eq` writes `Π_k` as
`∑_{z ∈ B} hcOcc (actK k) (S − N[A]) z`; then `H_hcE_disc_sub_le_osc` with `T = S − N[A]`,
`C = B` and test function `J ↦ f (A ∪ J)` (bounds from `hf` via `union_mem_indep`), and
`2|S − N[A]|ε ≤ 2|S|ε ≤ 1`.
-/

set_option linter.unusedSectionVars false

namespace CritFPTAS.SCClock.N

open Finset CritFPTAS.SCClock CritFPTAS.SCClock.ClockData

section CD

variable {V : Type*} [DecidableEq V] {M : ClockData V}

theorem postE_succ_sub_le_osc (hM : M.Valid) {A : Finset V} (hA : A ∈ indepSets M.G M.S)
    (hεn : 2 * (M.S.card : ℝ) * M.ε ≤ 1) (k : ℕ) (f : Finset V → ℝ) {lo hi : ℝ}
    (hf : ∀ I ∈ indepSets M.G M.S, lo ≤ f I ∧ f I ≤ hi)
    (H_hcE_disc_sub_le_osc : ∀ {b : V → ℝ}, (∀ v, 0 ≤ b v) → ∀ (T C : Finset V)
      (f : Finset V → ℝ) {lo hi : ℝ}, (∀ J ∈ indepSets M.G T, lo ≤ f J ∧ f J ≤ hi) → ∀ {ε : ℝ},
      0 ≤ ε → ε ≤ 1 → 2 * (T.card : ℝ) * ε ≤ 1 →
      |hcE M.G (disc b C ε) T f - hcE M.G b T f| ≤ 2 * ε * (hi - lo) * ∑ z ∈ C, hcOcc M.G b T z) :
    |M.postE A (k + 1) f - M.postE A k f| ≤ 2 * M.ε * (hi - lo) * M.unannOcc A k := by
  rw [postE_eq_hcE hM hA, postE_eq_hcE hM hA, actK_succ, unannOcc_eq hM hA]
  have hT : ((M.avail A).card : ℝ) ≤ M.S.card := by
    exact_mod_cast card_le_card (filter_subset _ _)
  exact H_hcE_disc_sub_le_osc (actK_nonneg hM k) (M.avail A) M.B (fun J => f (A ∪ J))
    (fun J hJ => hf (A ∪ J) (union_mem_indep hA hJ)) hM.eps_nonneg hM.eps_le_one
    (by nlinarith [hM.eps_nonneg])

/-- The same statement under the name requested by the prover task (alias of
`N.postE_succ_sub_le_osc`). -/
theorem postE_succ_sub_le_osc_proof (hM : M.Valid) {A : Finset V} (hA : A ∈ indepSets M.G M.S)
    (hεn : 2 * (M.S.card : ℝ) * M.ε ≤ 1) (k : ℕ) (f : Finset V → ℝ) {lo hi : ℝ}
    (hf : ∀ I ∈ indepSets M.G M.S, lo ≤ f I ∧ f I ≤ hi)
    (H_hcE_disc_sub_le_osc : ∀ {b : V → ℝ}, (∀ v, 0 ≤ b v) → ∀ (T C : Finset V)
      (f : Finset V → ℝ) {lo hi : ℝ}, (∀ J ∈ indepSets M.G T, lo ≤ f J ∧ f J ≤ hi) → ∀ {ε : ℝ},
      0 ≤ ε → ε ≤ 1 → 2 * (T.card : ℝ) * ε ≤ 1 →
      |hcE M.G (disc b C ε) T f - hcE M.G b T f| ≤ 2 * ε * (hi - lo) * ∑ z ∈ C, hcOcc M.G b T z) :
    |M.postE A (k + 1) f - M.postE A k f| ≤ 2 * M.ε * (hi - lo) * M.unannOcc A k :=
  postE_succ_sub_le_osc hM hA hεn k f hf H_hcE_disc_sub_le_osc

end CD

end CritFPTAS.SCClock.N
