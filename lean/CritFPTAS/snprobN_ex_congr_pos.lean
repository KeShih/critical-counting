import CritFPTAS.SCProbKernel

/-!
# SCPROB node `ex_congr_pos` (NULL-HISTORIES, congruence)

Frozen statement: `SCProbNodes.lean:217` (`CritFPTAS.SCProb.ex_congr_pos`); design report
`formalization/reports/SCPROB-design.md` §11.5 and §12.  `may_assume`: none.

`ex κ n w` only sees the extensions `w ++ u` of `w` along which every letter has nonzero weight:
a letter `a` with `κ v a = 0` contributes `0 * _ = 0` whatever the integrand.  No sign or
normalization condition on `κ` is needed.

Proof: the induction of `CriticalCounting.HardCore.Walk.Entropy.ex_congr` (on `n`, generalizing
`w`).  In the step `Σ_a κ w a * ex κ n (w ++ [a]) F`, a term with `κ w a = 0` is `0 = 0`; otherwise
the induction hypothesis at `w ++ [a]` is fed with `u ↦ a :: u`: index `0` of `a :: u` is the
letter `a` after the history `w ++ [] = w` (weight `κ w a ≠ 0`), index `i + 1` is index `i` of `u`
after the history `w ++ [a] ++ u.take i` (`List.take_succ_cons`, `List.getElem_cons_succ`,
`List.append_assoc`).

Reused: `CriticalCounting.HardCore.Walk.Entropy.ex` (definition) and the proof pattern of
`CriticalCounting.HardCore.Walk.Entropy.ex_congr`; Mathlib `Finset.sum_congr`,
`List.take_succ_cons`, `List.take_zero`, `List.getElem_cons_succ`, `List.getElem_cons_zero`,
`List.append_assoc`, `List.length_cons` (simp set).
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.SCProb.N

open Finset Real
open CriticalCounting.HardCore.Walk.Entropy (IsKernel ex)

section NullHist

variable {α : Type*} [Fintype α]

/-- **NULL-HISTORIES, congruence**: `ex κ n w` only sees the extensions of `w` that have positive
weight at every step (null letters contribute `0`).  With this lemma a consumer whose data are
defined only along positive-weight histories may redefine them arbitrarily elsewhere.  Source
(statement review 2026-12-23, item 5): "The kernel-model statements require their conditions along
every extension, including null histories and null letters … Optional FIX: guard these hypotheses
with `0 < κ v a` (or exW > 0)". -/
theorem ex_congr_pos (κ : List α → α → ℝ) (n : ℕ) (w : List α) {F F' : List α → ℝ}
    (h : ∀ u : List α, u.length = n →
      (∀ i (hi : i < u.length), κ (w ++ u.take i) (u[i]'hi) ≠ 0) → F (w ++ u) = F' (w ++ u)) :
    ex κ n w F = ex κ n w F' := by
  induction n generalizing w with
  | zero =>
    simpa [ex] using h [] rfl (fun i hi => absurd hi (Nat.not_lt_zero i))
  | succ n ih =>
    simp only [ex]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases ha : κ w a = 0
    · simp [ha]
    · congr 1
      refine ih (w ++ [a]) fun u hu hpos => ?_
      have key := h (a :: u) (by simp [hu]) fun i hi => ?_
      · simpa [List.append_assoc] using key
      · cases i with
        | zero => simpa using ha
        | succ i =>
          have hi' : i < u.length := by simpa using hi
          simpa [List.append_assoc] using hpos i hi'

/-- Alias of `N.ex_congr_pos` under the name requested by the prover workflow (same type, the
frozen statement `SCProbNodes.lean:217` verbatim). -/
theorem ex_congr_pos_proof (κ : List α → α → ℝ) (n : ℕ) (w : List α) {F F' : List α → ℝ}
    (h : ∀ u : List α, u.length = n →
      (∀ i (hi : i < u.length), κ (w ++ u.take i) (u[i]'hi) ≠ 0) → F (w ++ u) = F' (w ++ u)) :
    ex κ n w F = ex κ n w F' :=
  ex_congr_pos κ n w h

end NullHist

end CritFPTAS.SCProb.N
