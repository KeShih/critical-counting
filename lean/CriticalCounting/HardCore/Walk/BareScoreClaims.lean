import CriticalCounting.HardCore.Walk.SpineScore
import CriticalCounting.HardCore.Walk.Visits.G1

/-! # Joint Appendix C.2 scores, with no geometric hypothesis left

Integration notes (review). `bare_score_claims` composes `ScoreExpectation.additiveScoreClaim_of_heat`,
`SpineScore.spineScoreClaim_of_heat`, `ScoreExpectation.BSumClaim_of_green` and
`ScoreStopped.G2TailClaim_of_green` with the two uniform Green bounds of `Visits.G1_unconditional`
(constants `H = g1Const d C 242`, `K = 2C²(d+2)` depending only on `d`). The only hypothesis is
`2 ≤ d`. A three-lens skeptic review (statement fidelity, hidden hypotheses, downstream adequacy)
found no hidden or vacuous hypothesis. `G2TailClaim` is the strengthened `C·A·L` form;
`bare_score_paper_tail` gives the paper's `C_A` form. The composition with (G4) and (G5) is in
`Walk/AppendixC.lean`. The (G5) "consequently" clause used in D.2 is not formalized.

Contributed through the Dot helper handoff resumed-forecast-20261213/hc-bare-score-claims
(sha256 8e54d0ba...); rechecked here. -/

open Finset

namespace CriticalCounting.HardCore.Walk

/-- All four score assertions, sharing a single choice of the Green
constants from the regular-completion estimates in Appendix C.1. -/
theorem bare_score_claims {d : ℕ} (hd : 2 ≤ d) :
    Geometry.AdditiveScoreClaim d ∧ Geometry.SpineScoreClaim d ∧
    Geometry.BSumClaim d ∧ Geometry.G2TailClaim d := by
  let C := 3 * Real.exp 12 * (1 + 2 / (1 / (16 * (4 * (d : ℝ) + 5))))
  let H := g1Const d C 242
  let K := 2 * C^2 * ((d:ℝ)+2)
  have hH : 0 ≤ H := by unfold H g1Const; positivity
  have hg : ∀ (W : Type) [Fintype W] [DecidableEq W] (G : SimpleGraph W)
      [DecidableRel G.Adj], (∀ v, G.degree v ≤ d+1) →
      (∀ j x y, greenJ G d j x y ≤ H / ((j:ℝ)+1)^2) ∧
      (∀ x, ∑ y, green G d x y ^ 2 ≤ K * Real.log (2 * Fintype.card W)) := by
    intro W _ _ G _ hdeg
    exact (Visits.G1_unconditional hd hdeg).2
  exact ⟨ScoreExpectation.additiveScoreClaim_of_heat hd hH
      (fun W _ _ G _ hdeg => (hg W G hdeg).1),
    SpineScore.spineScoreClaim_of_heat hd hH
      (fun W _ _ G _ hdeg => (hg W G hdeg).1),
    ScoreExpectation.BSumClaim_of_green hd hH hg,
    ScoreStopped.G2TailClaim_of_green hd hH hg⟩

/-- Precisely the paper's weaker order of quantifiers for the threshold
constant. The preceding theorem gives a single constant times A. -/
theorem bare_score_paper_tail {d : ℕ} (hd : 2 ≤ d) : Geometry.G2TailClaimPaper d :=
  Geometry.G2TailClaim.toPaper (bare_score_claims hd).2.2.2

end CriticalCounting.HardCore.Walk
