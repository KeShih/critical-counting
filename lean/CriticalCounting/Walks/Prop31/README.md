# Prop31: Lean proof of Proposition 3.1 (§§4–9), hence the hard-core QPTAS

The Lean files cite the December 2026 draft *Critical Ising and hard-core counting by compressing walks*
(`paper/critical-counting-walks.tex`, not in the repository). Its hard-core part is published as
[`paper/hard-core.tex`](../../../../paper/hard-core.tex), with the following numbering.

| Draft (cited in the Lean files) | `paper/hard-core.tex` |
| --- | --- |
| §k, k = 3, …, 9 | §(k−1) |
| Proposition 3.1 (approximation on histories) | Proposition 2.1 |
| Proposition 6.1 (one added word) | Proposition 5.1 |
| Lemma 7.1 (squared norm estimate on trees) | Lemma 6.1 |
| Lemma 8.1 (ordered deletions) | Lemma 7.1 |
| Theorem 1(2) | Theorem 1 with every λ_v = λ_c |

The draft treats only the common critical activity. Activities that vary by vertex, as in Theorem 1 of the hard-core
paper, are not formalized. Labels such as S8.17, B4.1.3 or I-51 in docstrings refer to items of the working proof plans,
which are not part of the repository.

## Headline theorems (no hypotheses beyond `d ≥ 2` / `Δ ≥ 3`; `#print axioms`: propext, Classical.choice, Quot.sound)

| Lean | Statement |
| --- | --- |
| `Prop31.Final.prop61` | Proposition 6.1 ("one added word"), `Lift.Prop61 d` |
| `Prop31.Final.prop31` | Proposition 3.1, `HardCore.Prop31 d` (the statement of `Walks/HardCore/Prop31.lean`, unchanged since 2026-12-14) |
| `Prop31.Final.hcAlgM_quasipoly_unconditional` | `Cost.hcAlgM_quasipoly` without its `Prop31` hypothesis |
| `Prop31.hardcore_qptas` (`Headline.lean`) | accuracy `\|Ẑ/Z − 1\| ≤ ε` (`hcAlg_correct`) and `TimeM` time `≤ exp(C′(1+log((n+2)/ε))^{K′}) + tAccQ(size ε)` for every graph of max degree ≤ Δ |

`Everything.lean` imports all modules of this directory (≈ 366 files, ≈ 78k lines); it builds with no errors.
No `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `unsafe`; the only instances declared are on new types.

## Proof map (draft section → directory)

| Draft | Content | Directory |
| --- | --- | --- |
| §4 "The projections" | `Prop31 ⇐ ScaleTail`: commuting dyadic projections, cylinder tabulation, h and log B polylogarithmic | `Top/` |
| §4 "One scale", "Replacing intervals", "Restoring legality" | single-scale tail from Lemma 4.1 and the path bound | `Scale/` |
| §4 abstract tools | Hoeffding decomposition, (eq:swaps), legality tail 2(3/4)^{⌊r/4⌋}, product rule, exponential chords | `Anova/` |
| §5 Lemmas 5.1, 5.2 | bubble, tails, convolution, path bound, hazard, distant pairs, partition | `Geom/` (reuses the old Appendix C) |
| §6 | difference coordinates, (eq:blocks), (eq:diag), (eq:J), induction, Lemma 4.1 ⇐ Prop 6.1 | `Lift/` |
| §6 functional calculus, §7 analytic observation | rectangle Cauchy formula, iterated, multi-rectangle, lifted bounds | `FC/` |
| §7 Lemma 7.1 | squared norm estimate on trees: (back), forward, (weighted) | `Transport/` |
| §8 | chord recursion, (eq:transverse), Lemma 8.1 (abstract) | `Sec8/` |
| §8 | (eq:join), weighted join, exchange of sites, conversion factors | `Join/` |
| §9.1 | calibration, (eq:realcal), (eq:highmoment), power means, (eq:rbound) | `Moment/` |
| §9.2 graph-free | slot mean (κ = (3−d)/4), G(G^{[q]}) ⪯ G, neutrality, prediction, crossing | `Predict/` |
| §9.2 | telescoping (eq:tel), runs, (eq:short), exceptional departures, reduction to (eq:remaining) | `Word/` |
| §9.2 analytic | per-node bounds, (eq:cancel), calibrated rows (eq:pert) | `WordA/` |
| §9.3 | probes (eq:markers), Π-bound, (eq:twohazards), return terms, third term | `Away/` |
| — | model bridges (weighted ℓ² ↔ EuclideanSpace ↔ ℋ_s), lift systems, trial on subtrees | `Glue/` |
| — | Lemma 8.1 and (eq:join) on the concrete prefix trees | `Concrete8/` |
| — | wiring §9.3 into §9.2 | `Wire9/` |
| — | parameters and final assembly of Prop 6.1, Prop 3.1, time bound | `Final/` |

## Points where the paper had to be repaired or made explicit (none changes its claims)

* Lemma 4.1 must hold for arbitrary (possibly illegal) vacancy sets D and for word laws known only through a
  density bound; padding must repeat the terminal state.
* The functional calculus needs a sum of disjoint rectangle contours for the log-vacancy conversion factor
  (found in review, fixed in `FC/M*`).
* Operator-norm closeness of lifted angles at every row (from (eq:trial) at subtree roots); operator norm of the
  reference offset in Lemma 8.1.
* §9: predictions live on the raw word space; the run end must include the path cutoff; p-independent stopping sets
  in "the first three terms"; the cutoff bound holds only for prefixes of cost ≤ S.
* (eq:short) and the exceptional-departure count are proved with a Green-function supermartingale (sharper than the
  paper's concatenation argument).
* An intermediate abstract form of Lemma 8.1 (`Sec8.lemma81_sim`) had hypotheses that fail on the concrete objects;
  the concrete proof uses the corrected `Concrete8/FixWin`, `FixSim` (`lemma81_simC`). Only the hypothesis-free end
  theorems certify that nothing is vacuous.

## Scope of the time statement

Time is the charged cost of the `TimeM` mirror `Cost.hcAlgM` (value theorem `Cost.hcAlgM_val`), not machine time; the
known polynomial undercharges are listed in `Walks/Cost/HCHeadline.lean` and `Walks/NOTES.md`. The constants `C′, K′`
are existential.
