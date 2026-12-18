# Walks: formalization of *Critical Ising and hard-core counting by compressing walks*

Paper: the December 2026 draft *Critical Ising and hard-core counting by compressing walks*
(`paper/critical-counting-walks.tex`, not in the repository), cited by number throughout the Lean files. Its Ising part
was published as `paper/ising.tex` and its hard-core part as `paper/hard-core.tex`: draft §k is §(k−1) of the hard-core
paper for k = 3, …, 9 (Proposition 3.1 = Proposition 2.1, Proposition 6.1 = Proposition 5.1, Lemma 7.1 = Lemma 6.1,
Lemma 8.1 = Lemma 7.1). The draft treats the common activity λ_c only; the hard-core paper also allows activities that
vary by vertex, which is not formalized.
Scope (2026-12-14): §§1–3 (both algorithms, their accuracy and cost). **Update 2026-12-17:**
Proposition 3.1 (§§4–9) is now **proved** in `Walks/Prop31/`, so the hard-core time bound is unconditional: `Walks.Prop31.hardcore_qptas`. See `Walks/Prop31/README.md`
(proof map, repairs) and `lean/AuditProp31.lean` → `lean/audit/axioms_prop31.txt`.
Umbrella module: `CriticalCounting/Walks.lean` (121 modules). Axiom audit: `lean/AuditWalks.lean` →
`lean/audit/axioms_walks.txt` (7501 constants, 5848 theorems, all standard axioms; headline statements printed
at the top). The Ising part is also published separately (`paper/ising.tex`, README, `lean/CheckIsing.lean`,
`Walks/Ising/Paper.lean`).

## Claim table (state 2026-12-17)

| Claim | Lean | Status |
| --- | --- | --- |
| Thm 1(1) Ising accuracy, simple graphs, max degree ≤ Δ, rational \|t_e\| ≤ 1/(Δ−1) | `Ising.Final.isingSimple_correct`, `isingAlg_correct` (multigraph), `isingArray_correct` | proved |
| Thm 1(1) Ising time: polynomial in input size + ⌈1/ε⌉ (degree 35Δ+38) in the `TimeM` model | `Cost.IsingRun.ising_fptas`, `isingAlgM_val` | proved (multigraph/edge-list input) |
| Thm 1(2) hard-core accuracy at λ_c, max degree ≤ Δ | `HardCore.Alg.hcAlg_correct` | proved, unconditional (brute-force fallback, see below) |
| Prop 3.1 | statement `HardCore.Prop31` (unchanged); proof `Walks.Prop31.Final.prop31` | **proved** (2026-12-17, §§4–9; ≈78k lines in `Walks/Prop31/`) |
| Prop 3.1 ⇒ the computed driver only runs trials of order ≤ C(1+log((n+2)/ε))^K | `HardCore.Alg.hcAlg_accept_polylog` | proved, conditional |
| Thm 1(2) hard-core time exp(C′(1+log((n+2)/ε))^K′) + O(size(ε)²) | `Walks.Prop31.Final.hcAlgM_quasipoly_unconditional` (conditional form `Cost.hcAlgM_quasipoly`), `Cost.hcAlgM_val` | **proved, unconditional** (TimeM model) |
| Thm 1(2) together: accuracy + time, every graph of max degree ≤ Δ, Δ ≥ 3 | `Walks.Prop31.hardcore_qptas` | **proved** (TimeM model; only hypothesis Δ ≥ 3) |

Key lemmas: Lemma 1.1 `norm_herd_sub_le`; Lemma 2.1 `Ising.portNet_ratio_eq`; Lemma 2.2 `Ising.TurnNet.Valid.lemma_2_2`
(algebraic proof via the invariant `T ≤ κ − (κ−1)‖F^z‖₁`, no stochastic process); (2.6) `Ising.Table.table_hyps`;
(2.8) `Ising.TurnNet.Valid.accuracy`; (3.3) `Hist.push`; (3.5) `norm_transfer`; (3.6) `kernel`; (3.9) `HardCore.checkBound_sub`;
sample moment matching `HardCore.Sample.sample_momentMatch`; acceptance ⇒ accuracy `hardcore_accuracy_of_accept_orderOK`;
"why a small trial succeeds" `HardCore.trial_accepted` (conditional).

## Caveats a reader needs (final 4-lens audit, verified)

* **(Historical, superseded 2026-12-17: Prop 3.1 is now proved.)** Hard-core time was conditional. `Prop31` entered as a hypothesis, so it was invisible to `#print axioms`. Without it
  no time bound of any kind is proved for the hard-core algorithm.
* **Fallback.** If no trial up to `ordCap = n + 2 + gridExp θ` passes the residual test, `hcAlg` returns the exact sum over
  all `2^n` subsets. Not in the paper; it makes termination and accuracy unconditional, so `hcAlg_correct` alone says
  nothing about efficiency (its substance is `trial_sound`: accuracy upon acceptance). Under Prop 3.1 the fallback can
  only run when `n + 2` is polylogarithmic, so it does not affect the quasipolynomial bound. On tiny graphs the
  regression path is genuinely used (e.g. one edge, ε = 1/2: trial (8,8) accepted, Ẑ = 9215/1024 vs Z = 9).
* **`hcAlg_accept_polylog`** proves `DriverBound`: either a trial of order ≤ Lst is accepted, or none is and the cap is
  ≤ Lst; every executed trial has order ≤ Lst; the fallback runs only if `n + 2 ≤ Lst`.
* **Cost model.** Times are charged costs of monadic mirrors (`isingAlgM`, `hcAlgM`) in the `TimeM` writer monad, tied
  to the verified algorithms by value theorems; not compiled-code or Turing-machine time. Known polynomial undercharges
  on the hard-core side are listed in `Cost/HCHeadline.lean`. The compiled Lean code is impractically slow (with the
  paper's parameters M is astronomically large); the formal results are about the model.
* **Inputs.** The Ising time theorem covers the multigraph/edge-list input (`isingSimple`/`isingArray` conversions are
  not costed); the Ising bound assumes the promise `|t_e| ≤ 1/(Δ−1)`, which the algorithm does not check. The hard-core
  bound has an additive `tAccQ(sizeQ ε)` for reading/rounding an arbitrary rational ε (O(k²) for ε = 2^{-k});
  constants `C′, K′` are existential.
* **Ising parameterization.** The Lean Ising algorithm follows this paper's §2 parameters
  (ξ = (ε/(16d²NA(m+1)))^{d+1} with A ≤ D², ε not rounded to a power of two), which differ in constants from the
  choices written in the standalone `paper/ising.tex` (§ around line 282, ε rounded to 2^{-k}).
* **Prop 3.1 statement.** `Prop31` matches the paper clause by clause; its extra hypotheses (injective ports, a
  predecessor) only weaken it. It is proved in Lean (`Walks.Prop31.Final.prop31`, 2026-12-17). The final statement audit
  (independent review: faithful with caveats, no major issue) found no cheap proof: the zero
  approximant, order ≤ 1 and short windows fail at λ_c (informal argument; no formal lower bound in the repository).
* An earlier shared statement `Rows.CheckBound` omitted the paper's implicit subprobability hypothesis and is false
  (`CheckCounter.not_checkBound_general`); it is kept only for that counterexample. All consumers use `CheckBoundSub`.

## Shared definitions

* `Walks/Ising/Net.lean` — `TurnNet`, `Valid`, `firstHit` (solved form of (2.3)–(2.4)), `cont`, `F`, `U`, `Fp`, `retry`,
  `ratio` (2.5), `moment` (Lemma 2.2), `setLaw` (µ_h), `contStar`, `Assembled`, `localErr`, `Indicated`, `turnCount`, `l1`.
* `Walks/HardCore/Rows.lean` — `Cpoly`, `Spoly`, `rowRes` (3.8), `l2`, `OrderOK`, (superseded) `CheckBound`.

## Lanes (waves W1–W4, 2026-12-14; every lane adversarially reviewed, fixes re-reviewed)

| lane | files |
| --- | --- |
| I-exact (Lemma 2.1, port network, ℚ network, Z = ∏ ratios) | `Ising/Ratio*.lean` |
| I-analysis (Lemma 2.2, (2.7), (2.8)) | `Ising/Departures*.lean`, `Ising/Propagate*.lean` |
| I-lists (Lemma 1.1, signed lists, Gram, table, (2.6)) | `Average.lean`, `Ising/Lists.lean`, `Gram.lean`, `Table*.lean` |
| I-final (algorithm end to end) | `Ising/Final*.lean` |
| I-cost-pre, I-cost (polynomial time) | `Cost/IsingBase*.lean`, `Cost/Ising*.lean` |
| HC-fit (histories, cylinders, kernel ridge, (3.5), acceptance ⇒ accuracy) | `HardCore/{Hist,Cyl,Fit,Moments,Accept}*.lean` |
| HC-check ((3.9), rational arithmetic) | `HardCore/Check*.lean`, `Arith*.lean` |
| HC-sample (ν_t, (3.7), moment matching) | `HardCore/Sample*.lean` |
| HC-solve (exact rational solver, minimization, bit bounds) | `Solve*.lean` |
| HC-alg (algorithm, fallback, unconditional accuracy) | `HardCore/Alg*.lean`, `Brute.lean` |
| HC-complete (Prop 3.1 statement, small trial succeeds) | `HardCore/Prop31.lean`, `Complete*.lean` |
| HC-bridge (Prop 3.1 ⇒ computed driver accepts) | `HardCore/Bridge*.lean` |
| HC-cost-pre, HC-cost (quasipolynomial time) | `Cost/HC*.lean` (helpers renamed `hc_*` to avoid clashes with `IsingBase`) |

## Rules (for further work)

No `sorry`/`admit`/`axiom`/`native_decide`/`implemented_by`; narrow imports; algorithm definitions computable over ℚ;
module docstrings quote the paper and list deviations; report paper gaps instead of papering over them.
