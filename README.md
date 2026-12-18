# Counting at the tree uniqueness threshold

## Critical Ising Counting in Arbitrary Degree

[Ising paper (PDF)](paper/ising.pdf) · [LaTeX](paper/ising.tex) · [Lean](lean/CriticalCounting/Threshold) · [Exact arithmetic checks](checks/critical_ising.py)

We give an FPTAS for the zero-field Ising partition function at both tree uniqueness thresholds. The maximum degree may grow with the graph. Ferromagnetic and antiferromagnetic edges can occur together, even at opposite thresholds.

Let $G$ have $n$ vertices and maximum degree at most $\Delta \ge 3$. Each edge $e$ has weight $\beta_e$ for equal spins and weight one otherwise. Theorem 1 allows rational weights chosen independently in the interval

$$
\frac{\Delta-2}{\Delta} \le \beta_e \le \frac{\Delta}{\Delta-2}.
$$

After a linear scan of the input, the algorithm gives relative error at most $\varepsilon$ in $O((n/\varepsilon)^{64})$ bit operations.

## A QPTAS for the critical Hard-Core Model

[Hard-core paper (PDF)](paper/hard-core.pdf) · [LaTeX](paper/hard-core.tex) · [Lean (common activity $\lambda_c$)](#lean-verification-of-the-hard-core-result)

For each fixed maximum degree bound $\Delta \ge 3$, we give a deterministic quasipolynomial-time approximation scheme for the hard-core partition function. The rational activities may vary independently across vertices, including zero and the critical activity.

$$
0 \le \lambda_v \le \lambda_c(\Delta) = \frac{(\Delta-1)^{\Delta-1}}{(\Delta-2)^\Delta}.
$$

After a linear scan of the input, the algorithm achieves relative error at most $\varepsilon$ in time $(n/\varepsilon)^{\log^C(n/\varepsilon)}$, where $C$ depends only on $\Delta$.

## Lean verification of the Ising results

The formalization of Theorem 1 in the Ising paper is **partial**. [CheckThreshold.lean](lean/CheckThreshold.lean) prints the statements, hypotheses and axioms of the following results.

- [Edge insertion and comparison](lean/CriticalCounting/Threshold/Correlation.lean) start from sums over spin configurations on a finite vertex set.
- [Averaging over rotations](lean/CriticalCounting/Threshold/Rotations.lean), [the scan inequality](lean/CriticalCounting/Threshold/Scan.lean) and [the block estimate](lean/CriticalCounting/Threshold/Block.lean) give a [uniform moment bound](lean/CriticalCounting/Threshold/Moment.lean) for walks satisfying the local mass and pair estimates.
- [Truncation](lean/CriticalCounting/Threshold/Tail.lean) counts surviving orientations given the return constraint. [Accuracy](lean/CriticalCounting/Threshold/Accuracy.lean) bounds the error from the moment and compression estimates.
- [Cost](lean/CriticalCounting/Threshold/Cost.lean) verifies the arithmetic of the exponent given the operation counts in Section 4.

The remaining steps include constructing the walk from the graph, proving the required local bounds for that construction, and verifying the compressed algorithm and its operation counts end to end. The separate theorem [ising_fptas](lean/CriticalCounting/Walks/Cost/IsingPoly.lean#L553-L559) proves an FPTAS for each fixed $\Delta$: relative error at most $\varepsilon$ and a polynomial cost bound in the `TimeM` model, of degree $35\Delta+38$.

## Reproduce the Ising checks

The project pins Lean and Mathlib to v4.33.1. With [elan](https://github.com/leanprover/elan) installed, run from the repository root.

```sh
cd lean
lake exe cache get
lake build CriticalCounting.Threshold
lake env lean CheckThreshold.lean
```

For small-graph checks of the identities and inequalities, run the following from the repository root with Python 3.9 or later.

```sh
python3 checks/critical_ising.py --large
```

## Lean verification of the hard-core result

The formalization covers Theorem 1 of the hard-core paper when every activity equals $\lambda_c$. The only hypothesis of [hardcore_qptas](lean/CriticalCounting/Walks/Prop31/Headline.lean#L37-L46) is $\Delta \ge 3$. For every simple graph on $n$ vertices with maximum degree at most $\Delta$ and every rational $0<\varepsilon<1$, the deterministic algorithm `hcAlg` returns $\widehat Z$ with

$$
\left|\widehat Z / Z_G(\lambda_c) - 1\right| \le \varepsilon .
$$

Its cost in the [`TimeM` model](lean/CriticalCounting/Ising/Cost/TimeM.lean) is at most $\exp\bigl(C'(1+\log((n+2)/\varepsilon))^{K'}\bigr)$ plus the cost of reading $\varepsilon$, where $C'$ and $K'$ depend only on $\Delta$.

- The cost bound rests on Proposition 2.1, proved in Lean from the arguments of Sections 3–8. [Walks/Prop31](lean/CriticalCounting/Walks/Prop31) maps the sections to files and lists the places where the written argument had to be repaired or spelled out.
- The Lean files follow an earlier draft and cite its numbering: Section $k$ there is Section $k-1$ of the hard-core paper, and its Proposition 3.1 is Proposition 2.1 here.
- `TimeM` charges declared costs to a monadic mirror of the algorithm. It is not machine time. Known polynomial undercharges are listed in [NOTES.md](lean/CriticalCounting/Walks/NOTES.md).
- If no trial passes the residual test, the algorithm sums over all $2^n$ subsets. Lean shows this can happen only when $n$ is polylogarithmic in $1/\varepsilon$, within the stated bound.
- Activities that vary by vertex are not formalized.

## Reproduce the hard-core checks

From the repository root, run the following.

```sh
cd lean
lake exe cache get
lake build CriticalCounting.Walks.Prop31.Headline
lake env lean CheckHardCore.lean
```

[CheckHardCore.lean](lean/CheckHardCore.lean) prints the statements, the definitions of $\lambda_c$, $Z_G$ and Proposition 2.1, and the axioms used by the proofs.
