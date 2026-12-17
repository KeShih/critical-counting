# Counting at the tree uniqueness threshold

## Critical Ising Counting in Arbitrary Degree

[Ising paper (PDF)](paper/ising.pdf) · [LaTeX](paper/ising.tex) · [Lean](lean/CriticalCounting/Threshold) · [Exact arithmetic checks](checks/critical_ising.py)

We give an FPTAS for the zero-field Ising partition function at both tree uniqueness thresholds. The maximum degree may grow with the graph. Ferromagnetic and antiferromagnetic edges can occur together, even at opposite thresholds.

Let $G$ have $n$ vertices and maximum degree at most $\Delta \ge 3$. Each edge $e$ has weight $\beta_e$ for equal spins and weight one otherwise. Theorem 1 allows rational weights chosen independently in the interval

$$
\frac{\Delta-2}{\Delta} \le \beta_e \le \frac{\Delta}{\Delta-2}.
$$

After a linear scan of the input, the algorithm gives relative error at most $\varepsilon$ in $O((n/\varepsilon)^{64})$ bit operations.

## A QPTAS for the Hard-Core Model at the Tree Uniqueness Threshold

[Hard-core paper (PDF)](paper/hard-core.pdf) · [LaTeX](paper/hard-core.tex)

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

The remaining steps include constructing the walk from the graph, proving the required local bounds for that construction, and verifying the compressed algorithm and its operation counts end to end. The separate theorem [ising_fptas](lean/CriticalCounting/Walks/Cost/IsingPoly.lean#L553-L559) has a degree-dependent cost bound.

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
