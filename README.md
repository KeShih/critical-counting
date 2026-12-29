# Counting at the tree uniqueness threshold

## Verified polynomial-time machines for both models

For every **fixed** degree bound $\Delta \ge 3$, Lean verifies deterministic FPTASs for the zero-field Ising and hard-core partition functions. The [joint theorem](lean-tm2/FPTASBoth.lean) also gives one multitape Turing machine for both models. An input tag selects the model. The machine and its time polynomial are fixed before the graph, weights and precision are given.

| Model | Inputs covered by the error bound | Lean 4.37.0 proof |
| --- | --- | --- |
| Ising | Rational edge weights chosen independently in $[(\Delta-2)/\Delta,\Delta/(\Delta-2)]$ | [Error and step bound](lean-tm2/FPTASBoth/Ising/RelativeError.lean) |
| Hard-core | Common critical activity $\lambda_c(\Delta)$ | [Error and step bound](lean-tm2/FPTASBoth/HardMachine.lean) |

[Machine specifications and verification](lean-tm2/README.md) · [Axiom audit](lean-tm2/audit/axioms.txt)

The [Lean 4.33.1 project](lean) remains available with the earlier cost proofs and the partial formalization of the arbitrary-degree Ising result below.

## Critical Ising Counting in Arbitrary Degree

[Ising paper (PDF)](paper/ising.pdf) · [LaTeX](paper/ising.tex) · [Lean](lean/CriticalCounting/Threshold) · [Exact arithmetic checks](checks/critical_ising.py)

We give an FPTAS for the zero-field Ising partition function at both tree uniqueness thresholds. The maximum degree may grow with the graph. Ferromagnetic and antiferromagnetic edges can occur together, even at opposite thresholds.

Let $G$ have $n$ vertices and maximum degree at most $\Delta \ge 3$. Each edge $e$ has weight $\beta_e$ for equal spins and weight one otherwise. Theorem 1 allows rational weights chosen independently in the interval

$$
\frac{\Delta-2}{\Delta} \le \beta_e \le \frac{\Delta}{\Delta-2}.
$$

After a linear scan of the input, the algorithm gives relative error at most $\varepsilon$ in $O((n/\varepsilon)^{64})$ bit operations.

## An FPTAS for the critical Hard-Core Model

[Lean](lean/CritFPTAS.lean) · [Proof](lean/CritFPTAS) · [Axiom audit](lean/audit/axioms_fptas.txt) · [Verification](#lean-verification-of-the-hard-core-result)

For each fixed maximum degree bound $\Delta \ge 3$, we give a deterministic FPTAS for the hard-core partition function at the tree uniqueness threshold. Every vertex has activity

$$
\lambda_c(\Delta) = \frac{(\Delta-1)^{\Delta-1}}{(\Delta-2)^\Delta}.
$$

On a graph with $n$ vertices, the algorithm achieves relative error at most $\varepsilon$ with cost polynomial in $n$ and $1/\varepsilon$ in the [`TimeM` model](lean/CriticalCounting/Ising/Cost/TimeM.lean). The polynomial depends only on $\Delta$.

The earlier hard-core paper ([PDF](paper/hard-core.pdf) · [LaTeX](paper/hard-core.tex)) gives a QPTAS for activities that may vary independently in $[0,\lambda_c(\Delta)]$.

## Lean verification of the Ising results

The formalization of Theorem 1 in the Ising paper, where the maximum degree may grow with the graph, is **partial**. [CheckThreshold.lean](lean/CheckThreshold.lean) prints the statements, hypotheses and axioms of the following results.

- [Edge insertion and comparison](lean/CriticalCounting/Threshold/Correlation.lean) start from sums over spin configurations on a finite vertex set.
- [Averaging over rotations](lean/CriticalCounting/Threshold/Rotations.lean), [the scan inequality](lean/CriticalCounting/Threshold/Scan.lean) and [the block estimate](lean/CriticalCounting/Threshold/Block.lean) give a [uniform moment bound](lean/CriticalCounting/Threshold/Moment.lean) for walks satisfying the local mass and pair estimates.
- [Truncation](lean/CriticalCounting/Threshold/Tail.lean) counts surviving orientations given the return constraint. [Accuracy](lean/CriticalCounting/Threshold/Accuracy.lean) bounds the error from the moment and compression estimates.
- [Cost](lean/CriticalCounting/Threshold/Cost.lean) verifies the arithmetic of the exponent given the operation counts in Section 4.

The remaining steps include constructing the walk from the graph, proving the required local bounds for that construction, and verifying the compressed algorithm and its operation counts end to end. The separate theorem [ising_fptas](lean/CriticalCounting/Walks/Cost/IsingPoly.lean#L553-L559) proves an FPTAS for each fixed $\Delta$: relative error at most $\varepsilon$ and a polynomial cost bound in the `TimeM` model, of degree $35\Delta+38$.

## Reproduce the Ising checks

The project in `lean/` pins Lean and Mathlib to v4.33.1. With [elan](https://github.com/leanprover/elan) installed, run from the repository root.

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

The [TM2 proof](lean-tm2/FPTASBoth/HardMachine.lean) verifies a polynomial bound on machine steps for the same algorithm. The [choice of constants](lean-tm2/FPTASBoth/HardTarget.lean) simultaneously supplies its resource bounds and accuracy guarantee.

The only hypothesis of [hardcore_fptas](lean/CritFPTAS.lean#L12-L19) is $\Delta \ge 3$. For every simple graph $G$ on $n$ vertices with maximum degree at most $\Delta$ and every rational $0<\varepsilon\le 1$, the deterministic algorithm [pureFixed](lean/CritFPTAS/MilestoneAAssembly.lean#L93) returns a rational number $\widehat Z$ with

$$
\left|\widehat Z / Z_G(\lambda_c) - 1\right| \le \varepsilon .
$$

Its [`TimeM` implementation](lean/CritFPTAS/MilestoneAAssembly.lean#L101-L102) returns the same value and has cost at most $P_\Delta(n+\lceil 1/\varepsilon\rceil)$. Both the algorithm's constants and the polynomial $P_\Delta$ are fixed before the graph and the accuracy are given.

- [PartitionFunction.lean](lean/CritFPTAS/PartitionFunction.lean) defines $Z_G$ as the sum of $\lambda^{|I|}$ over independent sets $I$ of $G$.
- [Spec.lean](lean/CritFPTAS/Spec.lean) encodes the graph by its vertex count and edge list, with accuracy parameter $m=\lceil 1/\varepsilon\rceil$ in unary.
- [The proof on encoded inputs](lean/CritFPTAS/CA1V2_Asm_Done.lean) gives relative error at most $1/m$ and a polynomial cost bound in the input length. [MilestoneA.lean](lean/CritFPTAS/MilestoneA.lean#L357-L403) derives the bounds for graphs and rational $\varepsilon$.

## Reproduce the hard-core checks

From the repository root, run the following.

```sh
cd lean
lake exe cache get
lake build CritFPTAS
lake env lean CheckHardCore.lean
```

[CheckHardCore.lean](lean/CheckHardCore.lean) prints the statements, the definitions of $\lambda_c$ and $Z_G$, the input encoding and the axioms used by the proofs. Both theorems use only `propext`, `Classical.choice` and `Quot.sound`.
