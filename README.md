# An FPTAS for Zero-Field Ising at the Tree Uniqueness Threshold

[Paper (PDF)](paper/ising.pdf) · [LaTeX](paper/ising.tex) · [Lean theorem](lean/CriticalCounting/Walks/Cost/IsingPoly.lean#L553-L559)

For every fixed degree bound $\Delta \ge 3$, we give an FPTAS for the zero-field Ising partition function. Ferromagnetic and antiferromagnetic edges can occur together, even at their critical values.

An edge $e$ has weight $\beta_e$ for equal spins and weight one otherwise. Each rational $\beta_e$ can be chosen independently in the interval

$$
\frac{\Delta-2}{\Delta} \le \beta_e \le \frac{\Delta}{\Delta-2}.
$$

## Lean verification

[`ising_fptas`](lean/CriticalCounting/Walks/Cost/IsingPoly.lean#L553-L559) proves relative error at most $\varepsilon$ and polynomial [bit cost](lean/CriticalCounting/Ising/Cost/TimeM.lean) in the input size and $1/\varepsilon$ for the normalized model with $t_e=(\beta_e-1)/(\beta_e+1)$.

[`estimate_correct`](lean/CriticalCounting/Walks/Ising/Paper.lean#L63) proves the same relative error bound in the paper’s original weights. The paper also analyzes a linear scan to round long inputs.

## Reproduce the checks

With [elan](https://github.com/leanprover/elan) installed, run from the repository root.

```sh
cd lean
lake exe cache get
lake build CriticalCounting.Walks.Cost.IsingPoly CriticalCounting.Walks.Ising.Paper
lake env lean CheckIsing.lean
```

[CheckIsing.lean](lean/CheckIsing.lean) prints both statements and their axioms. The project pins Lean and Mathlib to v4.33.1.

[Earlier joint manuscript and proof notes](https://github.com/KeShih/critical-counting/tree/dbb6878ce38be0a99d773ebcde824fd689075e5e)
