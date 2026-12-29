# Counting at the Tree Uniqueness Threshold

## Zero-Field Ising

[Paper](paper/ising.pdf) · [LaTeX](paper/ising.tex) · [Lean theorem](lean-tm2/FPTASBoth/Ising/RelativeError.lean#L10-L26) · [Exact arithmetic checks](checks/critical_ising.py)

An edge $e$ has weight $\beta_e$ for equal spins and weight one otherwise. Ferromagnetic and antiferromagnetic edges can occur together, even at opposite thresholds.

**Theorem 1.** For every fixed degree bound $\Delta \ge 3$, there is a deterministic FPTAS for the zero-field Ising partition function. Each rational weight may be chosen independently in the interval

$$
\frac{\Delta-2}{\Delta} \le \beta_e \le \frac{\Delta}{\Delta-2}.
$$

The paper allows the maximum degree to grow with the graph. The [Lean formalization](lean/CriticalCounting/Threshold) of this extension is partial.

## Hard-Core Model

[Lean theorem](lean-tm2/FPTASBoth/HardMachine.lean#L20-L34) · [Earlier paper](paper/hard-core.pdf) · [LaTeX](paper/hard-core.tex)

An independent set $I$ has weight $\lambda^{|I|}$. The partition function is the sum of these weights over all independent sets.

**Theorem 2.** For every fixed degree bound $\Delta \ge 3$, there is a deterministic FPTAS for the hard-core partition function at the critical activity

$$
\lambda_c(\Delta) = \frac{(\Delta-1)^{\Delta-1}}{(\Delta-2)^\Delta}.
$$

The earlier paper gives a QPTAS for activities that may vary independently across vertices in $[0,\lambda_c(\Delta)]$.

## Lean verification

[Lean 4.37.0](lean-tm2) · [Reproduce the checks](lean-tm2/README.md#verification) · [Axiom audit](lean-tm2/audit/axioms.txt) · [Lean 4.33.1](lean)

For each $\Delta$, [one multitape Turing machine](lean-tm2/FPTASBoth.lean#L14-L25) handles both models. It achieves relative error at most $\varepsilon$ in time polynomial in the input length and $\frac{1}{\varepsilon}$.
