# Counting at the Tree Uniqueness Threshold

Let $G$ be a simple graph on $n \ge 1$ vertices with maximum degree at most $\Delta \ge 3$. Both algorithms approximate the partition function to relative error at most $\varepsilon$ for rational $0<\varepsilon<1$.

## Zero-Field Ising

[Paper](paper/ising.pdf) · [LaTeX](paper/ising.tex) · [Lean theorem (fixed degree)](lean-tm2/FPTASBoth/Ising/RelativeError.lean#L10-L26) · [Exact arithmetic checks](checks/critical_ising.py)

An edge $e$ has weight $\beta_e$ for equal spins and weight one otherwise. Ferromagnetic and antiferromagnetic edges can occur together, even at opposite thresholds.

**Theorem 1.** The zero-field Ising partition function admits a deterministic FPTAS for rational edge weights chosen independently in the interval

$$
\frac{\Delta-2}{\Delta} \le \beta_e \le \frac{\Delta}{\Delta-2}.
$$

After a linear scan of the input, the algorithm uses $O\!\left(\left(\frac{n}{\varepsilon}\right)^{64}\right)$ bit operations. The exponent is independent of $\Delta$.

## Hard-Core Model

[Lean theorem](lean-tm2/FPTASBoth/HardMachine.lean#L20-L34) · [Earlier paper](paper/hard-core.pdf) · [LaTeX](paper/hard-core.tex)

An independent set $I$ has weight $\lambda^{|I|}$. The partition function is the sum of these weights over all independent sets.

**Theorem 2.** For each fixed $\Delta$, the hard-core partition function admits a deterministic FPTAS at the critical activity

$$
\lambda_c(\Delta) = \frac{(\Delta-1)^{\Delta-1}}{(\Delta-2)^\Delta}.
$$

The running time is $\left(\frac{n}{\varepsilon}\right)^{O_\Delta(1)}$. The earlier paper gives a QPTAS for vertex activities chosen independently in $[0,\lambda_c(\Delta)]$.

## Lean verification

[Lean 4.37.0](lean-tm2) · [Machine step bounds](lean-tm2/README.md#running-time) · [Reproduce the checks](lean-tm2/README.md#verification) · [Axiom audit](lean-tm2/audit/axioms.txt)

For each fixed $\Delta$, [one multitape Turing machine](lean-tm2/FPTASBoth.lean#L14-L25) handles both models. Its running time is polynomial in $n$, $\frac{1}{\varepsilon}$ and the bit length of the edge weights. The [formalization of Theorem 1 for growing degree](lean/CriticalCounting/Threshold) is partial.
