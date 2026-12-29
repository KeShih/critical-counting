# Counting at the tree uniqueness threshold

For each fixed integer $\Delta \ge 3$, [a single deterministic multitape Turing machine](lean-tm2/FPTASBoth.lean#L14-L25) implements an FPTAS for each model. Its time polynomial depends only on $\Delta$.

Let $G=(V,E)$ be a simple graph on $n$ vertices with maximum degree at most $\Delta$. For any $\varepsilon>0$, the machine takes $m=\left\lceil\frac{1}{\varepsilon}\right\rceil$ in unary and returns a rational estimate $\widehat Z$ satisfying

$$
\left|\frac{\widehat Z}{Z}-1\right| \le \frac{1}{m} \le \varepsilon.
$$

## Theorem 1. Zero-field Ising

Each edge $e$ may have any rational weight $\beta_e$ in the closed interval $\left[\frac{\Delta-2}{\Delta},\frac{\Delta}{\Delta-2}\right]$. The machine approximates

$$
Z_{\mathrm{Ising}}(G,\beta)
= \sum_{\sigma\in\{-1,+1\}^V}
  \prod_{\substack{uv\in E\\ \sigma_u=\sigma_v}} \beta_{uv}
$$

in time polynomial in $n+m+L$, where $L$ is the total bit length of the edge weights. [Lean proof](lean-tm2/FPTASBoth/Ising/RelativeError.lean#L10-L26)

## Theorem 2. Critical hard-core model

At the tree uniqueness threshold, the machine approximates

$$
Z_{\mathrm{HC}}(G,\lambda_c)
= \sum_{\substack{I\subseteq V\\ I\text{ independent}}} \lambda_c^{|I|},
\qquad
\lambda_c(\Delta)=\frac{(\Delta-1)^{\Delta-1}}{(\Delta-2)^\Delta}
$$

in time polynomial in $n+m$. [Lean proof](lean-tm2/FPTASBoth/HardMachine.lean#L20-L34)

[Lean 4.37.0](lean-tm2) · [Verification](lean-tm2/README.md#verification) · [Axiom audit](lean-tm2/audit/axioms.txt) · [Lean 4.33.1](lean)

## Papers

- [Ising](paper/ising.pdf) gives an FPTAS even when the degree grows with the graph. The [Lean formalization](lean/CriticalCounting/Threshold) of this extension is partial.
- [Hard-core](paper/hard-core.pdf) gives a QPTAS for vertex activities chosen independently in $[0,\lambda_c(\Delta)]$.
