# Counting at the tree uniqueness threshold

For every fixed degree bound $\Delta \ge 3$, we verify deterministic FPTASs for both partition functions on a [single multitape Turing machine](lean-tm2/FPTASBoth.lean).

| Model and Lean proof | Parameters |
| --- | --- |
| [Zero-field Ising](lean-tm2/FPTASBoth/Ising/RelativeError.lean) | Rational edge weights $\beta_e \in [(\Delta-2)/\Delta,\Delta/(\Delta-2)]$ |
| [Hard-core](lean-tm2/FPTASBoth/HardMachine.lean) | Uniform activity $\lambda_c(\Delta)=(\Delta-1)^{\Delta-1}/(\Delta-2)^\Delta$ |

[Lean 4.37.0](lean-tm2) · [Verification](lean-tm2/README.md#verification) · [Axiom audit](lean-tm2/audit/axioms.txt) · [Lean 4.33.1](lean)

## Papers

- [Ising](paper/ising.pdf) gives an FPTAS even when the degree grows with the graph. The [Lean formalization](lean/CriticalCounting/Threshold) of this extension is partial.
- [Hard-core](paper/hard-core.pdf) gives a QPTAS for vertex activities chosen independently in $[0,\lambda_c(\Delta)]$.
