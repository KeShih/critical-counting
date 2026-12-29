# Deterministic FPTASs on multitape Turing machines

For each integer $\Delta \ge 3$, [`FPTASBoth.both`](FPTASBoth.lean) proves the two machine specifications for graphs of maximum degree at most $\Delta$. [`FPTASBoth.tagged_machine`](FPTASBoth.lean) gives a single machine with a common time polynomial. It accepts a model tag and the corresponding graph input, and returns a binary encoding of a rational number.

For any $\varepsilon>0$, supply the unary precision $m=\lceil 1/\varepsilon\rceil$. On the graph inputs described below, the estimate $\widehat Z$ satisfies

$$
\left|\widehat Z/Z-1\right| \le 1/m \le \varepsilon.
$$

The machine and its polynomial may depend on $\Delta$. The step bound holds for every encoded input tuple, even when the assumptions for accuracy fail. The statements make no claim about strings outside the encodings.

## The two guarantees

- **Ising.** The [input](FPTASBoth/Ising/Spec.lean) gives a unary vertex count, a lexicographically ordered list of edges with binary endpoints and rational weights, and the precision. For each edge, unequal spins have weight one and equal spins have weight $\beta_e \in [(\Delta-2)/\Delta,\Delta/(\Delta-2)]$. The [graph theorem](FPTASBoth/Ising/RelativeError.lean) includes the bit lengths of the weights in its step bound. The Ising paper also treats growing degree. The machine theorem here fixes the degree bound.
- **Hard-core.** Every vertex has activity $\lambda_c(\Delta)=(\Delta-1)^{\Delta-1}/(\Delta-2)^\Delta$. The [specification](CritFPTAS/Spec.lean) uses a unary vertex count, a list of binary endpoint pairs and the precision. [`HardInput.selected`](FPTASBoth/HardTarget.lean) obtains constants satisfying both the resource and error bounds. [`HardInput.finite_machine`](FPTASBoth/HardMachine.lean) runs the original algorithm with these constants, and `HardInput.relative_error` bounds the steps on the canonical graph encoding.

Both proofs use Mathlib's `TM2ComputableInPolyTime` and prove that every stack alphabet is finite. The common library handles [arithmetic](FPTASBoth/Arithmetic.lean), [loops](FPTASBoth/Loop.lean), [encoding conversion](FPTASBoth/Binary.lean) and [model selection](FPTASBoth/Dispatch.lean).

## Verification

This is a separate Lake project from [the Lean 4.33.1 development](../lean). It uses Lean 4.37.0 and CSLib Frontier v4.37.0. The [manifest](lake-manifest.json) fixes the dependency revisions, including Mathlib and CSLib. The default build omits the audit targets. To include them, run the following commands from the repository root.

```sh
cd lean-tm2
lake exe cache get
lake build FPTASBoth AuditBoth AuditJointSource
```

[`AuditJointSource.lean`](AuditJointSource.lean) checks all declarations in the three project libraries. It requires exactly `[propext, Classical.choice, Quot.sound]` for 13 selected results and permits subsets for the remaining declarations. [`AuditBoth.lean`](AuditBoth.lean) also prints the machine statements. To inspect the statements and rerun the checks with the built imports, use the following commands from this directory.

```sh
lake env lean AuditBoth.lean
lake env lean AuditJointSource.lean
```

The [recorded audit](audit/axioms.txt) covered 189,518 declarations, including 138,974 theorems. The [statements](audit/theorems.txt), [build and audit summary](audit/summary.txt) and [hard-core dependency scan](audit/hard-core-scan.txt) come from the Lean 4.37.0 verification build. Local path prefixes in source comments were removed for publication. The proof text is unchanged. The published checkout has not undergone a separate Lake rebuild.
