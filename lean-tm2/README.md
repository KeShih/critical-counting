# Polynomial-time Turing machines for Ising and hard-core

For each fixed degree bound $\Delta \ge 3$, [`FPTASBoth.tagged_machine`](FPTASBoth.lean) gives one machine and one time polynomial for both models. A tag selects the model. With unary precision $m=\left\lceil\frac{1}{\varepsilon}\right\rceil$, the rational output has relative error at most $\frac{1}{m} \le \varepsilon$.

| Model | Input | Error and step bounds |
| --- | --- | --- |
| Ising | [Graph with rational edge weights](FPTASBoth/Ising/Spec.lean) | [`Ising.relative_error`](FPTASBoth/Ising/RelativeError.lean) |
| Hard-core | [Graph at the critical activity](CritFPTAS/Spec.lean) | [`HardInput.relative_error`](FPTASBoth/HardMachine.lean) |

Both proofs use Mathlib's `TM2ComputableInPolyTime` with finite stack alphabets. The Ising step bound includes the bit lengths of the weights.

## Verification

Run from the repository root with Lean 4.37.0. The [manifest](lake-manifest.json) pins Mathlib, CSLib and CSLib Frontier.

```sh
cd lean-tm2
lake exe cache get
lake build FPTASBoth AuditBoth AuditJointSource
```

[The audit](AuditJointSource.lean) found no unexpected axioms in 189,518 declarations. All 13 selected results use exactly `propext`, `Classical.choice` and `Quot.sound`. The logs predate the removal of local paths from comments.

[Theorem statements](audit/theorems.txt) · [Axioms](audit/axioms.txt) · [Build summary](audit/summary.txt)

<details>
<summary>Earlier Lean 4.33.1 proofs and small-graph checks</summary>

From the repository root, run the following to check the [earlier cost proofs](../lean) and the [partial results for arbitrary degree](../lean/CheckThreshold.lean).

```sh
python3 checks/critical_ising.py --large
cd lean
lake exe cache get
lake build CriticalCounting.Threshold CritFPTAS CriticalCounting.Walks.Cost.IsingPoly
lake env lean CheckThreshold.lean
lake env lean CheckIsing.lean
lake env lean CheckHardCore.lean
```

</details>
