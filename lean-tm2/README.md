# Polynomial-time Turing machines for Ising and hard-core

For each fixed degree bound $\Delta \ge 3$, [`FPTASBoth.tagged_machine`](FPTASBoth.lean) gives one machine and one time polynomial for both models. A tag selects the model. With unary precision $m=\left\lceil\frac{1}{\varepsilon}\right\rceil$, the rational output has relative error at most $\frac{1}{m} \le \varepsilon$.

| Model | Input | Error and step bounds |
| --- | --- | --- |
| Ising | [Graph with rational edge weights](FPTASBoth/Ising/Spec.lean) | [`Ising.relative_error`](FPTASBoth/Ising/RelativeError.lean) |
| Hard-core | [Graph at the critical activity](CritFPTAS/Spec.lean) | [`HardInput.relative_error`](FPTASBoth/HardMachine.lean) |

Both proofs use Mathlib's `TM2ComputableInPolyTime` with finite stack alphabets.

## Running time

Let $n$ and $q$ be the numbers of vertices and edges. Let $L$ be the total bit length of the numerators and denominators of the reduced Ising weights. For each fixed $\Delta\ge 3$, the two graph theorems give polynomials $P_\Delta$ and $Q_\Delta$ such that

$$
\begin{aligned}
T_{\mathrm{Ising}} &\le P_\Delta\bigl(2n+m+2+(16n+22)q+8L\bigr),\\
T_{\mathrm{HC}} &\le Q_\Delta\bigl(n+m+2+n^2(2n+3)\bigr).
\end{aligned}
$$

These bounds count machine steps on the canonical graph encodings. Lean proves the existence of the polynomials without specifying their degrees. The exponent $64$ in the [Ising paper](../paper/ising.pdf) applies to its separate bit-operation analysis after input scanning.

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
