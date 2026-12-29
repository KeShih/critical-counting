# Polynomial-time Turing machines for Ising and hard-core

The [Ising machine](DegreeFree/Ising/Uniform.lean#L39-L51) and its time polynomial are uniform in $\Delta$. For each fixed degree bound $\Delta \ge 3$, [`FPTASBoth.tagged_machine`](FPTASBoth.lean) gives one machine and one time polynomial for both models. A tag selects the model. With unary precision $m=\left\lceil\frac{1}{\varepsilon}\right\rceil$, the rational output has relative error at most $\frac{1}{m} \le \varepsilon$.

| Model | Input | Error and step bounds |
| --- | --- | --- |
| Ising | [Graph with rational edge weights](FPTASBoth/Ising/Spec.lean) | [`Ising.Uniform.relative_error`](DegreeFree/Ising/Uniform.lean#L39-L51) |
| Hard-core | [Graph at the critical activity](CritFPTAS/Spec.lean) | [`HardInput.relative_error`](FPTASBoth/HardMachine.lean) |

Both proofs use Mathlib's `TM2ComputableInPolyTime` with finite stack alphabets.

## Running time

Let $n$ and $q$ be the numbers of vertices and edges. Let $L$ be the total bit length of the numerators and denominators of the reduced Ising weights. The Ising theorem gives one polynomial $P$ for all $\Delta\ge 3$. The hard-core theorem gives a polynomial $Q_\Delta$ for each fixed $\Delta$. The step bounds are

$$
\begin{aligned}
T_{\mathrm{Ising}} &\le P\bigl(2n+m+2+(16n+22)q+8L\bigr),\\
T_{\mathrm{HC}} &\le Q_\Delta\bigl(n+m+2+n^2(2n+3)\bigr).
\end{aligned}
$$

These bounds count machine steps on the canonical graph encodings. Lean proves the existence of the polynomials without specifying their degrees.

The [binary Ising evaluator](Ising64/Serialize.lean#L56-L66) takes rational $\varepsilon$ directly. In the [bit-cost model](Ising64.md), Lean bounds its time by $36B+C\left(\frac n\varepsilon\right)^{64}$, where $B$ counts every bit of the input and $C$ is independent of $\Delta$.

## Verification

Run from the repository root with Lean 4.37.0. The [manifest](lake-manifest.json) pins Mathlib, CSLib and CSLib Frontier.

```sh
cd lean-tm2
lake exe cache get
lake build FPTASBoth AuditBoth AuditJointSource
lake build DegreeFree AuditDegreeFree
lake build Ising64 AuditIsing64
```

[The joint audit](AuditJointSource.lean) found no unexpected axioms in 189,518 declarations. All 13 selected results use exactly `propext`, `Classical.choice` and `Quot.sound`. The logs predate the removal of local paths from comments.

[Uniform Ising audit](audit/ising-uniform.txt) · [Bit-cost audit](audit/ising-bit-cost.txt)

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
