# critical-counting

Lean 4 formalization (**partial, in progress**) of

> **Critical Ising and Hard-Core Counting: a compact self-contained proof** (December 2026)
> — [`paper/Critical_Ising_and_Hard_Core_Compact_Proof.pdf`](paper/Critical_Ising_and_Hard_Core_Compact_Proof.pdf)

**Scope, stated plainly.** Theorem 1 of the paper (deterministic FPTAS for zero-field Ising
with `|t_e| ≤ 1/d`; deterministic `exp(O_Δ(1 + log((n+2)/ε))^{C_Δ})` approximation for hard-core
at `λ_c`) is **not** verified in Lean. What is machine-checked are the self-contained finite,
algebraic and deterministic steps of the proof listed below. The analytic estimates on which
Theorem 1 rests — the Ising coefficient tail (2), walk norm (3) and loss propagation (4), the
simple-walk geometry of Appendix C and the hard-core forecast estimate of Appendices D–E — and
all running-time claims (no cost model is formalized) are open.

Every listed theorem builds with **no `sorry`, `admit`, `axiom` or `native_decide`** and depends
only on Lean's standard axioms `propext`, `Classical.choice`, `Quot.sound`
([`lean/audit/axioms.txt`](lean/audit/axioms.txt), produced by [`lean/Audit.lean`](lean/Audit.lean)).
These are machine-checked Lean proofs; no human has yet reviewed that each Lean *statement*
matches the paper's intent (the module docstrings quote the paper and list deviations).

## Build

Lean `v4.33.1`, Mathlib `v4.33.1` (rev `0df444a`).

```sh
cd lean
lake exe cache get          # Mathlib oleans
lake build                  # the library CriticalCounting
lake env lean Audit.lean    # axiom audit (compare with audit/axioms.txt)
```

## The two algorithms

Goal: formalize both algorithms of Theorem 1. Each algorithm is written as a Lean definition, and
its correctness is proved *conditionally*: every analytic estimate of the paper that is not yet
proved in Lean is an explicit, named hypothesis, and everything else is machine-checked.

**Hard-core at `λ_c` (§2) — conditional correctness proved** (`HardCore/Algorithm.lean`,
`HardCore/History.lean`, `HardCore/Main.lean`, theorem `hardcore_algorithm_correct`):
the algorithm deletes the vertices in a given order and multiplies the factors
`1 + λ_c ∏_i sech² ŷ_i` (`hcEstimate`), where each angle `ŷ_i` of a port of the deleted vertex is the root
prediction of a backward ridge regression over directed histories (`RegressionRun`).  If every regression
run met by the algorithm satisfies `RootRun`, then `|log Ẑ − log Z(G)| ≤ 2n(d+1)(ε₁ + δF)`.

* Proved: the directed history tree with slot erasures and the exact recursion `Y = F(children)`
  (`PortNumbering.gibbs`, `Yt_gibbs`); no live history at depth `≥ n` (`runF_lt_card`); the
  exact pushforward of the live law through the slots (`truePush`) and `Y = F(C(Y ∘ pull))` on live records
  (`trueGibbs`); existence of ridge minimisers; the backward error recursion `a_t ≤ a_{t+1} + η`
  (`RegressionRun.err_step`) with explicit `η = 2B√εG + √τ BF + δr√m + κ`; the root
  error; the exact deletion product with true angles (`hcZ_eq_hcEstimate_true`); log-error
  propagation (`abs_log_hcEstimate_sub_le`).
* Hypotheses (the paper's analytic inputs): entrywise Gram matching within `εG` of the
  constructed record measures (`gram_cur`, `gram_pull`; Appendix A and §2 "Finite measures"),
  the empirical nonlinear identity within `κ` (`nonlin`; §2, derived in the paper from the forecast
  estimate by Cauchy contours), and the forecast comparator with `ℓ¹` bound `BF` and root accuracy
  `δF` (Appendices C–E).  Running time: not yet formalized (no cost model).
* Non-vacuity: the hypotheses are jointly satisfiable for every graph (`rootRun_exists`,
  `hardcore_hypotheses_consistent`: exact-information runs with `εG = κ = δF = 0` give error
  `→ 0` as `τ → 0`; this instance uses exponentially many tests and says nothing about time).

**Ising with `|t_e| ≤ 1/d` (§1) — conditional correctness proved** (`Ising/Series.lean`,
`Ising/Algorithm.lean`, `Ising/RatioBounds.lean`, theorem
`Ising.portExpansion_algorithm_eps_of_coeffTail`): on the port expansion `G̃`, delete the ports in any
order and multiply the factors `1 + Σ_{k=1}^{K} orc(U, x, k)` (`Ising.algorithm`), where `orc` supplies
approximate cycle-series coefficients `[z^k] B_{G̃[U]}(x)`.  With `K = truncOrder …` and oracle accuracy
`η = oracleTol …` (explicit, `K = O_Δ(log(n/ε))`), `|log Ẑ − log Z_I(G)| ≤ ε`.

* Proved: the polymer polynomial `Z_U(z)` and the power series `B_U(x) = Z_U/Z_{U−x} − 1`;
  `Z_U(1) = Z_{U−x}(1)(1 + Σ_k [z^k]B_U(x))` from the tail bound alone (Cauchy product with a polynomial;
  no complex analysis); truncation error `A r^K/(1 − r)`; positivity of every residual `Z`; the ratio
  bounds `Z_U/Z_{U−x} ≤ 8` and `≥ c_Δ > 0` on the port expansion (`portExpansion_ratio_le`,
  `portExpansion_ratio_ge`; the lower bound by spin flips of port blocks instead of the paper's pinned
  pieces, with an unoptimised constant); log-error propagation; explicit parameter choices.
* Hypotheses: the coefficient tail (2) `|[z^k]B_U(x)| ≤ 3d(1−1/d)^{k−1}` for all residuals
  (`CoeffTail`; §1.2–1.3) and the accuracy of the numerical coefficient device at the queried pairs
  (`OracleAccurate`; §1.3–1.4 and Appendix A).  Running time: not yet formalized.

## Claim inventory

✅ proved in Lean  ·  🟡 deterministic skeleton proved, analytic inputs as explicit hypotheses  ·
⬜ not formalized  ·  🔢 numerical evidence only (not a proof)

### §1 Ising

| Paper claim | Status | Lean |
|---|---|---|
| §1.1 Equality-port reduction: the port-expanded graph has the same normalized partition function | ✅ | `Ising.WeightedMultigraph.Z_expand`, `Ising.Z_portExpansion` |
| §1.1 Expanded graph is subcubic, loopless, `nΔ` ports | ✅ | `degree_expand_le`, `degree_portExpansion_le`, `portExpansion_isLoopless`, `card_ports_expand`, `exists_subcubic_expansion` |
| §1.1 Proposal `P(e,f) = w(f)h(f)/h(e)`, row bound, word probabilities | ⬜ | |
| §1.2 Even-subgraph (high-temperature) expansion of `Z_I` | ✅ | `Ising.WeightedMultigraph.Z_eq_sum_isEven` |
| §1.2 In a subcubic residual, even subgraphs have degrees in {0,2}; connected polymers are 2-regular | ✅ | `degIn_eq_zero_or_two`, `polymersThrough_degIn` |
| §1.2 Deletion identity behind (1): `Z_H(z) = Z_{H−x}(z) + z Σ_{C∋x} w(C) Z_{H−V(C)}(z)` | ✅ | `ZPoly_eq_add_sum`, `Z_induce_eq_add_sum` (real `z`) |
| §1.2 Product form of (1) and its ordered-tree expansion | ⬜ | |
| §1.2 Coefficient tail (2): `|[z^k]B_H(x)| ≤ 3d(1−1/d)^{k−1}` | ⬜ 🔢 | brute force on port-expanded K₄, K₃,₃, prism (Δ=3, k ≤ 8): max ratio 0.08 — [`checks/eq2_bruteforce.py`](checks/eq2_bruteforce.py) |
| §1.3 Walk-norm bound (3) | ⬜ | |
| §1.4 Ratio bounds in physical vertex removal (`≤ 8`, `≥ c_Δ`) | ✅ | `portExpansion_ratio_le`, `portExpansion_ratio_ge` |
| §1.2 Truncation at `K = O(log(n/ε))` at `z = 1`, telescoped product, relative error | ✅ (given (2)) | `ZPoly_one_eq_mul_tsum`, `abs_tsum_sub_sum_le`, `algorithm_correct` |
| §1.4 Loss propagation (4), numerical device | ⬜ | |

### §2 Hard-core

| Paper claim | Status | Lean |
|---|---|---|
| `λ_c = d^d/(d−1)^{d+1}`, `F(y) = arsinh(√λ ∏ sech y_i)`, `y∗ = artanh(1/√d)` | ✅ defs | `lamC`, `angF`, `yStar` |
| `y∗` is the fixed point of `F`; angles lie in `[0,2)` | ✅ | `angF_yStar`, `angF_mem_Ico` |
| Hard-core recursion, occupation angle, `tanh² Y = p`, `sech² Y` = vacancy | ✅ | `hcZ_rec`, `hcAngle`, `tanh_sq_hcAngle`, `sech_sq_hcAngle` |
| `Y = F(y)` by factoring joint vacancy in slot order (missing slots = angle 0) | ✅ | `hcAngle_eq_angF` |
| Directed setting: at most `d` live slots when the predecessor is vacant | ✅ | `card_alive_nbrs_le` |
| Contraction: `F` is 1-Lipschitz for root-mean-square distance (numerator `D + λ(1 − dΣp_i) ≥ 0`) | ✅ | `gap_ineq`, `angF_sq_sub_le` (all real tuples; AM–GM proof instead of convexity) |
| Forecast estimate `‖f − proj f‖₂ ≤ e^{−L}`, `h = L^{O(1)}` (Appendices D–E) | ⬜ | main open input |
| Finite measures: greedy record choice ("`4D + 2` per step") | ✅ | `Integration.norm_sq_sum_le_of_inner_le` |
| Gram matching controls `L²` norms within `‖c‖₁√ε` | ✅ | `abs_sqrt_quad_sub_le` |
| Empirical nonlinear identity (product estimate, Cauchy contours) | ⬜ | |
| Backward ridge regression: projection in the augmented space | ✅ | `pythag_of_min`, `ridge_error` |
| Backward chain `a_t ≤ a_{t+1} + O(δ^{1/4})` ⇒ `a_0 ≤ H·O(δ^{1/4})` | 🟡 | `wnorm_angF_clip_le`, `backward_chain` (forecast, identity and Gram-matching inputs are hypotheses) |
| Deletion telescoping `Z = ∏ (1 + λ ∏ sech² Y_i)` | ✅ | `hcZ_eq_prod_cosh_sq`, `cosh_sq_hcAngle_eq`, `hcZ_ratio_eq_delFactor` |
| Log factors have coordinate derivatives ≤ 2; relative error of the assembled product | ✅ | `log_factor_lipschitz`, `abs_log_prod_factors_sub_le` |
| Running time `exp((1 + log((n+2)/ε))^{O_Δ(1)})` | ⬜ | no cost model |

### Appendices

| Paper claim | Status | Lean |
|---|---|---|
| A (Tape 1): greedy averaging with approximate Gram, `O(M^{−1/2} + √ζ)` | ✅ | `Integration.IsGreedy.norm_mean_sub_le` (`C/√M + √(6ζ)`), executable rational version `qSeq_norm_mean_sub_le` |
| A: fixed-arity Markov integral; locally normalized component tapes (Tape 2) | ⬜ | |
| A (Tape 3): `|N/Q − N′/Q′| ≤ 2δ/Q` | ✅ | `Integration.abs_div_sub_div_le`, `norm_div_sub_div_le` |
| B/E: degree-k ANOVA projection has sup norm `≤ ‖f‖∞ Σ_{j≤k} C(m,j) 2^j`; components orthogonal | ✅ | `Integration.abs_anova_le`, `abs_anovaTrunc_le`, `sum_anova`, `anova_orthogonal` |
| B: Walsh inversion and Parseval; exact sign-averaging of restricted coefficients; binomial thinning of degree (`E s^{deg} → (1+p(s−1))^{deg}`); decision trees of depth `D` have Fourier degree `≤ D`; transfer "restriction trees with depth-moment budget ⇒ `tail ≤ C e^{−ck}`" | ✅ | `Fourier.walsh_inversion`, `walsh_parseval`, `retained_degree_pgf`, `spectralMoment_restrict`, `DecisionTree.coeff_zero_of_depth_lt`, `tail_le_of_treeDepthMoment` |
| B/E: width-2 CNF on the Boolean cube has squared Walsh tail `Σ_{|A|≥k} f̂(A)² ≤ 4 e^{−k log(129/128)}` (random restriction, canonical decision tree, switching encoder) | ✅ | `Fourier.Switch.twoCNF_exponential_Walsh_tail : Fourier.BooleanTail` (`Fourier/Switch*.lean`) |
| B/E: general independent coordinates (selector-bit extension) and its use for chronological validity | ⬜ | |
| C: endpoint heat, row bubble (G1); scores (G2)–(G4); short-window partition (G5) | ⬜ | |
| D: (U1)–(U22), transport (T1)–(T3), (A1)–(A4e), (H1)–(H2) | ⬜ | |
| E: triangular algebra, order induction (I)–(II), midpoint coordinates, replacements | ⬜ | |

## Layout

```
lean/CriticalCounting/HardCore/    Params, Contraction, Recursion, Regression, Assembly, Algorithm, History, Main, Witness
lean/CriticalCounting/Integration/ Greedy, GreedyRat, Ratio, Anova
lean/CriticalCounting/Ising/       Defs, EqualityPort, EvenSubgraph, CycleRecursion, Series, Algorithm, RatioBounds
lean/CriticalCounting/Fourier/     BooleanTail, Switch* (Boolean 2-CNF switching lemma and Walsh tail)
lean/Audit.lean, lean/audit/       axiom audit
checks/                            numerical sanity checks (evidence, not proofs)
paper/                             the paper
```
