# critical-counting

Lean 4 formalization (**partial, in progress**) of

> **Critical Ising and Hard-Core Counting: a compact self-contained proof** (December 2026)
> — [`paper/Critical_Ising_and_Hard_Core_Compact_Proof.pdf`](paper/Critical_Ising_and_Hard_Core_Compact_Proof.pdf)

**Scope, stated plainly.** Theorem 1 of the paper (deterministic FPTAS for zero-field Ising
with `|t_e| ≤ 1/d`; deterministic `exp(O_Δ(1 + log((n+2)/ε))^{C_Δ})` approximation for hard-core
at `λ_c`) is **not** verified in Lean. What is machine-checked are the self-contained finite,
algebraic and deterministic steps of the proof listed below. The analytic estimates on which
Theorem 1 rests are partly proved: the Ising coefficient tail (2), walk norm (3), loss propagation
(4) and the stability limit are proved; Appendix A integration at every fixed arity is proved for a
single Markov forest; much of Appendix D.3 ((U1)–(U6) and parts of (U8), (U19)) and the algebra of
Appendix E are proved. The run-geometry estimates of Appendix C, (G1)–(G5) including the
probabilistic score claims and (G4), are proved for every `d ≥ 2`, uniformly over graphs of maximum
degree `≤ d + 1` (`Walk/AppendixC.lean`). One exception remains: the closing "consequently" clause of
(G5), which D.2 uses, is not formalized. Open: the forecast estimate of Appendices C–E as a whole (`ForecastTheorem`),
locally normalized component tapes with binary observations across components (Tape 2), the
graph-to-tape construction of the Ising device, and **all running-time claims: no cost model is
formalized**. Without one, every "the construction is accurate" hypothesis below is satisfiable by
exact, exponential-time values, so the conditional theorems state correctness, not efficiency.
Words such as "executable", "compiled", "cached" and "materialized" below mean that a Lean definition
is computable and is proved to equal the paper's quantity. They say nothing about how the generated
code runs. For example, inspection of the generated C for `Integration/Tapes/CachedMessages.lean`
shows that the "cached" rows are eta-expanded closures. Each lookup rebuilds `dom.map` and re-enters
the previous rows recursively, so the current compiled form is not known to run in polynomial time.

Every listed theorem builds with **no `sorry`, `admit`, `axiom` or `native_decide`** and depends
only on Lean's standard axioms `propext`, `Classical.choice`, `Quot.sound`
([`lean/audit/axioms.txt`](lean/audit/axioms.txt), produced by [`lean/Audit.lean`](lean/Audit.lean);
exhaustive audits of every declaration of the later modules: [`lean/AuditWave1.lean`](lean/AuditWave1.lean),
[`lean/AuditWave2.lean`](lean/AuditWave2.lean), [`lean/AuditWave3.lean`](lean/AuditWave3.lean) → `lean/audit/axioms_wave1.txt`, `axioms_wave2.txt`, `axioms_wave3.txt`).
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

**Hard-core at `λ_c` (§2) — end-to-end correctness conditional only on `ForecastTheorem`**
(`HardCore/Wiring/Main.lean`, theorem `Wiring.hardcore_correct_of_forecast`): for every simple graph
of maximum degree `≤ d+1`, every vertex order and every `ε > 0`, the algorithm `hcAlgorithm` (deletion
product on the residual graphs, ridge regressions over seed records with ANOVA projections onto
`span D_t(h)`, empirical record measures from a piece supplier) satisfies `|log Ẑ − log Z(G)| ≤ ε`,
given `ForecastTheorem` and Gram-matching pieces (`GramPieces`; satisfied by the exact supplier,
`hardcore_correct_exact_pieces`, and constructed with the derandomized greedy of §2 "Finite measures"
in `HardCore/Gram/`, `gramMeasures_spec`, whose support size is not yet bounded). No running time.

Earlier layer — **conditional correctness** (`HardCore/Algorithm.lean`,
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
  the empirical nonlinear identity within `κ` (`nonlin`; §2 — now **derived** by
  `Product.nonlin_of_inputs` from the primitive per-step inputs `Product.StepInputs`: forecast
  accuracy of the current angle and of analytic readouts at a coarse and a fine order, Gram matching
  of the test list and its pair products, the pushforward, coefficient bounds; the product, clipping
  and slot estimates and the contour identity are proved, and `κ ≤ C_d δ^{1/4}` under the paper's
  parameter relations, `nonlin_of_inputs_order`), and the forecast comparator with `ℓ¹` bound `BF` and root accuracy
  `δF` (Appendices C–E).  Running time: not yet formalized (no cost model).
* Seed records (`HardCore/Seeds/`): the nominal Markov path, dyadic midpoint quantile seeds and the
  seed law (`seed_path_law`, `seed_nomPath_law`), records with next-time seeds, the pushforward for
  next-time span functions (`seedPush`, `seed_push_field`) and the Gibbs identity (`seedGibbs`); the
  forecast estimate is stated as `ForecastTheorem` (**not proved**; it holds trivially when
  `h ≥ 2|S|`, `forecastEstimate_of_card_le`). `Seeds/Reset.lean` (contributed via the Dot helper
  branch, rechecked here) bridges records to `StepInputs` by resetting unused future calendars in the
  auxiliary target law (`seedTarget_push`, `seedTarget_forecast_norm`, `regressionOfSeedTargets`).
  `Residual.algorithm_correct` (Dot handoff, rechecked) re-bases each estimator call on the induced
  residual graph `G[S]` (ports to deleted vertices become missing, labels kept) and proves the deletion
  product's error `≤ 2n(d+1)η` from an estimator accurate within `η` at every good root of every
  residual; `Residual.forecast` instantiates `ForecastTheorem` there. `seedRootEvalError` (Dot,
  rechecked) bounds the root prediction of a seed-record regression by `H·η + δF`;
  `Product.guardedMerge_correct` (Dot, rechecked) merges the per-pattern empirical pieces with
  total mass `≤ 1` and Gram loss `2|β|ε`. Not yet composed into one theorem; Gram matching for the
  seed records is not constructed.
* Non-vacuity: the hypotheses are jointly satisfiable for every graph (`rootRun_exists`,
  `hardcore_hypotheses_consistent`: exact-information runs with `εG = κ = δF = 0` give error
  `→ 0` as `τ → 0`; this instance uses exponentially many tests and says nothing about time).

**Ising with `|t_e| ≤ 1/d` (§1) — correctness proved conditional only on the coefficient oracle**
(`Ising/Series.lean`, `Ising/Algorithm.lean`, `Ising/RatioBounds.lean`, `Ising/Tail/Main.lean`, theorem
`Ising.portExpansion_algorithm_eps_of_oracle`): on the port expansion `G̃`, delete the ports in any
order and multiply the factors `1 + Σ_{k=1}^{K} orc(U, x, k)` (`Ising.algorithm`), where `orc` supplies
approximate cycle-series coefficients `[z^k] B_{G̃[U]}(x)`.  With `K = truncOrder …` and oracle accuracy
`η = oracleTol …` (explicit, `K = O_Δ(log(n/ε))`), `|log Ẑ − log Z_I(G)| ≤ ε`.

* Proved: the polymer polynomial `Z_U(z)` and the power series `B_U(x) = Z_U/Z_{U−x} − 1`;
  `Z_U(1) = Z_{U−x}(1)(1 + Σ_k [z^k]B_U(x))` from the tail bound alone (Cauchy product with a polynomial;
  no complex analysis); truncation error `A r^K/(1 − r)`; positivity of every residual `Z`; the ratio
  bounds `Z_U/Z_{U−x} ≤ 8` and `≥ c_Δ > 0` on the port expansion (`portExpansion_ratio_le`,
  `portExpansion_ratio_ge`; the lower bound by spin flips of port blocks instead of the paper's pinned
  pieces, with an unoptimised constant); log-error propagation; explicit parameter choices.
* Proved as well: the coefficient tail (2) `|[z^k]B_U(x)| ≤ 3d(1−1/d)^{k−1}` for every residual of the
  port expansion (`Ising.portExpansion_coeffTail`, `Ising/Tail/`: re-derived tree expansion for
  parent-dependent orientations, splice encoding of trees as proposal words, active-list decoder with
  exactly `k − 1` forced closures each of probability `≤ 1 − 1/d`, injectivity), and the walk norm (3)
  `M(r_R) ≤ C_Δ(1 − M(R))^{−2}` with `C_3 = 150` (`Ising.WalkNorm.walkNorm`, `Ising/WalkNorm/`).
* Hypothesis: the accuracy of the numerical coefficient device at the queried pairs
  (`OracleAccurate`; §1.4 and Appendix A).  Running time: not yet formalized.
* The device, conditionally (`Ising/Device/`, `Device.portExpansion_algorithm_eps_of_device_polymer`):
  exact shape decomposition of the coefficient, retained laws dominated by the unrestricted ones,
  deficit propagation with a constant per tree link, the device error budget; its inputs are the
  stability limit and (4) (both proved) and `Tape2Accurate`, the Appendix A Tape-2 accuracy of the
  normalized retained expectations — satisfiable by exact values, so this is the §1.4 bias accounting,
  not the numerical device itself. `Device.tapeBridge_hypothesis_trivial` shows that the
  `TapeBridge` plan interface carries no information unless plan weights are pinned down.
* The Ising-specific spine route (Dot helper notes, refereed with no mathematical error found) is a
  candidate replacement for Tape 2; its Lean pieces are `Ising/SpineGram.lean`, `SpineKernel.lean`,
  `SpineScalar.lean`, `Proposal/Batch.lean`, `AncestorMask.lean`.
* §1.4 pieces (Dot handoff, rechecked): loss propagation (4) with constant `16 C_Δ`
  (`Ising.WalkNorm.Loss.loss_propagation`), invariance of the ball `M(T) ≤ 1/8` under the stability
  map for `ξ C_Δ ≤ 1/32` (`stepMass_ball`) and its ordered Lipschitz bound (`stepMass_lipschitz`);
  `Ising.portExpansion_algorithm_eps_of_tapes`: if for every query the true coefficient is within
  `η/2` of a finite weighted sum of exact binary Markov-forest integrals ("plans"), the algorithm with
  the deterministic binary tape procedure of Appendix A in place of the oracle is correct. This is a
  composition step: without size bounds on the plans the hypothesis is trivially satisfiable, and
  constructing small plans from the graph (the device proper) is open.
* First coefficient from raw graph data (`Ising/PortEvents/GraphFirst.lean`, Dot handoff, rechecked):
  `RationalPort.FiniteGraph.solve` is a compiled ℚ-valued function of the finite graph data
  (endpoints, rational weights, ports, residual, launch, sample size `m`). It is within
  `3(Δ−1)(vΔ)²/√m` of the exact `[z¹]B` (`solve_error`). This discharges the oracle for `k = 1` only.
  Coefficients `2 ≤ k ≤ K` need the §1.4 device and are open. "Compiled" is not a running-time
  statement: there is no cost model.

## Claim inventory

✅ proved in Lean  ·  🟡 deterministic skeleton proved, analytic inputs as explicit hypotheses  ·
⬜ not formalized  ·  🔢 numerical evidence only (not a proof)

### §1 Ising

| Paper claim | Status | Lean |
|---|---|---|
| §1.1 Equality-port reduction: the port-expanded graph has the same normalized partition function | ✅ | `Ising.WeightedMultigraph.Z_expand`, `Ising.Z_portExpansion` |
| §1.1 Expanded graph is subcubic, loopless, `nΔ` ports | ✅ | `degree_expand_le`, `degree_portExpansion_le`, `portExpansion_isLoopless`, `card_ports_expand`, `exists_subcubic_expansion` |
| §1.1 Proposal `P(e,f) = w(f)h(f)/h(e)`: `1/d ≤ h ≤ 1`, row bound after deletions, forward edges `≥ 1/d`, word telescoping with ratios in `[1/d, d]` / `[1/(3d), 1/3]`, complete transit `= 1/d` | ✅ | `Ising/Proposal/` (`Basic.lean`, `Words.lean`) |
| §1.2 Even-subgraph (high-temperature) expansion of `Z_I` | ✅ | `Ising.WeightedMultigraph.Z_eq_sum_isEven` |
| §1.2 In a subcubic residual, even subgraphs have degrees in {0,2}; connected polymers are 2-regular | ✅ | `degIn_eq_zero_or_two`, `polymersThrough_degIn` |
| §1.2 Deletion identity behind (1): `Z_H(z) = Z_{H−x}(z) + z Σ_{C∋x} w(C) Z_{H−V(C)}(z)` | ✅ | `ZPoly_eq_add_sum`, `Z_induce_eq_add_sum` (real `z`) |
| §1.2 Identity (1) in `ℝ⟦z⟧`: `B_H(x) = z Σ_{C∋x} w(C) ∏_{v∈C∖x} (1 + B_{H_v}(v))^{−1}`, telescoping to `Z_{H−V(C)}/Z_{H−x}`, independent of orientation | ✅ | `Ising.WeightedMultigraph.Bser_eq_sum_prod`, `ratio_eq_prod`, `stackProd_indep` (`Ising/Cycles/Telescoping.lean`) |
| §1.2 Expansion into ordered trees of cycles; every tree of size `k` has sign `(−1)^{k−1}` with the positive envelope; signed parameters are dominated tree by tree by the envelope | ✅ | `coeff_succ_Bser_eq_sum_trees`, `coeff_succ_Bser_eq_neg_one_pow_mul`, `abs_coeff_succ_Bser_le_trees`, `abs_coeff_Bser_le` (`Ising/Cycles/Trees.lean`, `Envelope.lean`) |
| §1.2 Coefficient tail (2): `|[z^k]B_H(x)| ≤ 3d(1−1/d)^{k−1}` (the splice/decoder argument; by the envelope domination it suffices for the positive weights `w`) | ✅ | `Ising.portExpansion_coeffTail`, `Proposal.coeffTail_expand`, `Proposal.sum_trees_le`, `coeff_succ_Bser_eq_sum_treesD`, `rword_inj`, `rword_decode`, `Tail.sum_kProb_le` (`Ising/Tail/`); also 🔢 [`checks/eq2_bruteforce.py`](checks/eq2_bruteforce.py) |
| §1.3 Walk-norm bound (3) `M(r_R) ≤ C_Δ(1 − M(R))^{−2}`; `M` bounds the sup norm | ✅ | `Ising.WalkNorm.walkNorm`, `rR_le`, `portExpansion_walkNorm` (`Ising/WalkNorm/`; `r_R` is half the sum over oriented rooted cycle words — the 2-to-1 map to simple cycles is not formalized; `Δ ≥ 3`) |
| §1.4 Ratio bounds in physical vertex removal (`≤ 8`, `≥ c_Δ`) | ✅ | `portExpansion_ratio_le`, `portExpansion_ratio_ge` |
| §1.2 Truncation at `K = O(log(n/ε))` at `z = 1`, telescoped product, relative error | ✅ | `ZPoly_one_eq_mul_tsum`, `abs_tsum_sub_sum_le`, `algorithm_correct`, `portExpansion_algorithm_eps_of_oracle` |
| §1.4 Loss propagation (4); invariant ball and Lipschitz bound of the stability map | ✅ | `Ising.WalkNorm.Loss.loss_propagation`, `stepMass_ball`, `stepMass_lipschitz` (`Ising/WalkNorm/Loss.lean`, Dot handoff) |
| §1.4 Ancestor masks as binary label tests: `T ∈ H.trees ↔ Candidate T ∧ Safe (treeRows T)` (exact), and the product of pair factors over local site records equals the tree indicator | ✅ (pointwise; proposal, local record emission and decoder open) | `Ising.AncestorMask.mem_trees_iff`, `prod_eq_tree_indicator` (`Ising/AncestorMask.lean`, Dot handoff) |
| §1.4 Plane tree shapes: injective `2k`-bit code, at most `4^k` shapes behind `[z^{k+1}]B`, exact regrouping of the coefficient by shape | ✅ | `Ising.PlaneShape.code_injective`, `card_layer_le`, `coeff_by_shape` (`Ising/PlaneShapes.lean`, Dot handoff) |
| §1.4 Batch proposal with restoration of the row factors — **simplified variant**: one Bernoulli bit per site with `P(J=1) = D − 1` instead of the paper's rounded-logarithm counter; exact restoration, second moment `3D − 2`, `(m+1)(K+1)+1` states, discarded mass `≤ 2^{−K} e^{4ΣT}` | ✅ (not yet a device kernel; bridge to `Tilted` open) | `Ising.Proposal.Batch.first_moment`, `second_moment`, `state_card`, `omitted_exp` (`Ising/Proposal/Batch.lean`, Dot handoff) |
| §1.4 Aggregate error budget: retained vs unrestricted masses over all shapes of order `≤ k`, contraction by the stability map, bias `≤ η/2` for `TapeBridge` | 🟡 conditional | `Ising.WalkNorm.RetainedBudget.absorbed`, `target_bias` (`Ising/WalkNorm/RetainedBudget.lean`, Dot handoff; open premises listed in its docstring: expansion identity, per-outcome domination, per-shape device error, overflow, placement in a difference form) |
| §1.4 (Ising-specific alternative to Tape 2, paper route `IsingSpine` from the Dot helper) one suffix cut: exact two-channel Gram split `U + V·φ(right a ∪ right b)`, one greedy list controls both unnormalized objectives `Q` and `N` with error `2β(1/√M + √(6ζ))`, no division by the exterior mass, domination `|N| ≤ Q` | ✅ (abstract single cut; decoder, `φ` realization, summation over cuts open) | `Ising.Spine.Cut.gram_split`, `replace_both`, `abs_N_le_Q` (`Ising/SpineGram.lean`, Dot handoff) |
| §1.4 spine route: exterior avoidance mass as an exact product of substochastic layer kernels along the ancestor spine (side data eliminated exactly, no division by entry probability) | ✅ exact identity | `Ising.Spine.Exterior.phi_matrix`, `phi_real`, `Layer.kernel_mass` (`Ising/SpineKernel.lean`, Dot handoff) |
| §1.4 spine route: backward scalar column (clip, divide by the local normalizer `≥ γ`, round down to `p` bits) is within `k(2τ/γ + 2^{−p})` of the exact avoidance mass, giving `Cut.Accurate` for `SpineGram`'s own `φ` — the hypothesis of `replace_both` | ✅ given a row oracle (`Sound`; not constructed) | `Ising.Spine.Exterior.sweep_bound`, `sweep_target`, `sweep_accurate` (`Ising/SpineScalar.lean`, Dot handoff) |
| §1.4 Stability limit: the monotone iteration from 0 stays in the ball and converges to the minimal fixed point `T*` with `M(T*) ≤ 1/8`; unrestricted tree masses (ordered child lists at internal sites, masks dropped, discount ξ) are bounded by `T*`; one-child loss insertion costs `2ξ·marked`, i.e. `32ξC_Δ ≤ 1` per tree link | ✅ | `Ising.Stability.stab_limit`, `tree_mass_le_Tstar`, `sum_nodeW_sub_le`, `tree_loss_total` (`Ising/Stability/`) |
| §1.4 Device bias accounting: exact shape decomposition, domination, deficit propagation, device error | ✅ conditional on `Tape2Accurate` (satisfiable by exact values) | `Ising.Device.coeff_succ_eq_sum_candidates`, `shape_term_eq`, `device_error`, `portExpansion_algorithm_eps_of_device_polymer` (`Ising/Device/`) |
| §1.4 component tape, local events: `N²` pair factors whose product is exactly the indicator of an accepted oriented cycle word (`IsOCyc` + computable canonical orientation `Forward rank`, accepted by the stability lane), endpoint factor `1/(d h(last))` and multiplier `3d`, signed ratios `t/w ∈ [−1,1]` | ✅ pointwise (tape law and expectation identity: `PortEvents/Raw.lean`, under review) | `Ising.PortEvents.factors_exact`, `orientOK_forward`, `signed_endpoint_restore` (`Ising/PortEvents.lean`, Dot handoff) |
| §1.4 component tape, law: the raw killed-dart tape on `N` sites is a genuine Markov forest whose law on clean tapes is `rootWordProb`; `3d·E_raw[checks·F] = Σ_{c ∈ wordsAt n} w(c)·g(c)` exactly (no division by acceptance mass), signed version with `t/w` | ✅ leaf component, fixed length (lengths mixture, batches/counter, polymer bridge open) | `Ising.PortEvents.Raw.tape_law`, `checks_exact`, `integrate`, `integrate_signed` (`Ising/PortEvents/Raw.lean`, Dot handoff) |
| §1.4 spine route, allocation-dependent retention: any local `L ≤ ξw` depending on the full child allocation (not on child configurations); tree totals, zero rows, normalized laws, `0 ≤ retained ≤ ξ^{nodes+1} envW`, signed bias, and `query_error` against the law actually sampled (no `Tape2Accurate` premise) | ✅ (not yet wired into the end-to-end chain) | `Ising.Spine.Retain.integrate`, `tree_bound`, `signed_bias`, `query_error` (`Ising/SpineRetain.lean`, Dot handoff) |
| §1.4 single-cycle plan: one concrete `TapeBridge.Atom` per cycle length (relabelled killed-dart chain, `N²+1` checks, `N` signed factors, weight `3d`); the plan's target is exactly the signed sum over accepted oriented cycle words, estimated by the binary sweep within `3d|Ṽ|²/√M` | ✅ `k = 1` only; identified with `[z¹]B` by `Polymer.plan_first` (below) | `Ising.PortEvents.FiniteTape.atom_val`, `plan_target`, `estimate_plan` (`Ising/PortEvents/FiniteTape.lean`, Dot handoff) |
| §1.4 single-cycle plan, integer inputs: every kernel entry (root, proposal, kill) has denominator dividing `3·(Δ−1)!`, every test/endpoint/sign entry `(Δ−1)!·D` when `D` clears all `t_e` | ✅ | `Ising.PortEvents.Denominators.row_clears`, `signedChecks_clears` (`Ising/PortEvents/Denominators.lean`, Dot handoff) |
| §1.4 word↔polymer bridge on the port expansion: forward oriented cycle words and rooted polymers `(X).polymersThrough x U` are in bijection (`edges`/`chosen`), darts use distinct edges, signed edge products preserved, slot order matches the tape; hence the single-cycle plan's target equals `coeff 1 (Bser U x)` exactly | ✅ (coefficient 1; the 2-to-1 statement for all words and `rR` = simple-cycle sum not stated) | `Ising.PortEvents.Polymer.chosen_spec`, `chosen_edges`, `prod_edges`, `sum_events`, `plan_first`, `estimate_first` (`Ising/PortEvents/FromWord.lean`, `ToWord.lean`, `PolymerSums.lean`, Dot handoffs) |
| §1.4 spine route, cap validity: the child-mass premises of `capped_query` follow from a polymer supersolution and Down by strong induction on nodes; capped masses form a dominated table; discounted local bound `(N+1)/2^B` | 🟡 (local bound conditional on a polymer↔word identity `hpush` and polymer-level stability inputs; not yet propagated to the bias term) | `Ising.Spine.Retain.cap_valid`, `capped_of_down`, `cap_dominated`, `cap_local_norm` (`Ising/SpineCap.lean`, Dot handoff) |
| §1.4 spine route, coefficient error on the canonical port model: the polymer↔word identity of `SpineCap` is discharged, the local bound propagated up the shape tree, the layer summed by Catalan counting with the same bits budget, giving `|query − [z^{k+1}]B| ≤ η` (bias term bounded) | 🟡 conditional on port-level stability (`PolymerSupersolution`, `M S ≤ 1/8`, ξ-absorbed loss propagation), the rounding premises (Down, `pre − z ≤ 2^{−B}`) and `Pool.Hybrid` witnesses (signed estimator, not constructed) | `Ising.Spine.Retain.canonical_query`, `canonical_propagated`, `cap_layer_bias`, `canonical_raw` (`Ising/SpineLayer.lean`, Dot handoff) |
| §1.4 spine route, local stamps and pooled row mean: closed-form per-occurrence stamps reproduce `AncestorMask.treeRows` (arithmetic part of local record emission; chain-state realization open); pooled `(ΣJ)/(ΣQ) = Retain.mean` with one division after summing lengths | ✅ | `Ising.Spine.Station.reconstruct`, `screen_obs`, `Ising.Spine.SignedRow.pooled_mean`, `signed_raw` (`Ising/SpineStation.lean`, `SpineSignedRow.lean`, Dot handoffs) |
| §1.4 batch moves: the Bernoulli batch counter as a row-stochastic kernel (under `Valid`) with absorbing dead state and overflow kill; its integral against 1 is `Batch.proposal`, against one allocation `Retain.paid` | ✅ for one fixed cycle's site list (summed identity, Markov-forest realization, raw-path augmentation open) | `Ising.Spine.Moves.kernel_sum`, `walk_proposal`, `walk_paid` (`Ising/SpineMoves.lean`, Dot handoff) |
| §1.4 spine route, analytic stability on the canonical model: the three port-level premises of `canonical_query` (supersolution, `M S ≤ 1/8`, loss propagation) instantiated by `T*` at `2ξ` when `2ξ·C_Δ ≤ 1/32`; `canonical_analytic` = `canonical_query` without them | ✅ (remaining premises: rounding table Down / `pre − z ≤ 2^{−B}`, and `Pool.Hybrid` for the signed estimator) | `Ising.Spine.Retain.canonical_stability`, `canonical_analytic` (`Ising/SpineAnalytic.lean`, Dot handoff) |
| §1.4 spine route, supported cut and joint `Q/J` on a positive-transition Markov forest (exact replacement decomposition, root representatives in the original support) | ✅ abstract forest (no premise of `canonical_query` discharged) | `Ising.Spine.Positive.hyb_change`, `root_support` (`Ising/SpineJoint.lean`, Dot handoff) |
| §1.4 physical tape: batch marks on fixed ordered slots (stochastic ticks, exact integration of count-vector observables); raw letter × mark as a genuine Markov forest with exact disintegration; per-length row denominator `Q_n` as a concrete `TapeBridge.Atom` with `(n+1)/√M` error | ✅ denominator (signed numerator separate) | `Ising.Spine.PathMarks.sum_marks`, `Ising.Spine.Lift.law_zip`, `Ising.Spine.Physical.denominator`, `atom_err` (`Ising/SpinePathMarks.lean`, `SpinePhysical.lean`, Dot handoffs) |
| §1.4 integer first coefficient: rational readout of integer sweeps within `3d·(|V|Δ)²/√m` of the true `[z¹]B` on the port expansion; integer root readout error; computable labelling and key lists; rational local factors of the port tape | ✅ (table family supplied here; for rational inputs the tables are built from the graph in the next row; no cost) | `Ising.PortEvents.IntegerTape.first_error`, `pooled_error`, `Integration.Tapes.Compact.DP.Input.evaluate_error`, `Ising.PortEvents.RationalPort.factorQ_cast` (`IntegerFirst.lean`, `IntegerTape.lean`, `IntegerRoot.lean`, `RationalPort.lean`, Dot handoffs) |
| §1.4 first coefficient from raw finite graph data: a compiled ℚ-valued function `FiniteGraph.solve` of endpoints `l, r : Fin b → Fin v`, rational weights `q`, ports `pf, ps`, residual `U`, launch `x` and sample size `m`, within `3(Δ−1)(vΔ)²/√m` of `[z¹]B` of the port expansion (exact coefficient, zero bias); alphabet coding, ranks and local tables are built, not supplied | ✅ k = 1 only (ports, `U`, `x` are inputs; `[z^k]B` for `k ≥ 2` and the assembly into the FPTAS not formalised; "compiled" is not a cost result: no running-time or bit-size bound) | `Ising.PortEvents.RationalPort.FiniteGraph.solve_error`, `order_injective`, `firstValue_error` (`Ising/PortEvents/GraphFirst.lean`, Dot handoff) |
| §1.4 spine route, signed numerator: `J_n` is the joint integral of the same lifted physical chain as `Q_n` (raw checks, unary root signs, terminal factor, readout table of exact descendant forests) | ✅ (readout table uses the exact retained law; no pair-local evaluator) | `Ising.Spine.Physical.numerator` (`Ising/SpinePhysicalSigned.lean`, Dot handoff) |
| §1.4 spine route, supported pickers: real and integer (archive-conditioned) pickers on positive support, one greedy list shared by both objectives, per-list buckets | 🟡 abstract forest; does **not** construct the `Pool.Hybrid` witnesses (the decoder identity and floor are premises of `pool_change`) | `Ising.Spine.Positive.real_minimizes`, `integer_minimizes`, `pool_change` (`Ising/SpineBuilder.lean`, Dot handoff) |
| §1.4 spine route, pooling: dyadic downward rounding with a pooled floor, pooled Tape-3 ratio bound `2Ne/γ` over `N` length buckets, `replace_both` summed over boundary states and rows | 🟡 (child-mass premises and bias as in `SpineBatch`) | `Ising.Spine.Pool.pool`, `hybrid_query` (`Ising/SpinePool.lean`, Dot handoff) |
| §1.4 spine route, Bernoulli batch as the local retention: `Batch.proposal` and `Batch.omitted` instantiate `SpineRetain`'s `L`; `capped_query` | 🟡 (child-mass premises `b ≤ T ≤ 1/8` assumed; bias term not bounded) | `Ising.Spine.Retain.pre_proposal`, `pre_omitted`, `capped_query` (`Ising/SpineBatch.lean`, Dot handoff) |
| §1.4 spine route, preorder windows: on the actual `treeRows` of device candidates the cross mask splits exactly, `Safe(X ∪ I) ↔ Safe X ∧ Safe I ∧ Disjoint D (labels I)`, with `D` the ancestors' strict-prefix labels; applied to `Device.obs` | ✅ | `Ising.Spine.Window.safe_cut`, `tree_spec`, `obs_split` (`Ising/SpineWindow.lean`, Dot handoff) |
| §1.4 Numerical device (plans/tapes from the graph, Tape 2 for the retained laws actually sampled) | ⬜ | composition with Appendix A binary tapes: `portExpansion_algorithm_eps_of_tapes` (`Ising/TapeBridge.lean`) |
| §1.4 spine route, station emission and micro-slots: on the support of the unsigned denominator integrand the root component's sites are read slot-locally (`Emit.supported`, `packet_exact`); `Micro.chain` is a Markov forest on `(n+1)(m+1)` positions (copied main symbol plus one `Option ι` child index per micro slot, subprobability pools completed at `none` without division) | ✅ structure (root component only; `ι` and the pools are free parameters; a `none` in an active window, which SpineBundle would read as an empty child with sign +1, has zero law only under the pool-normalisation hypothesis `hm` of the micro-slot law row) | `Ising.Spine.Emit.supported`, `launches_exact`, `packet_exact`, `Ising.Spine.Micro.trans_sum`, `conditional_total`, `physical_line` (`Ising/SpineEmit.lean`, `Ising/SpineMicro.lean`, Dot handoff) |
| §1.4 spine route, slotted signed packet: the `N²` ordered pair tests and `N` unary sign factors of a per-slot packet reader equal `1[Safe(collected rows)]·∏ signs` (`mask_product`, `signed_product`, unconditional); on the `(n+1)(m+1)` layout, `signed_exact` gives the pointwise integrand `∏ sg(mains)·screen(packet)·F.weight(t/w)` | 🟡 `signed_exact` assumes `hc` (selected packets = children of an unmasked forest `F`) and `hz` (main sites = sites of `F`), the decoding claim (derived in SpineAssemble from `Supported` and `hcopy`); `alphabet` is a type-cardinality identity only | `Ising.Spine.Bundle.mask_product`, `signed_product`, `packets`, `signed_exact` (`Ising/SpineBundle.lean`, Dot handoff) |
| §1.4 spine route, assembly from supported child IDs: given aligned main sites (`hx`, `hsum`), copied registers (`hcopy`) and a supported ID at each active slot (`Supported`), `recover` builds an unmasked forest `F` and derives the `Decoded`/`hc`/`hz` premises of `signed_exact`; `graph_candidate` identifies the accepted draw's labels and signed product with one genuine device candidate (`Device.obs` at `k = 0`) | 🟡 conditional on `Supported` (not enforced by the tests) and `hcopy`; composition with the Emit/Micro support lemmas not stated; `select`/`parse` are definitions with correctness lemmas, not cost results | `Ising.Spine.Bundle.parse_inverse`, `recover`, `graph_candidate` (`Ising/SpineAssemble.lean`, Dot handoff) |
| §1.4 spine route, micro-slot law: `law(pack q r) = T.law q·∏ K(r)` exactly, test integrals disintegrate without division, main-only integrands have the base law (`physical_forget` on the raw `Physical.chain`); on nonzero-law words an active station has a strictly positive table entry, and under pool normalisation at positive entries (`hm`) an active slot holds `some k` with nonzero weight | ✅ law identities; 🟡 child liveness conditional on `hm` (not derived from generated child rows) | `Ising.Spine.Micro.law_pack`, `disintegrate`, `physical_disintegrate`, `physical_forget`, `physical_active_table`, `physical_child_live` (`Ising/SpineMicroLaw.lean`, `Ising/SpineMicroActive.lean`, Dot handoff) |
| §1.4 spine route, micro-fibres and gates: under unique launches (`hu`) and pool normalisation (`hm`), integrals of the augmented chain regroup exactly as `Σ_q Base.law q·D q·Σ_k childMass·F(…)` (`physical_regroup`); `hu` is discharged for the actual unsigned gates (`physical_unique`); the lifted gates integrate to the denominator for every pool (`physical_denominator`) | 🟡 `hm` and the pool-support premise for `Supported` still assumed | `Ising.Spine.Micro.installed_range`, `physical_regroup`, `physical_unique`, `physical_denominator`, `physical_accepted` (`Ising/SpineMicroFibre.lean`, `Ising/SpineMicroGates.lean`, Dot handoff) |
| §1.4 spine route, realized candidates: on every nonzero-law accepted root micro word, the unpacked tree is a device candidate with strictly positive retained law, and its labels and signed product are those of that candidate (`realized`); `Supported` is derived inside | 🟡 conditional on `Catalogue` (pool normalisation `hm` plus pool support with positive retained law), which is assumed, not derived from generated child lists | `Ising.Spine.Bundle.realized` (`Ising/SpineWitness.lean`, Dot handoff) |
| §1.4 spine route, sibling masks: the masked signed test of a child tree factorizes exactly, one factor per direct child occurrence with inherited obstacle sets (`tree_product`, `sibling_product`) | ✅ pointwise algebra (no law or integral) | `Ising.Spine.Siblings.tree_product`, `sibling_product` (`Ising/SpineSiblings.lean`, Dot handoff) |
| §1.4 spine route, rational forms: ℚ-valued packet factors, physical chain rows and micro rows with exact cast lemmas to the real objects | ✅ casts (the `n`-uniform denominator clearing needs SpineScales, not yet installed; no `Input` term constructed) | `Ising.Spine.PacketQ.factorQ_cast`, `shift_child`, `Physical.Rational.chainQ_cast`, `gatesQ_cast`, `Micro.Rational.chainQ_cast` (`Ising/SpinePacketQ.lean`, `SpineRational.lean`, `SpineMicroQ.lean`, Dot handoffs) |
| §1.4 spine route, accepted packets and postorder bookkeeping: the compiled rational packet is stored for the parsed candidate on accepted words (`accepted`); one-level hybrid cascade (`cascade`, `postorder`) | 🟡 `accepted` conditional on `GoodPool`; `postorder` takes all swaps and hybrids as hypotheses (one parent level, no recursion over shapes) and does **not** construct the `Pool.Hybrid` witnesses of `canonical_query` | `Ising.Spine.PacketQ.selected`, `accepted`, `Ising.Spine.Post.cascade`, `postorder` (`Ising/SpinePacketAccepted.lean`, `SpinePostorder.lean`, Dot handoffs) |
| §1.4 spine route, exact-law inner recursion: the retained signed observation with an inherited blocked set factorizes over child occurrences at fixed parent counts (`conditional`, exact Fubini) and satisfies the one-level batch-walk recursion (`profile_pre`); `target_root` identifies it with `Retain.mean` at `D = ∅` | ✅ one level (the composed recursion and a `Post.postorder` instance are not stated) | `Ising.Spine.Inner.conditional`, `response_eq`, `profile_pre` (`Ising/SpineInner.lean`, Dot handoff) |
| §1.4 spine route, packet witness: `Catalogue ∧ Packaged` gives `GoodPool` (`good_of_catalogue`), unifying the two pool premises; total acceptance on the support (`totalRealized`) | 🟡 conditional on `Catalogue` and `Packaged` | `Ising.Spine.PacketQ.good_of_catalogue`, `totalRealized` (`Ising/SpinePacketWitness.lean`, Dot handoff) |
| §1.4 spine route, one-row compression: for one positive retained row, the hybrid-law moment regroups over main words (`moment_expansion`), and `graph_swap` gives a row with `Σp = 1` whose positive IDs are positive-law candidates, related to the old value by `Pool.Swap` | 🟡 **weaker than described** (review: two majors). The conclusions are existential and `Pool.Swap` allows `b = a`, so they hold without the greedy sweep and do not certify the compressor. The "old value" is a hybrid-law moment against an abstract exterior, not identified with `Retain.mean`, `J_n` or `Post.full`. Restating with explicit greedy witnesses is requested | `Ising.Spine.Bundle.moment_expansion`, `component`, `graph_swap` (`Ising/SpineRealization.lean`, Dot handoff) |

### §2 Hard-core

| Paper claim | Status | Lean |
|---|---|---|
| `λ_c = d^d/(d−1)^{d+1}`, `F(y) = arsinh(√λ ∏ sech y_i)`, `y∗ = artanh(1/√d)` | ✅ defs | `lamC`, `angF`, `yStar` |
| `y∗` is the fixed point of `F`; angles lie in `[0,2)` | ✅ | `angF_yStar`, `angF_mem_Ico` |
| Hard-core recursion, occupation angle, `tanh² Y = p`, `sech² Y` = vacancy | ✅ | `hcZ_rec`, `hcAngle`, `tanh_sq_hcAngle`, `sech_sq_hcAngle` |
| `Y = F(y)` by factoring joint vacancy in slot order (missing slots = angle 0) | ✅ | `hcAngle_eq_angF` |
| Directed setting: at most `d` live slots when the predecessor is vacant | ✅ | `card_alive_nbrs_le` |
| Contraction: `F` is 1-Lipschitz for root-mean-square distance (numerator `D + λ(1 − dΣp_i) ≥ 0`) | ✅ | `gap_ineq`, `angF_sq_sub_le` (all real tuples; AM–GM proof instead of convexity) |
| Seeds: nominal path, dyadic midpoint quantile seeds, law pushforward; records, pushforward of next-time span functions with weight `1/d`, Gibbs identity on records | ✅ | `Seeds.seed_path_law`, `PortNumbering.seed_nomPath_law`, `seedPush`, `seed_push_field`, `seedGibbs`, `seedTarget_push` (`HardCore/Seeds/`) |
| Forecast bridge: `ForecastEstimate` (same seed law, tests `D_t(h)`, targets, `e^{−L}`) from an aggregated per-birth-level sector-energy budget, via the explicit projection of the end-to-end theorem | 🟡 bookkeeping (glue from `branch_energy`, dead histories for `t > n+1`, physical per-level estimates open) | `ForecastLayers.common_error`, `forecast_of_levels` (`HardCore/Forecast/ForecastBridge.lean`, Dot handoff) |
| E dyadic reindexing: the branch hypotheses `htag`, `hX`, `hpush` of `branch_energy` hold for the actual nominal seed law at every dyadic birth level (no normalisation, no division by null masses) | ✅ | `ForecastLayers.Dyadic.pushforward` and companions (`HardCore/Forecast/DyadicReindex.lean`, Dot handoff) |
| E aligned decoder (step 12, single block): on actual seed vectors the decoded path at the level-r grid depends only on the tag; each decoded cell is the fill of its own endpoints; replacing one block gives exactly `K(s_a,s_{a+w})·P(window = p) = 1[endpoints agree]·pathW` under the original unscreened block marginal, with `K > 0`; the cemetery is absorbing along nominal decoded paths | ✅ single block (path outside the cell unchanged, joint product over cells, screens of step 13, steps 14–15 open) | `ForecastLayers.Dyadic.decode_grid`, `decoded_replacement`, `block_bridge_law`, `block_kernel_pos`, `nominal_block_law`, `cemetery_step` (`HardCore/Forecast/AlignedDecoder.lean`, Dot handoff) |
| E screened cells (steps 12–13): at a fixed coarse tag the decoded window on cell `j` depends only on the tag and block `j`; the full-path event factors over cells under any product of block weights; per-cell density `ξ²·P_ν(cell = p) ≤ pathW` under the unary-screened block law `ν` | 🟡 density conditional on `ξ ≤ K(endpoints)` and `ξ ≤` unary pass mass (discard costs unproved); screens are arbitrary per-block predicates; joint bridge law and seed-law link not stated | `ForecastLayers.Dyadic.decoded_cell_congr`, `stitched_product`, `stitched_marginal`, `nominal_screened_cell`, `nominal_screened_grid`, `cemetery_tag_zero` (`HardCore/Forecast/ScreenedCells.lean`, Dot handoff) |
| E chronology (step 13): on every assembled draw at a fixed tag, the per-cell unary tests plus the binary earlier-emission/later-arrival selector tests hold iff the draw is physically live and all extra unary tests pass (`selector_iff`, hypotheses PortInj and `1 ≤ d`); own-predecessor exclusion rejects no live draw; surviving set reconstructed from the tag and word erasures | ✅ predicate identities (no measure, estimate or cost; the geometric/score screens are not instantiated) | `ForecastLayers.Dyadic.Chronology.replay`, `selector_iff`, `compiled_iff`, `ownStart_of_live`, `reconstructed` (`HardCore/Forecast/Chronology.lean`, Dot handoff) |
| E virtual field (step 14 input): the union-only virtual readout `field D` (child angles of the state `S \ D` at the tag-fixed terminal dart) lies in `[0,2]^d` for every erasure union `D`, satisfies `Activated` on all draws (including jointly illegal ones), agrees with the true child angles on live draws, and `gate·h(field) = 1[extra]·target` pointwise for the current angle and every complex readout | ✅ pointwise identities (supplies only the `Activated` premise of SignedSwap/ReadoutBudget; the ν-tail (II) for this field, the order induction (I), and the glue to `screened_recovery` are open) | `ForecastLayers.Dyadic.Chronology.field_mem`, `field_activated`, `field_live`, `physical_identity` (`HardCore/Forecast/VirtualField.lean`, Dot handoff) |
| E branch assembly (steps 14–16): for a Good root, `forecast_of_mixed` gives the actual `ForecastEstimate s L h U B` (the object in `ForecastTheorem`/`ForecastAt`), for every time, the current angle and every analytic readout, from an `Allocation` at each `t < |S|`: per level an extra unary screen `E_r` and order data with Mixed (base-averaged (II) under the unary passing law), degree budget `1 + Σ(j_r + k_r) ≤ h`, and cost `Σ_r [4M²·discard_r + …] ≤ e^{−2L}` | 🟡 conditional on `Allocation` (Mixed, discard bounds, parameter arithmetic). Allocation is trivially satisfiable at `h ≍ t`, so its content lies in achieving `h = L^{O(1)}`, which is open; neither `ForecastTheorem` nor `ForecastAt` is proved | `ForecastLayers.Dyadic.Branch.discard_bound`, `one_branch`, `levels`, `forecast_of_mixed` (`HardCore/Forecast/BranchMixed.lean`, Dot handoff) |
| E (II) at good bases, scalar substitute: `ContourFamily.common_family` builds one depth-independent stable family (iterated rectangle Cauchy integrals) containing Re/Im of the current angle and of every analytic readout; `PositiveStack.mixed_of_frozen` proves the Mixed inequality `c_R²Σ pairSq ≤ 2M² + penalty·τ` from it | 🟡 conditional on `Frozen` (a per-grade stack bound `W` for the physical virtual field at good bases, i.e. the order induction (I) and the column/erasure/density estimates) and on the bad-base mass `τ`; the glue to `BranchMixed.Mixed` is not written | `ForecastLayers.Dyadic.Branch.Contour.common_family`, `ForecastSwap.PositiveStack.mixed_of_frozen` (`HardCore/Forecast/ContourFamily.lean`, `PositiveStack.lean`, Dot handoffs) |
| Forecast estimate `‖f − proj f‖₂ ≤ e^{−L}`, `h = L^{O(1)}` (Appendices D–E) | ⬜ stated | `ForecastTheorem` (Prop, not proved); trivial case `forecastEstimate_of_card_le` |
| Finite measures: greedy record choice ("`4D + 2` per step") | ✅ | `Integration.norm_sq_sum_le_of_inner_le` |
| Gram matching controls `L²` norms within `‖c‖₁√ε` | ✅ | `abs_sqrt_quad_sub_le` |
| Empirical nonlinear identity (Cauchy contours): `F` holomorphic on `|Im z_i| < 1/(4d)` with bound `8 + π`; product Cauchy formula on rectangles; iteration over the `d` slots | ✅ | `HardCore/Nonlinear/`: `differentiableOn_angFc`, `angF_eq_iterRect`, `l1_sub_prod_inv_le`, `nonlin_of_contour` |
| Product estimate, clipping estimate, slot estimate; `nonlin` of `RegressionRun` from forecast accuracy + Gram matching of pair products; `κ = O(δ^{1/4})` | ✅ (given the forecast and Gram inputs) | `Product.product_estimate`, `clip_estimate`, `StepInputs.nonlin_step`, `nonlin_of_inputs`, `nonlin_of_inputs_order` (`HardCore/Product/`; non-vacuity `stepInputs_nonempty`) |
| Backward ridge regression: projection in the augmented space | ✅ | `pythag_of_min`, `ridge_error` |
| Backward chain `a_t ≤ a_{t+1} + O(δ^{1/4})` ⇒ `a_0 ≤ H·O(δ^{1/4})` | 🟡 | `wnorm_angF_clip_le`, `backward_chain` (forecast, identity and Gram-matching inputs are hypotheses) |
| Deletion telescoping `Z = ∏ (1 + λ ∏ sech² Y_i)` | ✅ | `hcZ_eq_prod_cosh_sq`, `cosh_sq_hcAngle_eq`, `hcZ_ratio_eq_delFactor` |
| Self-reduction on the residual graph `G − D` (estimator called on `G[S]`) | ✅ | `Residual.algorithm_correct`, `Residual.angle`, `Residual.forecast` (`HardCore/Residual.lean`, Dot handoff) |
| End-to-end hard-core theorem: estimator on residual graphs, `StepInputs` from the forecast estimate at two orders, ANOVA projection onto `span D_t(h)` with `ℓ¹` coefficient norm `≤ (n+2)^{C(h+1)}`, analytic readouts on one fixed neighbourhood, injective ports, budget | ✅ conditional on `ForecastTheorem` (+ `GramPieces`, satisfiable) | `Wiring.hardcore_correct_of_forecast`, `estimatorA_accurate`, `cl1_projC_le`, `portsOf_inj` (`HardCore/Wiring/`) |
| §2 Finite measures: derandomized greedy choice of records by conditional expectations (path slot by slot, then seeds), squared-norm growth `≤ 4D + 2` per step, per-piece measures `1/M`, merged measures; seed literals as bounded-arity factors on the path | ✅ (support size not bounded; no cost model) | `Gram.mcePrefix_spec`, `recSeq_spec`, `PortNumbering.gramMeasures_spec`, `Seeds.seed_cond_law`, `pexp_testFn_eq_pathSum` (`HardCore/Gram/`) |
| Root prediction from seed records; merged empirical pieces | ✅ | `PortNumbering.seedRootEvalError` (`Seeds/Root.lean`), `Product.guardedMerge_correct` (`Product/Normalize.lean`), Dot handoffs |
| Forecast transfer: an approximant under the product seed law gives a record regression predictor with the same tolerance and `ℓ¹` cost (current angle; analytic child readouts on positive-mass records) | ✅ | `PortNumbering.seedProjection_l2`, `seedForecast_angle`, `seedForecast_readout` (`Seeds/Projection.lean`, Dot handoff) |
| Log factors have coordinate derivatives ≤ 2; relative error of the assembled product | ✅ | `log_factor_lipschitz`, `abs_log_prod_factors_sub_le` |
| Running time `exp((1 + log((n+2)/ε))^{O_Δ(1)})` | ⬜ | no cost model |

### Appendices

| Paper claim | Status | Lean |
|---|---|---|
| A (Tape 1): greedy averaging with approximate Gram, `O(M^{−1/2} + √ζ)` | ✅ | `Integration.IsGreedy.norm_mean_sub_le` (`C/√M + √(6ζ)`), executable rational version `qSeq_norm_mean_sub_le`; integer implementation with identical choices `Integration.TapeInt.run_eq` and a bit bound on compared scores `score_bits` (`Integration/GreedyInt.lean`, Dot handoff) |
| A: Markov trees, unary upward messages, replacement by greedy representatives (Tape 1 + Cauchy–Schwarz), errors adding over nodes; deterministic **binary** Markov integral via unary Gram messages with error `N/√M` | ✅ | `Integration/Tapes/`: `integral_unary`, `replacement_error`, `output_error`, `binOracle_eq_gramTrue`, `binaryOutput_error` |
| A: fixed-arity Markov integral by induction on the arity (Gram entries are integrals of arity `r−1`, errors add over nodes); Tape 2 unary bottom-up oracle (divide by local `Q`, clip, child errors add); two-objective sweep with Tape 3 on a single Markov forest | ✅ (precision only) | `Integration.TapesGeneral.arityOut_error`, `gramTrue_eq_integralFactors`, `CompTapes.orc_total_error`, `MarkovComp.markov_total_error`, `TwoObj.ratio_error_pair` (`Integration/TapesGeneral/`) |
| A: compact bottom-up recursion for the binary integral (blocks of a node and its processed children, one representative index per child, block size `|σ|·M^{#children}`), error `N/√M`, no `Sweep` hypothesis | ✅ (precision only) | `Integration.Tapes.Compact.mkReps_sweep`, `compact_error` (`Integration/Tapes/CompactSupport.lean`, Dot handoff) |
| A: integer denominator certificates for the compressed binary sweep (`tableScale`, `rowScale`), integer first-minimiser `intPick` equal to the rational greedy and valid for any relabelling, bit bound on compared scores, `integer_error = N/√M` | ✅ certificates only (no evaluation procedure, no cost; `integer_error` pinned to a noncomputable row labelling) | `Integration.Tapes.Compact.clears_gram`, `Table.compared_bits`, `Table.intPick_greedy`, `integer_error` (`Integration/Tapes/GramBounds.lean`, `IntegerGreedy.lean`, Dot handoff) |
| A: integer cached message DP: rows cached per active site, cast to the real `outMsg`/`mpValue`; executable integer Gram entries equal to `binOracle × tableScale` | ✅ per entry (no query schedule, total cost or end-to-end integer program; magnitudes `(a·m)^N∏H_w`; "cached" is semantic only: the compiled rows are closures recomputed on each lookup, see the scope note) | `Integration.Tapes.Compact.DP.Data.rows_cast`, `total_cast`, `Input.entry_cast` (`Integration/Tapes/CachedMessages.lean`, `ScaledInput.lean`, Dot handoffs) |
| A: compiled integer picker valid for every labelling with `N/√M` sweep bound; exact pair-key enumeration and counts; a concrete materialized row archive with cell count `N·|dom|·M·N` and the same bound on its output | ✅ (representatives still from the noncomputable, unmemoized `mkReps`; no end-to-end integer program, no cost; the "materialized" archive is a semantic identity, not evidence of polynomial execution of the compiled form) | `Integration.Tapes.Compact.DP.Input.picker_error`, `sweepKeys_le`, `Input.materialize_error` (`Integration/Tapes/Provider.lean`, `Materialized.lean`, Dot handoffs) |
| A: first-order row journal for the cached DP and eagerly packed Gram pairs (`read_build`, `totalList_eq`, `fetch_packed_mem`); batched materialized archive (`frameBatch_eq`, `buildBatch_eq`); all earlier statements unchanged | ✅ semantic identities only (no cost model; the toy call counts in the helper notes are not a running-time result) | `Integration.Tapes.Compact.DP.read_build`, `totalList_eq`, `Input.buildBatch_eq` (`Integration/Tapes/FirstOrder.lean`, `Materialized.lean`, Dot size lane) |
| A: binary observations across components (superleaves, exterior laws, per-entry composition); running time | ⬜ | |
| A (Tape 3): `|N/Q − N′/Q′| ≤ 2δ/Q` | ✅ | `Integration.abs_div_sub_div_le`, `norm_div_sub_div_le` |
| B/E: degree-k ANOVA projection has sup norm `≤ ‖f‖∞ Σ_{j≤k} C(m,j) 2^j`; components orthogonal | ✅ | `Integration.abs_anova_le`, `abs_anovaTrunc_le`, `sum_anova`, `anova_orthogonal` |
| B: Walsh inversion and Parseval; exact sign-averaging of restricted coefficients; binomial thinning of degree (`E s^{deg} → (1+p(s−1))^{deg}`); decision trees of depth `D` have Fourier degree `≤ D`; transfer "restriction trees with depth-moment budget ⇒ `tail ≤ C e^{−ck}`" | ✅ | `Fourier.walsh_inversion`, `walsh_parseval`, `retained_degree_pgf`, `spectralMoment_restrict`, `DecisionTree.coeff_zero_of_depth_lt`, `tail_le_of_treeDepthMoment` |
| B/E: width-2 CNF on the Boolean cube has squared Walsh tail `Σ_{|A|≥k} f̂(A)² ≤ 4 e^{−k log(129/128)}` (random restriction, canonical decision tree, switching encoder) | ✅ | `Fourier.Switch.twoCNF_exponential_Walsh_tail : Fourier.BooleanTail` (`Fourier/Switch*.lean`) |
| B/E: general independent coordinates (selector bits): a conjunction of unary/binary tests on a finite product space has ANOVA tail `≤ 4 e^{−k log(257/256)}`; truncation error; product degree `≤ j + k`; bounded-multiplier transfer `‖V w − V_{≤j} w‖² ≤ 4M² e^{−(j+1) log(257/256)}` | ✅ | `Integration.Selector.anova_tail_of_selectorCNF`, `anova_trunc_error_of_selectorCNF`, `l2_degree_mul`, `validity_multiplier_transfer` (`Fourier/Selector*.lean`) |
| C.1 (G1): `Σ_y G_j(x,y) ≤ C`, `G_j(x,y) ≤ C(1+j)^{−2}` (pointwise — the summed form is false, e.g. Petersen; the paper's layout and uses are pointwise), `Σ_y G(x,y)² ≤ C log(2n)`; completion to a regular graph; port-mass identity; entropy step; Ihara/Hashimoto block algebra; the `M`-bootstrap | ✅ (G1) **unconditional** for every graph of maximum degree `≤ d+1`, `d ≥ 2`, with explicit constants depending only on `d` (`Visits.G1_unconditional`). Its two inputs are proved: `HeatBound` for every `(d+1)`-regular graph with constant `≤ 242` (exact lift formula plus a three-regime scalar bound, no block projectors), and `RestrictedVisitsTail` with `C = 3e¹²`, `c = 1/(16(4d+5))` for every graph of maximum degree `≤ d+1` (Kraft in the tree of simple extensions, no completion needed) | `HardCore.Walk.G1`, `G1_of_completion`, `sum_greenJ_le`, `row_heat`, `Entropy.entropy_step` (`HardCore/Walk/`); `HeatProof.heatBound_regular`, `heatBound_regular_242`, `G1_of_completion_tail_regular` (`HardCore/Walk/HeatProof/`); `Visits.restrictedVisitsTail`, `restrictedVisitsMean`, `G1_unconditional` (`HardCore/Walk/Visits/`) |
| C.2 (G2), probabilistic half: from a uniform first moment of the closed-neighbourhood score (`Σ_z G(x,z)w(z) ≤ A`), the exponential potential `F ≤ 2κn` and the tail `Σ_j Σ_p d^{−j} 1_{S(p) ≥ s} ≤ 2κn e^{−ts}` over all simple prefixes (replaces the paper's restart argument) | ✅ in use (the first moment is supplied by `ScoreMoment.neighborhood_moment` inside `ScoreStopped`) | `HardCore.Walk.ScoreExp.potential_le`, `tail_le` (`HardCore/Walk/ScoreExp.lean`, Dot handoff) |
| C.2 (G3), first inequality: first-intersection cut, `Σ_w G(x,w)G_{≤R}(w,y) ≤ (R+1)B·G(x,y)` given the row bubble `Σ_y G(x,y)² ≤ B` (size `C log(2n)`, now available from `G1_unconditional`) | ✅ (neighbour shift of (G3) open) | `HardCore.Walk.green_one_cap_G3`, `greenCap_first_common` (`HardCore/Walk/GreenCut.lean`, Dot handoff) |
| C.2 pair split: `B_j(x) = Σ_z G_{[j/4,2j]}(x,z)² ≤ κ Σ d^{−k} + 2j·M·Σ_u d^{−2r}m_r(x,u)·cycleCharge(u)` pointwise, given the row bubble `M` (`cycleCharge = 2c`) | ✅ pointwise display (spine summation, bridge to `Geometry.cs` open) | `HardCore.Walk.PairSplit.window_pair_bound`, `offMass_sum_le` (`HardCore/Walk/PairSplit.lean`, Dot handoff) |
| C.2 (G4), probabilistic half: anytime window-entropy bound `P(A) ≤ e^{−β/h}` for every event whose words reach load `β + min(h, m+1)` with all complete windows good, for any finite-alphabet kernel (no union over time or residues); scale family `|S|e^{−u}`; `orderedLag` is the (G4) left-hand side, and its tail bound holds given the stripping comparison `hstrip` | ✅ (`hstrip` is discharged by `G4Lag.lowerLag_of_profile`; the stopped-law identification is in StoppedRaw/StoppedG4; see the C.2 probabilistic claims row) | `HardCore.Walk.PreSlot.anytime`, `anytime_family`, `orderedLag_eq_twice`, `orderedLag_tail` (`HardCore/Walk/PreSlot.lean`, Dot handoff) |
| C.2 geometry of the bare run: reversal and splitting of Green sums, Kraft and first-visit bounds, first-meeting decomposition `meet_le`, both (G3) bounds including the neighbour shift (`G3_nbhd`, explicit constants), `c ≤ (d+1)²/(2d²)`, `Σ_z G(x,z)c(z) ≤ 2C log(2n)` from the additive score, the run model (`stopW_total`: the bare run is a probability) | ✅ (`green_cs_le` assumes the Green-form `AdditiveScore`; the step from the paper's run form is not formalized) | `HardCore.Geometry.meet_le`, `G3_conv_cap`, `G3_nbhd`, `cs_le`, `green_cs_le`, `stopW_total` (`HardCore/Geometry/`) |
| C.2 (G2), deterministic half: cuts, Cauchy–Schwarz, rank-one long bound, `‖G_DD‖` bound and the binomial-moment recursion give the deterministic (G2) bound with constants depending only on `d` | ✅ | `HardCore.Geometry.greenN_le_explicit`, `G2_det` (`HardCore/Geometry/G2Det.lean`) |
| C.2 (G5): violation lemma and the short-window partition with a common, `y`-independent partition and an explicit polynomial count | ✅ (the closing "consequently" clause used in D.2 is not yet formalized) | `HardCore.Geometry.pairI_gt_of_violation`, `good_window`, `G5` (`HardCore/Geometry/G5.lean`) |
| C.2 probabilistic claims: additive score, spine score, `B`-sum, (G2) tail, (G4) with its Green profile, for every `d ≥ 2` with constants depending only on `d` (and `A`) | ✅ **unconditional** (`appendixC_claims`; a three-lens skeptic review found no hidden or vacuous hypothesis). `G2TailClaim` is proved in the stronger `C·A·L` form, and the paper's `C_A` form follows (`bare_score_paper_tail`). Route: additive score in Green form from the pointwise (G1) bound by a first-repeat cycle code (CycleCode); `bD` first moment (ScoreMoment); stopped-law tail (ScoreStopped); exact occupation identity and Green domination of the run (ScoreExpectation); spine score by first-entry injection (SpineScore); deterministic half of (G4) by pivot stripping (`G4Lag.lowerLag_of_profile`, discharging PreSlot's `hstrip`); raw-witness domination of the stopped law (StoppedRaw); profile from (G2) (G2Profile) | `Walk.appendixC_claims`, `bare_score_claims`, `CycleCode.additiveScore_of_heat`, `ScoreMoment.neighborhood_moment`, `ScoreStopped.G2TailClaim_of_green`, `ScoreExpectation.BSumClaim_of_green`, `SpineScore.spineScoreClaim_of_heat`, `PreSlot.lowerLag_of_profile`, `PreSlot.G4_of_green` (`HardCore/Walk/`, Dot handoffs; capstone `Walk/AppendixC.lean`) |
| C.2 (G5) on stopped words: one exceptional event of probability `≤ e^{−AL}` outside which every prefix of the final word passes the profile and dyadic lag tests and, for every `ε > 0`, has a common short-window partition of explicit polynomial size; (G3) and deterministic (G2) with the bubble discharged by (G1) | ✅ (the closing "consequently" clause of (G5), used in D.2, is **not** formalized; the transfer to runs with prior erasures used in D.3/E is a consumer-side coupling, not formalized) | `Walk.appendixC_windows`, `appendixC_G3`, `appendixC_G2_det`, `Geometry.windows_of_tests`, `stopped_windows_of_G4` (`Geometry/StoppedG5.lean`, Dot handoff) |
| D (U1) pointwise: `E_i a_i² ≤ 1 − cH_y²`, `max|a_i − 1| ≤ CH_y`, `0 ≤ 1 − E_i a_i ≤ CH_y²` for `a_i = −d∂_iF` at `λ_c`, constants depending only on `d` | ✅ | `AngularLoss.slope_gap`, `slope_deviation_max`, `slope_mean_drift` (`HardCore/Forecast/AngularLoss.lean`, Dot handoff; exp-tangent/AM–GM instead of a Hessian) |
| D (U2): `|Y − y∗|² ≤ C/(j+1) + 4·Pr(killed by depth j)` at every good root, uniform slot law, no conditioning on survival | ✅ | `PortNumbering.angle_first_failure`, `stAngle_decay` (`HardCore/Forecast/NeutralDecay.lean`, Dot handoff) |
| D.3 (U4) pointwise: warm calibrated slopes `E_i (a#_i)^P ≤ 1` for every integer `P ≥ 1`, explicit `P`-independent constants (`δ = 1/(sinh 2 cosh 2)`, `B = 150d` admissible), equality at `y∗`; scalar Jensen route, no (U3) | ✅ (pointwise; the chord version of line 1262 is `Chord.warm_chord`, below) | `AngularLoss.Warm.warm_moment` (`HardCore/Forecast/WarmMoment.lean`, Dot handoff) |
| D.3 (U3): calibrated slopes `E_i(a#_i)² ≤ 1 − cH²`, `|a#_i − 1| ≤ CH`, `0 ≤ 1 − E_i a#_i ≤ C·P·H²` (`b = B₀P`), explicit constants, on a box containing all physical angles; compatible with (U4) for the same calibration | ✅ (live parent; the `P`-rescaled form is in the docstring) | `AngularLoss.Warm.calibrated_loss` (`HardCore/Forecast/CalibratedLoss.lean`, Dot handoff) |
| D.3 (U5): chart `Ψ` (`Ψ' = e^h`), slopes integrated along the straight `Ψ`-chord, the three chord bounds with `R = H₀² + H₁² + 1_{common deletion}` and the exact transport identity `Ψ(Y¹) − Ψ(Y⁰) = −E_i U_i[Ψ(y¹_i) − Ψ(y⁰_i)]`; chord (U4) `E_i U_i^P ≤ 1` between warm tuples (line 1262) | ✅ (real; complex/lifted (U7) open) | `AngularLoss.Chord.chart_exists`, `signed_transport`, `calibrated_chord`, `warm_chord` (`HardCore/Forecast/CalibratedChord.lean`, Dot handoff) |
| D.3 (U6) from (A1): summed half with constant `4(d+1)`, pointwise half via root trials (abstract raw-trial form of (A1); the paper's `D_t(w)`, perturbations and `σ` are not defined in Lean) | 🟡 conditional on (A1) | `RawRowTrial.u6_of_a1`, `root_bound` (`HardCore/Forecast/RawRowTrial.lean`, Dot handoff) |
| D.3 cold columns — **simplified route** (Dot note `D3-prefix-density`, refereed): the finite one-row Bellman bound `Σ p_i F(y_i)‖u+v_i‖² ≤ F(x)‖u‖² + (2+16Λ)x m²` | 🟡 one row only (telescope, (U19), (U14) open) | `PrefixDensity.conditional_row` (`HardCore/Forecast/PrefixDensityBellman.lean`, Dot handoff) |
| D.3 cold columns — simplified route, integrated estimate (A): stopped telescope `Σ ν‖Σ_{t<N} 1_{t<τ}X_t‖² ≤ (2+16Λ) Σ_t Σ (ν + ηP)(1_{t<τ} m_t)²` on a finite tree, no lower bound on raw atoms | 🟡 (A) proved; physical identification of `X_t, m_t`, (C), (D), (U14) open | `PrefixDensity.stopped_telescope` (`HardCore/Forecast/PrefixDensityTelescope.lean`, Dot handoff) |
| D.3 cold columns — simplified route, integrated core of the absolute-drift estimate (C) (replaces, in integrated form, the Cauchy paragraph of the proof of (U19)): `Σ_{i∈G} ν_i(Σ_s b_s)² ≤ J·log(1+NK/η)·[η Σ_s E_P b_s² + Σ_t ∫ L_t dν]` with raw predictions `L_t` | 🟡 core of (C); retention split, `L_t ≤ 3^{2−r}M_t^{2−r}Q_t`, run count, physical scores, pathwise (U19), (U14) open | `PrefixDensity.Reversal.prefix_reversal` (`HardCore/Forecast/PrefixReversal.lean`, Dot handoff) |
| D.3 (U8), unlifted real-diagonal backward step: `c·e² ≤ (1+2C)·D` from a lower loss bound and a pointwise movement bound (both supplied by (U5) with `c = 1/(48 gapDen d)`, `C = 9d³`) | 🟡 conditional (lifted coercivity, source term, (U9) open) | `AngularLoss.Residual.diagonal_row`, `real_identity` (`HardCore/Forecast/DiagonalLoss.lean`, Dot handoff) |
| D: (U7), (U9)–(U22), transport (T1)–(T3), (A1)–(A4e), (H1)–(H2) | ⬜ | |
| E: triangular algebra — Möbius transform `∂_Q` and its inverse, Leibniz rule, plus lift `f̃⁺` = conjugated multiplication, multiplicative, diagonal = `M_f`, truncation without boundary term (single outputs), weights `c_k = α^k/√k!` with `c²_{t+k}/c²_t = c_k²/binom(t+k,k)` | ✅ (algebra only; real symbols) | `Triangular.diff_mul`, `backward_forward`, `forward_backward`, `plus_conjugate`, `plus_mul`, `plus_sub_diag`, `plus_truncated`, `weight_ratio` (`HardCore/Forecast/Triangular.lean`, Dot handoff) |
| E: two-sign stack estimate from the stack hypothesis `c_k² Σ_p P(p) Σ_{|Q|=k} E_Q|∂_Q f_p(T)|² ≤ b_k²`, via one incidence factorization; the minus sign is the genuine adjoint | ✅ (given the stack hypothesis) | `Triangular.both_stacks`, `derivative_stacks`, `factor_adjoint` (`HardCore/Forecast/TriangularStack.lean`, Dot handoff) |
| E (II) readout, finite pointwise half of a simpler substitute (real scalar row recursion instead of the operator Cauchy/Neumann argument): row recursion with exact diagonal cancellation, anchor-free majorant `|plus(G∘Y)u| ≤ M·envelope_k` for a `StableFamily` | 🟡 (`StableFamily` assumed, not constructed; norm bound and (II) itself open) | `Triangular.row_recur`, `StableFamily.majorize`, `scoped_envelope` (`HardCore/Forecast/TriangularReadout.lean`, Dot handoff) |
| E: from levelwise approximations to one common seed projection — best approximation in the original product law, per-scale union bound with a dyadic birth-level cover, transfer of the validity selector, lift of block-law truncations | 🟡 bookkeeping (analytic inputs are hypotheses) | `ForecastLayers.union_bound`, `selector_recovery`, `lift_truncation`, `branch_energy` (`HardCore/Forecast/LayerEnergy.lean`, Dot handoff) |
| E replacements: signed swaps give `binom(k+1,R)·‖f − anovaTrunc_k f‖² ≤ 4^R Σ_{|Q|=R} E[D_Q²]` (the paper's exact `2^R` swap identity is not formalized; the extra `2^R` is absorbed by the constant in `k = ⌈CR²/α²⌉`) | ✅ (given the `Activated` symmetry of the readout) | `ForecastSwap.single_Q`, `replacement_bound` (`HardCore/Forecast/SignedSwap.lean`, Dot handoff) |
| E derivative budget → ANOVA tail: empty-spike identification `plus_c g δ_∅ (Q) = c_{|Q|} ∂_Q g(∅)`; cutoff `k ≥ R + ⌈4e^a R²/α²⌉` pays `binom(k+1,R) c_R² ≥ (4e^a)^R`; the base-averaged (II) gives squared tail `≤ C e^{−aR}`; with a `StableFamily` and envelope budget `K`, `C = M²K` | 🟡 conditional (StableFamily, envelope budget `K` = analytic content of (II), union factorisation of the physical fields) | `ForecastSwap.plus_spike`, `cutoff_pays`, `tail_weighted`, `tail_of_majorant` (`HardCore/Forecast/ReadoutBudget.lean`, Dot handoff) |
| E validity: genuine independent unary screens give `μ·1[good] = p·ν` exactly (no division at null screens), hence the mass domination of `LayerEnergy`; the tail premise is needed only when all pass masses are positive | 🟡 bookkeeping (tail under ν, branch discard of tiny pass masses, physical chronology open) | `ForecastLayers.screen_product`, `screened_domination`, `screened_recovery` (`HardCore/Forecast/UnaryPass.lean`, Dot handoff) |
| E: erasure-indicator bound, physical column estimate, order induction (I)–(II), midpoint coordinates | ⬜ | |

## Points of the paper made precise by the formalization

None of these is an error in the paper; each is a reading the Lean statements had to fix
(AI-reviewed, not yet human-checked).

* (2): "the orientation choice does not change the formal coefficient" — the orientation needed by the
  encoding depends on the parent's departure dart, so the tree expansion is re-derived for
  parent-dependent orientations (it only uses that the telescoped stack product depends on the slot
  set). The `(1 − 1/d)` cost per closure needs "forced" to be a function of the word prefix, which the
  paper's active-list decoder provides.
* (3): the definition of `M` must say whether the tail of the starting dart counts as visited (Lean:
  visited `= {head e}`; either convention works); cycles through the initial incoming dart need the
  first-return argument; "summing over the two directions" is handled by reversal.
* Seeds: the port numbering must be injective (automatic for simple graphs; Lean's `PortNumbering`
  does not yet require it, `PortInj` is a separate hypothesis); the nominal chain and hence the seed
  law of the forecast estimate live on the current graph `G − D`; the pushforward with weight `1/d`
  holds for functions of the next record's current seeds only (as the paper says, no nested
  calendars), so the product step uses a reset auxiliary target (`Seeds/Reset.lean`).
* (G1): the second bound holds pointwise (`G_j(x,y) ≤ C(1+j)^{−2}`); summed over `y` it is false
  (in a `(d+1)`-regular graph of girth `> j+1` at `x`, `Σ_y G_j(x,y) = (d+1)/d`). The paper's display
  and its later uses are pointwise; the formalization makes the reading explicit. All of Appendix C
  needs `d ≥ 2`, as the paper assumes.
* (G2), probability half: the paper's threshold is `C_A L log⁴(2n)` with `C_A` depending on `A`
  (a text extraction shows `CA L`). The Lean statement `G2TailClaim` and its proof use one constant
  times `A`, which is stronger; the paper's form follows (`G2TailClaim.toPaper`).
* Appendix C statements: the Lean claims require only `L ≥ 2 + log(n + 2)` (the paper's preamble
  takes `L ≥ 2 + log(n + H + W + 2)`) and allow every live simple start; the (G5) far sum counts
  multiplicity (`Σ_i G(y, N_i)`, at least the paper's `G(y, N_{I∖D})`). These make the proved
  statements stronger. The proof of (G4) uses `n·d^{−b} ≤ 1` where the paper's argument uses
  `n·d^{−⌊b₀/2⌋} ≤ 1`, and the exported constant is `b₀ = ⌈2L⌉`.
* (G2), deterministic half: the paper prints the binomial moment `E binom(V, k)`; power moments
  `E V^k` (a text-extraction reading) would make the step false.
* (U19): the paper's "with the same stopping rules" is imprecise — `Q^paper ≤ Q^reroll` can fail if
  the paper's `σ₀` lacks the score stop; the refereed Dot note bypasses it via `Q^safe ≤` both.
* D.4, around line 1584: `e^{−AE}` is a typo for `e^{−AL}`; "the removed mass is at most τ in each chart by (U18)–(U20)" fails when `v` is fixed-erased, harmlessly since then `Z = 0` (Dot note `D4-local-cold`, refereed).
* Product step: `ν_t = Σ_b ν_{t,b}` has mass `≤ μ_t(Ω) + O(εG)`, not `≤ 1`; constants only
  (`guardedMerge` divides by the known bound `1 + |β|ε`).

## Layout

```
lean/CriticalCounting/HardCore/    Params, Contraction, Recursion, Regression, Assembly, Algorithm, History, Main, Witness, Residual, Nonlinear/, Product/, Seeds/, Forecast/, Gram/, Wiring/
lean/CriticalCounting/Integration/ Greedy, GreedyRat, GreedyInt, Ratio, Anova, Tapes/, TapesGeneral/
lean/CriticalCounting/Ising/       Defs, EqualityPort, EvenSubgraph, CycleRecursion, Series, Algorithm, RatioBounds, TapeBridge, AncestorMask, PlaneShapes, Spine*, Cycles/, Proposal/, Tail/, WalkNorm/, Stability/, Device/
lean/CriticalCounting/Fourier/     BooleanTail, Switch* (Boolean 2-CNF switching lemma), Selector* (finite product spaces)
lean/Audit.lean, lean/audit/       axiom audit (main theorems); lean/AuditWave1.lean, AuditWave2.lean, AuditWave3.lean: every declaration of the later modules
checks/                            numerical sanity checks (evidence, not proofs)
paper/                             the paper
```
