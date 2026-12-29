import CritFPTAS.Intersection
import CritFPTAS.InterDefs
import CritFPTAS.InterMarks
import CritFPTAS.InterTail
import CritFPTAS.InterSpectral
import CritFPTAS.InterChain
import CritFPTAS.InterPot
import CritFPTAS.InterSkel
import CritFPTAS.InterFew
import CritFPTAS.InterW2Main
import CritFPTAS.BinMatLemma1
import CritFPTAS.BinMatGaps
import CritFPTAS.OnlineDefs
import CritFPTAS.Lemma2
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.List.Infix
import Mathlib.Data.Set.Finite.List

/-!
# Theorem (1) of `intersection.md`: intersections of two simple paths

Statements (frozen) of Theorem (1) of `intersection.md` (= `thm:intersection` of
`paper/parts/intersection.tex` for `r = 0`) and of the steps of its proof: Lemma 1 (binary matrix
lemma), Lemma 2 (online diagonal argument), Lemma 3 (switch sum), Lemma 4 (gap count), the two
facts of §4 (marks from common vertices; few order changes), and the §5 assembly.

## Conventions and deviations (with reasons)

* Graphs: `G : SimpleGraph V`, `V : Type` finite (universe `0` so that the constants can be
  quantified before the graph), maximum degree `≤ d + 1`, `n = card V`.
* Paths: oriented vertex-simple paths are nonempty vertex lists `P` with `P.Nodup` and consecutive
  vertices adjacent (`IsSPath`); length `|P| = P.length - 1` edges; `w(P) = d^{-|P|}`.
  `|V(P) ∩ V(Q)|` is `common P Q`.
* "Probability" of a set of walks `Q` with prescribed first dart `(u₀,u₁)` and length `l ≥ 1`:
  the nonbacktracking walk with `d` slots per step gives every nonbacktracking walk from the dart
  the probability `d^{-(l-1)}` (missing slots kill the walk), so the probability of a set of
  simple paths is the sum of `d^{-(l-1)}` over it (`walkMass`). Simple paths are nonbacktracking,
  so this is exactly the note's probability of the event (the note never conditions on
  simplicity).
* The mark data `k, π, opp, M, a, N(M)` of a pair are those of the chosen mark decomposition
  `decomp P Q` of `CritFPTAS.Intersection` (it exists for every pair of simple paths,
  `exists_decomp`, and is the decomposition at the maximal common segments).
* Lemma 2: the process is modelled by a deterministic adaptive strategy (`Strategy`) against
  i.i.d. fair coins; probabilities are counts of coin vectors over `2^k`. A randomised
  environment (as in §4, where the off-diagonal entries depend on the walk's other choices) is a
  mixture of deterministic adaptive strategies (the coins at ordinary steps stay fair and
  independent of the strategy's own randomness), so the bound for every deterministic strategy
  gives the bound for the randomised one. §4 records the application directly in walk terms
  (`walk_lemma2`), which is what §5 uses.
* Constants: `∃ c C` with the quantifier order of the note (constants depend only on `d`; in
  Lemmas 1, 2, 4 they are absolute).

## Changes (round 3)

* No statement in this file was changed. `lemma1`, `lemma2`, `lemma4` are proved:
  `lemma1` from `CritFPTAS.BinMat.lemma1_gen` (`BinMatLemma1.lean`, constant `90` as stated);
  `lemma4` with `C = 12` from `BinMat.diag_approx` and `BinMat.gaps_le_rank`
  (`BinMatApprox.lean`, `BinMatGaps.lean`); `lemma2` with `c = 1/8`, `C = 2071` from
  `CritFPTAS.Online.lemma2_gen` (`Lemma2.lean`, using the counting Azuma–Hoeffding inequality
  of `Azuma.lean`).
* Structural only: the definitions `Strategy`, `runOnline`, `toMat`, `pad` were moved verbatim
  (same namespace `CritFPTAS.IntersectionBound`, same names and bodies) to `OnlineDefs.lean`,
  imported here, so that `Lemma2.lean` can use them without an import cycle.
* Proof route of Lemma 1 (`intersection.md` §1, reorganized for formalization; all steps and the
  constant `90` are those of the note): `N(M) = Σ_{z ∈ 𝔽₂^B} ν(C⁻¹ + Vᵀ diag z V)` with
  `ν(K) = #{y : det (K + diag y) = 1}` (Weinstein–Aronszajn), and `ν(K) ≥ 2^{b(K)}` (inequality
  (3)) proved by extending a cut minor to a principal basis and completing the diagonal, instead
  of the exterior-power argument.
* Proof of Lemma 2 (`intersection.md` §2): only lower bounds on the one-step conditional means of
  the rank increments are used (`OnlineRank.inc_dichotomy` records `(2,2)` or increments `≤ 1`
  not both `0`), and all three concentration steps (rank increments, the fractions `z`, and the
  successes, for the last on coins × independent colors) use Azuma–Hoeffding with deviation
  `δk`, giving the stated `exp(−c δ² k)`.

## Changes (round 4)

* No statement in this file was changed (`theorem1`, `theorem1_subfamily` and all intermediate
  statements are verbatim as in round 3).
* Structural only: the definitions `IsSPath`, `finite_spaths`, `spaths`, `mem_spaths`, `plen`,
  `wt`, `common`, `walkMass`, `Nm`, `cutRank`, `bcut`, `surplus`, `twoPowS`, `gaps` were moved
  verbatim (same namespace, names and bodies) to `InterDefs.lean`, imported here, so that the helper
  files can use them without an import cycle.
* `lemma3` is proved (`C = 18`) in `InterSwitch.lean` (`lemma3_gen`, `lemma3_core`):
  `Σ w w 2^s = Σ_{(P,Q,S) good} w w 2^{-a}`, grouped by the output `Φ(P,Q,S) = (A,B,ε)` with
  Proposition R (`propR`: `a` constant on fibres, `|fibre| ≤ 2^a`) and `output_length`; the outputs
  are nonbacktracking walks (`isNBW_output`: segments of the run decomposition of the output are
  vertex-simple, junctions join a non-doubled and a doubled edge), and nonbacktracking walks of
  length `≤ 2n` have total `d^{-|A|}`-mass `≤ n + n²(2n+1)` (`InterWalk.sum_nbw_le`). Explicit
  bound: `2 (n + n²(2n+1))² ≤ 18 (n+1)^18`.
* `many_marks` is proved in `InterMarks.lean` (`many_marks_gen`) by two multiplicative
  supermartingales over the nonbacktracking walk (`InterWalk.walkMass_le_pot`): type (i) trials
  (arrival along `P`, success = leaving `P`, ≥ `d - 1` of the `≤ d` continuations) and type (ii)
  trials (arrival off `P` at a vertex with two `P`-neighbours, success = taking a `P`-edge, `≥ 2`
  continuations); every common vertex except the two ends of each path is a trial
  (`common_le_mid`, `two_le_card_pnb`, `ends_card_le`), and successes of either type are at most
  `k` (rises/falls of the run decomposition of `Q`, `rise_fall_le_k`). Constants: `β = 1 + 1/(2d)`,
  `L = log β`, `c' = L/(4 log 2)`, `c = L/4`, `C = 2 e^{2L}`.
* `tail_bound` is proved from `lemma1`, `lemma3`, `lemma4`, `many_marks`, `walk_lemma2`,
  `few_changes` by `InterTail.tail_assembly` (the §5 assembly: `δ = min(1/2, η/(4 C₅ C₂))` with `C₅` the
  constant of Lemma 4 and `C₂` that of `walk_lemma2`, split by
  first path, first dart and length, union bound over `k ≥ c'h`, geometric tails, bounded `h`
  absorbed via the total mass `≤ (n+1)^6`).
* Remaining `sorry`s: `walk_lemma2`, `few_changes` (so `theorem1` depends on exactly these two).
* Toward `few_changes` (not yet connected to it): `InterSpectral.lean` proves the spectral
  estimate (10) with an explicit constant, `spectral_estimate`:
  `(2d+1) ⟨z, M C M x⟩² ≤ 2d ‖z‖² ‖x‖²` (so `ρ_d = (2d/(2d+1))^{1/2}`) for the segment kernel
  `C_{iα,jβ} = ½ d^{-|i-j|} 1_{i≠j}` on `d - 1` ports per position and every `M ≥ 0` with row sum
  plus column sum `≤ 1` at each port. The note's compactness argument is replaced by
  `‖Cu‖² ≤ (1-β)⟨u,Cu⟩ + β‖u‖²` (`key_op`, from `-β ≤ C ≤ I`, `β = (d-1)/(d+1)`; the lower bound
  via an AR(1) induction for the Toeplitz form `d^{-|i-j|}`, `toeplitz_lower`) and elementary
  Cauchy–Schwarz steps (`mcm_bound`). Also `sign_changes_le`: direction changes of successive
  positions are at most twice the number of steps `|π_i - π_{i+1}| > 1`. Still missing for
  `few_changes`: the factorization of the walk mass of a prescribed comparison sequence into the
  kernels `C R_±` (with the excursion kernel `R` symmetric and substochastic, endpoints of `P`
  cut out) and the binomial sum over sign sequences.
* Still missing for `walk_lemma2`: the coupling of the nonbacktracking walk with Lemma 2's
  strategies (slot sequences `x` × direction coins `ω`, every bad walk has `2^k` preimages; for
  fixed `x` the mark matrix is revealed by a deterministic adaptive strategy reading the coins off
  the revealed diagonal, with at most three exceptions), and the identification of the online
  matrix with `(decomp P Q).sk.M + 1` (marks = maximal runs of `P`-edges along `Q`; `π`, `opp` read
  off positions along `P`).

## Changes (round 5)

* No statement was changed. `walk_lemma2` and `few_changes` are still `sorry`; `theorem1` depends
  on exactly these two. New sorry-free helper files (imported here):
  * `InterChain.lean` (abstract part of (11)): `norm_app_le` (row/column sums `≤ 1` ⇒ `ℓ²`
    contraction), `spectral_norm` (`(2d+1)‖MCMx‖² ≤ 2d‖x‖²`), `chainVal`/`chain_bound`
    (`‖C R_{σ₁} ⋯ C R_{σ_r} 1‖² ≤ |ι| θ^{pairs σ}` for contractions with `‖R_s C R_s‖² ≤ θ`),
    `length_le_pairs` (`|σ| ≤ 2 pairs σ + changes σ + 1`), `ip_sq_le_of_subprob`
    (`⟨μ,v⟩² ≤ ‖v‖²`), `bseqs`/`sum_changes_pow` (`Σ_σ t^{changes σ} = 2(1+t)^r`),
    `card_changes_le`, `sum_pairs_le` (`Σ_{changes ≤ u} (ψ²)^{pairs} ≤ 2(1+t)^r ψ^{r-u}/t^u`).
  * `InterPot.lean`: prefix potentials on reversed walks, `sum_potr_le`, `walkMass_le_potr`
    (if `Σ_{w ∈ nbr u v} Ψ(w :: v :: u :: R) ≤ d Ψ(v :: u :: R)` on nonbacktracking prefixes and
    `Ψ(Q.reverse) ≥ 1` on the event, then `walkMass ≤ Ψ [u₁, u₀]`).
  * `InterSkel.lean`: `glue_idx_lt`, `mrk_idx_lt`, `pi_lt_iff` (`π i < π j ↔ idx_P v < idx_P x`
    for any vertices `v` of mark `i`, `x` of mark `j`, `i ≠ j`), `mem_mkAlong_true`,
    `infix_glue`, `idxOf_infix`, `mrk_idx_succ` (consecutive vertices of a mark have consecutive
    positions in `P`), `opp_iff` (`opp i ↔ idx_P (mkAlong true i)[1] < idx_P (mkAlong true i)[0]`).
* **Plan for `few_changes`** (remaining work, in this order):
  1. Ports `ι = Fin m × Fin (d-1)`, `m = P.length`: `port(v,w) = (idx_P v, ext_v w)` for an internal
     `v` of `P` (`2 ≤ |pnb P v|`) and an external neighbour `w` (`¬ s(v,w) ∈ edgesL P`), with an
     injective enumeration `ext_v` of the `≤ d - 1` external neighbours.
  2. Excursion kernel `R(x,y)`, `x = port(v,w)`, `y = port(v',w')`: the sum over nonbacktracking
     vertex lists `v = z₀, z₁ = w, …, z_{s-1} = w', z_s = v'` (`1 ≤ s ≤ n`) using no edge of `P`,
     with no intermediate vertex an endpoint of `P` and intermediate internal vertices of `P` passed
     external-to-external, of `d^{-(s-1)} · 2/d`. Prove `R x y = R y x` (`List.reverse`; weight and
     conditions are reversal-invariant) and `Σ_y R x y ≤ 1` (prefix-free family; e.g. via
     `sum_potr_le`). Then `R_true x y = R x y · [idx v < idx v']`, `R_false` likewise with `>`:
     column sums of `R_true` are row sums of `R_false`, so row + column sums `≤ 1` and
     `spectral_norm`, `norm_app_le` apply; `C = segC d m (d-1)` (`segC_symm`, `segC_row`, Schur).
  3. Markov decomposition by a prefix potential (`walkMass_le_potr`): for a prescribed comparison
     sequence `σ` of the recorded marks, the state of a reversed prefix is (stage `j`, mode: before
     the first record / along a mark in a direction / in an excursion since a departure at position
     `p`, current dart); `Ψ` = the matching tail of the kernel product applied to
     `chainVal` (excursion mode: `R`-tail applied to `C R_{σ_{j+1}} ⋯ 1` restricted to the right
     side of `p`; mark mode: the `C`-tail `Σ_{t≥0} d^{-(t+1)} Σ_β g(pos + dir·t, β)`; stage `r`:
     `Ψ = 1`). The one-step inequality is checked mode by mode; the true mark kernel is
     `d^{-|i-j|-1} = (2/d)·C`. At the start, `Ψ ≤ ⟨μ, chainVal σ⟩` with `μ` a subprobability, so
     `walkMass ≤ (|ι| θ^{pairs σ})^{1/2}` (`chain_bound`, `ip_sq_le_of_subprob`).
  4. Exceptions: the initial dart on `P` and marks entered at an endpoint of `P` (at most three,
     `Q` simple) and visits of endpoints during excursions (at most two): cut there (fix the time and
     dart, polynomial factor) and drop the `O(1)` adjacent comparisons.
  5. Link to `sk`: the `i`-th maximal run of `P`-edges of `Q` is `mkAlong true i`
     (`RunDec.unique` with `InterMarks.runDec_segs_true`), so `π_i < π_{i+1}` iff the exit of run
     `i` precedes the entry of run `i+1` along `P` (`pi_lt_iff`, `mem_mkAlong_true`); direction
     changes `≤ 2 gaps ≤ 2ηk` (`sign_changes_le` with `fun i => (sk.π i : ℕ)`); sum over `σ` by
     `sum_pairs_le` with `ψ⁴ = 2d/(2d+1)`, `t` and `η` small.
* **Plan for `walk_lemma2`**: slot enumeration of `nbr u v` into `Fin d`; walk `W_x(ω)` from slots
  `x : Fin (l-1) → Fin d` and coins `ω : Fin k → Bool` (at a recorded arrival whose slot hits a
  `P`-neighbour, the coin of the current mark index picks the direction); each simple `Q` with `k`
  marks has `≥ 2^k` preimages `(x, ω)` (injection from `Bool^k`); for fixed `x`, the strategy `σ_x`
  (`OnlineDefs.Strategy`) re-simulates `W_x` with the coins read off the revealed diagonal and
  outputs the column `(i ↦ [idx_P entry_i < idx_P entry_j])` (`pi_lt_iff`) and the exception flag
  (initial dart on `P`, entry at an endpoint: `≤ 3`); prove `runOnline σ_x (pad ω) k = some (A, ex)`
  with `toMat A k = (decomp P Q).sk.M + 1`, `ex ≤ 3` (off-diagonal entries by `pi_lt_iff`, diagonal
  by `opp_iff`; the `i`-th run of `Q` is `mkAlong true i` by `RunDec.unique` and
  `InterMarks.runDec_segs_true`).

## Changes (round 6)

* No statement was changed. `few_changes` is proved: `CritFPTAS.FewCh.few_changes_gen`
  (`#print axioms`: `propext`, `Classical.choice`, `Quot.sound`). `theorem1` now depends on exactly
  one `sorry`, `walk_lemma2`. New sorry-free files (namespace `CritFPTAS.FewCh`, imported here via
  `InterFew`):
  * `InterExc.lean`: positions, endpoints and internal vertices of `P` (`PE_iff`, `PE_end_unique`,
    `PE_int_other`); excursion weights `Gs t a b c e` (nonbacktracking non-`P` walks
    `a, b, …, c, e`, no endpoint of `P` inside, weight `d^{-t}`) by first-step recursion, with the
    last-step recursion `Gs_succ_back` and the reversal symmetry `Gs_rev`; `F_le_one` (exit weight
    `2/d` at an internal vertex, `1` at an endpoint, total `≤ 1`; `card_ext_le`); the excursion
    functional `Hn` and `Hn_le`; ports `portN v w = (pos v, rank of w among the external neighbours
    of v)` and the kernels `Rk` (`Rk_symm`) and `Ek` with `Σ_x Rk y x + Ek y ≤ 1` (`Rk_row`);
    `Hn_le_port`.
  * `InterVal.lean` (abstract in `Rk`, `Ek`): arrival/departure/mark values `Wv`, `Dep`, `MkL` and
    the common bound `Lam b`; the mark recursion `mkOf_step`; the chain inequality `Wv_le_chain`
    (`W(s :: τ) ≤ C R_s W(τ) + 2 L(τ)`, `C = segC`); `nrm_RCR_le` (`‖R_s C R_s v‖ ≤ ψ₂ ‖v‖`,
    `ψ₂² = 2d/(2d+1)`, from `spectral_norm`); `Wv_bound`, `Lam_step_bound`, `Lam3_le`
    (`Λ_3 τ ≤ 3 A³ ψ₂^{pairs τ}`, `A` polynomial in `n`).
  * `InterRun.lean`: the online record `run` (last exit, comparisons `cmps`, tracked/started
    flags) with invariants `runInv`, and the link `run_cmps_decomp`: for simple `P`, `Q` the record
    has `k - 1` comparisons, the `i`-th being `π_i < π_{i+1}` (`fold_piece`, `fold_mark`,
    `fold_runDec` over `segs true`, `pi_lt_iff`).
  * `InterFew.lean`: the prefix potential `Psi σ` (modes: free = at an endpoint or in an untracked
    excursion, mark, tracked excursion), the one-step inequality `Psi_step` (`free_succ`,
    `mark_step`, `exc_step`), `walkMass_le_Lam` (`walkMass (record = σ) ≤ Λ_3 σ` by
    `walkMass_le_potr`), `changes_le_gaps` (`sign_changes_le`), and `few_changes_gen` (sum over sign
    sequences by `sum_pairs_le`; `ψ = ψ₂^{1/2}`, `t = (1-ψ)/2`, `ρ = (1+t)ψ`,
    `η = -log ρ / (4 log (tψ)⁻¹)`, `c = -log ρ / 2`, polynomial factor `6 κ³ ρ^{-2} (n+1)^9`).
* Deviation from step 4 of the round-5 plan (no effect on any statement): instead of cutting the
  walk at the visits to the endpoints of `P`, the potential carries an endpoint budget (`budget`:
  endpoints of `P` not yet visited, plus one); a visit to an endpoint switches to the bound
  `Λ_{b-1}` of the remaining comparisons (the comparison across the visit is not checked), and the
  at most three budget levels are absorbed into `Λ_3`. The initial dart and runs entered at an
  endpoint are free states, bounded by `Λ_b`. The excursion kernel is defined by recursions in the
  number of steps (`Gs`), truncated at `|V| + 1` steps.

## Changes (round 7)

* No statement was changed. `walk_lemma2` is proved: `CritFPTAS.W2.walk_lemma2_gen` applied to
  `lemma2` with `e = 3` (so `c = 1/8`, `C = 2071`). This file has no `sorry` any more; `theorem1`,
  `theorem1_subfamily`, `tail_bound` and `walk_lemma2` depend only on `propext`,
  `Classical.choice`, `Quot.sound`. New sorry-free files (namespace `CritFPTAS.W2`, imported here
  via `InterW2Main`):
  * `InterW2Rec.lean`: the record machine `rstep`/`recs` along a walk: a record
    `(entry, second vertex, exceptional)` whenever a `P`-edge follows a non-`P`-edge or is the first
    edge; exceptional = first edge of the walk or entry not internal to `P`. Prefix lemmas
    (`recs_snoc2`, `recs_prefix_append`), `recs_decomp` (for vertex-simple `P`, `Q` the `i`-th record
    is the first two vertices of `mkAlong true i`, by a fold over `runDec_segs_true` as in
    `InterRun.fold_runDec`), `countP_exc_le` (at most three exceptional records: the entries are
    distinct, `recs_entries_sublist`, and every non-first exceptional entry is an endpoint of `P`).
  * `InterW2Gen.lean`: the walk `genL` from slots `x` (index into `nbL u v = (nbr G u v).toList`; a
    missing slot kills the walk) and coins `c`: at a *coin step* (arrival along a non-`P`-edge at an
    internal vertex of `P`, slot hitting a `P`-neighbour) the coin of the current record index
    chooses the direction (`fwdV`/`bwdV`). `genL_congr` (the walk depends only on the coins used at
    its coin steps), `recs_gstep_used`, `genL_coin_inv` (ordinary record `i` is forward iff coin `i`).
  * `InterW2Strat.lean`: the strategy `strat` for fixed slots (re-simulates the walk with the coins
    read off the revealed diagonal, `diagC`, and outputs the comparisons of the entry of record `j`
    with the earlier entries, the exceptional flag, and `1 + [second vertex before entry]`);
    `recT_agree`/`strat_spec` (the re-simulated walk agrees with the true one up to the arrival at
    record `j`); `runOnline_strat` (run on the true coins, `runOnline` reveals the record matrix `Dn`
    with exception count the number of exceptional records).
  * `InterW2Count.lean`: `genL_of_sets`: every element of `slotSet × coinSet` generates `Q` (two
    slots at each coin step of `Q`, one elsewhere; the coin of each ordinary record fixed to its
    direction, the others free).
  * `InterW2Main.lean`: `Dn_eq_M` (`Dn = M + I` for the chosen decomposition, by `pi_lt_iff` and
    `opp_iff`), `bad_of_gen` (a bad simple path generated from `(x, ω)` makes `ω` bad for Lemma 2
    with the strategy `strat x`, `e = 3`), `card_sets` (`|slotSet × coinSet| = 2^k`, since coin steps
    and ordinary records are equinumerous, `prod_coin_steps`), and `walk_lemma2_gen`:
    `|bad| 2^k ≤ #{(x, ω) : walk ∈ bad} ≤ Σ_x #{ω : Lemma2Bad (strat x) ω} ≤ d^{l-1} C e^{-cδ²k} 2^k`.
* Deviation from the round-5 plan (no effect on any statement): the `2^k` preimages of a bad path
  are a product set of exactly `2^k` slot/coin pairs instead of an injection from `Bool^k`; the
  strategy re-simulates the whole walk with the read coins and uses only its first `j + 1` records.
-/

namespace CritFPTAS.IntersectionBound

open CritFPTAS.Intersection Finset

-- `IsSPath`, `spaths`, `plen`, `wt`, `common`, `walkMass`, `Nm`, `cutRank`, `bcut`, `surplus`,
-- `twoPowS`, `gaps` are defined (unchanged, same namespace) in `CritFPTAS.InterDefs`.

/-! ## Binary matrices -/

section Binary

/-- `J` is one on a family of disjoint principal square blocks and zero elsewhere (indices outside
the blocks are allowed: `blk i = none`). -/
def IsBlockOnes {k : ℕ} (J : Matrix (Fin k) (Fin k) (ZMod 2)) : Prop :=
  ∃ blk : Fin k → Option ℕ, ∀ i j, J i j = if (blk i).isSome ∧ blk i = blk j then 1 else 0

/-- **Lemma 1** (`lem:blocks`). For symmetric `M`, `D = M + I`, `a = dim ker D`:
`s = log₂ N(M) − a ≥ 0` (stated as `2^a ≤ N(M)`), and some block matrix `J` has
`rank (D − J) ≤ 90 s`. -/
theorem lemma1 {k : ℕ} (M : Matrix (Fin k) (Fin k) (ZMod 2)) (hM : M.IsSymm) :
    2 ^ nullity (M + 1) ≤ Nm M ∧
      ∃ J, IsBlockOnes J ∧ ((M + 1 - J).rank : ℝ) ≤ 90 * surplus M := by
  -- proved for any finite index type in `CritFPTAS.BinMatLemma1` (blocks named by an index)
  obtain ⟨h1, J, ⟨blk, hblk⟩, hJ⟩ := BinMat.lemma1_gen M hM
  refine ⟨h1, J, ⟨fun i => (blk i).map Fin.val, fun i j => ?_⟩, hJ⟩
  have e : (blk i).map Fin.val = (blk j).map Fin.val ↔ blk i = blk j :=
    (Option.map_injective Fin.val_injective).eq_iff
  rw [hblk i j]
  simp only [Option.isSome_map, e]

end Binary

/-! ## Lemma 2: revealing the diagonal online -/

section Online

-- `Strategy`, `runOnline`, `toMat`, `pad` are defined (unchanged, same namespace) in
-- `CritFPTAS.OnlineDefs`, so that the proof of Lemma 2 can use them without an import cycle.

/-- The bad event of Lemma 2 for size `k`, at most `e` exceptions and slack `δ`, with constant `C`:
size `k` is reached and `b(D) > C (s + e + δ k)`, where `M = D + I` and
`s = log₂ N(M) − dim ker D` (`M + I = D` over `𝔽₂`). -/
def Lemma2Bad (σ : Strategy) (k e : ℕ) (δ C : ℝ) (ω : Fin k → Bool) : Prop :=
  ∃ A ex, runOnline σ (pad ω) k = some (A, ex) ∧ ex ≤ e ∧
    (bcut (toMat A k) : ℝ) > C * (surplus (toMat A k + 1) + e + δ * k)

/-- **Lemma 2** (`lem:diagonal`): with absolute constants,
`P{size k reached and b(D) > C (s + e + δ k)} ≤ C exp(−c δ² k)` for every `0 < δ < 1`. -/
theorem lemma2 : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (σ : Strategy) (k e : ℕ) (δ : ℝ), 0 < δ → δ < 1 →
    (Nat.card {ω : Fin k → Bool // Lemma2Bad σ k e δ C ω} : ℝ) ≤
      C * Real.exp (-c * δ ^ 2 * k) * 2 ^ k :=
  -- proved in `CritFPTAS.Lemma2` (`c = 1/8`, `C = 2071`)
  CritFPTAS.Online.lemma2_gen

end Online

/-! ## Lemmas 3 and 4 -/

section Switch

/-- **Lemma 3** (`lem:switch`): `Σ_{P,Q} w(P) w(Q) 2^{s} ≤ C_d (n+1)^{C_d}`. -/
theorem lemma3 (d : ℕ) (hd : 2 ≤ d) : ∃ C : ℝ, 0 < C ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) →
      ∑ P ∈ spaths G, ∑ Q ∈ spaths G, wt d P * wt d Q * twoPowS P Q ≤
        C * ((Fintype.card V : ℝ) + 1) ^ C :=
  -- proved in `CritFPTAS.InterSwitch` (`C = 18`)
  lemma3_gen d hd

end Switch

/-- **Lemma 4** (`lem:consecutive`): the number of `i < k` with `|π_i − π_{i+1}| > 1` is at most
`C b(D)`, `D = M + I`, `C` absolute. -/
theorem lemma4 : ∃ C : ℝ, 0 < C ∧ ∀ (k : ℕ) (sk : Skel k), (gaps sk : ℝ) ≤ C * bcut (sk.M + 1) := by
  -- `C = 12`: a diagonal change of `D` has rank `≤ 3 b(D)` (`BinMat.diag_approx`), and the gaps are
  -- at most four times its rank (`BinMat.gaps_le_rank`)
  refine ⟨12, by norm_num, fun k sk => ?_⟩
  obtain ⟨δ, hδ⟩ := BinMat.diag_approx (sk.M + 1)
  have hA : ∀ i j, i ≠ j → (sk.M + 1 - Matrix.diagonal δ) i j =
      if i < j then (if sk.π i < sk.π j then 1 else 0) else (if sk.π j < sk.π i then 1 else 0) := by
    intro i j hij
    simp [Matrix.sub_apply, Matrix.add_apply, Matrix.one_apply_ne hij, Skel.M, hij]
  have hg : gaps sk ≤ 4 * (sk.M + 1 - Matrix.diagonal δ).rank :=
    BinMat.gaps_le_rank k sk.π _ hA
  have hb : bcut (sk.M + 1) = BinMat.bc (sk.M + 1) := rfl
  have h12 : gaps sk ≤ 12 * bcut (sk.M + 1) := by rw [hb]; omega
  exact_mod_cast h12

/-! ## §4: traversal along the first path -/

section Traversal

/-- **§4, first fact** (`lem:fewchanges` preamble): a simple walk with at least `h` vertices on
`P` has at least `c' h` marks, except on an event of probability `C e^{-c h}`. -/
theorem many_marks (d : ℕ) (hd : 2 ≤ d) : ∃ c' c C : ℝ, 0 < c' ∧ 0 < c ∧ 0 < C ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) →
      ∀ (P : List V), IsSPath G P → ∀ (u₀ u₁ : V) (l h : ℕ), 1 ≤ l →
        walkMass G d u₀ u₁ l (fun Q => h ≤ common P Q ∧ ((decomp P Q).k : ℝ) < c' * h) ≤
          C * Real.exp (-c * h) :=
  -- proved in `CritFPTAS.InterMarks` (potentials `β^{T} 2^{-S}`, `β = 1 + 1/(2d)`)
  many_marks_gen d hd

/-- **§4, Lemma 2 applied to the walk** (`D` of `(8)`, at most three exceptions). -/
theorem walk_lemma2 (d : ℕ) (hd : 2 ≤ d) : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) →
      ∀ (P : List V), IsSPath G P → ∀ (u₀ u₁ : V) (l k : ℕ) (δ : ℝ), 1 ≤ l → 0 < δ → δ < 1 →
        walkMass G d u₀ u₁ l (fun Q => (decomp P Q).k = k ∧
          (bcut ((decomp P Q).sk.M + 1) : ℝ) >
            C * (surplus (decomp P Q).sk.M + 3 + δ * k)) ≤ C * Real.exp (-c * δ ^ 2 * k) := by
  -- proved in `CritFPTAS.InterW2Main` (`walk_lemma2_gen`) from `lemma2` with `e = 3`
  obtain ⟨c, C, hc, hC, h2⟩ := lemma2
  exact ⟨c, C, hc, hC, fun V _ _ G _ hdeg P hP u₀ u₁ l k δ hl hδ hδ1 =>
    CritFPTAS.W2.walk_lemma2_gen d hd c C (fun σ k δ h1 h1' => h2 σ k 3 δ h1 h1') V G hdeg P hP
      u₀ u₁ l k δ hl hδ hδ1⟩

/-- **§4, `lem:fewchanges`**: for some `η > 0`, a simple trajectory with `k` marks and at most
`η k` indices with `|π_i − π_{i+1}| > 1` has probability at most `C (n+1)^C e^{-c k}`, for any
fixed `P`, initial dart and length. -/
theorem few_changes (d : ℕ) (hd : 2 ≤ d) : ∃ η c C : ℝ, 0 < η ∧ 0 < c ∧ 0 < C ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) →
      ∀ (P : List V), IsSPath G P → ∀ (u₀ u₁ : V) (l k : ℕ), 1 ≤ l →
        walkMass G d u₀ u₁ l (fun Q => (decomp P Q).k = k ∧
          (gaps (decomp P Q).sk : ℝ) ≤ η * k) ≤
          C * ((Fintype.card V : ℝ) + 1) ^ C * Real.exp (-c * k) :=
  -- proved in `CritFPTAS.InterFew` (prefix potential of the comparison chain `C R_±`)
  CritFPTAS.FewCh.few_changes_gen d hd

end Traversal

/-! ## §5: conclusion -/

section Conclusion

/-- **§5 tail bound**: the mass of pairs with at least `h` common vertices is at most
`C (n+1)^C e^{-c h}`. -/
theorem tail_bound (d : ℕ) (hd : 2 ≤ d) : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) → ∀ h : ℕ,
      ∑ P ∈ spaths G, ∑ Q ∈ (spaths G).filter (fun Q => h ≤ common P Q), wt d P * wt d Q ≤
        C * ((Fintype.card V : ℝ) + 1) ^ C * Real.exp (-c * h) :=
  -- the assembly of §5 is `CritFPTAS.InterTail.tail_assembly`
  tail_assembly d hd (fun M hM => (lemma1 M hM).1) (lemma3 d hd) lemma4 (many_marks d hd)
    (walk_lemma2 d hd) (few_changes d hd)

end Conclusion

/-- **Theorem (1)** of `intersection.md`: for fixed `d ≥ 2` there are `c, C > 0` such that for
every finite graph `G` on `n` vertices of maximum degree `≤ d + 1`,
`Σ_{P,Q} w(P) w(Q) exp(c |V(P) ∩ V(Q)|) ≤ C (n+1)^C`, the sum running over all ordered pairs of
oriented vertex-simple paths (any endpoints, coincidences allowed). -/
theorem theorem1 (d : ℕ) (hd : 2 ≤ d) : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) →
      ∑ P ∈ spaths G, ∑ Q ∈ spaths G, wt d P * wt d Q * Real.exp (c * common P Q) ≤
        C * ((Fintype.card V : ℝ) + 1) ^ C := by
  -- §5, last sentence: sum the tail bound with a smaller positive exponent
  obtain ⟨c, C, hc, hC, htail⟩ := tail_bound d hd
  set r := Real.exp (-(c / 2)) with hr
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : r < 1 := by
    have := Real.exp_lt_exp.2 (show -(c / 2) < 0 by linarith)
    rwa [Real.exp_zero] at this
  set K := (1 - r)⁻¹ with hK
  have hK1 : 1 ≤ K := by
    rw [hK]; exact one_le_inv₀ (by linarith) |>.2 (by linarith)
  refine ⟨c / 2, C * K + C, by linarith, by positivity, fun V _ _ G _ hdeg => ?_⟩
  set n := Fintype.card V
  have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by have : (0 : ℝ) ≤ n := Nat.cast_nonneg _; linarith
  have hw : ∀ P : List V, 0 ≤ wt d P := fun P => pow_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) _
  -- pointwise: `e^{c' m} ≤ Σ_{h ≤ n} [h ≤ m] e^{c' h}` with `m = common P Q ≤ n`
  have hpt : ∀ P Q : List V, wt d P * wt d Q * Real.exp (c / 2 * common P Q) ≤
      ∑ h ∈ range (n + 1), if h ≤ common P Q then wt d P * wt d Q * Real.exp (c / 2 * h) else 0 := by
    intro P Q
    have hm : common P Q ≤ n := by
      unfold common; exact (Finset.card_le_univ _)
    rw [← Finset.sum_filter]
    apply Finset.single_le_sum (f := fun h : ℕ => wt d P * wt d Q * Real.exp (c / 2 * h))
      (fun h _ => by have := hw P; have := hw Q; positivity)
    simp only [mem_filter, mem_range, le_refl, and_true]; omega
  calc ∑ P ∈ spaths G, ∑ Q ∈ spaths G, wt d P * wt d Q * Real.exp (c / 2 * common P Q)
      ≤ ∑ P ∈ spaths G, ∑ Q ∈ spaths G, ∑ h ∈ range (n + 1),
          (if h ≤ common P Q then wt d P * wt d Q * Real.exp (c / 2 * h) else 0) :=
        Finset.sum_le_sum (fun P _ => Finset.sum_le_sum (fun Q _ => hpt P Q))
    _ = ∑ h ∈ range (n + 1), Real.exp (c / 2 * h) *
          ∑ P ∈ spaths G, ∑ Q ∈ (spaths G).filter (fun Q => h ≤ common P Q), wt d P * wt d Q := by
        simp_rw [Finset.mul_sum, Finset.sum_filter]
        conv_rhs => rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun P _ => ?_)
        conv_rhs => rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun Q _ => Finset.sum_congr rfl (fun h _ => ?_))
        split_ifs <;> ring
    _ ≤ ∑ h ∈ range (n + 1), Real.exp (c / 2 * h) *
          (C * ((n : ℝ) + 1) ^ C * Real.exp (-c * h)) :=
        Finset.sum_le_sum (fun h _ => mul_le_mul_of_nonneg_left (htail V G hdeg h)
          (Real.exp_pos _).le)
    _ = C * ((n : ℝ) + 1) ^ C * ∑ h ∈ range (n + 1), r ^ h := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun h _ => ?_)
        rw [hr, ← Real.exp_nat_mul]
        rw [show Real.exp (c / 2 * h) * (C * ((n : ℝ) + 1) ^ C * Real.exp (-c * h)) =
          C * ((n : ℝ) + 1) ^ C * (Real.exp (c / 2 * h) * Real.exp (-c * h)) by ring, ← Real.exp_add]
        congr 2; ring
    _ ≤ C * ((n : ℝ) + 1) ^ C * K := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have hg := geom_sum_mul r (n + 1)
        have hp : 0 ≤ r ^ (n + 1) := pow_nonneg hr0 _
        rw [hK, ← one_div, le_div_iff₀ (by linarith)]
        nlinarith
    _ ≤ (C * K + C) * ((n : ℝ) + 1) ^ (C * K + C) := by
        have hpow : ((n : ℝ) + 1) ^ C ≤ ((n : ℝ) + 1) ^ (C * K + C) :=
          Real.rpow_le_rpow_of_exponent_le hn1 (by nlinarith)
        have hp1 : 0 ≤ ((n : ℝ) + 1) ^ (C * K + C) := by positivity
        calc C * ((n : ℝ) + 1) ^ C * K = (C * K) * ((n : ℝ) + 1) ^ C := by ring
          _ ≤ (C * K) * ((n : ℝ) + 1) ^ (C * K + C) :=
            mul_le_mul_of_nonneg_left hpow (by positivity)
          _ ≤ (C * K + C) * ((n : ℝ) + 1) ^ (C * K + C) :=
            mul_le_mul_of_nonneg_right (by linarith) hp1

/-- **"In particular"**: the bound holds for any sub-family of pairs (fixed lengths, fixed starting
darts, the erasures of the counting recursion, …), since all terms are nonnegative. -/
theorem theorem1_subfamily (d : ℕ) (hd : 2 ≤ d) : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) → ∀ F ⊆ spaths G ×ˢ spaths G,
      ∑ PQ ∈ F, wt d PQ.1 * wt d PQ.2 * Real.exp (c * common PQ.1 PQ.2) ≤
        C * ((Fintype.card V : ℝ) + 1) ^ C := by
  obtain ⟨c, C, hc, hC, h⟩ := theorem1 d hd
  refine ⟨c, C, hc, hC, fun V _ _ G _ hdeg F hF => ?_⟩
  refine le_trans ?_ (h V G hdeg)
  rw [← Finset.sum_product']
  apply Finset.sum_le_sum_of_subset_of_nonneg hF
  intro PQ _ _
  have h1 : 0 ≤ wt d PQ.1 := pow_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) _
  have h2 : 0 ≤ wt d PQ.2 := pow_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) _
  positivity

end CritFPTAS.IntersectionBound
