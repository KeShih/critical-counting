import CritFPTAS.SCClockAPI
import CritFPTAS.snclockN_riemann_inv
import CritFPTAS.snclockN_riemann_inv_grid
import CritFPTAS.snclockN_prod_one_add_inv_grid_le
import CritFPTAS.snclockN_hcE_disc_sub_le_osc
import CritFPTAS.snclockN_hcE_disc_expansion_osc
import CritFPTAS.snclockN_sum_powerset_biUnion_prod
import CritFPTAS.snclockN_postE_succ_sub_le_osc
import CritFPTAS.snclockN_postE_disc_expansion_osc
import CritFPTAS.snclockN_transProb_empty_bounds
import CritFPTAS.snclockN_stepW_restrict
import CritFPTAS.snclockN_recW_restrict
import CritFPTAS.snclockN_recordProb_restrict
import CritFPTAS.snclockN_posterior_restrict
import CritFPTAS.snclockN_transProb_restrict
import CritFPTAS.snclockN_blockLaw_cons
import CritFPTAS.snclockN_sum_blockLaw_mul_prod
import CritFPTAS.snclockN_blockLaw_ne_zero
import CritFPTAS.snclockN_logLik_cons
import CritFPTAS.snclockN_logLik_eq_log_div
import CritFPTAS.snclockN_sum_recs_succ_append
import CritFPTAS.snclockN_clockKernel_isKernel
import CritFPTAS.snclockN_recordProb_mul_ex
import CritFPTAS.snclockN_sum_recs_eq_ex
import CritFPTAS.snclockN_ex_postProc
import CritFPTAS.snclockN_sum_recs_eq_sum_fin
import CritFPTAS.snclockN_c9_qerr_sum_le
import CritFPTAS.snclockN_c9_sum_le

/-!
# CLOCK-DISCRETE v1: assembly of the 27 statement-review additions

Spin-core shared node CLOCK-DISCRETE (`reports/SCCLOCK-design.md` §§9–10). This file restates,
**verbatim and with their docstrings**, the 27 frozen statements of the template
`SCClockNodes.lean` (frozen v1, sha256 `12a8cbcf6021cc909049ba72eaa4ccec2327ac9279e2e931b6b50efbb22487d2`,
copies in `frozen/snclock/` and `frozen-snapshots/snclock/`), in the same namespaces and order
(`CritFPTAS.SCClock`, `CritFPTAS.SCClock.ClockData`, `CritFPTAS.SCClock.C9`). The file is generated
from the frozen template by `scratch/snclock/asm/gen_final.py`: only this header and the proof
bodies (placeholders in the template) differ from the template.

Each statement is proved as `N.<node> <frozen binders> (H_<other> := <assembled other>)`, where
`N.<node>` is the node lemma of `snclockN_<node>.lean` (namespace `CritFPTAS.SCClock.N`) and every
`H_<other>` hypothesis of a node (its `may_assume` entry) is discharged by the theorem `<other>`
assembled earlier in this file. The frozen order is a topological order of the `may_assume` DAG
(design log §10.3), so no statement uses a later one.

Groups (review item in brackets):
* **RIEMANN-LOG** [5b]: `riemann_inv`, `riemann_inv_grid`, `prod_one_add_inv_grid_le`.
* **DISC-OSC** [5a]: `hcE_disc_sub_le_osc`, `hcE_disc_expansion_osc`, `postE_succ_sub_le_osc`,
  `postE_disc_expansion_osc`.
* **API-EXPORT** [3]: `transProb_empty_bounds`.
* **C37-BLOCK** [2]: `stepW_restrict`, `recW_restrict`, `recordProb_restrict`, `posterior_restrict`,
  `transProb_restrict`, `blockLaw_cons`, `sum_powerset_biUnion_prod`, `sum_blockLaw_mul_prod`,
  `blockLaw_ne_zero`, `logLik_cons`, `logLik_eq_log_div`.
* **SCPROB-BRIDGE** [6]: `sum_recs_succ_append`, `clockKernel_isKernel`, `recordProb_mul_ex`,
  `sum_recs_eq_ex`, `ex_postProc`, `sum_recs_eq_sum_fin`.
* **C9-REAL** [4]: `C9.c9_qerr_sum_le`, `C9.c9_sum_le`.

Hypotheses (unchanged from the frozen statements): only `M.Valid` (`0 ≤ a`, `0 ≤ ε ≤ 1`),
independence of the announced set, `2|S|ε ≤ 1`, `B' ⊆ B` / partitions of `B` into blocks, and, in
`C9.c9_sum_le`, the named consumer inputs of (C9) (uniform majorants of `B_k(I+εA_k)` and of the
deterministic `ε²` terms, a lower bound on the initial activities). No hypothesis implies its
conclusion. No `H_` hypothesis remains: every `may_assume` input is discharged here.

**Labelling (review item 7).** By design (J1) no theorem relates the discrete experiment to a
continuous process: "exact at the grid times" has only the formal content `actK_eq_exp` /
`one_sub_pow_eq_exp_gridT`. Every consumer's intermediate statements depend on `ε` and carry
`+O_n(ε)` errors up to the first `ε`-free conclusion.
-/

set_option linter.unusedSectionVars false

namespace CritFPTAS.SCClock

open Finset
open CriticalCounting.HardCore.Walk.Entropy (IsKernel ex)

/-! ## RIEMANN-LOG (review item 5b) -/

/-- **RIEMANN, logarithmic form.** For `t > 0` and `ε > 0`:
`∑_{k<K} ε/(t + kε) ≤ ε/t + log((t + Kε)/t)`.

Source: `levels.md` §4.1 (N10), "Integrating the resulting differential inequality bounds the
original entropy by `(T/t)^B` times the expected residual entropy at `T`" (the integral
`∫_t^T B ds/s = B log(T/t)`); `G1-clocks.md` §6 item 7, "Time integrals become Riemann sums". -/
theorem riemann_inv {t ε : ℝ} (ht : 0 < t) (hε : 0 < ε) (K : ℕ) :
    ∑ k ∈ range K, ε / (t + (k : ℝ) * ε) ≤ ε / t + Real.log ((t + (K : ℝ) * ε) / t) := by
  exact CritFPTAS.SCClock.N.riemann_inv ht hε K

/-- **RIEMANN, logarithmic form at the grid times.** For `t > 0`, `0 < ε < 1`, with
`t_k = gridT ε k`: `∑_{k<K} ε/(t + t_k) ≤ ε/t + log((t + t_K)/t)`.

Source: `levels.md` §4.1 (N10), "Continue the clocks up to a fixed `T` … Integrating the resulting
differential inequality bounds the original entropy by `(T/t)^B`"; the discrete clocks run from `t`
and reach `T = t + t_K` (`gridT_hit` makes `T − t` an exact grid time). -/
theorem riemann_inv_grid {t ε : ℝ} (ht : 0 < t) (hε0 : 0 < ε) (hε1 : ε < 1) (K : ℕ) :
    ∑ k ∈ range K, ε / (t + gridT ε k) ≤ ε / t + Real.log ((t + gridT ε K) / t) := by
  exact CritFPTAS.SCClock.N.riemann_inv_grid ht hε0 hε1 K
    (H_riemann_inv := @CritFPTAS.SCClock.riemann_inv)

/-- **The `(T/t)^B` factor of (N10), discrete form.** For `c ≥ 0`, `t > 0`, `0 < ε < 1`:
`∏_{k<K} (1 + cε/(t + t_k)) ≤ e^{cε/t} ((t + t_K)/t)^c`.

Source: `levels.md` §4.1 (N10), "Integrating the resulting differential inequality bounds the
original entropy by `(T/t)^B` times the expected residual entropy at `T`" (discrete Gronwall: a
per-step factor `1 + Bε/s_k` at time `s_k = t + t_k`). -/
theorem prod_one_add_inv_grid_le {c t ε : ℝ} (hc : 0 ≤ c) (ht : 0 < t) (hε0 : 0 < ε)
    (hε1 : ε < 1) (K : ℕ) :
    ∏ k ∈ range K, (1 + c * ε / (t + gridT ε k)) ≤
      Real.exp (c * ε / t) * ((t + gridT ε K) / t) ^ c := by
  exact CritFPTAS.SCClock.N.prod_one_add_inv_grid_le hc ht hε0 hε1 K
    (H_riemann_inv_grid := @CritFPTAS.SCClock.riemann_inv_grid)

/-! ## DISC-OSC, weighted hard-core level (review item 5a) -/

section HC

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- **DISCOUNT0, oscillation form.** For `f` with values in `[lo, hi]` on the independent sets of
`G[T]`: discounting the activities on `C` by `1 − ε` moves `E f` by at most
`2ε (hi − lo) ∑_{z ∈ C} P(σ_z = 1)`.

Source: `observations.md` §3 ("For a fixed `h` the conditional exponential moment in `L_t(h)` is a
martingale"; the test function is `exp(⟨h, X⟩)`, not `[0,1]`-valued) with `G1-clocks.md` §6 item 5,
"Each continuous drift identity … holds per step with an `O_n(ε²)` remainder"; review item 5a. -/
theorem hcE_disc_sub_le_osc {b : V → ℝ} (hb : ∀ v, 0 ≤ b v) (T C : Finset V)
    (f : Finset V → ℝ) {lo hi : ℝ} (hf : ∀ J ∈ indepSets G T, lo ≤ f J ∧ f J ≤ hi) {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hεn : 2 * (T.card : ℝ) * ε ≤ 1) :
    |hcE G (disc b C ε) T f - hcE G b T f| ≤ 2 * ε * (hi - lo) * ∑ z ∈ C, hcOcc G b T z := by
  exact CritFPTAS.SCClock.N.hcE_disc_sub_le_osc hb T C f hf hε0 hε1 hεn

/-- **DISCOUNT1, oscillation form.** For `f` with values in `[lo, hi]` on the independent sets of
`G[T]`: `|ΔE f + ε ∑_{z ∈ C} Cov(f, σ_z)| ≤ 4 |T| (∑_{z ∈ C} P(σ_z = 1)) ε² (hi − lo)`.

Source: `clocks.md` §6.1, "Between announcements the relative derivative is `-∑_z p_z^v U_v(z)`";
`observations.md` §3 (test function `exp(⟨h, X⟩)`); review item 5a. -/
theorem hcE_disc_expansion_osc {b : V → ℝ} (hb : ∀ v, 0 ≤ b v) (T C : Finset V)
    (f : Finset V → ℝ) {lo hi : ℝ} (hf : ∀ J ∈ indepSets G T, lo ≤ f J ∧ f J ≤ hi) {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hεn : 2 * (T.card : ℝ) * ε ≤ 1) :
    |hcE G (disc b C ε) T f - hcE G b T f + ε * ∑ z ∈ C, hcCov G b T f (occ z)| ≤
      4 * (T.card : ℝ) * (∑ z ∈ C, hcOcc G b T z) * ε ^ 2 * (hi - lo) := by
  exact CritFPTAS.SCClock.N.hcE_disc_expansion_osc hb T C f hf hε0 hε1 hεn

end HC

/-- **Powerset of a disjoint union** (pure combinatorics, used for the product structure of `π`):
for pairwise disjoint blocks, `∑_{N ⊆ ⋃ B_i} ∏_i h_i(N ∩ B_i) = ∏_i ∑_{N_i ⊆ B_i} h_i(N_i)`.

Source: `clocks.md` §10.1, "Denote the joint record law by `ν` and the product of its block marginals
on `B_i` by `π`"; §10.2, "Under `π`, the variables `g_i` … are independent". -/
theorem sum_powerset_biUnion_prod {V : Type*} [DecidableEq V] {ι : Type*} (J : Finset ι)
    (Bs : ι → Finset V) (hdisj : (J : Set ι).PairwiseDisjoint Bs) (h : ι → Finset V → ℝ) :
    ∑ N ∈ (J.biUnion Bs).powerset, ∏ i ∈ J, h i (N ∩ Bs i) =
      ∏ i ∈ J, ∑ N ∈ (Bs i).powerset, h i N := by
  exact CritFPTAS.SCClock.N.sum_powerset_biUnion_prod J Bs hdisj h

namespace ClockData

variable {V : Type*} [DecidableEq V] {M : ClockData V}

/-! ## DISC-OSC, posterior level (review item 5a) -/

/-- **Posterior DISCOUNT0, oscillation form.** For an independent `A ⊆ S`, `2|S|ε ≤ 1` and `f` with
values in `[lo, hi]` on configurations: one step without announcement moves the posterior expectation
by at most `2ε (hi − lo) Π_k`: `|E_{A,k+1} f − E_{A,k} f| ≤ 2ε (hi − lo) Π_k`.

Source: `observations.md` §3 (the martingale `L_t(h)` and the tangent bound "after an update", here
the no-announcement update); `G1-clocks.md` §6 item 5. -/
theorem postE_succ_sub_le_osc (hM : M.Valid) {A : Finset V} (hA : A ∈ indepSets M.G M.S)
    (hεn : 2 * (M.S.card : ℝ) * M.ε ≤ 1) (k : ℕ) (f : Finset V → ℝ) {lo hi : ℝ}
    (hf : ∀ I ∈ indepSets M.G M.S, lo ≤ f I ∧ f I ≤ hi) :
    |M.postE A (k + 1) f - M.postE A k f| ≤ 2 * M.ε * (hi - lo) * M.unannOcc A k := by
  exact CritFPTAS.SCClock.N.postE_succ_sub_le_osc hM hA hεn k f hf
    (H_hcE_disc_sub_le_osc := fun {b₁} hb₁ T₁ C₁ f₁ {lo₁ hi₁} hf₁ {ε₁} h0₁ h1₁ hn₁ =>
      CritFPTAS.SCClock.hcE_disc_sub_le_osc hb₁ T₁ C₁ f₁ hf₁ h0₁ h1₁ hn₁)

/-- **Posterior DISCOUNT1, oscillation form.** For an independent `A ⊆ S`, `2|S|ε ≤ 1` and `f` with
values in `[lo, hi]` on configurations:
`|E_{A,k+1} f − E_{A,k} f + ε ∑_{z ∈ B} Cov_{A,k}(f, σ_z)| ≤ 4 |S| Π_k ε² (hi − lo)`.

Source: `clocks.md` §6.1, "Between announcements the relative derivative is `-∑_z p_z^v U_v(z)`";
`observations.md` §3 (test function `exp(⟨h, X⟩)`); `G1-clocks.md` §6 item 5, "Each continuous drift
identity … holds per step with an `O_n(ε²)` remainder". -/
theorem postE_disc_expansion_osc (hM : M.Valid) {A : Finset V} (hA : A ∈ indepSets M.G M.S)
    (hεn : 2 * (M.S.card : ℝ) * M.ε ≤ 1) (k : ℕ) (f : Finset V → ℝ) {lo hi : ℝ}
    (hf : ∀ I ∈ indepSets M.G M.S, lo ≤ f I ∧ f I ≤ hi) :
    |M.postE A (k + 1) f - M.postE A k f +
        M.ε * ∑ z ∈ M.B, (M.postE A k (fun I => f I * occ z I) - M.postE A k f * M.postMean A k z)| ≤
      4 * (M.S.card : ℝ) * M.unannOcc A k * M.ε ^ 2 * (hi - lo) := by
  exact CritFPTAS.SCClock.N.postE_disc_expansion_osc hM hA hεn k f hf
    (H_hcE_disc_expansion_osc := fun {b₁} hb₁ T₁ C₁ f₁ {lo₁ hi₁} hf₁ {ε₁} h0₁ h1₁ hn₁ =>
      CritFPTAS.SCClock.hcE_disc_expansion_osc hb₁ T₁ C₁ f₁ hf₁ h0₁ h1₁ hn₁)

/-! ## API-EXPORT: the no-announcement weight (review item 3) -/

/-- **No-announcement weight.** For an independent `A ⊆ S`:
`0 ≤ w_∅ − (1 − εΠ_k) ≤ ε² |S| Π_k`, `w_∅ = P(N_{k+1} = ∅ | F_k)`.

Source: review item 3, "The no-announcement weight expansion `w_empty = 1 - eps Pi_k +
O(eps^2 |S| Pi_k)` is missing entirely; the drift of `l` in (C37) and the `N = empty` case of (C18)
need it"; `clocks.md` §10.1, "The log likelihood `ℓ_s` … has … derivative `−∑_y(p_y − p̄_y)` between
jumps". -/
theorem transProb_empty_bounds (hM : M.Valid) {A : Finset V} (hA : A ∈ indepSets M.G M.S)
    (k : ℕ) :
    0 ≤ M.transProb A k ∅ - (1 - M.ε * M.unannOcc A k) ∧
      M.transProb A k ∅ - (1 - M.ε * M.unannOcc A k) ≤
        M.ε ^ 2 * (M.S.card : ℝ) * M.unannOcc A k := by
  exact CritFPTAS.SCClock.N.transProb_empty_bounds hM hA k

/-! ## C37-BLOCK (review item 2) -/

/-- **One step seen on a block.** For `B' ⊆ B`, the newly announced set of one thinning step,
restricted to `B'`, is the newly announced set of the step of the experiment observing only `B'`:
`∑_{N ⊆ B, N ∩ B' = N'} P(N | σ = I, A) = P_{B'}(N' | σ = I, A ∩ B')`.

Source: `clocks.md` §10.1, "Given the spins, use independent rate-one clocks at occupied sites of `B`
… Denote the joint record law by `ν` and the product of its block marginals on `B_i` by `π`";
`G1-clocks.md` §6, "each occupied and not yet announced site … is announced independently with
probability `ε`". -/
theorem stepW_restrict {B' : Finset V} (hB' : B' ⊆ M.B) (I A N' : Finset V) :
    ∑ N ∈ M.B.powerset.filter (fun N => N ∩ B' = N'), M.stepW I A N =
      (M.restrictB B').stepW I (A ∩ B') N' := by
  exact CritFPTAS.SCClock.N.stepW_restrict hB' I A N'

/-- **Block marginal, per configuration.** For `B' ⊆ B` and a record `r'` of the block experiment:
`∑_{r : r|B' = r'} P(r | σ = I) = P_{B'}(r' | σ = I)`.

Source: `clocks.md` §10.1, "Denote the joint record law by `ν` and the product of its block marginals
on `B_i` by `π`"; review item 2, "add `recordProb_restrict` … together with its per-configuration
`recW` form". -/
theorem recW_restrict {B' : Finset V} (hB' : B' ⊆ M.B) (I : Finset V) (k : ℕ)
    (r' : List (Finset V)) (hr' : r' ∈ (M.restrictB B').recs k) :
    ∑ r ∈ (M.recs k).filter (fun r => recRestrict B' r = r'), M.recW I r =
      (M.restrictB B').recW I r' := by
  exact CritFPTAS.SCClock.N.recW_restrict hB' I k r' hr'
    (H_stepW_restrict := fun {B₁} hB₁ I₁ A₁ N₁ =>
      CritFPTAS.SCClock.ClockData.stepW_restrict hB₁ I₁ A₁ N₁)

/-- **Block marginal (projection consistency).** For `B' ⊆ B`, the marginal on `B'` of the joint
record law is the record law of the experiment observing only `B'`.

Source: `clocks.md` §10.1, "Denote the joint record law by `ν` and the product of its block marginals
on `B_i` by `π`"; review item 2 (`recordProb_restrict`, checked exactly in rational arithmetic). -/
theorem recordProb_restrict {B' : Finset V} (hB' : B' ⊆ M.B) (k : ℕ) (r' : List (Finset V))
    (hr' : r' ∈ (M.restrictB B').recs k) :
    ∑ r ∈ (M.recs k).filter (fun r => recRestrict B' r = r'), M.recordProb r =
      (M.restrictB B').recordProb r' := by
  exact CritFPTAS.SCClock.N.recordProb_restrict hB' k r' hr'
    (H_recW_restrict := fun {B₁} hB₁ I₁ k₁ r₁ hr₁ =>
      CritFPTAS.SCClock.ClockData.recW_restrict hB₁ I₁ k₁ r₁ hr₁)

/-- **Block posterior.** Given only the observations on `B' ⊆ B`, the posterior of `σ` is the
posterior of the experiment observing only `B'`:
`∑_{r : r|B' = r'} P(σ = I, r) = P_{B'}(r') · π^{B'}_{A',k}(I)`, `A' = annSet r'`.

Source: `clocks.md` §10.1, "`m̄_{i,r}` the posterior given just the observations on that block … In
the second law only that one block is observed". -/
theorem posterior_restrict (hM : M.Valid) {B' : Finset V} (hB' : B' ⊆ M.B) (k : ℕ)
    (r' : List (Finset V)) (hr' : r' ∈ (M.restrictB B').recs k) (I : Finset V) :
    ∑ r ∈ (M.recs k).filter (fun r => recRestrict B' r = r'), M.gibbs I * M.recW I r =
      (M.restrictB B').recordProb r' * (M.restrictB B').postLaw (annSet r') k I := by
  exact CritFPTAS.SCClock.N.posterior_restrict hM hB' k r' hr' I
    (H_recW_restrict := fun {B₁} hB₁ I₁ k₁ r₁ hr₁ =>
      CritFPTAS.SCClock.ClockData.recW_restrict hB₁ I₁ k₁ r₁ hr₁)

/-- **One-step block marginal of the joint kernel.** For `B' ⊆ B`:
`∑_{N ⊆ B, N ∩ B' = N'} P(N_{k+1} = N | A_k = A) = ∑_I π_{A,k}(I) · P_{B'}(N' | σ = I, A ∩ B')`: under
`ν` the block coins are those of the block experiment, mixed over the **joint** posterior.

Source: `clocks.md` §10.1, "Under `ν`, the predictable drift of `m` is zero and that of `m̄` equals
`J̄(p − p̄)`, by compensation under its own law". -/
theorem transProb_restrict {B' : Finset V} (hB' : B' ⊆ M.B) (A : Finset V) (k : ℕ)
    (N' : Finset V) :
    ∑ N ∈ M.B.powerset.filter (fun N => N ∩ B' = N'), M.transProb A k N =
      ∑ I ∈ indepSets M.G M.S, M.postLaw A k I * (M.restrictB B').stepW I (A ∩ B') N' := by
  exact CritFPTAS.SCClock.N.transProb_restrict hB' A k N'
    (H_stepW_restrict := fun {B₁} hB₁ I₁ A₁ N₁ =>
      CritFPTAS.SCClock.ClockData.stepW_restrict hB₁ I₁ A₁ N₁)

/-- **`π` is Markov with the product kernel.** `π(N :: r) = π(r) · ∏_i P_{B_i}(N ∩ B_i | A_k ∩ B_i)`.

Source: `clocks.md` §10.1, "Denote … the product of its block marginals on `B_i` by `π`"; "The log
likelihood `ℓ_s` of the record up to `s` has jumps `log(p_y/p̄_y)`". -/
theorem blockLaw_cons (hM : M.Valid) {ι : Type*} (J : Finset ι) (Bs : ι → Finset V)
    (N : Finset V) (r : List (Finset V)) :
    M.blockLaw J Bs (N :: r) = M.blockLaw J Bs r * M.blockKernel J Bs (annSet r) r.length N := by
  exact CritFPTAS.SCClock.N.blockLaw_cons hM J Bs N r

/-- **`π` is the product law** (independence of the blocks under `π`). If the blocks `B_i`
(`i ∈ J`) are pairwise disjoint with union `B`, then for all test functions `g_i` of the block
records: `E_π[∏_i g_i(r|B_i)] = ∏_i E_{P_{B_i}}[g_i]`. In particular `π` is a probability law on
the records of `B` (`g ≡ 1`).

Source: `clocks.md` §10.2, "Under `π`, the variables `g_i = f̂_i − z_i(u)` are independent, centered
and bounded"; §10.1, "the product of its block marginals on `B_i` by `π`". -/
theorem sum_blockLaw_mul_prod (hM : M.Valid) {ι : Type*} (J : Finset ι) (Bs : ι → Finset V)
    (hdisj : (J : Set ι).PairwiseDisjoint Bs) (hB : M.B = J.biUnion Bs) (k : ℕ)
    (g : ι → List (Finset V) → ℝ) :
    ∑ r ∈ M.recs k, M.blockLaw J Bs r * ∏ i ∈ J, g i (recRestrict (Bs i) r) =
      ∏ i ∈ J, ∑ r ∈ (M.restrictB (Bs i)).recs k, (M.restrictB (Bs i)).recordProb r * g i r := by
  exact CritFPTAS.SCClock.N.sum_blockLaw_mul_prod hM J Bs hdisj hB k g
    (H_blockLaw_cons := fun hM₁ J₁ Bs₁ N₁ r₁ =>
      CritFPTAS.SCClock.ClockData.blockLaw_cons hM₁ J₁ Bs₁ N₁ r₁)
    (H_sum_powerset_biUnion_prod := fun J₁ Bs₁ hd₁ h₁ =>
      CritFPTAS.SCClock.sum_powerset_biUnion_prod J₁ Bs₁ hd₁ h₁)

/-- **`ν ≪ π`.** If every block lies in `B`, a record of positive `ν`-probability has positive
`π`-probability, so `dν/dπ` is defined on the support of `ν`.

Source: `clocks.md` §10.1, "The two record laws are mutually absolutely continuous" (the direction
used by `E_ν(dν/dπ)^{c₀}`). -/
theorem blockLaw_ne_zero (hM : M.Valid) {ι : Type*} (J : Finset ι) (Bs : ι → Finset V)
    (hBs : ∀ i ∈ J, Bs i ⊆ M.B) {k : ℕ} {r : List (Finset V)} (hr : r ∈ M.recs k)
    (h0 : M.recordProb r ≠ 0) : M.blockLaw J Bs r ≠ 0 := by
  exact CritFPTAS.SCClock.N.blockLaw_ne_zero hM J Bs hBs hr h0
    (H_recordProb_restrict := fun {B₁} hB₁ k₁ r₁ hr₁ =>
      CritFPTAS.SCClock.ClockData.recordProb_restrict hB₁ k₁ r₁ hr₁)

/-- **Per-step log-likelihood increments.** On records of positive `ν`- and `π`-probability,
`ℓ(N :: r) = ℓ(r) + log P(N | A_k) − ∑_i log P_{B_i}(N ∩ B_i | A_k ∩ B_i)`.

Source: `clocks.md` §10.1, "The log likelihood `ℓ_s` of the record up to `s` has jumps
`log(p_y/p̄_y)` and derivative `−∑_y(p_y − p̄_y)` between jumps"; `G1-clocks.md` §3 §10, "(C37)
becomes a discrete induction: one-step expansions of `exp(γ_kS_k + c₀ℓ_k)`". -/
theorem logLik_cons (hM : M.Valid) {ι : Type*} (J : Finset ι) (Bs : ι → Finset V)
    (N : Finset V) (r : List (Finset V)) (h0 : M.recordProb (N :: r) ≠ 0)
    (h1 : M.blockLaw J Bs (N :: r) ≠ 0) :
    M.logLik J Bs (N :: r) = M.logLik J Bs r +
      (Real.log (M.transProb (annSet r) r.length N) -
        ∑ i ∈ J, Real.log
          ((M.restrictB (Bs i)).transProb (annSet r ∩ Bs i) r.length (N ∩ Bs i))) := by
  exact CritFPTAS.SCClock.N.logLik_cons hM J Bs N r h0 h1
    (H_blockLaw_cons := fun hM₁ J₁ Bs₁ N₁ r₁ =>
      CritFPTAS.SCClock.ClockData.blockLaw_cons hM₁ J₁ Bs₁ N₁ r₁)

/-- **`ℓ = log(dν/dπ)`.** On records of positive `ν`- and `π`-probability.

Source: `clocks.md` §10.1, "`E_ν (dν/dπ)^{c₀} ≤ e^{CαZ}`" (C37) and "The log likelihood `ℓ_s` of
the record". -/
theorem logLik_eq_log_div {ι : Type*} (J : Finset ι) (Bs : ι → Finset V) (r : List (Finset V))
    (h0 : M.recordProb r ≠ 0) (h1 : M.blockLaw J Bs r ≠ 0) :
    M.logLik J Bs r = Real.log (M.recordProb r / M.blockLaw J Bs r) := by
  exact CritFPTAS.SCClock.N.logLik_eq_log_div J Bs r h0 h1

/-! ## SCPROB-BRIDGE (review item 6) -/

/-- **Records by their oldest entry** (pure combinatorics): the records of length `k + 1` are
`r ++ [N]` with `r` of length `k` and `N ⊆ B`.

Source: review item 6, "a roughly 60-120 line adapter, sum_{r in recs k} recordProb r * F r =
ex kappa k [] F-tilde, with alphabet the subtype of B.powerset, histories reversed". -/
theorem sum_recs_succ_append (k : ℕ) (F : List (Finset V) → ℝ) :
    ∑ r ∈ M.recs (k + 1), F r = ∑ N ∈ M.B.powerset, ∑ r ∈ M.recs k, F (r ++ [N]) := by
  exact CritFPTAS.SCClock.N.sum_recs_succ_append k F

/-- **The clock kernel is a kernel** of the SCPROB kernel model (`IsKernel`).

Source: review item 6, "the parallel SCPROB kernel model (`IsKernel`/`ex`, MART/AZUMA-W/OST/DV,
`kl_record`) has no bridge to the clock record law … FIX: a roughly 60-120 line adapter … kappa
patched on null histories". -/
theorem clockKernel_isKernel (hM : M.Valid) : IsKernel M.clockKernel := by
  exact CritFPTAS.SCClock.N.clockKernel_isKernel hM

/-- **The record law is the kernel law, from any history.** For every history `w` (oldest first)
and every test function `F` of records:
`P(recOf w) · E_κ[F(record after n more steps) | w] = ∑_{r ∈ recs n} P(r ++ recOf w) F(r ++ recOf w)`.

Source: review item 6, "sum_{r in recs k} recordProb r * F r = ex kappa k [] F-tilde"; `G1-clocks.md`
§6 item 3 (the filtration `F_k` of the record). -/
theorem recordProb_mul_ex (hM : M.Valid) (n : ℕ) (w : List M.Alph) (F : List (Finset V) → ℝ) :
    M.recordProb (M.recOf w) * ex M.clockKernel n w (fun u => F (M.recOf u)) =
      ∑ r ∈ M.recs n, M.recordProb (r ++ M.recOf w) * F (r ++ M.recOf w) := by
  exact CritFPTAS.SCClock.N.recordProb_mul_ex hM n w F
    (H_sum_recs_succ_append := fun k₁ F₁ =>
      CritFPTAS.SCClock.ClockData.sum_recs_succ_append k₁ F₁)

/-- **The record law is the kernel law** (root form):
`∑_{r ∈ recs k} P(r) F(r) = ex κ k [] (F ∘ recOf)`.

Source: review item 6, "sum_{r in recs k} recordProb r * F r = ex kappa k [] F-tilde". -/
theorem sum_recs_eq_ex (hM : M.Valid) (k : ℕ) (F : List (Finset V) → ℝ) :
    ∑ r ∈ M.recs k, M.recordProb r * F r = ex M.clockKernel k [] (fun w => F (M.recOf w)) := by
  exact CritFPTAS.SCClock.N.sum_recs_eq_ex hM k F
    (H_recordProb_mul_ex := fun hM₁ n₁ w₁ F₁ =>
      CritFPTAS.SCClock.ClockData.recordProb_mul_ex hM₁ n₁ w₁ F₁)

/-- **Posterior expectations are kernel martingales.** For every history `w` and test function `f`:
`ex κ n w (postProc f) = postProc f w`, i.e. `E[f(σ) | F_k]` is a martingale of the kernel model.

Source: `G1-clocks.md` §6 item 3, "`m_k = E[σ|F_k]` is a martingale"; `observations.md` §3, "For a
fixed `h` the conditional exponential moment in `L_t(h)` is a martingale"; review item 6. -/
theorem ex_postProc (hM : M.Valid) (n : ℕ) (w : List M.Alph) (f : Finset V → ℝ) :
    ex M.clockKernel n w (M.postProc f) = M.postProc f w := by
  exact CritFPTAS.SCClock.N.ex_postProc hM n w f

/-- **Records as a finite product space** (for DV/`kl_record` on `Ω = Fin k → Alph`):
`∑_{r ∈ recs k} F(r) = ∑_{u : Fin k → Alph} F(recOf (ofFn u))`.

Source: review item 6 (DV and `kl_record` of SCPROB are stated on finite types; `levels.md` §3 (N9),
"For a set selected by a finite random record `R` made from the sample, apply (N9) to each
conditional law and average"). -/
theorem sum_recs_eq_sum_fin (k : ℕ) (F : List (Finset V) → ℝ) :
    ∑ r ∈ M.recs k, F r = ∑ u : Fin k → M.Alph, F (M.recOf (List.ofFn u)) := by
  exact CritFPTAS.SCClock.N.sum_recs_eq_sum_fin k F
    (H_sum_recs_succ_append := fun k₁ F₁ =>
      CritFPTAS.SCClock.ClockData.sum_recs_succ_append k₁ F₁)

end ClockData

/-! ## C9-REAL (review item 4) -/

namespace C9

open Matrix ClockData

variable {V : Type*} [Fintype V] [DecidableEq V] {M : ClockData V}

/-- **The summed `Q`-error of (C9), via QEXP and COUNT.** With `R_r R_rᵀ = Λ⁻¹(C P⁺ C)Λ⁻¹` at every
record (`hRR`), activities `≥ a_min > 0` and a uniform bound `β` on the entries of the propagators
`L_r` (`= B_k(I + εA_k)`): `∑_{k<K} E|(L (Λ⁻¹QΛ⁻¹ − εRRᵀ) Lᵀ)(x,y)| ≤ 16|V|²β²|S||B∩S| ε / a_min²`,
uniformly in `K`.

Source: `G1-clocks.md` §6 item 6, "Summed over `K = ⌈δ/ε⌉` steps, the remainders total `O_n(ε)`";
review item 4, "`c9_sum` never uses `hRR` … COUNT is never exercised". -/
theorem c9_qerr_sum_le (hM : M.Valid) (hεn : 2 * (M.S.card : ℝ) * M.ε ≤ 1)
    (Lf Rf : List (Finset V) → Matrix V V ℝ) {β amin : ℝ} (hamin : 0 < amin)
    (ha : ∀ v, amin ≤ M.a v) (hL : ∀ r u v, |Lf r u v| ≤ β)
    (hRR : ∀ r, Rf r * (Rf r)ᵀ = Pmat M (annSet r) r.length) (K : ℕ) (x y : V) :
    ∑ k ∈ range K, ∑ r ∈ M.recs k, M.recordProb r *
        |(Lf r * (Qmat M (annSet r) k - M.ε • (Rf r * (Rf r)ᵀ)) * (Lf r)ᵀ) x y| ≤
      16 * (Fintype.card V : ℝ) ^ 2 * β ^ 2 * (M.S.card : ℝ) * ((M.B ∩ M.S).card : ℝ) * M.ε /
        amin ^ 2 := by
  exact CritFPTAS.SCClock.N.c9_qerr_sum_le hM hεn Lf Rf hamin ha hL hRR K x y

/-- **(C9), discrete, with its remainder bounded.** Under the hypotheses of `c9_sum`, with
`R_r R_rᵀ = Λ⁻¹(C P⁺ C)Λ⁻¹` (`hRR`), activities `≥ a_min > 0`, the uniform bound `β` on the entries
of `B_r(I + εA_r)` and the bound `D ε²` on the deterministic second-order terms (the uniform
majorants (C10)–(C12) of the consumer, named inputs):
`|E[B_KY_KB_Kᵀ](x,y) − Y_0(x,y) − ∑_{k<K} E[ε B_k(R^sR^{sᵀ} − R^lR^{lᵀ})B_kᵀ](x,y)|
  ≤ K D ε² + 16|V|²β²|S||B∩S| ε / a_min²`.
With `K = ⌈δ/ε⌉` the right side is `O(ε)` with a constant fixed before `ε`, so LIM applies.

Source: `clocks.md` §4, "taking expectations of the product differential of `B_tY_tB_tᵀ` gives
`Y_0 = E[B_δY_δB_δᵀ] + ∫_0^δ E[(B_tR^l_t)(B_tR^l_t)ᵀ − (B_tR^s_t)(B_tR^s_t)ᵀ] dt` (C9)";
`G1-clocks.md` §6 items 5–6. -/
theorem c9_sum_le (hM : M.Valid) (hεn : 2 * (M.S.card : ℝ) * M.ε ≤ 1)
    (Bf Af Rf Rsf Rlf : List (Finset V) → Matrix V V ℝ) (hB0 : Bf [] = 1)
    (hBs : ∀ N r, Bf (N :: r) = Bf r * (1 + M.ε • Af r))
    (hRR : ∀ r, Rf r * (Rf r)ᵀ = Pmat M (annSet r) r.length) (hR : ∀ r, Rf r = Rsf r + Rlf r)
    (hAY : ∀ r, Af r * Ymat M (annSet r) r.length = Rsf r * (Rf r)ᵀ)
    {β amin D : ℝ} (hamin : 0 < amin) (ha : ∀ v, amin ≤ M.a v)
    (hL : ∀ r u v, |(Bf r * (1 + M.ε • Af r)) u v| ≤ β) (x y : V)
    (hD : ∀ r, |(Bf r * (M.ε ^ 2 • (Af r * Ymat M (annSet r) r.length * (Af r)ᵀ -
        Af r * (Rf r * (Rf r)ᵀ) - Rf r * (Rf r)ᵀ * (Af r)ᵀ) -
        M.ε ^ 3 • (Af r * (Rf r * (Rf r)ᵀ) * (Af r)ᵀ)) * (Bf r)ᵀ) x y| ≤ D * M.ε ^ 2)
    (K : ℕ) :
    |∑ r ∈ M.recs K, M.recordProb r * (Bf r * Ymat M (annSet r) K * (Bf r)ᵀ) x y -
        Ymat M ∅ 0 x y -
        ∑ k ∈ range K, ∑ r ∈ M.recs k, M.recordProb r *
          (M.ε • (Bf r * (Rsf r * (Rsf r)ᵀ - Rlf r * (Rlf r)ᵀ) * (Bf r)ᵀ)) x y| ≤
      (K : ℝ) * D * M.ε ^ 2 +
        16 * (Fintype.card V : ℝ) ^ 2 * β ^ 2 * (M.S.card : ℝ) * ((M.B ∩ M.S).card : ℝ) *
          M.ε / amin ^ 2 := by
  exact CritFPTAS.SCClock.N.c9_sum_le hM hεn Bf Af Rf Rsf Rlf hB0 hBs hRR hR hAY hamin ha hL x y hD K
    (H_c9_qerr_sum_le := fun hM₁ hεn₁ Lf₁ Rf₁ {β₁ amin₁} hamin₁ ha₁ hL₁ hRR₁ K₁ x₁ y₁ =>
      CritFPTAS.SCClock.C9.c9_qerr_sum_le hM₁ hεn₁ Lf₁ Rf₁ hamin₁ ha₁ hL₁ hRR₁ K₁ x₁ y₁)

end C9

end CritFPTAS.SCClock
