import CritFPTAS.SCProbMart
import CritFPTAS.SCProbMaximal
import CritFPTAS.SCProbTele
import CritFPTAS.SCProbTilt
import CritFPTAS.SCProbDefs
import CritFPTAS.SCProbBridgeDefs
import CritFPTAS.SCProbChecks
import CritFPTAS.snprobN_azumaW_ae
import CritFPTAS.snprobN_b22_check
import CritFPTAS.snprobN_condE_eq_ex
import CritFPTAS.snprobN_doob_ls_sub
import CritFPTAS.snprobN_ex_congr_pos
import CritFPTAS.snprobN_ex_le_of_supermart_ae
import CritFPTAS.snprobN_hbRes_hcMu
import CritFPTAS.snprobN_hcMu_pos_iff
import CritFPTAS.snprobN_hcMu_prob
import CritFPTAS.snprobN_hc_transfer
import CritFPTAS.snprobN_hoeffding_step_ae
import CritFPTAS.snprobN_kl_rademacher_fintype
import CritFPTAS.snprobN_mart_holder_ex
import CritFPTAS.snprobN_mart_nn
import CritFPTAS.snprobN_mart_seq
import CritFPTAS.snprobN_mart_seq_holder
import CritFPTAS.snprobN_mcdiarmid_fintype
import CritFPTAS.snprobN_n11_centered_check
import CritFPTAS.snprobN_n14_check
import CritFPTAS.snprobN_n9_rec_check
import CritFPTAS.snprobN_n9p_check
import CritFPTAS.snprobN_r4_check
import CritFPTAS.snprobN_seq_ex_bridge
import CritFPTAS.snprobN_tilt_core_const
import CritFPTAS.snprobN_tilt_core_hc
import CritFPTAS.snprobN_y6_check

/-!
# SCPROB v1: final assembly of the 26 frozen node statements (obligation `snprob`, round 1)

Design: `formalization/reports/SCPROB-design.md` §11 (statement review), §12 (proving plan; §12.4
is this assembly) and the round log "§13 Assembly".

This file is generated from the frozen template `SCProbNodes.lean` (v1, sha256 `5fae0e833dda138343b4c95281467a199e1d65347e41c6a0acad9b74bf982b3e`;
verbatim copies in `frozen/snprob/` and
`formalization/frozen-snapshots/snprob/`) by `scratch/snprob/asm/gen_final.py`: everything from
`noncomputable section` on is the template **verbatim** (statements, binder names, docstrings,
sections, `variable`s, options), except that each proof `sorry` is replaced by one `exact` line.
It never imports `SCProbNodes`.

Each statement `X` is proved by the node theorem `N.X` of `lean/CritFPTAS/snprobN_X.lean`
(namespace `CritFPTAS.SCProb.N`, the frozen statement preceded by one explicit hypothesis per
`may_assume` entry).  The five nodes with `may_assume` entries are closed here by passing the
already assembled theorems, in the file order, which is a topological order of the `may_assume` DAG:
`mart_holder_ex` ← `mart_nn`; `mart_seq` ← `mart_nn`, `seq_ex_bridge`; `mart_seq_holder` ←
`mart_seq`; `tilt_core_hc` ← `hcMu_prob`, `hbRes_hcMu`; `azumaW_ae` ← `ex_le_of_supermart_ae`,
`hoeffding_step_ae`.

**No `sorry`**: all 26 nodes are proved, so every statement below is sorry-free; `#print axioms`
of all 26 is `[propext, Classical.choice, Quot.sound]` (checked in
`scratch/snprob/asm/AsmAxioms.lean`).  No remaining hypotheses beyond the frozen statements.

* **MART-CANON**: `mart_nn`, `mart_holder_ex`, `seq_ex_bridge`, `mart_seq`, `mart_seq_holder`
  (M2's `AH.mart`/`AH.mart_holder` are direct instances, design report §11.2).
* **CONDE-BRIDGE**: `condE_eq_ex`.
* **TILT-HC**: `hcMu_prob`, `hcMu_pos_iff`, `hbRes_hcMu`, `hc_transfer`, `tilt_core_hc`.
* **NULL-HISTORIES**: `ex_congr_pos`, `ex_le_of_supermart_ae`, `hoeffding_step_ae`, `azumaW_ae`.
* **Review nits** (b), (d): `doob_ls_sub`, `mcdiarmid_fintype`, `kl_rademacher_fintype`.
* **CONSUMER-CHECKS**: `tilt_core_const`, `n9p_check`, `n9_rec_check`, `b22_check`, `y6_check`,
  `n14_check`, `r4_check`, `n11_centered_check`.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.SCProb

open Finset Real
open CriticalCounting.HardCore.Walk.Entropy (IsKernel ex)

/-! ## MART-CANON -/

section MartCanon

variable {α : Type*} [Fintype α]

/-- **MART, canonical form** (nonnegative kernels — probability, sub-probability or unnormalized
transition weights — from any prefix).
Source (`G8-readout-B25-B26-D6.md`, S2): "On a finite filtered probability space (𝔽_j), let
Y_j ≥ 0 be 𝔽_j-measurable and A_j be 𝔽_{j−1}-measurable with E[Y_j|𝔽_{j−1}] ≤ e^{A_j}. Then
E[∏_j Y_j e^{−A_j}] ≤ 1, by backward induction."  Generalizes `mart` (`IsKernel κ` replaced by
`κ ≥ 0`), so that M2's sub-probability kernels ("Sub-probability kernels encode stopping 'after a
bare failure'", `AHRDMart.lean`) are covered. -/
theorem mart_nn (κ : List α → α → ℝ) (hκ : ∀ v a, 0 ≤ κ v a) (Y : List α → α → ℝ)
    (A : List α → ℝ) (hY : ∀ v a, 0 ≤ Y v a) (n : ℕ) (w : List α)
    (hmean : ∀ u : List α, u.length < n →
      ∑ a, κ (w ++ u) a * Y (w ++ u) a ≤ Real.exp (A (w ++ u))) :
    ex κ n w (pathProd fun v a => Y v a * Real.exp (-A v)) ≤
      pathProd (fun v a => Y v a * Real.exp (-A v)) w := by
  exact N.mart_nn κ hκ Y A hY n w hmean

/-- **MART-H, canonical form** (the Hölder corollary, every `r > 1`, nonnegative kernels, from the
empty history; `r' = r/(r−1)`, and `Σ_j A_j` along `v` is `pathSum (fun v _ => A v) v`).
Source (G8 S2): "Hence for every V ≥ 0 and r > 1: E[V ∏Y_j^{1/r}] ≤ (E[V^{r'} e^{(r'/r)ΣA_j}])^{1/r'}." -/
theorem mart_holder_ex (κ : List α → α → ℝ) (hκ : ∀ v a, 0 ≤ κ v a) (Y : List α → α → ℝ)
    (A : List α → ℝ) (hY : ∀ v a, 0 ≤ Y v a) (n : ℕ)
    (hmean : ∀ v : List α, v.length < n → ∑ a, κ v a * Y v a ≤ Real.exp (A v))
    (V : List α → ℝ) (hV : ∀ v, 0 ≤ V v) {r : ℝ} (hr : 1 < r) :
    ex κ n [] (fun v => V v * pathProd Y v ^ (1 / r)) ≤
      ex κ n [] (fun v => V v ^ (r / (r - 1)) *
        Real.exp (r / (r - 1) / r * pathSum (fun v _ => A v) v)) ^ ((r - 1) / r) := by
  exact N.mart_holder_ex (@mart_nn α _) κ hκ Y A hY n hmean V hV hr

/-- **SEQ-BRIDGE** (MART-CANON; review option (b) without a dead letter, since `ex` needs no
normalization): a finite sequential experiment on `Fin n → α` whose kernels `κ j ω` depend on `ω`
only through `ω_{<j}` (M2's `SeqKer` model) is the kernel model `ex` with the list kernel
`listKer a₀ κ`:  `Σ_ω (∏_j κ_j(ω, ω_j)) G(ω) = ex (listKer a₀ κ) n [] (G ∘ seqOfList a₀)`.
Source (statement review 2026-12-23, item 2): "Option (b): add a bridge lemma
`∑ ω, K.law ω * G ω = ex κ' n [] G'`". -/
theorem seq_ex_bridge {n : ℕ} (a₀ : α) (κ : Fin n → (Fin n → α) → α → ℝ)
    (hκp : ∀ j ω ω', (∀ i, i < j → ω i = ω' i) → κ j ω = κ j ω') (G : (Fin n → α) → ℝ) :
    ∑ ω, (∏ j, κ j ω (ω j)) * G ω = ex (listKer a₀ κ) n [] (fun l => G (seqOfList a₀ l)) := by
  exact N.seq_ex_bridge a₀ κ hκp G

/-- **MART on finite sequential experiments** (M2's `SeqKer` form with arbitrary nonnegative
predictable kernels).  Source (G8 S2): "... let Y_j ≥ 0 be 𝔽_j-measurable and A_j be
𝔽_{j−1}-measurable with E[Y_j|𝔽_{j−1}] ≤ e^{A_j}. Then E[∏_j Y_j e^{−A_j}] ≤ 1, by backward
induction."  Instance map (design report §11.2):
`AH.mart K Y A hY0 hYp hAp hstep = mart_seq K.κ K.nonneg K.past Y A hY0 hYp hAp hstep`
(`SeqKer.law ω` unfolds to `∏ j, K.κ j ω (ω j)`; `K.sum_le_one` is not used). -/
theorem mart_seq {n : ℕ} (κ : Fin n → (Fin n → α) → α → ℝ) (hκ0 : ∀ j ω a, 0 ≤ κ j ω a)
    (hκp : ∀ j ω ω', (∀ i, i < j → ω i = ω' i) → κ j ω = κ j ω')
    (Y A : Fin n → (Fin n → α) → ℝ) (hY0 : ∀ j ω, 0 ≤ Y j ω)
    (hYp : ∀ j ω ω', (∀ i, i ≤ j → ω i = ω' i) → Y j ω = Y j ω')
    (hAp : ∀ j ω ω', (∀ i, i < j → ω i = ω' i) → A j ω = A j ω')
    (hstep : ∀ j ω, ∑ a, κ j ω a * Y j (Function.update ω j a) ≤ Real.exp (A j ω)) :
    ∑ ω, (∏ j, κ j ω (ω j)) * ∏ j, (Y j ω * Real.exp (-A j ω)) ≤ 1 := by
  exact N.mart_seq (@mart_nn α _) (@seq_ex_bridge α _) κ hκ0 hκp Y A hY0 hYp hAp hstep

/-- **MART-H on finite sequential experiments** (M2's `AH.mart_holder` form, every `r > 1`).
Source (G8 S2): "Hence for every V ≥ 0 and r > 1: E[V ∏Y_j^{1/r}] ≤ (E[V^{r'} e^{(r'/r)ΣA_j}])^{1/r'}."
Instance map: `AH.mart_holder K Y A hY0 hYp hAp hstep Vf hV hr =
mart_seq_holder K.κ K.nonneg K.past Y A hY0 hYp hAp hstep Vf hV hr`. -/
theorem mart_seq_holder {n : ℕ} (κ : Fin n → (Fin n → α) → α → ℝ) (hκ0 : ∀ j ω a, 0 ≤ κ j ω a)
    (hκp : ∀ j ω ω', (∀ i, i < j → ω i = ω' i) → κ j ω = κ j ω')
    (Y A : Fin n → (Fin n → α) → ℝ) (hY0 : ∀ j ω, 0 ≤ Y j ω)
    (hYp : ∀ j ω ω', (∀ i, i ≤ j → ω i = ω' i) → Y j ω = Y j ω')
    (hAp : ∀ j ω ω', (∀ i, i < j → ω i = ω' i) → A j ω = A j ω')
    (hstep : ∀ j ω, ∑ a, κ j ω a * Y j (Function.update ω j a) ≤ Real.exp (A j ω))
    (Vf : (Fin n → α) → ℝ) (hV : ∀ ω, 0 ≤ Vf ω) {r : ℝ} (hr : 1 < r) :
    ∑ ω, (∏ j, κ j ω (ω j)) * (Vf ω * ∏ j, Y j ω ^ (1 / r)) ≤
      (∑ ω, (∏ j, κ j ω (ω j)) * (Vf ω ^ (r / (r - 1)) *
        Real.exp (r / (r - 1) / r * ∑ j, A j ω))) ^ ((r - 1) / r) := by
  exact N.mart_seq_holder (@mart_seq α _) κ hκ0 hκp Y A hY0 hYp hAp hstep Vf hV hr

end MartCanon

/-! ## CONDE-BRIDGE -/

/-- **CONDE-BRIDGE** (design report §2: "consumers on `Word d t` need the `(List.ofFn w).reverse`
adapter for `ex`"): the main-line nominal conditional expectation
`condE F k t w = E[F(P_{t+k}) | P_t = w]` is `ex` with the uniform letter kernel, read on
oldest-first lists.  Source (design report §2): "`(List.ofFn w).reverse` maps them to oldest-first
lists with `Fin.cons a w ↦ l ++ [a]` …, and `CritFPTAS.condE F k t w = ex unif k (List.ofFn w).reverse F̃`". -/
theorem condE_eq_ex {d : ℕ} (F : Fn d) (k t : ℕ) (w : Word d t) :
    condE F k t w = ex (unifK d) k (List.ofFn w).reverse (liftFn F) := by
  exact N.condE_eq_ex F k t w

/-! ## TILT-HC -/

section TiltHC

variable {Z : Type*} [Fintype Z] [DecidableEq Z]

/-- **TILT-HC, probability**: with nonnegative activities `hcMu G lam` is a probability on
`Z → Bool` (the empty configuration has weight `1`).  Source (statement review 2026-12-23, item 3):
"add a scratch or library lemma that for μ the normalized hard-core weight on `Z → Bool`, every
feasible σ has `hbRes μ z σ = …`, together with the transfer from `hcΩ G S` to `Z → Bool`". -/
theorem hcMu_prob (G : SimpleGraph Z) [DecidableRel G.Adj] (lam : Z → ℝ)
    (hlam : ∀ z, 0 ≤ lam z) :
    (∀ σ, 0 ≤ hcMu G lam σ) ∧ ∑ σ, hcMu G lam σ = 1 := by
  exact N.hcMu_prob G lam hlam

/-- **TILT-HC, feasibility**: with positive activities, the feasible configurations
(`0 < hcMu G lam σ`, TILT-CORE's convention) are exactly the independent ones.  Source (G6 S3):
"Fix a finite hard-core Gibbs measure μ" (design J8: feasible = positive mass). -/
theorem hcMu_pos_iff (G : SimpleGraph Z) [DecidableRel G.Adj] (lam : Z → ℝ)
    (hlam : ∀ z, 0 < lam z) (σ : Z → Bool) :
    0 < hcMu G lam σ ↔ IsIndep G (occSet σ) := by
  exact N.hcMu_pos_iff G lam hlam σ

/-- **TILT-HC, residual**: at every feasible configuration of the hard-core Gibbs measure, the
heat-bath residual `hbRes μ z` of TILT-CORE is the hard-core residual of (K3),
`D_z = σ_z − λ_z/(1+λ_z) ∏_{w∼z}(1−σ_w)`.
Source (`proof/projection.md:56`): "(I−P_z)h = D_z(h(1)−h(0)), using zero when an occupied neighbor
forbids a flip".  The right-hand side is literally `SCAn.Poisson.hcD G lam z (occSet σ)`
(`SCAnPoisson.lean:379`, not in the root yet). -/
theorem hbRes_hcMu (G : SimpleGraph Z) [DecidableRel G.Adj] (lam : Z → ℝ) (hlam : ∀ z, 0 ≤ lam z)
    (σ : Z → Bool) (hσ : 0 < hcMu G lam σ) (z : Z) :
    hbRes (hcMu G lam) z σ = (if σ z then 1 else 0) -
      lam z / (1 + lam z) * (if ∀ w ∈ occSet σ, ¬ G.Adj z w then 1 else 0) := by
  exact N.hbRes_hcMu G lam hlam σ hσ z

/-- **TILT-HC, transfer** from configurations `Z → Bool` to independent sets of the free-site set
`S` (`CritFPTAS.indepSets G S`, the carrier of `SCAn.Poisson.hcΩ G S`; `∏_{v∈I} λ_v` is
`SCAn.Poisson.hcWt`): with activities vanishing off `S` (vacant pins),
`Σ_σ hcWeight(σ) g(occ σ) = Σ_{I ∈ indepSets G S} (∏_{v∈I} λ_v) g(I)`.  Source (statement review
2026-12-23, item 3): "together with the transfer from `hcΩ G S` to `Z → Bool`". -/
theorem hc_transfer (G : SimpleGraph Z) [DecidableRel G.Adj] (lam : Z → ℝ) (S : Finset Z)
    (hS : ∀ z, z ∉ S → lam z = 0) (g : Finset Z → ℝ) :
    ∑ σ, hcWeight G lam σ * g (occSet σ) = ∑ I ∈ indepSets G S, (∏ v ∈ I, lam v) * g I := by
  exact N.hc_transfer G lam S hS g

/-- **TILT-HC** (TILT-CORE at the hard-core Gibbs measure, with the (K3) residual written out;
the design's claim "the hard-core Gibbs measure is an instance").
Source (`G6-levels-projection-stops-shortening.md`, S3): "Fix a finite hard-core Gibbs measure μ,
functions S_i = Σ_z c_iz D_z + ξ_i with c_iz omitting σ_z, |c_iz| ≤ L_iz, flip bounds B_iz,
|ξ_i| ≤ ε, and any law ν. Then: E_ν Σ_J S_i² ≤ C(Σ L_iz B_iz + ε²|J|) + C(‖L_J‖‖B_J‖)·KL(ν‖μ)". -/
theorem tilt_core_hc {ι : Type*} (G : SimpleGraph Z) [DecidableRel G.Adj] (lam : Z → ℝ)
    (hlam : ∀ z, 0 ≤ lam z)
    (ν : (Z → Bool) → ℝ) (hν : ∀ σ, 0 ≤ ν σ) (hν1 : ∑ σ, ν σ = 1)
    (hac : ∀ σ, hcMu G lam σ = 0 → ν σ = 0) (J : Finset ι)
    (S ξ : ι → (Z → Bool) → ℝ) (c : ι → Z → (Z → Bool) → ℝ) (L B : ι → Z → ℝ)
    (hL : ∀ i z, 0 ≤ L i z) (hB : ∀ i z, 0 ≤ B i z) (ε : ι → ℝ) {κ : ℝ} (hκ : 0 ≤ κ)
    (hrep : ∀ i ∈ J, ∀ σ, 0 < hcMu G lam σ → S i σ = ∑ z, c i z σ *
      ((if σ z then 1 else 0) - lam z / (1 + lam z) * (if ∀ w ∈ occSet σ, ¬ G.Adj z w then 1 else 0)) +
        ξ i σ)
    (homit : ∀ i ∈ J, ∀ z σ, c i z (flipAt σ z) = c i z σ)
    (hc : ∀ i ∈ J, ∀ z σ, 0 < hcMu G lam σ → |c i z σ| ≤ L i z)
    (hξ : ∀ i ∈ J, ∀ σ, 0 < hcMu G lam σ → |ξ i σ| ≤ ε i)
    (hflip : ∀ i ∈ J, ∀ z σ, 0 < hcMu G lam σ → 0 < hcMu G lam (flipAt σ z) →
      |S i σ - S i (flipAt σ z)| ≤ B i z)
    (hnorm : ∀ x : ι → ℝ, (∀ i, 0 ≤ x i) →
      ∑ i ∈ J, ∑ j ∈ J, x i * (∑ z, L i z * B j z) * x j ≤ κ * ∑ i ∈ J, x i ^ 2) :
    ∑ σ, ν σ * sqSum J S σ ≤
      2 * ((∑ i ∈ J, ∑ z, L i z * B i z) + ∑ i ∈ J, ε i ^ 2) + 8 * κ * kl ν (hcMu G lam) := by
  exact N.tilt_core_hc (fun G _ lam h => hcMu_prob G lam h)
    (fun G _ lam h => hbRes_hcMu G lam h) G lam hlam ν hν hν1 hac J S ξ c L B hL hB ε hκ hrep
    homit hc hξ hflip hnorm

end TiltHC

/-! ## NULL-HISTORIES (almost-sure forms) -/

section NullHist

variable {α : Type*} [Fintype α]

/-- **NULL-HISTORIES, congruence**: `ex κ n w` only sees the extensions of `w` that have positive
weight at every step (null letters contribute `0`).  With this lemma a consumer whose data are
defined only along positive-weight histories may redefine them arbitrarily elsewhere.  Source
(statement review 2026-12-23, item 5): "The kernel-model statements require their conditions along
every extension, including null histories and null letters … Optional FIX: guard these hypotheses
with `0 < κ v a` (or exW > 0)". -/
theorem ex_congr_pos (κ : List α → α → ℝ) (n : ℕ) (w : List α) {F F' : List α → ℝ}
    (h : ∀ u : List α, u.length = n →
      (∀ i (hi : i < u.length), κ (w ++ u.take i) (u[i]'hi) ≠ 0) → F (w ++ u) = F' (w ++ u)) :
    ex κ n w F = ex κ n w F' := by
  exact N.ex_congr_pos κ n w h

/-- **NULL-HISTORIES, supermartingale bound** (nonnegative kernels; the supermartingale property is
required only along the positive-weight extensions of `w`).  Source (G8 S2): "… E[Y_j|𝔽_{j−1}] ≤
e^{A_j}. Then E[∏_j Y_j e^{−A_j}] ≤ 1, by backward induction" (conditional expectations are only
defined on non-null fibres; review item 5). -/
theorem ex_le_of_supermart_ae {κ : List α → α → ℝ} (hκ : ∀ v a, 0 ≤ κ v a) (Z : List α → ℝ)
    (n : ℕ) (w : List α)
    (hZ : ∀ u : List α, u.length < n →
      (∀ i (hi : i < u.length), κ (w ++ u.take i) (u[i]'hi) ≠ 0) →
      ∑ a, κ (w ++ u) a * Z (w ++ u ++ [a]) ≤ Z (w ++ u)) :
    ex κ n w Z ≤ Z w := by
  exact N.ex_le_of_supermart_ae hκ Z n w hZ

/-- **NULL-HISTORIES, fibrewise Hoeffding** with the range condition only on the support of `q`.
Source (SPINCORE-SIMPLIFIED §3.3): "fibrewise Hoeffding on finite spaces". -/
theorem hoeffding_step_ae (q : α → ℝ) (hq : ∀ a, 0 ≤ q a) (hq1 : ∑ a, q a = 1) (x : α → ℝ)
    (hx0 : ∑ a, q a * x a = 0) {B : ℝ} (hxB : ∀ a, q a ≠ 0 → |x a| ≤ B) (l : ℝ) :
    ∑ a, q a * Real.exp (l * x a) ≤ Real.exp (l ^ 2 * B ^ 2 / 2) := by
  exact N.hoeffding_step_ae q hq hq1 x hx0 hxB l

/-- **NULL-HISTORIES, AZUMA-W**: `azumaW` with centering and range conditions required only along
positive-weight histories and on positive-weight letters (the source's almost-sure form).
Source (SPINCORE-SIMPLIFIED §3.3): "a weighted conditional sub-Gaussian bound with **predictable**
parameters: fibrewise Hoeffding on finite spaces". -/
theorem azumaW_ae {κ : List α → α → ℝ} (hκ : IsKernel κ) (X : List α → α → ℝ) (B : List α → ℝ)
    (l : ℝ) (n : ℕ) (w : List α)
    (hcent : ∀ u : List α, u.length < n →
      (∀ i (hi : i < u.length), κ (w ++ u.take i) (u[i]'hi) ≠ 0) →
      ∑ a, κ (w ++ u) a * X (w ++ u) a = 0)
    (hbd : ∀ u : List α, u.length < n →
      (∀ i (hi : i < u.length), κ (w ++ u.take i) (u[i]'hi) ≠ 0) →
      ∀ a, κ (w ++ u) a ≠ 0 → |X (w ++ u) a| ≤ B (w ++ u)) :
    ex κ n w (fun v => Real.exp (pathSum (fun v a => l * X v a - l ^ 2 * B v ^ 2 / 2) v)) ≤
      Real.exp (pathSum (fun v a => l * X v a - l ^ 2 * B v ^ 2 / 2) w) := by
  exact N.azumaW_ae (@ex_le_of_supermart_ae α _) (@hoeffding_step_ae α _) hκ X B l n w
    hcent hbd

end NullHist

/-! ## Review nits (b) and (d) -/

section Nits

variable {α : Type*} [Fintype α]

/-- **DOOB-LS for nonnegative submartingales** (review nit (b)): `doob_ls` with the martingale
identity weakened to `x_v ≤ E[x_{v·a} | v]`.  Gives a signed-martingale Doob `L^s` bound via `|S|`.
Source (statement review 2026-12-23, nit (b)): "doob_ls could take a nonnegative submartingale
(`x (w++u) ≤ ∑ a, κ … * x (w++u++[a])`); the proof is unchanged because the dropped term has sign
q·y^{s−1} ≥ 0." -/
theorem doob_ls_sub {κ : List α → α → ℝ} (hκ : IsKernel κ) (x : List α → ℝ) (hx : ∀ v, 0 ≤ x v)
    {s : ℝ} (hs : 1 < s) (n : ℕ) (w : List α)
    (hsub : ∀ u : List α, u.length < n → x (w ++ u) ≤ ∑ a, κ (w ++ u) a * x (w ++ u ++ [a])) :
    ex κ n w (fun v => runMax x w.length v ^ s) ≤
      (s / (s - 1)) ^ s * ex κ n w (fun v => x v ^ s) := by
  exact N.doob_ls_sub hκ x hx hs n w hsub

/-- **McDiarmid over an arbitrary finite index type** (review nit (d)): `mcdiarmid` with
coordinates indexed by any `Fintype ι`.  Source (`proof/interpolation.md:161`, (I8)): "Apply the
independent bounded-difference inequality at both signs of a sufficiently small exponent." -/
theorem mcdiarmid_fintype {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ι → α → ℝ)
    (hp : ∀ i a, 0 ≤ p i a) (hp1 : ∀ i, ∑ a, p i a = 1) (f : (ι → α) → ℝ) (c : ι → ℝ)
    (hf : ∀ x i a, |f (Function.update x i a) - f x| ≤ c i) (l : ℝ) :
    ∑ x, (∏ i, p i (x i)) * Real.exp (l * (f x - ∑ y, (∏ i, p i (y i)) * f y)) ≤
      Real.exp (l ^ 2 * (∑ i, c i ^ 2) / 2) := by
  exact N.mcdiarmid_fintype p hp hp1 f c hf l

/-- **KL-RADEMACHER over an arbitrary finite index type** (review nit (d)).
Source (`G5-interp-v6-static-scores.md` §4.1): "Superadditivity of KL over the product law, with
the Bernoulli bound KL ≥ m²/2, gives E[L log L] ≥ Σ_i(τz_i)²/2". -/
theorem kl_rademacher_fintype {ι : Type*} [Fintype ι] [DecidableEq ι] (L : (ι → Bool) → ℝ) (hL : ∀ x, 0 ≤ L x)
    (hL1 : ∑ x, (2 : ℝ)⁻¹ ^ Fintype.card ι * L x = 1) :
    ∑ i, (∑ x, (2 : ℝ)⁻¹ ^ Fintype.card ι * L x * sgn (x i)) ^ 2 / 2 ≤
      ∑ x, (2 : ℝ)⁻¹ ^ Fintype.card ι * (L x * Real.log (L x)) := by
  exact N.kl_rademacher_fintype L hL hL1

end Nits

/-! ## CONSUMER-CHECKS -/

section Checks

variable {Z : Type*} [Fintype Z] [DecidableEq Z] {ι : Type*}

/-- **TILT-CORE v0 recovered** (constant `ε`; the frozen v0 statement of `tilt_core`, now a
corollary of the row-dependent v1).  Source (G6 S3): "E_ν Σ_J S_i² ≤ C(Σ L_iz B_iz + ε²|J|) +
C(‖L_J‖‖B_J‖)·KL(ν‖μ)". -/
theorem tilt_core_const (μ : (Z → Bool) → ℝ) (hμ : ∀ σ, 0 ≤ μ σ) (hμ1 : ∑ σ, μ σ = 1)
    (ν : (Z → Bool) → ℝ) (hν : ∀ σ, 0 ≤ ν σ) (hν1 : ∑ σ, ν σ = 1)
    (hac : ∀ σ, μ σ = 0 → ν σ = 0) (J : Finset ι)
    (S ξ : ι → (Z → Bool) → ℝ) (c : ι → Z → (Z → Bool) → ℝ) (L B : ι → Z → ℝ)
    (hL : ∀ i z, 0 ≤ L i z) (hB : ∀ i z, 0 ≤ B i z) {ε κ : ℝ} (hκ : 0 ≤ κ)
    (hrep : ∀ i ∈ J, ∀ σ, 0 < μ σ → S i σ = ∑ z, c i z σ * hbRes μ z σ + ξ i σ)
    (homit : ∀ i ∈ J, ∀ z σ, c i z (flipAt σ z) = c i z σ)
    (hc : ∀ i ∈ J, ∀ z σ, 0 < μ σ → |c i z σ| ≤ L i z)
    (hξ : ∀ i ∈ J, ∀ σ, 0 < μ σ → |ξ i σ| ≤ ε)
    (hflip : ∀ i ∈ J, ∀ z σ, 0 < μ σ → 0 < μ (flipAt σ z) → |S i σ - S i (flipAt σ z)| ≤ B i z)
    (hnorm : ∀ x : ι → ℝ, (∀ i, 0 ≤ x i) →
      ∑ i ∈ J, ∑ j ∈ J, x i * (∑ z, L i z * B j z) * x j ≤ κ * ∑ i ∈ J, x i ^ 2) :
    ∑ σ, ν σ * sqSum J S σ ≤
      2 * ((∑ i ∈ J, ∑ z, L i z * B i z) + ε ^ 2 * J.card) + 8 * κ * kl ν μ := by
  exact N.tilt_core_const μ hμ hμ1 ν hν hν1 hac J S ξ c L B hL hB hκ hrep homit hc hξ
    hflip hnorm

/-- **(N9′) composition check** (`reports/WN-residual.md` §2.4 and F6): rows rescaled by weights
`w_i ≥ 0` (`w_i = d^{−|y_i|}`), an unscaled error bound `η` (`|ξ_i| ≤ η = Ce^{−cr}`) and the
bilinear bound of the **scaled** matrices `w_i L_iz`, `w_j B_jz` give
`E_ν Σ_J (w_i S_i)² ≤ 2(Σ_J w_i² Σ_z L_iz B_iz + η² Σ_J w_i²) + 8κ KL(ν‖μ)`.
Source (F6): "Multiply (N7) by d^{−|y_i|}: S̃_i = Σ_z c̃_iz D_z + ξ̃_i, with |c̃| ≤ L̃ = d^{−|y_i|}L,
δ̃_zS ≤ B̃ = d^{−|y_i|}B and |ξ̃_i| ≤ Cd^{−|y_i|}e^{−cr}"; "(N9′): E_ν Σ_{i∈J}(d^{−|y_i|}S_i)² ≤
Ce^{−c₁r} Σ_{i∈J} d^{−2|y_i|} + Ce^{−c₂r}K". -/
theorem n9p_check (μ : (Z → Bool) → ℝ) (hμ : ∀ σ, 0 ≤ μ σ) (hμ1 : ∑ σ, μ σ = 1)
    (ν : (Z → Bool) → ℝ) (hν : ∀ σ, 0 ≤ ν σ) (hν1 : ∑ σ, ν σ = 1)
    (hac : ∀ σ, μ σ = 0 → ν σ = 0) (J : Finset ι)
    (S ξ : ι → (Z → Bool) → ℝ) (c : ι → Z → (Z → Bool) → ℝ) (L B : ι → Z → ℝ)
    (hL : ∀ i z, 0 ≤ L i z) (hB : ∀ i z, 0 ≤ B i z) (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    {η κ : ℝ} (hκ : 0 ≤ κ)
    (hrep : ∀ i ∈ J, ∀ σ, 0 < μ σ → S i σ = ∑ z, c i z σ * hbRes μ z σ + ξ i σ)
    (homit : ∀ i ∈ J, ∀ z σ, c i z (flipAt σ z) = c i z σ)
    (hc : ∀ i ∈ J, ∀ z σ, 0 < μ σ → |c i z σ| ≤ L i z)
    (hξ : ∀ i ∈ J, ∀ σ, 0 < μ σ → |ξ i σ| ≤ η)
    (hflip : ∀ i ∈ J, ∀ z σ, 0 < μ σ → 0 < μ (flipAt σ z) → |S i σ - S i (flipAt σ z)| ≤ B i z)
    (hnorm : ∀ x : ι → ℝ, (∀ i, 0 ≤ x i) →
      ∑ i ∈ J, ∑ j ∈ J, x i * (∑ z, (w i * L i z) * (w j * B j z)) * x j ≤
        κ * ∑ i ∈ J, x i ^ 2) :
    ∑ σ, ν σ * ∑ i ∈ J, (w i * S i σ) ^ 2 ≤
      2 * ((∑ i ∈ J, w i ^ 2 * ∑ z, L i z * B i z) + η ^ 2 * ∑ i ∈ J, w i ^ 2) +
        8 * κ * kl ν μ := by
  exact N.n9p_check μ hμ hμ1 ν hν hν1 hac J S ξ c L B hL hB w hw hκ hrep homit hc hξ hflip
    hnorm

/-- **(N9) record version with the (N13) entropy comparison** (`tilt_core_rec` + `entR` bounded by
comparison with positive weights `wR` on the record values).
Source (`proof/levels.md:115`): "For a set selected by a finite random record R made from the
sample, apply (N9) to each conditional law and average. Replace |J| by its expectation and K by
K + H_ν(R)"; (`levels.md:205`, (N13)): "Comparison to these normalized weights bounds entropy by
C Z plus A times the expected sum of level times size." -/
theorem n9_rec_check {ρ : Type*} [Fintype ρ] [DecidableEq ρ]
    (μ : (Z → Bool) → ℝ) (hμ : ∀ σ, 0 ≤ μ σ) (hμ1 : ∑ σ, μ σ = 1)
    (ν : (Z → Bool) → ℝ) (hν : ∀ σ, 0 ≤ ν σ) (hν1 : ∑ σ, ν σ = 1)
    (hac : ∀ σ, μ σ = 0 → ν σ = 0) (R : (Z → Bool) → ρ) (Jr : ρ → Finset ι)
    (S ξ : ι → (Z → Bool) → ℝ) (c : ι → Z → (Z → Bool) → ℝ) (L B : ι → Z → ℝ)
    (hL : ∀ i z, 0 ≤ L i z) (hB : ∀ i z, 0 ≤ B i z) (ε : ι → ℝ) {κ : ℝ} (hκ : 0 ≤ κ)
    (hrep : ∀ r, ∀ i ∈ Jr r, ∀ σ, 0 < μ σ → S i σ = ∑ z, c i z σ * hbRes μ z σ + ξ i σ)
    (homit : ∀ r, ∀ i ∈ Jr r, ∀ z σ, c i z (flipAt σ z) = c i z σ)
    (hc : ∀ r, ∀ i ∈ Jr r, ∀ z σ, 0 < μ σ → |c i z σ| ≤ L i z)
    (hξ : ∀ r, ∀ i ∈ Jr r, ∀ σ, 0 < μ σ → |ξ i σ| ≤ ε i)
    (hflip : ∀ r, ∀ i ∈ Jr r, ∀ z σ, 0 < μ σ → 0 < μ (flipAt σ z) →
      |S i σ - S i (flipAt σ z)| ≤ B i z)
    (hnorm : ∀ r, ∀ x : ι → ℝ, (∀ i, 0 ≤ x i) →
      ∑ i ∈ Jr r, ∑ j ∈ Jr r, x i * (∑ z, L i z * B j z) * x j ≤ κ * ∑ i ∈ Jr r, x i ^ 2)
    (wR : ρ → ℝ) (hwR : ∀ r, 0 < wR r) :
    ∑ σ, ν σ * sqSum (Jr (R σ)) S σ ≤
      2 * ∑ σ, ν σ * ((∑ i ∈ Jr (R σ), ∑ z, L i z * B i z) + ∑ i ∈ Jr (R σ), ε i ^ 2) +
        8 * κ * (kl ν μ + (Real.log (∑ r, wR r) - ∑ σ, ν σ * Real.log (wR (R σ)))) := by
  exact N.n9_rec_check μ hμ hμ1 ν hν hν1 hac R Jr S ξ c L B hL hB ε hκ hrep homit hc hξ
    hflip hnorm wR hwR

/-- **(B22) composition check** (`telescope_first` with the source's `A_i(h)`): for selected marks
`M ⊆ {1,…,n}` (the horizon `n_i`), `A(h) = 𝟙[no mark in {1,…,h}]`, the first mark `g` (`∞` if
`M = ∅`) and `Δ(h) = K(h) − K(∞)`: `K(g) = K(∞) + Σ_{h=1}^{n} Δ(h)[A(h−1) − A(h)]`.
Source (`proof/placement.md:52–55`): "Write A_i(h) for the indicator of absence of selected marks
or wall marks at the next h positions, A_i(0)=1. … Let g be the next positive stop, infinity in its
absence. … K_Γ(g)=K_Γ(∞)+Σ_{h=1}^{n_i}Δ_Γ(h)[A_i(h−1)−A_i(h)]." -/
theorem b22_check (K : ℕ → ℝ) (Kinf : ℝ) (n : ℕ) (M : Finset ℕ) (hM : M ⊆ Icc 1 n) :
    (if h : M.Nonempty then K (M.min' h) else Kinf) =
      Kinf + ∑ h ∈ Icc 1 n, (K h - Kinf) *
        ((if ∀ m ∈ M, h - 1 < m then (1 : ℝ) else 0) - (if ∀ m ∈ M, h < m then (1 : ℝ) else 0)) := by
  exact N.b22_check K Kinf n M hM

/-- **(Y6) composition check** (`dv_gibbs` with the linear test): if the test `F` has `π_H`-mean
`αQ` (`Q = Σ_z L_zΔ_z² ≥ 0`) and log moment `log E_{π_G} e^F ≤ C₁α²Q + P` under `π_G`, then for
`C₁α ≤ 1/2`: `Q ≤ (2/α)(KL(π_H‖π_G) + P)`.
Source (`proof/static.md:161`): "Its π_H mean is α Σ L_zΔ_z². Its log moment under π_G costs
Cα² Σ L_zΔ_z² … The cost is at most C Σ (α² L_zΔ_z² + L_z²) by Young's inequality. The entropy
variational inequality with small fixed α proves (Y6)." -/
theorem y6_check {Ω : Type*} [Fintype Ω] (πG πH F : Ω → ℝ) (hG : ∀ ω, 0 ≤ πG ω)
    (hH : ∀ ω, 0 ≤ πH ω) (hH1 : ∑ ω, πH ω = 1) (hac : ∀ ω, πG ω = 0 → πH ω = 0)
    {α Q P C₁ : ℝ} (hα : 0 < α) (hQ : 0 ≤ Q) (hC₁ : 0 ≤ C₁) (hsmall : C₁ * α ≤ 1 / 2)
    (hmean : ∑ ω, πH ω * F ω = α * Q)
    (hmom : Real.log (∑ ω, πG ω * Real.exp (F ω)) ≤ C₁ * α ^ 2 * Q + P) :
    Q ≤ 2 / α * (kl πH πG + P) := by
  exact N.y6_check πG πH F hG hH hH1 hac hα hQ hC₁ hsmall hmean hmom

/-- **(N14) consequence, composition check** (subset expansion of `e^{θN}` + `dv_gibbs`): if under
`μ` every fixed set `I` of candidates consists entirely of unretained marks with probability at
most `exp(−θ₀|I|)`, then the expected number of unretained marks under any `ν ≪ μ` is at most
`(2/θ₀)(KL(ν‖μ) + |candidates| e^{−θ₀/2})`.
Source (`proof/levels.md:213–215`): "the probability that **all** these labels are unretained
marks is at most exp(−e^{cr}|I|) … In particular on any fixed set of at most C e^{Cr} Z candidates,
the expected number of unretained marks under ν is at most C e^{−cr}H. To see this expand the
exponential of the count at e^{cr}/2 over all subsets, then use entropy duality." -/
theorem n14_check {Ω : Type*} [Fintype Ω] (μ ν : Ω → ℝ) (hμ : ∀ ω, 0 ≤ μ ω)
    (hν : ∀ ω, 0 ≤ ν ω) (hν1 : ∑ ω, ν ω = 1) (hac : ∀ ω, μ ω = 0 → ν ω = 0)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (X : ι → Ω → Bool) {θ₀ : ℝ} (hθ₀ : 0 < θ₀)
    (hall : ∀ I : Finset ι,
      ∑ ω ∈ univ.filter (fun ω => ∀ m ∈ I, X m ω = true), μ ω ≤ Real.exp (-(θ₀ * I.card))) :
    ∑ ω, ν ω * ((univ.filter fun m => X m ω = true).card : ℝ) ≤
      2 / θ₀ * (kl ν μ + Fintype.card ι * Real.exp (-(θ₀ / 2))) := by
  exact N.n14_check μ ν hμ hν hν1 hac X hθ₀ hall

/-- **(R4) composition check** (`mcdiarmid` + Jensen): the log average of `e^f` over independent
coordinates is within `Σ c_i²/2` above the mean of `f`.
Source (`proof/chain.md:79`): "The independent bounded-difference estimate and Jensen give the
required estimate of the log average over the bits." -/
theorem r4_check {α : Type*} [Fintype α] {n : ℕ} (p : Fin n → α → ℝ) (hp : ∀ i a, 0 ≤ p i a)
    (hp1 : ∀ i, ∑ a, p i a = 1) (f : (Fin n → α) → ℝ) (c : Fin n → ℝ)
    (hf : ∀ x i a, |f (Function.update x i a) - f x| ≤ c i) :
    ∑ x, (∏ i, p i (x i)) * f x ≤ Real.log (∑ x, (∏ i, p i (x i)) * Real.exp (f x)) ∧
      Real.log (∑ x, (∏ i, p i (x i)) * Real.exp (f x)) ≤
        ∑ x, (∏ i, p i (x i)) * f x + (∑ i, c i ^ 2) / 2 := by
  exact N.r4_check p hp hp1 f c hf

/-- **(N11) composition check, centered case** (`herbst` at `κ₁ = 0`).
Source (`proof/levels.md:190`): "The centered log moment is at most C t^{-B}e^{-cr}m_R s² for every
real s, by integrating the entropy inequality." (Here `s ∈ [0, s₀]`; negative `s` via `−F`.) -/
theorem n11_centered_check {Ω : Type*} [Fintype Ω] (pr F : Ω → ℝ) (hpr : ∀ ω, 0 ≤ pr ω)
    (hpr1 : ∑ ω, pr ω = 1) {κ₀ s₀ : ℝ} (hκ₀ : 0 ≤ κ₀) (hs₀ : 0 < s₀)
    (hent : ∀ s, 0 < s → s ≤ s₀ →
      ∑ ω, pr ω * (s * F ω * Real.exp (s * F ω)) -
          (∑ ω, pr ω * Real.exp (s * F ω)) * Real.log (∑ ω, pr ω * Real.exp (s * F ω)) ≤
        s ^ 2 * (κ₀ * ∑ ω, pr ω * Real.exp (s * F ω)))
    {s : ℝ} (hs0 : 0 ≤ s) (hs : s ≤ s₀) :
    Real.log (∑ ω, pr ω * Real.exp (s * (F ω - ∑ ω', pr ω' * F ω'))) ≤ κ₀ * s ^ 2 := by
  exact N.n11_centered_check pr F hpr hpr1 hκ₀ hs₀ hent hs0 hs

end Checks

end CritFPTAS.SCProb
