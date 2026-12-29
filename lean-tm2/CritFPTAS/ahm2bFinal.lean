import CritFPTAS.ahm2bDefs
import CritFPTAS.snprobFinal
import CritFPTAS.ahm2bN_mart
import CritFPTAS.ahm2bN_mart_holder
import CritFPTAS.ahm2bN_expect_prod_blocks
import CritFPTAS.ahm2bN_k2_cutoff
import CritFPTAS.ahm2bN_r20_sum
import CritFPTAS.ahm2bN_r22_sum
import CritFPTAS.ahm2bN_rd9_core
import CritFPTAS.ahm2bN_rd8_S
import CritFPTAS.ahm2bN_rd9_D
import CritFPTAS.ahm2bN_revLab_law
import CritFPTAS.ahm2bN_rd_transport
import CritFPTAS.ahm2bN_rdQ_moment
import CritFPTAS.ahm2bN_rd5_mean
import CritFPTAS.ahm2bN_rd5_identity
import CritFPTAS.ahm2bN_clip_wsum
import CritFPTAS.ahm2bN_clip_mix
import CritFPTAS.ahm2bN_rd11_combine

/-!
# APPROXHYP milestone M2 (obligation `ahm2b`): assembly

Design: `formalization/reports/AHM2-design.md` §11.5 (assembly), §10 (statement review v1), §11.8
(prover logs).  This file restates, **verbatim** and with their docstrings, the 17 frozen node
statements of the template `AHRDNodes.lean` (sha256 `34b0fb25…`) and the
three targets of the template `AHM2.lean` (sha256 `84f31399…`), whose proofs are
copied verbatim.  Each node is proved by its node theorem `N.<node>` (file
`ahm2bN_<node>.lean`), applied to the assembled theorems it may assume, in topological order:

* `mart`, `mart_holder` ⇐ `SCProb.mart_seq`, `SCProb.mart_seq_holder` (the canonical MART of the
  workstream `snprob`, root module `snprobFinal`; coordinator decision 2026-12-23, instance map);
* `expect_prod_blocks`, `k2_cutoff`, `r20_sum`, `r22_sum`, `revLab_law`, `rd5_mean`, `clip_wsum`,
  `clip_mix`: no assumption;
* `rd9_core` ⇐ `mart`; `rd8_S` ⇐ `r20_sum`, `expect_prod_blocks` (at `Type`);
  `rd9_D` ⇐ `r22_sum`, `mart_holder` (at `Type`; `rd9_core` was not needed);
  `rd_transport` ⇐ `revLab_law`; `rdQ_moment` ⇐ `revLab_law`, `rd_transport`;
  `rd5_identity` ⇐ `rd5_mean`; `rd11_combine` ⇐ `revLab_law`, `rd_transport`, `clip_wsum`,
  `clip_mix`;
* targets: `phiRead` ⇐ RD10 (`readout_params`), `rd8_S`, `rd9_D`, `rdQ_moment`, `rd5_identity`,
  `rd11_combine`; `coefRead_of_readout` ⇐ `k2_cutoff`, `phiRead`; `approxHypT_of_m2` ⇐
  `coefRead_of_readout`, `AHM1.m1_approxHypT_paired`.

Every node is proved here (no open node remains), so the three targets are unconditional on the
node level: they rest exactly on the `RDHyps` fields and the hypotheses of the target statements.
The file never imports the templates `AHRDNodes`/`AHM2`.
-/

namespace CritFPTAS.AH

open Finset MeasureTheory

/-! ## MART and MART-H (instance maps to the canonical SCPROB MART; coordinator decision 2026-12-23) -/

section Mart

variable {α : Type*} [Fintype α]

/-- **MART** (G8 S2; simplification §3.3 node M-18, shared by (B29) and RD9): on a finite
sequential experiment, let `Y_j ≥ 0` depend on the coordinates `≤ j` and `A_j` on the coordinates
`< j`, with `E[Y_j | 𝔽_{j−1}] ≤ e^{A_j}` (here: `∑_a κ_j(ω, a) Y_j(ω[j ↦ a]) ≤ e^{A_j(ω)}`).  Then
`E[∏_j Y_j e^{−A_j}] ≤ 1`.  Source (G8 S2): "On a finite filtered probability space `(𝔽_j)`, let
`Y_j ≥ 0` be `𝔽_j`-measurable and `A_j` be `𝔽_{j−1}`-measurable with `E[Y_j|𝔽_{j−1}] ≤ e^{A_j}`.
Then `E[∏_j Y_j e^{−A_j}] ≤ 1`, by backward induction."  Statement unchanged since v0.  Proof
(node file): the instance map `SCProb.mart_seq K.κ K.nonneg K.past Y A hY0 hYp hAp hstep`
(`SCPROB-design.md` §11.2; the canonical MART, coordinator decision 2026-12-23). -/
theorem mart {n : ℕ} (K : SeqKer α n) (Y A : Fin n → (Fin n → α) → ℝ)
    (hY0 : ∀ j ω, 0 ≤ Y j ω)
    (hYp : ∀ j ω ω', (∀ i, i ≤ j → ω i = ω' i) → Y j ω = Y j ω')
    (hAp : ∀ j ω ω', (∀ i, i < j → ω i = ω' i) → A j ω = A j ω')
    (hstep : ∀ j ω, ∑ a, K.κ j ω a * Y j (Function.update ω j a) ≤ Real.exp (A j ω)) :
    ∑ ω, K.law ω * ∏ j, (Y j ω * Real.exp (-A j ω)) ≤ 1 :=
  N.mart (fun {_} κ' h0 hp Y' A' h1 h2 h3 h4 =>
    SCProb.mart_seq κ' h0 hp Y' A' h1 h2 h3 h4) K Y A hY0 hYp hAp hstep

/-- **MART-H** (G8 S2, "Hence for every `V ≥ 0` and `r > 1`:
`E[V ∏Y_j^{1/r}] ≤ (E[V^{r'} e^{(r'/r)ΣA_j}])^{1/r'}`"): Hölder with exponents `(r, r')` on
`V ∏ Y_j^{1/r} = (∏ Y_j e^{−A_j})^{1/r} · V e^{(1/r) Σ A_j}`, then MART.  Statement unchanged since v0.  Proof (node file): the instance map
`SCProb.mart_seq_holder K.κ K.nonneg K.past Y A hY0 hYp hAp hstep Vf hV hr` (`SCPROB-design.md`
§11.2). -/
theorem mart_holder {n : ℕ} (K : SeqKer α n) (Y A : Fin n → (Fin n → α) → ℝ)
    (hY0 : ∀ j ω, 0 ≤ Y j ω)
    (hYp : ∀ j ω ω', (∀ i, i ≤ j → ω i = ω' i) → Y j ω = Y j ω')
    (hAp : ∀ j ω ω', (∀ i, i < j → ω i = ω' i) → A j ω = A j ω')
    (hstep : ∀ j ω, ∑ a, K.κ j ω a * Y j (Function.update ω j a) ≤ Real.exp (A j ω))
    (Vf : (Fin n → α) → ℝ) (hV : ∀ ω, 0 ≤ Vf ω) {r : ℝ} (hr : 1 < r) :
    ∑ ω, K.law ω * (Vf ω * ∏ j, Y j ω ^ (1 / r)) ≤
      (∑ ω, K.law ω * (Vf ω ^ (r / (r - 1)) *
        Real.exp (r / (r - 1) / r * ∑ j, A j ω))) ^ ((r - 1) / r) :=
  N.mart_holder (fun {_} κ' h0 hp Y' A' h1 h2 h3 h4 V' hV' _ hr' =>
    SCProb.mart_seq_holder κ' h0 hp Y' A' h1 h2 h3 h4 V' hV' hr') K Y A hY0 hYp hAp hstep
    Vf hV hr

end Mart

/-! ## BLOCKS -/

/-- **BLOCKS** (independence of disjoint coordinate blocks under a product law; used to bring the
bare readout experiment into the form of `powprod_pi`, `proof/readout.md:64` "Increments on
disjoint retained intervals are then independent"): if `G_a` depends only on the coordinates in
`I a` and the blocks are pairwise disjoint, then `E[∏_a G_a] = ∏_a E[G_a]` under `∏_i π_i`
(coordinates with their own finite alphabets `X i`, e.g. letter–priority pairs and hit lengths). -/
theorem expect_prod_blocks {ι A : Type*} [Fintype ι] [DecidableEq ι] {X : ι → Type*}
    [∀ i, Fintype (X i)] [Fintype A] [DecidableEq A] (π : ∀ i, X i → ℝ)
    (hπ1 : ∀ i, ∑ x, π i x = 1) (I : A → Finset ι) (hI : ∀ a b, a ≠ b → Disjoint (I a) (I b))
    (G : A → (∀ i, X i) → ℝ) (hG : ∀ a ω ω', (∀ i ∈ I a, ω i = ω' i) → G a ω = G a ω') :
    ∑ ω : (∀ i, X i), (∏ i, π i (ω i)) * ∏ a, G a ω =
      ∏ a, ∑ ω : (∀ i, X i), (∏ i, π i (ω i)) * G a ω :=
  N.expect_prod_blocks π hπ1 I hI G hG


/-! ## K-side: the two cutoffs at the instance (node K2-CUT, S3) -/

/-- **K2-CUT** (`combination.md:120–126`: "for every `C₁` there are `C₂`, `C₃` and weights
`λ_β ∈ [0,1]` … `‖[u^α]Φ(·,1,1) − ∑_{k ≤ C₂L} ∑_{β ≤ C₃L} λ_β [u^α z^k v^β]Φ‖_{2,live} ≤ e^{−C₁L}`";
design §1.2 S3): from K-ID, K-BD, holomorphy and finite degree (fields of `RDHyps`), Cauchy's
estimate in `u` on the polydisc of radius `ρ` and `AHCutoff.two_cutoffs` (formal) in the live letter
space, the masked coefficient function `coefFn α` of (V8) is approximated by the weighted sum of
the retained conditional coefficients `Re [u^α z^k v^β]Φ^let`, with `k ≤ ⌈C_z L⌉`, `β ≤ ⌈C_v L⌉`,
for every `|α| ≤ C_d L`.  The constants depend only on `K`, `C_T`, `C_d` and the precision. -/
theorem k2_cutoff {d : ℕ} (hd : 2 ≤ d) (K : RDConst) (hK : K.Ok) (CT Cd D : ℝ) (hCT : 0 ≤ CT)
    (hCd : 0 ≤ Cd) :
    ∃ (Cz Cv : ℝ) (lam : ℕ → ℕ → ℝ), 0 ≤ Cz ∧ 0 ≤ Cv ∧ (∀ N j, 0 ≤ lam N j ∧ lam N j ≤ 1) ∧
    ∀ {V : Type} [Fintype V] [DecidableEq V] {m : ℕ} (P : DirectedProblem V d)
      (Qd : Quadrature d m) (Dp : V → ℝ) (rb bexp n t : ℕ) (s T : ℝ) (R : ℕ) {H Qlen r₁ : ℕ}
      {κ c : ℚ} {B : ℕ} (𝓜 : RDModel P Qd t H Qlen r₁ κ c B) (ε ξ Ccap : ℝ),
      0 < s → s < 1 / 2 → 0 ≤ T → T ≤ CT * scaleL n s →
      RDHyps hd 𝓜 K ε ξ Ccap Dp rb bexp n s T R →
      ∀ α : ℕ × ℕ × ℕ, ((α.1 + α.2.1 + α.2.2 : ℕ) : ℝ) ≤ Cd * scaleL n s →
        (P.toTree hd).levelNormSq (fun tt w => coefFn P Qd R Dp rb bexp n T α tt w -
          levFn t (fun w => ∑ k ∈ range (cutL Cz n s + 1), ∑ β ∈ range (cutL Cv n s + 1),
            lam (cutL Cv n s) β * (𝓜.phiLet w α k β).re) tt w) t ≤
          Real.exp (-D * scaleL n s) ^ 2 :=
  N.k2_cutoff hd K hK CT Cd D hCT hCd

/-! ## Static coefficients: (R20) and (R22) (generic arithmetic) -/

/-- **(R20)** (`readout.md:52–57`: "Fix `ϑ` strictly between `max(θ,d^{-1})` and `d^{-1/2}`. For
sufficiently small losses in (R18), small `ξ` and then small `t₀`, summing the absolute bounds after
dividing by `p_m`, before the reverse trial, gives `C t₀ ϑ^m W_{s,m}` (P), `C t₀ ϑ^m W_{s,m}²` (O).
Multiply by `ϑ^{-m}` and sum geometric series in `k,l,G`, using `m ≤ G+l+Ck` and the strict
inequalities in the choice of `ϑ`. The factor `m(1−ξ)^{2−2m}` fits the slack"; V3 M4): the sum of
the (R18) bounds over any set of shapes obeying LENGTH, divided by `p_m`, is `≤ C₂₀ t₀ ϑ^m`. -/
theorem r20_sum {d : ℕ} (hd : 2 ≤ d) {θ ϑ : ℝ} (hθ : 0 < θ) (hϑ : max θ (1 / (d : ℝ)) < ϑ)
    (hϑ1 : ϑ < 1) :
    ∃ ε₀ ξ₀ : ℝ, 0 < ε₀ ∧ 0 < ξ₀ ∧ ξ₀ < 1 ∧
      ∀ ε ξ Cε : ℝ, 0 < ε → ε ≤ ε₀ → 0 < ξ → ξ ≤ ξ₀ → 0 ≤ Cε → ∀ Clen : ℕ,
        ∃ C₂₀ t₂₀ : ℝ, 0 ≤ C₂₀ ∧ 0 < t₂₀ ∧ ∀ t₀ : ℝ, 0 < t₀ → t₀ ≤ t₂₀ → ∀ mm : ℕ, 1 ≤ mm →
          ∀ S : Finset (ℕ × ℕ × ℕ),
            (∀ x ∈ S, 1 ≤ x.1 ∧ x.2.2 ≤ mm ∧ mm ≤ x.2.2 + x.2.1 + Clen * x.1) →
            (∑ x ∈ S, (Cε * t₀) ^ x.1 * Real.exp (ε * ((mm : ℝ) + x.2.1 + x.2.2)) * θ ^ x.2.1 *
              ((d : ℝ) ^ x.2.2)⁻¹) / pm ξ mm ≤ C₂₀ * t₀ * ϑ ^ mm :=
  N.r20_sum hd hθ hϑ hϑ1

/-- **(R22)** (`readout.md:74–79`: "For some fixed `b>0` and arbitrarily small `ε'>0`, (R18) gives
`|c_{aGx}|/p_m ≤ C_{ε'} t₀ e^{−b(m−G)+ε'm} d^{−G}`. Use `m−G ≤ l+Ck` and choose small losses and `ξ`
before shrinking `t₀`"; V3 M10): for `0 < b < −log θ` and every `ε' > 0`, the sum of the (R18)
bounds at a fixed gap `G` over shapes obeying LENGTH, divided by `p_m`, is
`≤ C₂₂ t₀ e^{−b(m−G)+ε'm} d^{−G}`. -/
theorem r22_sum {d : ℕ} (hd : 2 ≤ d) {θ b ε' : ℝ} (hθ : 0 < θ) (hθ1 : θ < 1) (hb : 0 < b)
    (hbθ : b < -Real.log θ) (hε' : 0 < ε') :
    ∃ ε₀ ξ₀ : ℝ, 0 < ε₀ ∧ 0 < ξ₀ ∧ ξ₀ < 1 ∧
      ∀ ε ξ Cε : ℝ, 0 < ε → ε ≤ ε₀ → 0 < ξ → ξ ≤ ξ₀ → 0 ≤ Cε → ∀ Clen : ℕ,
        ∃ C₂₂ t₂₂ : ℝ, 0 ≤ C₂₂ ∧ 0 < t₂₂ ∧ ∀ t₀ : ℝ, 0 < t₀ → t₀ ≤ t₂₂ →
          ∀ mm G : ℕ, 1 ≤ mm → G ≤ mm →
          ∀ S : Finset (ℕ × ℕ), (∀ x ∈ S, 1 ≤ x.1 ∧ mm ≤ G + x.2 + Clen * x.1) →
            (∑ x ∈ S, (Cε * t₀) ^ x.1 * Real.exp (ε * ((mm : ℝ) + x.2 + G)) * θ ^ x.2 *
              ((d : ℝ) ^ G)⁻¹) / pm ξ mm ≤
              C₂₂ * t₀ * Real.exp (-b * ((mm : ℝ) - G) + ε' * mm) * ((d : ℝ) ^ G)⁻¹ :=
  N.r22_sum hd hθ hθ1 hb hbθ hε'

/-! ## RD9-CORE: MART with the slot-independent trial (generic) -/

/-- **RD9-CORE** (`readout.md:98–102`: "At each assigned `j` use the increment
`w_j = ∑_x (1 − d 1{J_j = x}) B_{jx} ĉ_{ax}`. It is conditionally centered over the actual slot,
including the slots leading to failure. … Thus the conditional expectation of `|1+w_j|^p` is at
most `exp(C_p t₀² R_j⁰)`. … multiply these bounds with their predictable exponential
compensators"; binding change (a): the trial law is **slot-independent** — an explicit
hypothesis `hslot`; (c): the proof goes through MART): on a finite sequential experiment whose step
`a` carries a slot `slot a` and a trial outcome `tr a`, if the joint law of (slot, trial) at every
step is uniform in the slot times a law of the trial (`hslot`), and the coefficients `bc` of the
increment depend only on the past (`hbc`), then with `C_q` of `expect_one_add_rpow_le`,
`E[∏_j |1+w_j|^q e^{−A_j}] ≤ 1` for the predictable compensator
`A_j = C_q E_j(|w_j|² + |w_j|^q)`. -/
theorem rd9_core {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] {d n : ℕ}
    (hd : 1 ≤ d) (q : ℝ) (hq : 2 ≤ q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (K : SeqKer α n) (slot : α → Fin d) (tr : α → β)
      (κ' : Fin n → (Fin n → α) → β → ℝ)
      (_hslot : ∀ j ω (x : Fin d) (r : β),
        ∑ a ∈ univ.filter (fun a => slot a = x ∧ tr a = r), K.κ j ω a = (d : ℝ)⁻¹ * κ' j ω r)
      (bc : Fin n → (Fin n → α) → β → Fin d → ℂ)
      (_hbc : ∀ j ω ω', (∀ i, i < j → ω i = ω' i) → bc j ω = bc j ω'),
      ∑ ω, K.law ω * ∏ j, (‖1 + ∑ x, (1 - (d : ℂ) * (if slot (ω j) = x then 1 else 0)) *
          bc j ω (tr (ω j)) x‖ ^ q *
        Real.exp (-(C * ∑ a, K.κ j ω a *
          (‖∑ x, (1 - (d : ℂ) * (if slot a = x then 1 else 0)) * bc j ω (tr a) x‖ ^ (2 : ℝ) +
           ‖∑ x, (1 - (d : ℂ) * (if slot a = x then 1 else 0)) * bc j ω (tr a) x‖ ^ q)))) ≤ 1 :=
  N.rd9_core (fun {_} K Y A => mart K Y A) hd q hq

/-! ## RD8 and RD9: the moments of `S` and `D` on the bare experiment -/

/-- **RD8** (`readout.md:57–68`: "For fixed `p₀>2` sufficiently close to two and `q<1` sufficiently
close to one we have `ϑ^{p₀}(d/q)^{p₀−1}<1`. Conditional on the bare path, the schedule and all
hidden data except for the priority draws in the interval, `|E z_a|+E|z_a|²+E|z_a|^{p₀} ≤ C t₀
e^{−b₀m} W_{s,m}²` (R21) … The linear term for `P` is zero because of its nonempty centered
priority product. … Increments on disjoint retained intervals are then independent given that path
and the other hidden data. Applying `|1+z|^p ≤ 1+p Re z+C_p(|z|²+|z|^p)` and (R19)–(R21), the
product `S=∏_a(1+z_a)` has masked live `p₀`-norm at most `e^{O(L)}`, reducing `t₀` as needed";
binding change (b): conditional on the bare **slot** path with raw orders averaged, P1): with the
parameters of RD10 (`AHParams.readout_params`), there is a loss threshold `ε₀` (before the model
constants `K`; v1, statement review H1, `readout.md:104`), and for all `K` and every loss `ε ≤ ε₀`
there are a rate `b₀` and a schedule threshold such that for every small `ξ` and every small circle
radius `t₀`, at every instance satisfying the named
inputs (here: (R18), LENGTH, PCENT, locality, forecast bounds, (R19)), the bare `p₀`-moment of `S`
at every `η` and every point of the readout torus is at most the (R19) bound at `b₀`.
(Internal nodes, design §3: (R20) `r20_sum`, (R21), POWPROD `powprod_pi`, BLOCKS.) -/
theorem rd8_S {d : ℕ} (hd : 2 ≤ d) {ϑ p₀ : ℝ} {κ c : ℚ}
    (hϑ : max (thetaW d) (1 / (d : ℝ)) < ϑ) (hϑ1 : ϑ < 1 / Real.sqrt d) (hp₀ : 2 < p₀)
    (hκ : 0 < κ ∧ κ < 1) (hc : 0 < c ∧ c * ((d : ℚ) + 1) * κ ≤ (d : ℚ) * (1 - κ))
    (hκϑ : ∀ p' ∈ Set.Icc (2 : ℝ) p₀, ϑ ^ p' * ((d : ℝ) / κ) ^ (p' - 1) < 1) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ K : RDConst, K.Ok → ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
    ∃ b₀ ξ₀ : ℝ, 0 < b₀ ∧ 0 < ξ₀ ∧ ∀ ξ : ℝ, 0 < ξ → ξ ≤ ξ₀ → ∃ t₀S : ℝ, 0 < t₀S ∧
      ∀ t₀ : ℝ, 0 < t₀ → t₀ ≤ t₀S →
      ∀ {V : Type} [Fintype V] [DecidableEq V] {m : ℕ} (P : DirectedProblem V d)
        (Qd : Quadrature d m) (Dp : V → ℝ) (rb bexp n t : ℕ) (s T : ℝ) (R : ℕ) {H Qlen r₁ B : ℕ}
        (𝓜 : RDModel P Qd t H Qlen r₁ κ c B) (Ccap : ℝ),
        RDHyps hd 𝓜 K ε ξ Ccap Dp rb bexp n s T R →
        ∀ (η : 𝓜.ΦHid) (y : Fin 6 → ℂ), y ∈ readTorus t₀ (K.rz B) (K.rvv B) (K.re B) →
          𝓜.bareRev ξ n T (fun w ρ h hits => ‖MvPolynomial.aeval y (𝓜.Sb ξ w ρ η h hits)‖ ^ p₀) ≤
            K.C19 b₀ * (2 * (n : ℝ) + 2) ^ K.C19 b₀ * Real.exp (K.C19 b₀ * T) :=
  N.rd8_S @r20_sum @expect_prod_blocks.{0, 0, 0} hd hϑ hϑ1 hp₀ hκ hc hκϑ

/-- **RD9** (`readout.md:79–104`: "At `j` apply the trial (R17) and use `ĉ_{ax}` … For any fixed
`p ≥ 2`, conditional on the prefix up to arrival, the hidden data and the schedule, we have
`E|ĉ_{ax}|^p ≤ C_p t₀^p` (R23). … Its conditional `p` and second moments sum to at most
`C_p t₀² R_j⁰`. … Cauchy–Schwarz on the mask using (B26) gives an `e^{O(L)}` bound on the live
`p/2`-norm of `D=∏_j(1+w_j)` when `t₀` is small enough"; binding change (a): (R23) at **one**
moment `q = 4 a_H`, fixed before `κ` (P3, `readout.md:120` "Use `p=4a` in §2.2"); (c): through
MART (`rd9_core`, with the slot-independence of (R17), T1)): with the RD10 parameters, there is a
loss threshold `ε₀` before the model constants `K` (v1, review H1), and for all `K` and every loss
`ε ≤ ε₀`, for every small `ξ` and `t₀`, the bare `2a_H`-moment of `D` is at most the square root of the (B26) bound for
`∑_j R_j⁰`. (Internal nodes: (R22) `r22_sum`, (R23), RD9-CORE, MART-H.) -/
theorem rd9_D {d : ℕ} (hd : 2 ≤ d) {aH b ε' : ℝ} {κ c : ℚ}
    (haH : 2 ≤ aH) (hb : 0 < b) (hbθ : b < -Real.log (thetaW d)) (hε' : 0 < ε') (hε'b : ε' < b)
    (hκ : 0 < κ ∧ κ < 1) (hc : 0 < c ∧ c * ((d : ℚ) + 1) * κ ≤ (d : ℚ) * (1 - κ))
    (hq : (4 * aH - 1) * (-Real.log κ) + 4 * aH * ε' < Real.log d) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ K : RDConst, K.Ok → ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
    ∃ ξ₀ : ℝ, 0 < ξ₀ ∧ ∀ ξ : ℝ, 0 < ξ → ξ ≤ ξ₀ → ∃ t₀D : ℝ, 0 < t₀D ∧
      ∀ t₀ : ℝ, 0 < t₀ → t₀ ≤ t₀D →
      ∀ {V : Type} [Fintype V] [DecidableEq V] {m : ℕ} (P : DirectedProblem V d)
        (Qd : Quadrature d m) (Dp : V → ℝ) (rb bexp n t : ℕ) (s T : ℝ) (R : ℕ) {H Qlen r₁ B : ℕ}
        (𝓜 : RDModel P Qd t H Qlen r₁ κ c B) (Ccap : ℝ),
        RDHyps hd 𝓜 K ε ξ Ccap Dp rb bexp n s T R →
        ∀ (η : 𝓜.ΦHid) (y : Fin 6 → ℂ), y ∈ readTorus t₀ (K.rz B) (K.rvv B) (K.re B) →
          𝓜.bareRev ξ n T (fun w ρ h hits =>
              ‖MvPolynomial.aeval y (𝓜.Db ξ w ρ η h hits)‖ ^ (2 * aH)) ≤
            Real.sqrt (K.C26 * (2 * (n : ℝ) + 2) ^ K.C26 * Real.exp (K.C26 * T)) :=
  N.rd9_D @r22_sum @mart_holder.{0} hd haH hb hbθ hε' hε'b hκ hc hq

/-! ## The table side: hit lengths and labels (REVLAB), transport to the bare law -/

/-- **REVLAB** (T2/T7 and the readTable-wide label kernel; `readout.md:21`, "On a simple path just
one trajectory at each available length passes, namely that consecutive suffix" with mass
`q_b = c q^b d^{−b}`; "Different departures use independent trials"; `packets.md:15`, the
conditional mixture of the strings given the lists): on a live history, the joint law of the
reverse-trial hit lengths `revHits` and the request labels under the draws of `readTable` and
`readLabKernel` is the product of `revHitLaw` at every time and of `reqLabLaw` for every request
trial at every departure.  (Uses `revTable_unique_hit`, `dummyRev_unique_hit`,
`revTable_law_path`, `sum_push_condW`.) -/
theorem revLab_law {d : ℕ} (hd : 2 ≤ d) {V : Type} [Fintype V] [DecidableEq V]
    (P : DirectedProblem V d) (H : ℕ) {κ c : ℚ} (hκ : 0 < κ ∧ κ < 1)
    (hc : 0 < c ∧ c * ((d : ℚ) + 1) * κ ≤ (d : ℚ) * (1 - κ)) (B Qlen r₁ : ℕ)
    (hB : 2 * (d + 2) ≤ B) {t : ℕ} (w : Word d t) (hw : P.live w)
    (F : (Fin (t + 1) → Fin (H + 1)) → (Fin t → Fin (4 + 4) → ReqLab Qlen d) → ℂ) :
    ∑ D ∈ jointSupp P (readTable P H κ c B Qlen r₁) t w,
        ((jointWeight P (readTable P H κ c B Qlen r₁) t w D : ℝ) : ℂ) *
        ∑ x : Fin t → (readLabKernel P H κ c B Qlen r₁).Lab,
          ((∏ j, labStepW P (readLabKernel P H κ c B Qlen r₁) (stepHist t w j).2 (w j) (D j)
            (x j) : ℝ) : ℂ) * F (revHits P H κ c B Qlen r₁ w D) x =
      ∑ hits : Fin (t + 1) → Fin (H + 1), ((∏ τ : Fin (t + 1), revHitLaw d H κ c τ (hits τ) : ℝ) : ℂ) *
        ∑ x : Fin t → Fin (4 + 4) → ReqLab Qlen d,
          ((∏ j, ∏ i, (reqLabLaw d B Qlen (x j i) : ℝ) : ℝ) : ℂ) * F hits x :=
  N.revLab_law hd P H hκ hc B Qlen r₁ hB w hw F

/-- **TRANSPORT** (`readout.md:64`, "Use the priority law before erasure-order survival, keeping
simplicity of the bare path. The hidden priority table conditional on each raw letter recovers
exactly this law on averaging the raw orders"; `pivots.md:140–144`; W-L §4.1, "the second inequality
holds because live histories are bare simple histories with the same mass"): for a nonnegative
function of (letters, priorities, readout hidden data, hit lengths), its masked live table
expectation, read through the hidden priority table and `revHits`, is at most its bare readout
expectation. (Uses REVLAB, `prior_table_average`, `augLiveSum_le_augBareSum`-type domination and
`maskV = maskBare` on live paths.) -/
theorem rd_transport {d : ℕ} (hd : 2 ≤ d) {V : Type} [Fintype V] [DecidableEq V] {m : ℕ}
    {P : DirectedProblem V d} {Qd : Quadrature d m} {t H Qlen r₁ : ℕ} {κ c : ℚ} {B : ℕ}
    (𝓜 : RDModel P Qd t H Qlen r₁ κ c B) (K : RDConst) (ε ξ Ccap : ℝ) (Dp : V → ℝ)
    (rb bexp n : ℕ) (s T : ℝ) (R : ℕ) (hH : RDHyps hd 𝓜 K ε ξ Ccap Dp rb bexp n s T R)
    (hξ : 0 < ξ ∧ ξ < 1) (hκ : 0 < κ ∧ κ < 1)
    (hc : 0 < c ∧ c * ((d : ℚ) + 1) * κ ≤ (d : ℚ) * (1 - κ)) (hB : 2 * (d + 2) ≤ B)
    (F : Word d t → (Fin t → Fin m) → 𝓜.Hd → (Fin (t + 1) → Fin (H + 1)) → ℝ)
    (hF : ∀ w ρ h hits, 0 ≤ F w ρ h hits) :
    𝓜.tabE hd ξ n T (fun w Hh h D _ =>
        F w (fun j => Hh (depKey P w j)) h (revHits P H κ c B Qlen r₁ w D)) ≤
      𝓜.bareRev ξ n T F :=
  N.rd_transport @revLab_law hd 𝓜 K ε ξ Ccap Dp rb bexp n s T R hH hξ hκ hc hB F hF

/-! ## RQ: the moment of the number of hits ((R10) ⇒ (R11), RD6 on readTable) -/

/-- **RQ** (`packets.md:20–25`: "In (R10) passing to sets only increases `C` in the exponential
count, by choosing a first successful request and then counting strings at its issuing site.
Conditional independence therefore gives for the total number `N` of hits `E[1_𝒮 M_T e^{c₁N}] ≤
e^{C(L+T)}` (R11) at any fixed `c₁`, increasing `B` after fixing `c₁`"; design §2.8 RD6): for every
`c₁ ≥ 0` there is a request base threshold, and for every larger `B` a constant, such that at every
instance satisfying the named inputs ((R10), `hitsucc`, the realization of the hits), the
`η`-integrated masked live table expectation of `e^{c₁ N}` is at most `e^{C(L+T)}`.  (Uses REVLAB,
`AHHit.reqHit_mass_le`, `AHHit.hits_expMoment_le`, the live-to-bare domination.) -/
theorem rdQ_moment {d : ℕ} (hd : 2 ≤ d) (K : RDConst) (hK : K.Ok) (c₁ : ℝ) (hc₁ : 0 ≤ c₁) :
    ∃ B₁ : ℕ, ∀ B : ℕ, B₁ ≤ B → ∃ CQm : ℝ, 0 ≤ CQm ∧
    ∀ {V : Type} [Fintype V] [DecidableEq V] {m : ℕ} (P : DirectedProblem V d)
      (Qd : Quadrature d m) (Dp : V → ℝ) (rb bexp n t : ℕ) (s T : ℝ) (R : ℕ) {H Qlen r₁ : ℕ}
      {κ c : ℚ} (𝓜 : RDModel P Qd t H Qlen r₁ κ c B) (ε ξ Ccap : ℝ),
      0 < ξ → ξ < 1 → (0 < κ ∧ κ < 1) → (0 < c ∧ c * ((d : ℚ) + 1) * κ ≤ (d : ℚ) * (1 - κ)) →
      0 < s → s < 1 / 2 → 0 ≤ T →
      RDHyps hd 𝓜 K ε ξ Ccap Dp rb bexp n s T R →
      Integrable (fun η => 𝓜.tabE hd ξ n T (fun w Hh h D x =>
        Real.exp (c₁ * (labHitCount P (𝓜.hitQ η Hh h) t w D x : ℝ)))) 𝓜.μΦ ∧
      ∫ η, 𝓜.tabE hd ξ n T (fun w Hh h D x =>
          Real.exp (c₁ * (labHitCount P (𝓜.hitQ η Hh h) t w D x : ℝ))) ∂𝓜.μΦ ≤
        Real.exp (CQm * (scaleL n s + T)) :=
  N.rdQ_moment @revLab_law @rd_transport hd K hK c₁ hc₁

/-! ## RD5-MEAN: the trial means (v1 sub-node of RD5) -/

open Classical in
/-- **RD5-MEAN** (v1 sub-node of RD5; `readout.md:114`: "The reverse estimates have exactly the
means given by the scalar sums, conditional on the common hidden data and retained schedule. One
trial is used at each assigned interval and their assigned times are distinct"; `readout.md:15`,
"For each retained interval sum the weights of that class at these numerical parameters, including
`1+ξ_a` for the names of (R15), and divide by `p_m`. Average the product of one plus these
increments"): for every path, priority draw, `η` and readout hidden data, the average of `S·D` over
the reverse-trial hit lengths (law `∏_τ revHitLaw τ`) is `∏_{a retained}(1 + X_a/p_m)`.  (Uses
`names`, `xsplit`, `length` of `RDHyps`; the hit-length law sums to one at every time and gives
`q_b` to every `1 ≤ b ≤ min(τ, H)`; retained intervals are disjoint, so their processing times are
distinct.) -/
theorem rd5_mean {d : ℕ} (hd : 2 ≤ d) {V : Type} [Fintype V] [DecidableEq V] {m : ℕ}
    {P : DirectedProblem V d} {Qd : Quadrature d m} {t H Qlen r₁ : ℕ} {κ c : ℚ} {B : ℕ}
    (𝓜 : RDModel P Qd t H Qlen r₁ κ c B) (K : RDConst) (ε ξ Ccap : ℝ) (Dp : V → ℝ)
    (rb bexp n : ℕ) (s T : ℝ) (R : ℕ) (hH : RDHyps hd 𝓜 K ε ξ Ccap Dp rb bexp n s T R)
    (hκ : 0 < κ ∧ κ < 1) (hc : 0 < c ∧ c * ((d : ℚ) + 1) * κ ≤ (d : ℚ) * (1 - κ))
    (w : Word d t) (ρ : Fin t → Fin m) (η : 𝓜.ΦHid) (h : 𝓜.Hd) :
    ∑ hits : Fin (t + 1) → Fin (H + 1),
        ((∏ τ : Fin (t + 1), revHitLaw d H κ c τ (hits τ) : ℝ) : ℂ) •
          (𝓜.Sb ξ w ρ η h hits * 𝓜.Db ξ w ρ η h hits) =
      ∏ a ∈ retained h.1, (1 + MvPolynomial.C (((pm ξ a.len : ℝ) : ℂ))⁻¹ * 𝓜.Xa w ρ η h a) :=
  N.rd5_mean hd 𝓜 K ε ξ Ccap Dp rb bexp n s T R hH hκ hc w ρ η h

/-! ## RD5: the identity (R24) at the retained degrees -/

open Classical in
/-- **RD5** (`readout.md:109–114`, (R24): "At each of the retained degrees the value of (B25),
including its hidden integration, is exactly the corresponding coefficient in `M_T c_* U E[QDS]`.
… The reverse estimates have exactly the means given by the scalar sums, conditional on the common
hidden data and retained schedule. One trial is used at each assigned interval and their assigned
times are distinct. On expanding this product, (R16) removes precisely the probabilities of the
chosen disjoint intervals. Use (R15) on the resulting selected terms. This is valid coefficientwise
since the padded length of every selected sublist of retained total cost is `O(H)`"; V3 R5,
binding change (d): auxiliary cap `≥ (C_aux+1) H`, CERT explicit): on live letters, for every
priority draw and every `η`, at every retained `z`-degree `k ≤ H`, the retained coefficient of the
valid-placement sum equals the retained coefficient of the expectation of `Q·S·D` over the readout
hidden data, the reverse-trial hit lengths and the request strings.  (Uses RD4 (a)–(e), CERT, AUX,
`AHSchedule.schedule_identity` (RD1), `AHPacket.PlacementSystem.packet_decomposition` (RD3, PD),
the trial means of (R17) = sub-node RD5-MEAN `rd5_mean`.) -/
theorem rd5_identity {d : ℕ} (hd : 2 ≤ d) {V : Type} [Fintype V] [DecidableEq V] {m : ℕ}
    {P : DirectedProblem V d} {Qd : Quadrature d m} {t H Qlen r₁ : ℕ} {κ c : ℚ} {B : ℕ}
    (𝓜 : RDModel P Qd t H Qlen r₁ κ c B) (K : RDConst) (ε ξ Ccap : ℝ) (Dp : V → ℝ)
    (rb bexp n : ℕ) (s T : ℝ) (R : ℕ) (hH : RDHyps hd 𝓜 K ε ξ Ccap Dp rb bexp n s T R)
    (hξ : 0 < ξ ∧ ξ < 1) (hκ : 0 < κ ∧ κ < 1)
    (hc : 0 < c ∧ c * ((d : ℚ) + 1) * κ ≤ (d : ℚ) * (1 - κ))
    (hcap : (K.Caux + 1) * H ≤ cutL Ccap n s) :
    ∀ w : Word d t, P.live w → ∀ (ρ : Fin t → Fin m) (η : 𝓜.ΦHid) (α : ℕ × ℕ × ℕ) (k β : ℕ),
      k ≤ H →
      coefRet α k β (∑ 𝔭 ∈ univ.filter (𝓜.PValid w ρ η), 𝓜.wPl w ρ η 𝔭) =
        ∑ h : 𝓜.Hd, ((𝓜.hLaw ξ h : ℝ) : ℂ) * ∑ hits : Fin (t + 1) → Fin (H + 1),
          ((∏ τ : Fin (t + 1), revHitLaw d H κ c τ (hits τ) : ℝ) : ℂ) *
          ∑ x : Fin t → Fin (4 + 4) → ReqLab Qlen d,
            ((∏ j, ∏ i, (reqLabLaw d B Qlen (x j i) : ℝ) : ℝ) : ℂ) *
              coefRet α k β (𝓜.Qb w ρ η h x * 𝓜.Sb ξ w ρ η h hits * 𝓜.Db ξ w ρ η h hits) :=
  N.rd5_identity_proof @rd5_mean hd 𝓜 K ε ξ Ccap Dp rb bexp n s T R hH hξ hκ hc hcap

/-! ## CLIP-W and CLIPMIX (v1 sub-nodes of RD11; generic) -/

/-- **CLIP-W** (v1 sub-node of RD11; `readout.md:131`: "For `p'>p≥1` the `p`-error is at most
`e^{-b(p'-p)/p}‖Y‖_{p'}^{p'/p}`"; the finite weighted form of `AHClip.clip_Lp_error` needed on the
table space, design §6 RD11 hint): on a finite space with nonnegative weights,
`‖clip_b Y − Y‖_p ≤ e^{−b(p'−p)/p} ‖Y‖_{p'}^{p'/p}` in the weighted norms `wNorm`. -/
theorem clip_wsum {Ω : Type*} [Fintype Ω] (m : Ω → ℝ) (hm : ∀ ω, 0 ≤ m ω) {p p' : ℝ}
    (hp : 1 ≤ p) (hpp' : p < p') (Y : Ω → ℂ) (b : ℝ) :
    wNorm m p (fun ω => clip b (Y ω) - Y ω) ≤
      Real.exp (-b * (p' - p) / p) * wNorm m p' Y ^ (p' / p) :=
  N.clip_wsum m hm hp hpp' Y b

/-- **CLIPMIX** (v1 sub-node of RD11; `readout.md:127–133`: "Replace `Y` by `Yχ(log|Y|−b)` … This
has gauge `C e^b` in the local alphabet of the factors. Indeed `f(x)=e^xχ(x)` … is an integral of
unit phases with bounded total variation. Use the local contractions `(y_j/|y_j|) exp(iω log|y_j|)`
… and use the frequency multiplier `e^b e^{−iωb}` in Fourier inversion. The factors are read after
seeing the outcome of the public tuple at that time. … Finite-dimensional compactness on the finite
public alphabet permits all the hidden mixtures and frequency averages"): there is a constant `C_c`
(from `AHClip.clip_fourier`) such that for any two products of scalar local factors `yS`, `yD` on a
table and any complex path function `G` of path gauge `N`, the real part of the draw average of
`clip_b(∏ yS) · clip_{b'}(∏ yD) · G` is, at every level `t` and to any accuracy `δ > 0`, a function
of table gauge `C_c N e^{b+b'}`. -/
theorem clip_mix :
    ∃ Cc : ℝ, 0 ≤ Cc ∧ ∀ {V : Type} [Fintype V] [DecidableEq V] {d : ℕ} (P : DirectedProblem V d)
      (𝔗 : PublicTable V d) (yS yD : LocalScalar V d 𝔗.k ℂ) (G : PathFn V d 𝔗.k ℂ) (N : ℝ),
      InPathGauge ℂ P 𝔗 N G → ∀ (b b' : ℝ) (t : ℕ) (δ : ℝ), 0 < δ →
      ∃ f : Fn d, InGaugeT P 𝔗 (Cc * N * Real.exp (b + b')) f ∧
        ∀ w : Word d t, |f t w - (pathAvg P 𝔗 (fun t w D => clip b (pathScalar P 𝔗 yS t w D) *
          clip b' (pathScalar P 𝔗 yD t w D) * G t w D) t w).re| ≤ δ :=
  N.clip_mix

/-! ## RD11: clipping, Hölder, Fourier extraction and gauge bookkeeping -/

open Classical in
/-- **RD11** (`readout.md:116–133`: "All coefficient operations in `u,z` can be finite Fourier
averages on the above circles before any approximation of products. … This permits errors
`exp(−D₀L)` for a sufficiently large fixed `D₀` at these circle points"; "Choose `2<p₁<p₀`, then
finite `a≥2` with `1/p₁+2/a≤1/2` … `‖S‖_{p₀}+‖D‖_{2a}+‖Q‖_{2a} ≤ e^{CL}` … Apply to `S` from `p₀` to
`p₁` and to `D` from `2a` to `a`. With `b=C'L` and (R11) for the clipping of `Q`, the respective
errors can all be made `exp(−D₁L)` … Subtract one factor at a time and apply Hölder, followed by
conditional Jensen. … Append the rounded mask as in (V8), the bounded constant `c_*`, and the local
contraction `U`. … The resulting contact products have gauge `exp(O_d(L))`, including the finite
coefficient operations. Finite-dimensional compactness on the finite public alphabet permits all
the hidden mixtures and frequency averages"): given the outputs of RD8, RD9, RQ (at
`c₁ = 2a_H log 2`) and RD5 at an instance, every retained coefficient `Re [u^α z^k v^β]Φ^let` is
`e^{−DL}`-approximable at gauge `e^{C₁L}` on the readout table.  (Uses TRANSPORT, REVLAB,
`AHClip.clip_fourier`/`clip_bounds`, `AHHit.inPathGauge_hitTruncL`/`wNorm_trunc_le`,
`AHHolder.holder_telescope`/`cond_jensen`/`levelNormSq_pathAvg_le`,
`AHFourierCoef.fourierCoef_poly`/`inPathGauge_fourierCoef`, `AHMask.inPathGauge_maskT`,
`AHULocal.isPathReading_dampU`, `AHHidden.approx_integral_density`/`prior_mix_inGaugeT`,
`AHProduct.InPathGauge.*`; sub-nodes CLIP-W `clip_wsum` and CLIPMIX `clip_mix`.)  v1 (review H4): the
circle radius `t₀` is at most the realization radius `K.ru B`, so that the readout torus lies in the
polydisc of `realSD`, `realQ`, `normQ`. -/
theorem rd11_combine {d : ℕ} (hd : 2 ≤ d) (K : RDConst) (hK : K.Ok) {p₀ p₁ aH t₀ : ℝ}
    (hp₁ : 2 < p₁) (hp₀ : p₁ < p₀) (haH : 2 ≤ aH) (hpa : 1 / p₁ + 2 / aH ≤ 1 / 2)
    (ht₀ : 0 < t₀) (ht₀1 : t₀ ≤ 1) (rb bexp : ℕ) (ε ξ : ℝ) (κ c : ℚ) (B : ℕ) (CH CQ Ccap : ℝ)
    (r₁ : ℕ) (hadm : ReadoutAdm d K rb ξ κ c B CH CQ Ccap r₁) (ht₀u : t₀ ≤ K.ru B)
    (CS CD CQm CT Cd Cz Cv D : ℝ) (hCT : 0 ≤ CT) (hCd : 0 ≤ Cd) (hCz : 0 ≤ Cz) (hCv : 0 ≤ Cv)
    (hCH : Cz + Cv + Cd + 1 ≤ CH) (hcap : ((K.Caux : ℝ) + 1) * (CH + 1) ≤ Ccap) :
    ∃ C₁ : ℝ, 0 ≤ C₁ ∧
    ∀ {V : Type} [Fintype V] [DecidableEq V] {m : ℕ} (P : DirectedProblem V d)
      (Qd : Quadrature d m) (R : ℕ) (Dp : V → ℚ) (n t : ℕ) (s T : ℝ), 0 < s → s < 1 / 2 →
      P.S.card ≤ n → P.DampSandwich (fun v => (Dp v : ℝ)) n → 0 ≤ T → T ≤ CT * scaleL n s →
      ∀ 𝓜 : RDModel P Qd t (cutL CH n s) (cutL CQ n s) r₁ κ c B,
        RDHyps hd 𝓜 K ε ξ Ccap (fun v => (Dp v : ℝ)) rb bexp n s T R →
        (∀ (η : 𝓜.ΦHid) (y : Fin 6 → ℂ), y ∈ readTorus t₀ (K.rz B) (K.rvv B) (K.re B) →
          𝓜.bareRev ξ n T (fun w ρ h hits => ‖MvPolynomial.aeval y (𝓜.Sb ξ w ρ η h hits)‖ ^ p₀) ≤
            Real.exp (CS * scaleL n s)) →
        (∀ (η : 𝓜.ΦHid) (y : Fin 6 → ℂ), y ∈ readTorus t₀ (K.rz B) (K.rvv B) (K.re B) →
          𝓜.bareRev ξ n T (fun w ρ h hits =>
            ‖MvPolynomial.aeval y (𝓜.Db ξ w ρ η h hits)‖ ^ (2 * aH)) ≤
            Real.exp (CD * scaleL n s)) →
        (Integrable (fun η => 𝓜.tabE hd ξ n T (fun w Hh h D x =>
            Real.exp (2 * aH * Real.log 2 * (labHitCount P (𝓜.hitQ η Hh h) t w D x : ℝ)))) 𝓜.μΦ ∧
          ∫ η, 𝓜.tabE hd ξ n T (fun w Hh h D x =>
            Real.exp (2 * aH * Real.log 2 * (labHitCount P (𝓜.hitQ η Hh h) t w D x : ℝ))) ∂𝓜.μΦ ≤
            Real.exp (CQm * scaleL n s)) →
        (∀ w : Word d t, P.live w → ∀ (ρ : Fin t → Fin m) (η : 𝓜.ΦHid) (α : ℕ × ℕ × ℕ)
          (k β : ℕ), k ≤ cutL CH n s →
          coefRet α k β (∑ 𝔭 ∈ univ.filter (𝓜.PValid w ρ η), 𝓜.wPl w ρ η 𝔭) =
            ∑ h : 𝓜.Hd, ((𝓜.hLaw ξ h : ℝ) : ℂ) * ∑ hits : Fin (t + 1) → Fin (cutL CH n s + 1),
              ((∏ τ : Fin (t + 1), revHitLaw d (cutL CH n s) κ c τ (hits τ) : ℝ) : ℂ) *
              ∑ x : Fin t → Fin (4 + 4) → ReqLab (cutL CQ n s) d,
                ((∏ j, ∏ i, (reqLabLaw d B (cutL CQ n s) (x j i) : ℝ) : ℝ) : ℂ) *
                  coefRet α k β (𝓜.Qb w ρ η h x * 𝓜.Sb ξ w ρ η h hits * 𝓜.Db ξ w ρ η h hits)) →
        ∀ (α : ℕ × ℕ × ℕ) (k β : ℕ), ((α.1 + α.2.1 + α.2.2 : ℕ) : ℝ) ≤ Cd * scaleL n s →
          k ≤ cutL Cz n s → β ≤ cutL Cv n s →
          ∃ f : Fn d, InGaugeT P (readTable P (cutL CH n s) κ c B (cutL CQ n s) r₁)
              (gaugeExp C₁ n s) f ∧
            (P.toTree hd).levelNormSq (fun tt w => f tt w -
              levFn t (fun w => (𝓜.phiLet w α k β).re) tt w) t ≤
              Real.exp (-D * scaleL n s) ^ 2 :=
  N.rd11_combine @revLab_law @rd_transport @clip_wsum clip_mix hd K hK hp₁ hp₀ haH hpa ht₀ ht₀1
    rb bexp ε ξ κ c B CH CQ Ccap r₁ hadm ht₀u CS CD CQm CT Cd Cz Cv D hCT hCd hCz hCv hCH hcap

end CritFPTAS.AH

namespace CritFPTAS.AH

open Finset MeasureTheory

/-! ## PHIREAD -/

open Classical in
/-- **PHIREAD** (design §1.2 S4; `readout.md:3`, "We prove that the finite coefficients retained
in combination satisfy the approximation hypothesis of the algorithm"; `readout.md:133–135`): for
every damping there is a static loss `ε > 0` of (R18) — fixed from the numerical parameters of
RD10 and the loss thresholds of RD8, RD9 only, **before** the model constants (v1, statement review
H1; `readout.md:104`, "Make the static loss … sufficiently small for these choices. Take the block
and geometric constants for these losses") — such that for every model constant record `K` and
every requested box `(C_T, C_d, C_z, C_v)` and
precision `D`, there are readout parameters (with the table conditions of `readTable_res` and the
readout admissibility) and a gauge constant `C₁` — all before the instance — such that at every
instance and for every abstract model satisfying the named inputs at `ε`, every retained coefficient
`Re [u^α z^k v^β]Φ^let` (`|α| ≤ C_d L`, `k ≤ ⌈C_z L⌉`, `β ≤ ⌈C_v L⌉`) is within `e^{−DL}` in
`L²(μ_t)` of a function of gauge `e^{C₁L}` on the readout table.  **Proved from the nodes** RD10
(`readout_params`, formal), RD8, RD9, RQ, RD5 and RD11. -/
theorem phiRead {d : ℕ} (hd : 2 ≤ d) {m : ℕ} (Qd : Quadrature d m) (R rb bexp : ℕ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ K : RDConst, K.Ok → ∀ (CT Cd Cz Cv D : ℝ), 0 ≤ CT → 0 ≤ Cd → 0 ≤ Cz →
      0 ≤ Cv →
    ∃ (ξ : ℝ) (κ c : ℚ) (B : ℕ) (aA2 CH CQ Ccap : ℝ) (r₁ : ℕ) (C₁ : ℝ),
      ReadoutAdm d K rb ξ κ c B CH CQ Ccap r₁ ∧ 0 < aA2 ∧ (κ : ℝ) * Real.exp aA2 < 1 ∧
      ((d : ℝ) + 2) ^ 2 * Real.exp aA2 < B ∧ Cz ≤ CH ∧ 0 ≤ C₁ ∧
      ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (Dp : V → ℚ) (n t : ℕ)
        (s T : ℝ), 0 < s → s < 1 / 2 → P.S.card ≤ n → P.DampSandwich (fun v => (Dp v : ℝ)) n →
        0 ≤ T → T ≤ CT * scaleL n s →
        ∀ 𝓜 : RDModel P Qd t (cutL CH n s) (cutL CQ n s) r₁ κ c B,
          RDHyps hd 𝓜 K ε ξ Ccap (fun v => (Dp v : ℝ)) rb bexp n s T R →
          ∀ (α : ℕ × ℕ × ℕ) (k β : ℕ), ((α.1 + α.2.1 + α.2.2 : ℕ) : ℝ) ≤ Cd * scaleL n s →
            k ≤ cutL Cz n s → β ≤ cutL Cv n s →
            ∃ f : Fn d, InGaugeT P (readTable P (cutL CH n s) κ c B (cutL CQ n s) r₁)
                (gaugeExp C₁ n s) f ∧
              (P.toTree hd).levelNormSq (fun tt w => f tt w -
                levFn t (fun w => (𝓜.phiLet w α k β).re) tt w) t ≤
                Real.exp (-D * scaleL n s) ^ 2 := by
  -- RD10: the numerical parameters in the order of V3 §4 (`d` only)
  obtain ⟨ϑ, p₀, p₁, aH, hϑ1, hϑ2, hp1, hp01, -, haH, hpa, κ, hκ0, hκ1, hκp, -, c, hc0, hcm, aA2,
    ha0, hκa, ⟨B₀, hB₀⟩, b, hb0, hbθ, ε₀, hε₀, hε⟩ := readout_params hd
  obtain ⟨hε₀b, hε₀q⟩ := hε ε₀ hε₀ le_rfl
  -- RD8 and RD9: the loss thresholds, before the model constants (review H1)
  obtain ⟨εS, hεS, hSK⟩ :=
    rd8_S hd hϑ1 hϑ2 (by linarith) ⟨hκ0, hκ1⟩ ⟨hc0, hcm⟩ hκp
  obtain ⟨εD, hεD, hDK⟩ :=
    rd9_D hd haH hb0 hbθ hε₀ hε₀b ⟨hκ0, hκ1⟩ ⟨hc0, hcm⟩ hε₀q
  set εl : ℝ := min εS εD with hεldef
  have hεl0 : 0 < εl := lt_min hεS hεD
  refine ⟨εl, hεl0, fun K hK CT Cd Cz Cv D hCT hCd hCz hCv => ?_⟩
  obtain ⟨-, -, -, -, -, -, hrad, -, -, h19, -, h26, -⟩ := id hK
  -- RD8 and RD9 at the loss `εl`: rates and schedule thresholds
  obtain ⟨b₀, ξS, hb₀, hξS, hS⟩ := hSK K hK εl hεl0 (min_le_left _ _)
  obtain ⟨ξD, hξD, hDm⟩ := hDK K hK εl hεl0 (min_le_right _ _)
  set ξ : ℝ := min (min ξS ξD) (1 / 2) with hξdef
  have hξ0 : 0 < ξ := lt_min (lt_min hξS hξD) (by norm_num)
  have hξ1 : ξ < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hξS' : ξ ≤ ξS := le_trans (min_le_left _ _) (min_le_left _ _)
  have hξD' : ξ ≤ ξD := le_trans (min_le_left _ _) (min_le_right _ _)
  -- RQ at `c₁ = 2 a_H log 2`, then the request base (before `t₀`, since `t₀ ≤ K.ru B`, review H4)
  have hc₁ : (0 : ℝ) ≤ 2 * aH * Real.log 2 := by
    have := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2); positivity
  obtain ⟨B₁, hB₁⟩ := rdQ_moment hd K hK (2 * aH * Real.log 2) hc₁
  set B : ℕ := max (max B₀ B₁) (2 * (d + 2)) with hBdef
  obtain ⟨CQm, hCQm, hQ⟩ := hB₁ B (le_trans (le_max_right _ _) (le_max_left _ _))
  obtain ⟨hBa, -⟩ := hB₀ B (le_trans (le_max_left _ _) (le_max_left _ _))
  have hB2 : 2 * (d + 2) ≤ B := le_max_right _ _
  -- the circle radius
  obtain ⟨t₀S, ht₀S, hS'⟩ := hS ξ hξ0 hξS'
  obtain ⟨t₀D, ht₀D, hD'⟩ := hDm ξ hξ0 hξD'
  set t₀ : ℝ := min (min t₀S t₀D) (min 1 (K.ru B)) with ht₀def
  have ht₀0 : 0 < t₀ := lt_min (lt_min ht₀S ht₀D) (lt_min one_pos (hrad B).1)
  have ht₀1 : t₀ ≤ 1 := le_trans (min_le_right _ _) (min_le_left _ _)
  have ht₀u : t₀ ≤ K.ru B := le_trans (min_le_right _ _) (min_le_right _ _)
  have ht₀S' : t₀ ≤ t₀S := le_trans (min_le_left _ _) (min_le_left _ _)
  have ht₀D' : t₀ ≤ t₀D := le_trans (min_le_left _ _) (min_le_right _ _)
  -- the cutoff, request length, auxiliary cap and ball radius
  set CH : ℝ := Cz + Cv + Cd + 1 with hCHdef
  set Ccap : ℝ := ((K.Caux : ℝ) + 1) * (CH + 1) with hCcapdef
  set CQ : ℝ := (K.Creq : ℝ) * CH with hCQdef
  set r₁ : ℕ := rb + 2 + K.Cball with hr₁def
  have hadm : ReadoutAdm d K rb ξ κ c B CH CQ Ccap r₁ := by
    refine ⟨hξ0, hξ1, ⟨hκ0, hκ1⟩, ⟨hc0, hcm⟩, hB2, by linarith, le_rfl, ?_, le_rfl⟩
    have : (0 : ℝ) ≤ K.Caux := Nat.cast_nonneg _
    nlinarith
  -- the moment exponents in the form `e^{C L}`
  set C19 : ℝ := K.C19 b₀ with hC19def
  have hC19 : 0 ≤ C19 := (h19 b₀ hb₀).2
  set CS : ℝ := 3 * C19 + C19 * CT + 1 with hCSdef
  set CD : ℝ := (3 * K.C26 + K.C26 * CT + 1) + 1 with hCDdef
  set CQe : ℝ := CQm * (1 + CT) with hCQedef
  -- RD11
  obtain ⟨C₁, hC₁, hread⟩ := rd11_combine hd K hK hp1 hp01 haH hpa ht₀0 ht₀1 rb bexp εl ξ κ c B CH
    CQ Ccap r₁ hadm ht₀u CS CD CQe CT Cd Cz Cv D hCT hCd hCz hCv le_rfl le_rfl
  refine ⟨ξ, κ, c, B, aA2, CH, CQ, Ccap, r₁, C₁, hadm, ha0, hκa, hBa, by linarith, hC₁, ?_⟩
  intro V _ _ P Dp n t s T hs0 hs1 hn hD hT0 hT1 𝓜 hH α k β hα hk hβ
  have hL1 : 1 ≤ scaleL n s := one_le_scaleL hs0 hs1
  refine hread P Qd R Dp n t s T hs0 hs1 hn hD hT0 hT1 𝓜 hH ?_ ?_ ?_ ?_ α k β hα hk hβ
  · -- RD8
    intro η y hy
    exact (hS' t₀ ht₀0 ht₀S' P Qd _ rb bexp n t s T R 𝓜 Ccap hH η y hy).trans
      (poly_exp_le hC19 hCT hs0 hs1 hT0 hT1)
  · -- RD9
    intro η y hy
    refine (hD' t₀ ht₀0 ht₀D' P Qd _ rb bexp n t s T R 𝓜 Ccap hH η y hy).trans ?_
    exact sqrt_le_exp_succ (by positivity) hL1 (poly_exp_le h26 hCT hs0 hs1 hT0 hT1)
  · -- RQ
    obtain ⟨hint, hle⟩ := hQ P Qd _ rb bexp n t s T R 𝓜 εl ξ Ccap hξ0 hξ1 ⟨hκ0, hκ1⟩ ⟨hc0, hcm⟩
      hs0 hs1 hT0 hH
    refine ⟨hint, hle.trans (Real.exp_le_exp.2 ?_)⟩
    have h1 : scaleL n s + T ≤ (1 + CT) * scaleL n s := by
      have e1 : (1 + CT) * scaleL n s = scaleL n s + CT * scaleL n s := by ring
      rw [e1]; linarith
    calc CQm * (scaleL n s + T) ≤ CQm * ((1 + CT) * scaleL n s) :=
          mul_le_mul_of_nonneg_left h1 hCQm
      _ = CQe * scaleL n s := by rw [hCQedef]; ring
  · -- RD5
    exact rd5_identity hd 𝓜 K εl ξ Ccap _ rb bexp n s T R hH ⟨hξ0, hξ1⟩ ⟨hκ0, hκ1⟩ ⟨hc0, hcm⟩
      (cap_le (by positivity) hs0 hs1)

/-! ## The M2 ledger statement -/

/-- **M2: the readout gives `CoefRead`** (design §1.2 S2–S5; `readout.md:135`, "Thus the
approximation hypothesis follows from (V8) and (B25)"; `combination.md:120–126`): the readout
hypothesis family implies M1's readout interface `CoefRead` at the same window.  **Proved from**
K2-CUT (`k2_cutoff`) and PHIREAD (`phiRead`).  Statement unchanged since v0 (the v1 change H1 is in
`ReadoutHyp`, which now quantifies the static loss before the constants; this weakens the
hypothesis, so the theorem gets stronger). -/
theorem coefRead_of_readout (d : ℕ) (hd : 2 ≤ d) {m : ℕ} (Qd : Quadrature d m) (R : ℕ)
    (h : ReadoutHyp d hd Qd R) : CoefRead d hd Qd R := by
  classical
  obtain ⟨rb₀, hrb⟩ := h
  refine ⟨rb₀, fun rb hrb' => ?_⟩
  obtain ⟨bexp₀, hb⟩ := hrb rb hrb'
  refine ⟨bexp₀, fun bexp hbexp => ?_⟩
  -- the static loss first (PHIREAD, review H1), then the model constants at that loss
  obtain ⟨ε, hε0, hread0⟩ := phiRead hd Qd R rb bexp
  obtain ⟨K, hK, hmod⟩ := hb bexp hbexp ε hε0
  intro CT Cd D₀
  set CT' : ℝ := max CT 0 with hCT'def
  set Cd' : ℝ := max Cd 0 with hCd'def
  have hCT' : 0 ≤ CT' := le_max_right _ _
  have hCd' : 0 ≤ Cd' := le_max_right _ _
  -- K2-CUT at precision `D₀ + 1`
  obtain ⟨Cz, Cv, lam, hCz, hCv, hlam, hcut⟩ := k2_cutoff hd K hK CT' Cd' (D₀ + 1) hCT' hCd'
  -- PHIREAD at the precision absorbing the number of retained coefficients
  set Dr : ℝ := D₀ + 1 + (Cz + 2) + (Cv + 2) with hDrdef
  obtain ⟨ξ, κ, c, B, aA2, CH, CQ, Ccap, r₁, C₁, hadm, ha, hκa, hBa, -, hC₁, hread⟩ :=
    hread0 K hK CT' Cd' Cz Cv Dr hCT' hCd' hCz hCv
  have hadm' := hadm
  obtain ⟨-, -, hκ, hc, -, -, -, -, -⟩ := hadm'
  refine ⟨κ, c, B, aA2, CH, CQ, r₁, C₁ + (Cz + 2) + (Cv + 2), hκ, hc, ha, hκa, hBa,
    by linarith, ?_⟩
  intro V _ _ P Dp n t s hs0 hs1 hn hD T hT0 hT1 α hα
  have hL1 : 1 ≤ scaleL n s := one_le_scaleL hs0 hs1
  have hL0 : 0 < scaleL n s := by linarith
  have hT1' : T ≤ CT' * scaleL n s :=
    hT1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hL0.le)
  have hα' : ((α.1 + α.2.1 + α.2.2 : ℕ) : ℝ) ≤ Cd' * scaleL n s :=
    hα.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hL0.le)
  obtain ⟨𝓜, hH⟩ := hmod ξ κ c B CH CQ Ccap r₁ hadm V P Dp n t s T hs0 hs1 hn hD hT0
  set 𝔗 := readTable P (cutL CH n s) κ c B (cutL CQ n s) r₁ with h𝔗
  set Nz : ℕ := cutL Cz n s with hNz
  set Nv : ℕ := cutL Cv n s with hNv
  -- the readouts of the retained coefficients
  have hex : ∀ kb : ℕ × ℕ, ∃ f : Fn d, InGaugeT P 𝔗 (gaugeExp C₁ n s) f ∧
      (kb.1 ≤ Nz → kb.2 ≤ Nv → (P.toTree hd).levelNormSq (fun tt w => f tt w -
        levFn t (fun w => (𝓜.phiLet w α kb.1 kb.2).re) tt w) t ≤
          Real.exp (-Dr * scaleL n s) ^ 2) := by
    intro kb
    by_cases hk : kb.1 ≤ Nz ∧ kb.2 ≤ Nv
    · obtain ⟨f, hf1, hf2⟩ := hread V P Dp n t s T hs0 hs1 hn hD hT0 hT1' 𝓜 hH α kb.1 kb.2 hα'
        hk.1 hk.2
      exact ⟨f, hf1, fun _ _ => hf2⟩
    · exact ⟨fun _ _ => 0, (inGaugeT_zero P 𝔗).mono (Real.exp_pos _).le,
        fun h1 h2 => absurd ⟨h1, h2⟩ hk⟩
  choose f hf using hex
  have hlam1 : ∀ β, |lam Nv β| ≤ 1 := fun β => by
    rw [abs_of_nonneg (hlam Nv β).1]; exact (hlam Nv β).2
  have hNz1 : ((Nz + 1 : ℕ) : ℝ) ≤ Real.exp ((Cz + 2) * scaleL n s) := cutL_succ_le_exp hCz hs0 hs1
  have hNv1 : ((Nv + 1 : ℕ) : ℝ) ≤ Real.exp ((Cv + 2) * scaleL n s) := cutL_succ_le_exp hCv hs0 hs1
  refine ⟨fun tt w => ∑ k ∈ range (Nz + 1), ∑ β ∈ range (Nv + 1), lam Nv β * f (k, β) tt w,
    ?_, ?_⟩
  · -- the gauge
    refine (InGaugeT.sum (range (Nz + 1)) fun k _ =>
      InGaugeT.mix (range (Nv + 1)) (fun β => lam Nv β) fun β _ => (hf (k, β)).1).mono ?_
    have h1 : ∀ k ∈ range (Nz + 1), ∑ β ∈ range (Nv + 1), |lam Nv β| * gaugeExp C₁ n s ≤
        ((Nv + 1 : ℕ) : ℝ) * gaugeExp C₁ n s := by
      intro k _
      calc ∑ β ∈ range (Nv + 1), |lam Nv β| * gaugeExp C₁ n s
          ≤ ∑ β ∈ range (Nv + 1), 1 * gaugeExp C₁ n s :=
            Finset.sum_le_sum fun β _ =>
              mul_le_mul_of_nonneg_right (hlam1 β) (Real.exp_pos _).le
        _ = ((Nv + 1 : ℕ) : ℝ) * gaugeExp C₁ n s := by simp
    calc ∑ k ∈ range (Nz + 1), ∑ β ∈ range (Nv + 1), |lam Nv β| * gaugeExp C₁ n s
        ≤ ∑ k ∈ range (Nz + 1), ((Nv + 1 : ℕ) : ℝ) * gaugeExp C₁ n s := Finset.sum_le_sum h1
      _ = ((Nz + 1 : ℕ) : ℝ) * (((Nv + 1 : ℕ) : ℝ) * gaugeExp C₁ n s) := by simp
      _ ≤ Real.exp ((Cz + 2) * scaleL n s) *
            (Real.exp ((Cv + 2) * scaleL n s) * gaugeExp C₁ n s) :=
          mul_le_mul hNz1 (mul_le_mul_of_nonneg_right hNv1 (Real.exp_pos _).le)
            (mul_nonneg (Nat.cast_nonneg _) (Real.exp_pos _).le) (Real.exp_pos _).le
      _ = gaugeExp (C₁ + (Cz + 2) + (Cv + 2)) n s := by
          unfold gaugeExp; rw [← Real.exp_add, ← Real.exp_add]; ring_nf
  · -- the error: K2-CUT, then the retained readouts
    set G : Fn d := levFn t (fun w => ∑ k ∈ range (Nz + 1), ∑ β ∈ range (Nv + 1),
      lam Nv β * (𝓜.phiLet w α k β).re) with hG
    set F : Fn d := fun tt w => ∑ k ∈ range (Nz + 1), ∑ β ∈ range (Nv + 1),
      lam Nv β * f (k, β) tt w with hF
    have hcutα := hcut P Qd (fun v => (Dp v : ℝ)) rb bexp n t s T R 𝓜 ε ξ Ccap hs0 hs1 hT0 hT1' hH
      α hα'
    -- the cutoff part
    have hA : Real.sqrt ((P.toTree hd).levelNormSq
        (fun tt w => coefFn P Qd R (fun v => (Dp v : ℝ)) rb bexp n T α tt w - G tt w) t) ≤
        Real.exp (-(D₀ + 1) * scaleL n s) :=
      (Real.sqrt_le_left (Real.exp_pos _).le).mpr hcutα
    -- the readout part, by Minkowski over the retained indices
    have hGF : (fun tt w => G tt w - F tt w) = fun tt w =>
        ∑ kb ∈ range (Nz + 1) ×ˢ range (Nv + 1), lam Nv kb.2 *
          (levFn t (fun w => (𝓜.phiLet w α kb.1 kb.2).re) tt w - f kb tt w) := by
      funext tt w
      rw [hG, hF, levFn_sum, ← Finset.sum_sub_distrib, Finset.sum_product]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun β _ => ?_
      ring
    have hB' : Real.sqrt ((P.toTree hd).levelNormSq (fun tt w => G tt w - F tt w) t) ≤
        Real.exp (-(D₀ + 1) * scaleL n s) := by
      rw [hGF]
      refine (levelNorm_sum_mul_le (P.toTree hd) (range (Nz + 1) ×ˢ range (Nv + 1))
        (fun kb => lam Nv kb.2) (fun kb tt w =>
          levFn t (fun w => (𝓜.phiLet w α kb.1 kb.2).re) tt w - f kb tt w) t).trans ?_
      have hterm : ∀ kb ∈ range (Nz + 1) ×ˢ range (Nv + 1),
          |lam Nv kb.2| * Real.sqrt ((P.toTree hd).levelNormSq (fun tt w =>
            levFn t (fun w => (𝓜.phiLet w α kb.1 kb.2).re) tt w - f kb tt w) t) ≤
          1 * Real.exp (-Dr * scaleL n s) := by
        intro kb hkb
        rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hkb
        refine mul_le_mul (hlam1 _) ?_ (Real.sqrt_nonneg _) zero_le_one
        rw [levelNormSq_sub_comm]
        exact (Real.sqrt_le_left (Real.exp_pos _).le).mpr
          ((hf kb).2 (by omega) (by omega))
      refine (Finset.sum_le_sum hterm).trans ?_
      rw [Finset.sum_const, Finset.card_product, Finset.card_range, Finset.card_range,
        nsmul_eq_mul, one_mul]
      calc ((((Nz + 1) * (Nv + 1) : ℕ) : ℝ)) * Real.exp (-Dr * scaleL n s)
          = ((Nz + 1 : ℕ) : ℝ) * ((Nv + 1 : ℕ) : ℝ) * Real.exp (-Dr * scaleL n s) := by
            push_cast; ring
        _ ≤ Real.exp ((Cz + 2) * scaleL n s) * Real.exp ((Cv + 2) * scaleL n s) *
              Real.exp (-Dr * scaleL n s) :=
            mul_le_mul_of_nonneg_right (mul_le_mul hNz1 hNv1 (Nat.cast_nonneg _)
              (Real.exp_pos _).le) (Real.exp_pos _).le
        _ = Real.exp (-(D₀ + 1) * scaleL n s) := by
            rw [← Real.exp_add, ← Real.exp_add, hDrdef]; ring_nf
    -- combine (Minkowski) and absorb the factor `2`
    have hsplit : (fun tt w => coefFn P Qd R (fun v => (Dp v : ℝ)) rb bexp n T α tt w - F tt w) =
        (fun tt w => coefFn P Qd R (fun v => (Dp v : ℝ)) rb bexp n T α tt w - G tt w) +
          (fun tt w => G tt w - F tt w) := by
      funext tt w; simp only [Pi.add_apply]; ring
    have hsum : Real.sqrt ((P.toTree hd).levelNormSq
        (fun tt w => coefFn P Qd R (fun v => (Dp v : ℝ)) rb bexp n T α tt w - F tt w) t) ≤
        Real.exp (-D₀ * scaleL n s) := by
      rw [hsplit]
      refine (levelNorm_add_le (P.toTree hd) _ _ t).trans ?_
      have h2 : 2 * Real.exp (-(D₀ + 1) * scaleL n s) ≤ Real.exp (-D₀ * scaleL n s) := by
        have he : Real.exp (-(D₀ + 1) * scaleL n s) =
            Real.exp (-D₀ * scaleL n s) * Real.exp (-scaleL n s) := by
          rw [← Real.exp_add]; ring_nf
        have hL2 : 2 * Real.exp (-scaleL n s) ≤ 1 := by
          have h3 : Real.exp (-scaleL n s) ≤ Real.exp (-1) := Real.exp_le_exp.2 (by linarith)
          have h4 : Real.exp (-1) < 1 / 2 := by
            have := Real.exp_one_gt_d9
            rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 1) (by norm_num)]
            linarith
          linarith
        rw [he]
        nlinarith [Real.exp_pos (-D₀ * scaleL n s)]
      linarith
    rw [levelNormSq_sub_comm]
    exact (Real.sqrt_le_left (Real.exp_pos _).le).mp hsum

/-- **Composition with M1** (design §6.7, `m1_approxHypT_paired`): (I2), (V9) and the paired (V6) +
readout hypothesis give `ApproxHypT`. -/
theorem approxHypT_of_m2 (d : ℕ) (hd : 2 ≤ d) {m : ℕ} (Qd : Quadrature d m)
    (hI2 : I2Hyp d Qd) (hV9 : V9Hyp d hd) (hV6R : V6ReadoutHyp d hd Qd) : ApproxHypT d hd := by
  obtain ⟨cZ, CZ, hcZ, h⟩ := hV6R
  refine m1_approxHypT_paired d hd Qd hI2 hV9 ⟨cZ, CZ, hcZ, fun δ hδ => ?_⟩
  obtain ⟨R, hR6, hRR⟩ := h δ hδ
  exact ⟨R, hR6, coefRead_of_readout d hd Qd R hRR⟩

end CritFPTAS.AH
