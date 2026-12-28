import CritFPTAS.AHM2v2Defs
import CritFPTAS.ahm2bN_rd11_combine
import CritFPTAS.PropositionAll
import CritFPTAS.AHRDv2N_fibre_hyps
import CritFPTAS.AHRDv2N_fold_Db
import CritFPTAS.AHRDv2N_fold_hyps
import CritFPTAS.AHRDv2N_rd8_S_v2
import CritFPTAS.AHRDv2N_rd9_D_v2
import CritFPTAS.AHRDv2N_rd5_identity_v2
import CritFPTAS.AHRDv2N_rdQ_moment_v2
import CritFPTAS.AHRDv2N_k2_cutoff_v2
import CritFPTAS.AHRDv2N_rd11_core_at
import CritFPTAS.AHRDv2N_rd11_combine_v2

/-!
# M2 v2 (obligation `ahm2v2`): the assembly (sorry-free)

Design: `formalization/reports/AHM2V2-design.md` §11.  Generated mechanically by
`scratch/ahm2v2/asm_gen_final.py` from the frozen copies in
`frozen/ahm2v2/`: the `namespace … end` block of the skeleton `AHRDv2Nodes.lean`
with each proof placeholder of the skeleton replaced by its node proof term (the node theorems `CritFPTAS.AH.N2.*` of the files
`AHRDv2N_*.lean`, their `may_assume` hypotheses discharged by the restated nodes), followed by the
`namespace … end` blocks of the target template `AHM2v2.lean` with their proofs verbatim.  It never imports
`AHRDv2Nodes` or `AHM2v2`.

**Result.** The M2 v2 ledger statement `coefReadOn_of_readout_v2` (`ReadoutHyp2On … Adm → CoefReadOn … Adm`),
`coefRead_of_readout_v2`, `coefReadCard_of_readout_v2`, `approxHypT_of_m2_v2` and
`proposition_accuracy_of_m2_v2` are FORMAL-COND exactly on the fields of `RDHyps2` (and, for the
composition, on `I2Hyp`, `V9Hyp` and the paired (V6)).
-/

namespace CritFPTAS.AH

open Finset MeasureTheory

/-! ## The two adapters (proof devices) -/

/-- **FIBRE** (device; `readout.md:57`, "Conditional on the bare path, the schedule and all hidden
data except for the priority draws in the interval"; design §5): the fibre of a v2 instance at one
hidden datum `η₀`, with the empty mask (threshold `−1`), is a v1 instance with the **same** constants
and loss: every pointwise field of `RDHyps` is the v2 field at `η₀`; the Φ-side fields (`Φv = 0`,
`coefFn = 0` under the empty mask) and the integrated fields (`bareE = 0` under the empty mask) hold
trivially. -/
theorem fibre_hyps {d : ℕ} (hd : 2 ≤ d) {V : Type} [Fintype V] [DecidableEq V] {m : ℕ}
    {P : DirectedProblem V d} {Qd : Quadrature d m} {t H Qlen r₁ : ℕ} {κ c : ℚ} {B : ℕ}
    (𝓜 : RDModel2 P Qd t H Qlen r₁ κ c B) (K : RDConst) (hK : K.Ok) (ε ξ Ccap : ℝ) (Dp : V → ℝ)
    (rb bexp n : ℕ) (s T : ℝ) (R : ℕ) (hH : RDHyps2 hd 𝓜 K ε ξ Ccap Dp rb bexp n s T R)
    (η₀ : 𝓜.base.ΦHid) :
    RDHyps hd (𝓜.fibre η₀) K ε ξ Ccap Dp rb bexp n s (-1) R :=
  N2.fibre_hyps hd 𝓜 K hK ε ξ Ccap Dp rb bexp n s T R hH η₀

/-- **FOLD** (device; `readout.md:33`, "omitting terminal forecast factors"; `readout.md:72, 100`,
"`w_j = ∑_x (1 − d 1{J_j=x}) B_{jx} ĉ_{ax}`"; design §5): folding the η-dependent forecast ratios into
the static coefficients turns a v2 instance into a v1 instance at the **same** mask threshold, with the
fixed constants `foldK d K` (forecast bounds `≥ 1`, (R19)/(B26) of the decaying folded forecasts) and
an instance-dependent static loss `ε₁` (the ratios are at most `max(1, W_max², W_max, B_max) 4^{t+1}`,
absorbed by `e^{(ε₁−ε)(m+l+G)}`, `m ≥ 1`). -/
theorem fold_hyps {d : ℕ} (hd : 2 ≤ d) {V : Type} [Fintype V] [DecidableEq V] {m : ℕ}
    {P : DirectedProblem V d} {Qd : Quadrature d m} {t H Qlen r₁ : ℕ} {κ c : ℚ} {B : ℕ}
    (𝓜 : RDModel2 P Qd t H Qlen r₁ κ c B) (K : RDConst) (ε ξ Ccap : ℝ) (Dp : V → ℝ)
    (rb bexp n : ℕ) (s T : ℝ) (R : ℕ) (hH : RDHyps2 hd 𝓜 K ε ξ Ccap Dp rb bexp n s T R) :
    ∃ ε₁ : ℝ, RDHyps hd 𝓜.fold (foldK d K) ε₁ ξ Ccap Dp rb bexp n s T R :=
  N2.fold_hyps hd 𝓜 K ε ξ Ccap Dp rb bexp n s T R hH

/-- **FOLD-D** (device; `readout.md:100`, "`w_j = ∑_x (1 − d 1{J_j = x}) B_{jx} ĉ_{ax}`"): the class-D
product of the fold is the v2 product `Db2` (the folded slot value times the folded ratio is the true
slot value; `foldB j ≠ 0`). -/
theorem fold_Db {d : ℕ} {V : Type} [Fintype V] [DecidableEq V] {m : ℕ}
    {P : DirectedProblem V d} {Qd : Quadrature d m} {t H Qlen r₁ : ℕ} {κ c : ℚ} {B : ℕ}
    (𝓜 : RDModel2 P Qd t H Qlen r₁ κ c B) (ξ : ℝ) (w : Word d t) (ρ : Fin t → Fin m)
    (η : 𝓜.base.ΦHid) (h : 𝓜.base.Hd) (hits : Fin (t + 1) → Fin (H + 1)) :
    𝓜.fold.Db ξ w ρ η h hits = 𝓜.Db2 ξ w ρ η h hits :=
  N2.fold_Db 𝓜 ξ w ρ η h hits

/-! ## RD8 and RD9 at every hidden datum -/

/-- **RD8 v2** (`readout.md:57–68`: "Conditional on the bare path, the schedule and all hidden data
except for the priority draws in the interval, `|E z_a|+E|z_a|²+E|z_a|^{p₀} ≤ C t₀ e^{−b₀m}
W_{s,m}²` (R21) … Increments on disjoint retained intervals are then independent given that path and
the other hidden data. Applying `|1+z|^p ≤ 1+p Re z+C_p(|z|²+|z|^p)` and (R19)–(R21), the product
`S=∏_a(1+z_a)` has masked live `p₀`-norm at most `e^{O(L)}`"; repair R-M2, A5-VERDICT §4.1 proof change
1: "Stop at `AS(η) := bareE(exp(c19 b₀ ∑ e^{−b₀m} Wenv w η²))`"): with the parameters of RD10 there is
a loss threshold `ε₀` before the constants, and for all `K` and every loss `ε ≤ ε₀` there are a rate
`b₀` and a schedule threshold such that for every small `ξ` and `t₀`, at every v2 instance, the bare
`p₀`-moment of `S` at **each** hidden datum `η` and torus point is at most the (R19) integrand
`AS(η)`. (Reuses the v1 slot-fibre bound `N.RD8S.fibre_bound` on the fibre, FIBRE.) -/
theorem rd8_S_v2 {d : ℕ} (hd : 2 ≤ d) {ϑ p₀ : ℝ} {κ c : ℚ}
    (hϑ : max (thetaW d) (1 / (d : ℝ)) < ϑ) (hϑ1 : ϑ < 1 / Real.sqrt d) (hp₀ : 2 < p₀)
    (hκ : 0 < κ ∧ κ < 1) (hc : 0 < c ∧ c * ((d : ℚ) + 1) * κ ≤ (d : ℚ) * (1 - κ))
    (hκϑ : ∀ p' ∈ Set.Icc (2 : ℝ) p₀, ϑ ^ p' * ((d : ℝ) / κ) ^ (p' - 1) < 1) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ K : RDConst, K.Ok → ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
    ∃ b₀ ξ₀ : ℝ, 0 < b₀ ∧ 0 < ξ₀ ∧ ∀ ξ : ℝ, 0 < ξ → ξ ≤ ξ₀ → ∃ t₀S : ℝ, 0 < t₀S ∧
      ∀ t₀ : ℝ, 0 < t₀ → t₀ ≤ t₀S →
      ∀ {V : Type} [Fintype V] [DecidableEq V] {m : ℕ} (P : DirectedProblem V d)
        (Qd : Quadrature d m) (Dp : V → ℝ) (rb bexp n t : ℕ) (s T : ℝ) (R : ℕ) {H Qlen r₁ B : ℕ}
        (𝓜 : RDModel2 P Qd t H Qlen r₁ κ c B) (Ccap : ℝ),
        RDHyps2 hd 𝓜 K ε ξ Ccap Dp rb bexp n s T R →
        ∀ (η : 𝓜.base.ΦHid) (y : Fin 6 → ℂ), y ∈ readTorus t₀ (K.rz B) (K.rvv B) (K.re B) →
          𝓜.base.bareRev ξ n T (fun w ρ h hits =>
              ‖MvPolynomial.aeval y (𝓜.base.Sb ξ w ρ η h hits)‖ ^ p₀) ≤
            𝓜.r19At n T (K.c19 b₀) b₀ η :=
  N2.rd8_S_v2 @fibre_hyps hd hϑ hϑ1 hp₀ hκ hc hκϑ

/-- **RD9 v2** (`readout.md:79–104`: "For any fixed `p ≥ 2`, conditional on the prefix up to arrival,
the hidden data and the schedule, we have `E|ĉ_{ax}|^p ≤ C_p t₀^p` (R23). … Its conditional `p` and
second moments sum to at most `C_p t₀² R_j⁰`. … Cauchy–Schwarz on the mask using (B26) gives an
`e^{O(L)}` bound on the live `p/2`-norm of `D=∏_j(1+w_j)`"; repair R-M2 proof change 2, "The same,
giving `AD(η)`"): with the RD10 parameters there is a loss threshold `ε₀` before the constants, and for
all `K`, every loss `ε ≤ ε₀`, every small `ξ` and `t₀`, at every v2 instance, the bare `2a_H`-moment of
the v2 product `D` at **each** hidden datum `η` is at most the square root of the (B26) integrand
`AD(η)`. (Reuses `N.rd9D_Db_eq`, `N.rd9D_ker_moment`, `N.rd9DBeta_past` on the fibre, FIBRE, and
`N.rd9D_mart_apply` with `SCProb.mart_seq_holder`.) -/
theorem rd9_D_v2 {d : ℕ} (hd : 2 ≤ d) {aH b ε' : ℝ} {κ c : ℚ}
    (haH : 2 ≤ aH) (hb : 0 < b) (hbθ : b < -Real.log (thetaW d)) (hε' : 0 < ε') (hε'b : ε' < b)
    (hκ : 0 < κ ∧ κ < 1) (hc : 0 < c ∧ c * ((d : ℚ) + 1) * κ ≤ (d : ℚ) * (1 - κ))
    (hq : (4 * aH - 1) * (-Real.log κ) + 4 * aH * ε' < Real.log d) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ K : RDConst, K.Ok → ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
    ∃ ξ₀ : ℝ, 0 < ξ₀ ∧ ∀ ξ : ℝ, 0 < ξ → ξ ≤ ξ₀ → ∃ t₀D : ℝ, 0 < t₀D ∧
      ∀ t₀ : ℝ, 0 < t₀ → t₀ ≤ t₀D →
      ∀ {V : Type} [Fintype V] [DecidableEq V] {m : ℕ} (P : DirectedProblem V d)
        (Qd : Quadrature d m) (Dp : V → ℝ) (rb bexp n t : ℕ) (s T : ℝ) (R : ℕ) {H Qlen r₁ B : ℕ}
        (𝓜 : RDModel2 P Qd t H Qlen r₁ κ c B) (Ccap : ℝ),
        RDHyps2 hd 𝓜 K ε ξ Ccap Dp rb bexp n s T R →
        ∀ (η : 𝓜.base.ΦHid) (y : Fin 6 → ℂ), y ∈ readTorus t₀ (K.rz B) (K.rvv B) (K.re B) →
          𝓜.base.bareRev ξ n T (fun w ρ h hits =>
              ‖MvPolynomial.aeval y (𝓜.Db2 ξ w ρ η h hits)‖ ^ (2 * aH)) ≤
            Real.sqrt (𝓜.b26At n T K.c26 η) :=
  N2.rd9_D_v2 @fibre_hyps hd haH hb hbθ hε' hε'b hκ hc hq

/-! ## RD5, RQ and K2-CUT through the adapters -/

open Classical in
/-- **RD5 v2** (`readout.md:109–114`, (R24): "At each of the retained degrees the value of (B25),
including its hidden integration, is exactly the corresponding coefficient in `M_T c_* U E[QDS]`. …
The reverse estimates have exactly the means given by the scalar sums, conditional on the common hidden
data and retained schedule"): the v1 identity RD5 with the v2 product `Db2`, at every hidden datum
(v1 `rd5_identity` on the fibre, FIBRE). -/
theorem rd5_identity_v2 {d : ℕ} (hd : 2 ≤ d) {V : Type} [Fintype V] [DecidableEq V] {m : ℕ}
    {P : DirectedProblem V d} {Qd : Quadrature d m} {t H Qlen r₁ : ℕ} {κ c : ℚ} {B : ℕ}
    (𝓜 : RDModel2 P Qd t H Qlen r₁ κ c B) (K : RDConst) (hK : K.Ok) (ε ξ Ccap : ℝ) (Dp : V → ℝ)
    (rb bexp n : ℕ) (s T : ℝ) (R : ℕ) (hH : RDHyps2 hd 𝓜 K ε ξ Ccap Dp rb bexp n s T R)
    (hξ : 0 < ξ ∧ ξ < 1) (hκ : 0 < κ ∧ κ < 1)
    (hc : 0 < c ∧ c * ((d : ℚ) + 1) * κ ≤ (d : ℚ) * (1 - κ))
    (hcap : (K.Caux + 1) * H ≤ cutL Ccap n s) :
    ∀ w : Word d t, P.live w → ∀ (ρ : Fin t → Fin m) (η : 𝓜.base.ΦHid) (α : ℕ × ℕ × ℕ) (k β : ℕ),
      k ≤ H →
      coefRet α k β (∑ 𝔭 ∈ univ.filter (𝓜.base.PValid w ρ η), 𝓜.base.wPl w ρ η 𝔭) =
        ∑ h : 𝓜.base.Hd, ((𝓜.base.hLaw ξ h : ℝ) : ℂ) * ∑ hits : Fin (t + 1) → Fin (H + 1),
          ((∏ τ : Fin (t + 1), revHitLaw d H κ c τ (hits τ) : ℝ) : ℂ) *
          ∑ x : Fin t → Fin (4 + 4) → ReqLab Qlen d,
            ((∏ j, ∏ i, (reqLabLaw d B Qlen (x j i) : ℝ) : ℝ) : ℂ) *
              coefRet α k β (𝓜.base.Qb w ρ η h x * 𝓜.base.Sb ξ w ρ η h hits *
                𝓜.Db2 ξ w ρ η h hits) :=
  N2.rd5_identity_v2 @fibre_hyps hd 𝓜 K hK ε ξ Ccap Dp rb bexp n s T R hH hξ hκ hc hcap

/-- **RQ v2** (`packets.md:20–25`: "Conditional independence therefore gives for the total number `N`
of hits `E[1_𝒮 M_T e^{c₁N}] ≤ e^{C(L+T)}` (R11) at any fixed `c₁`, increasing `B` after fixing
`c₁`"): the v1 statement `rdQ_moment` for v2 instances (v1 `rdQ_moment` at `foldK d K` on the fold,
FOLD). -/
theorem rdQ_moment_v2 {d : ℕ} (hd : 2 ≤ d) (K : RDConst) (hK : K.Ok) (c₁ : ℝ) (hc₁ : 0 ≤ c₁) :
    ∃ B₁ : ℕ, ∀ B : ℕ, B₁ ≤ B → ∃ CQm : ℝ, 0 ≤ CQm ∧
    ∀ {V : Type} [Fintype V] [DecidableEq V] {m : ℕ} (P : DirectedProblem V d)
      (Qd : Quadrature d m) (Dp : V → ℝ) (rb bexp n t : ℕ) (s T : ℝ) (R : ℕ) {H Qlen r₁ : ℕ}
      {κ c : ℚ} (𝓜 : RDModel2 P Qd t H Qlen r₁ κ c B) (ε ξ Ccap : ℝ),
      0 < ξ → ξ < 1 → (0 < κ ∧ κ < 1) → (0 < c ∧ c * ((d : ℚ) + 1) * κ ≤ (d : ℚ) * (1 - κ)) →
      0 < s → s < 1 / 2 → 0 ≤ T →
      RDHyps2 hd 𝓜 K ε ξ Ccap Dp rb bexp n s T R →
      Integrable (fun η => 𝓜.base.tabE hd ξ n T (fun w Hh h D x =>
        Real.exp (c₁ * (labHitCount P (𝓜.base.hitQ η Hh h) t w D x : ℝ)))) 𝓜.base.μΦ ∧
      ∫ η, 𝓜.base.tabE hd ξ n T (fun w Hh h D x =>
          Real.exp (c₁ * (labHitCount P (𝓜.base.hitQ η Hh h) t w D x : ℝ))) ∂𝓜.base.μΦ ≤
        Real.exp (CQm * (scaleL n s + T)) :=
  N2.rdQ_moment_v2 @fold_hyps hd K hK c₁ hc₁

/-- **K2-CUT v2** (`combination.md:120–126`: "for every `C₁` there are `C₂`, `C₃` and weights
`λ_β ∈ [0,1]` … `‖[u^α]Φ(·,1,1) − ∑_{k ≤ C₂L} ∑_{β ≤ C₃L} λ_β [u^α z^k v^β]Φ‖_{2,live} ≤
e^{−C₁L}`"): the v1 statement `k2_cutoff` for v2 instances (v1 `k2_cutoff` at `foldK d K` on the fold,
FOLD; K-ID, K-BD, holomorphy and degree are untouched by the fold). -/
theorem k2_cutoff_v2 {d : ℕ} (hd : 2 ≤ d) (K : RDConst) (hK : K.Ok) (CT Cd D : ℝ) (hCT : 0 ≤ CT)
    (hCd : 0 ≤ Cd) :
    ∃ (Cz Cv : ℝ) (lam : ℕ → ℕ → ℝ), 0 ≤ Cz ∧ 0 ≤ Cv ∧ (∀ N j, 0 ≤ lam N j ∧ lam N j ≤ 1) ∧
    ∀ {V : Type} [Fintype V] [DecidableEq V] {m : ℕ} (P : DirectedProblem V d)
      (Qd : Quadrature d m) (Dp : V → ℝ) (rb bexp n t : ℕ) (s T : ℝ) (R : ℕ) {H Qlen r₁ : ℕ}
      {κ c : ℚ} {B : ℕ} (𝓜 : RDModel2 P Qd t H Qlen r₁ κ c B) (ε ξ Ccap : ℝ),
      0 < s → s < 1 / 2 → 0 ≤ T → T ≤ CT * scaleL n s →
      RDHyps2 hd 𝓜 K ε ξ Ccap Dp rb bexp n s T R →
      ∀ α : ℕ × ℕ × ℕ, ((α.1 + α.2.1 + α.2.2 : ℕ) : ℝ) ≤ Cd * scaleL n s →
        (P.toTree hd).levelNormSq (fun tt w => coefFn P Qd R Dp rb bexp n T α tt w -
          levFn t (fun w => ∑ k ∈ range (cutL Cz n s + 1), ∑ β ∈ range (cutL Cv n s + 1),
            lam (cutL Cv n s) β * (𝓜.base.phiLet w α k β).re) tt w) t ≤
          Real.exp (-D * scaleL n s) ^ 2 :=
  N2.k2_cutoff_v2 @fold_hyps hd K hK CT Cd D hCT hCd

/-! ## RD11: the core at one hidden datum, and the η-integration -/

section Core

variable {V : Type} [Fintype V] [DecidableEq V] {d m : ℕ} {P : DirectedProblem V d}
  {Qd : Quadrature d m} {t H Qlen r₁ : ℕ} {κ c : ℚ} {B : ℕ}

open Classical in
/-- **RD11-AT** (`readout.md:116–133`, at one hidden datum: "Subtract one factor at a time and apply
Hölder, followed by conditional Jensen. … Finite-dimensional compactness on the finite public alphabet
permits all the hidden mixtures and frequency averages"; repair R-M2 proof change 3: "`rd11_core` takes
uniform `AS0` and `AD0`. Replace them by `AS(η)` and `AD(η)`"): the v1 lemma `N.rd11_core`
(`ahm2bN_rd11_combine.lean:1765`) with its moment hypotheses `hS`, `hDm` required **only at the given
hidden datum `η`** (in `N.rd11_core` they are required at every `η`, but used only at the given one);
statement otherwise verbatim. -/
theorem rd11_core_at (HT : N.rd11Transport) (HR : N.rd11RevLab) (HW : N.rd11ClipW) {Cc : ℝ}
    (HM : N.rd11ClipMixAt Cc) (hCc : 0 ≤ Cc) (𝓜 : RDModel P Qd t H Qlen r₁ κ c B) (hd : 2 ≤ d)
    {K : RDConst} (hK : K.Ok) {ε ξ Ccap : ℝ} {Dp : V → ℝ} {rb bexp n : ℕ} {s T : ℝ} {R : ℕ}
    (hH : RDHyps hd 𝓜 K ε ξ Ccap Dp rb bexp n s T R) (hξ : 0 < ξ ∧ ξ < 1)
    (hκ : 0 < κ ∧ κ < 1) (hc : 0 < c ∧ c * ((d : ℚ) + 1) * κ ≤ (d : ℚ) * (1 - κ))
    (hB : 2 * (d + 2) ≤ B) (hR : rb + 2 ≤ r₁) (hDp : ∀ v, 0 ≤ Dp v ∧ Dp v ≤ 2) (hT : 0 ≤ T)
    {p₀ p₁ a t₀ : ℝ} (hp₁ : 2 < p₁) (hp₀ : p₁ < p₀) (ha : 2 ≤ a) (hpa : 1 / p₁ + 2 / a ≤ 1 / 2)
    (ht₀ : 0 < t₀) (ht₀u : t₀ ≤ K.ru B) {AS0 AD0 : ℝ} (hAS0 : 0 ≤ AS0) (hAD0 : 0 ≤ AD0)
    (η : 𝓜.ΦHid)
    (hS : ∀ (y : Fin 6 → ℂ), y ∈ readTorus t₀ (K.rz B) (K.rvv B) (K.re B) →
      𝓜.bareRev ξ n T (fun w ρ h hits => ‖MvPolynomial.aeval y (𝓜.Sb ξ w ρ η h hits)‖ ^ p₀) ≤
        AS0)
    (hDm : ∀ (y : Fin 6 → ℂ), y ∈ readTorus t₀ (K.rz B) (K.rvv B) (K.re B) →
      𝓜.bareRev ξ n T (fun w ρ h hits =>
        ‖MvPolynomial.aeval y (𝓜.Db ξ w ρ η h hits)‖ ^ (2 * a)) ≤ AD0)
    (α : ℕ × ℕ × ℕ) (k β : ℕ)
    (hRD5 : ∀ w : Word d t, P.live w → ∀ (ρ : Fin t → Fin m) (η : 𝓜.ΦHid),
      coefRet α k β (∑ 𝔭 ∈ univ.filter (𝓜.PValid w ρ η), 𝓜.wPl w ρ η 𝔭) =
        ∑ h : 𝓜.Hd, ((𝓜.hLaw ξ h : ℝ) : ℂ) * ∑ hits : Fin (t + 1) → Fin (H + 1),
          ((∏ τ : Fin (t + 1), revHitLaw d H κ c τ (hits τ) : ℝ) : ℂ) *
          ∑ x : Fin t → Fin (4 + 4) → ReqLab Qlen d,
            ((∏ j, ∏ i, (reqLabLaw d B Qlen (x j i) : ℝ) : ℝ) : ℂ) *
              coefRet α k β (𝓜.Qb w ρ η h x * 𝓜.Sb ξ w ρ η h hits * 𝓜.Db ξ w ρ η h hits))
    (b b' δ₁ : ℝ) (M : ℕ) (hδ₁ : 0 < δ₁) {Wb : ℝ}
    (hWb : ∑ j ∈ range (cutL Ccap n s + 1),
      ∏ i, ‖N.rd11r t₀ (K.rz B) (K.rvv B) (K.re B) i‖⁻¹ ^ (N.rd11Mu α k β j i) ≤ Wb) :
    ∃ f : Fn d, InGaugeT P (readTable P H κ c B Qlen r₁)
        (Real.sqrt ((⌊((n : ℝ) + 1) * T⌋₊ : ℝ) + 1) * 1 *
          (|cstar d| * (2 * Wb * (Cc * (‖(𝓜.scaleQ : ℂ)‖ * 2 ^ (M + 1)) * Real.exp (b + b'))))) f ∧
      Real.sqrt (∑ w : Word d t, liveMass (P.toTree hd) w *
        ((if P.live w then (∑ ρ : Fin t → Fin m, (postW Qd w ρ : ℂ) *
            (((maskV P n T t w * cstar d * P.dampU Dp rb bexp t w : ℝ) : ℂ) *
              coefRet α k β (∑ 𝔭 ∈ univ.filter (𝓜.PValid w ρ η), 𝓜.wPl w ρ η 𝔭))).re
          else 0) - f t w) ^ 2) ≤
      cstar d * Wb * ((1 + 𝓜.tabE hd ξ n T (fun w Hh h D x =>
          Real.exp (2 * a * Real.log 2 * (labHitCount P (𝓜.hitQ η Hh h) t w D x : ℝ)))) *
        (𝓜.scaleQ * (Real.exp (-b * (p₀ - p₁) / p₁) * (AS0 ^ (1 / p₀)) ^ (p₀ / p₁) *
            AD0 ^ (1 / (2 * a)) +
          AS0 ^ (1 / p₀) * (Real.exp (-b') * (AD0 ^ (1 / (2 * a))) ^ 2) +
          AS0 ^ (1 / p₀) * AD0 ^ (1 / (2 * a)) *
            Real.exp (-(2 * a * Real.log 2 * ((M : ℝ) + 1))) ^ (1 / (2 * a)))) + 2 * δ₁) :=
  N2.rd11_core_at HT HR HW HM hCc 𝓜 hd hK hH hξ hκ hc hB hR hDp hT hp₁ hp₀ ha hpa ht₀ ht₀u hAS0 hAD0 η hS hDm α k β hRD5 b b' δ₁ M hδ₁ hWb

end Core

open Classical in
/-- **RD11 v2** (`readout.md:116–133`: "Choose `2<p₁<p₀`, then finite `a≥2` with `1/p₁+2/a≤1/2` …
`‖S‖_{p₀}+‖D‖_{2a}+‖Q‖_{2a} ≤ e^{CL}` … Subtract one factor at a time and apply Hölder, followed by
conditional Jensen. … Finite-dimensional compactness on the finite public alphabet permits all the
hidden mixtures and frequency averages"; repair R-M2 proof change 4: "Integrate the per-η error with
`rd11_mixL2` … Then use generalized Hölder in η … This needs `∫(1+X)² ≤ 2(1 + ∫X²)`. `X² ≤
tabE(2^{4aN})` by Jensen. So it needs `r10` at `c₀ = 4a·log 2`"): given, at every v2 instance, the
per-η moment bounds of `S` by `AS(η)` and of `D` by `√AD(η)` with `∫AS ≤ e^{C_S L}`, `∫AD ≤ e^{C_D L}`,
the `η`-integrated table moment of `e^{4a log 2 · N}` (the doubled rate), and RD5, every retained
coefficient `Re [u^α z^k v^β]Φ^let` is `e^{−DL}`-approximable at gauge `e^{C₁L}` on the readout table.
(Per η: RD11-AT on the fold, FOLD, FOLD-D; the exponent budget `α+β ≤ 1/p₁ + 1/(2a) ≤ 1/2` and
weighted AM–GM `AS^α AD^β (1+X) ≤ AS + AD + (1+X)²` make the per-η error integrable; `X² ≤
tabE(e^{4a log 2 N})` by Cauchy–Schwarz on the sub-probability table law; then `N.rd11_mixL2`.) -/
theorem rd11_combine_v2 {d : ℕ} (hd : 2 ≤ d) (K : RDConst) (hK : K.Ok) {p₀ p₁ aH t₀ : ℝ}
    (hp₁ : 2 < p₁) (hp₀ : p₁ < p₀) (haH : 2 ≤ aH) (hpa : 1 / p₁ + 2 / aH ≤ 1 / 2)
    (ht₀ : 0 < t₀) (ht₀1 : t₀ ≤ 1) (rb bexp : ℕ) (ε ξ : ℝ) (κ c : ℚ) (B : ℕ) (CH CQ Ccap : ℝ)
    (r₁ : ℕ) (hadm : ReadoutAdm d K rb ξ κ c B CH CQ Ccap r₁) (ht₀u : t₀ ≤ K.ru B)
    (CS CD CQm CT Cd Cz Cv D : ℝ) (hCT : 0 ≤ CT) (hCd : 0 ≤ Cd) (hCz : 0 ≤ Cz) (hCv : 0 ≤ Cv)
    (hCH : Cz + Cv + Cd + 1 ≤ CH) (hcap : ((K.Caux : ℝ) + 1) * (CH + 1) ≤ Ccap) :
    ∃ C₁ : ℝ, 0 ≤ C₁ ∧
    ∀ {V : Type} [Fintype V] [DecidableEq V] {m : ℕ} (P : DirectedProblem V d)
      (Qd : Quadrature d m) (R : ℕ) (Dp : V → ℚ) (n t : ℕ) (s T : ℝ), 0 < s → s < 1 / 2 →
      P.S.card ≤ n → P.DampSandwich (fun v => (Dp v : ℝ)) n → 0 ≤ T → T ≤ CT * scaleL n s →
      ∀ 𝓜 : RDModel2 P Qd t (cutL CH n s) (cutL CQ n s) r₁ κ c B,
        RDHyps2 hd 𝓜 K ε ξ Ccap (fun v => (Dp v : ℝ)) rb bexp n s T R →
        ∀ AS AD : 𝓜.base.ΦHid → ℝ,
        (∀ η, 0 ≤ AS η) → Integrable AS 𝓜.base.μΦ →
          ∫ η, AS η ∂𝓜.base.μΦ ≤ Real.exp (CS * scaleL n s) →
        (∀ η, 0 ≤ AD η) → Integrable AD 𝓜.base.μΦ →
          ∫ η, AD η ∂𝓜.base.μΦ ≤ Real.exp (CD * scaleL n s) →
        (∀ (η : 𝓜.base.ΦHid) (y : Fin 6 → ℂ), y ∈ readTorus t₀ (K.rz B) (K.rvv B) (K.re B) →
          𝓜.base.bareRev ξ n T (fun w ρ h hits =>
              ‖MvPolynomial.aeval y (𝓜.base.Sb ξ w ρ η h hits)‖ ^ p₀) ≤ AS η) →
        (∀ (η : 𝓜.base.ΦHid) (y : Fin 6 → ℂ), y ∈ readTorus t₀ (K.rz B) (K.rvv B) (K.re B) →
          𝓜.base.bareRev ξ n T (fun w ρ h hits =>
            ‖MvPolynomial.aeval y (𝓜.Db2 ξ w ρ η h hits)‖ ^ (2 * aH)) ≤ Real.sqrt (AD η)) →
        (Integrable (fun η => 𝓜.base.tabE hd ξ n T (fun w Hh h D x =>
            Real.exp (4 * aH * Real.log 2 * (labHitCount P (𝓜.base.hitQ η Hh h) t w D x : ℝ))))
            𝓜.base.μΦ ∧
          ∫ η, 𝓜.base.tabE hd ξ n T (fun w Hh h D x =>
            Real.exp (4 * aH * Real.log 2 * (labHitCount P (𝓜.base.hitQ η Hh h) t w D x : ℝ)))
              ∂𝓜.base.μΦ ≤ Real.exp (CQm * scaleL n s)) →
        (∀ w : Word d t, P.live w → ∀ (ρ : Fin t → Fin m) (η : 𝓜.base.ΦHid) (α : ℕ × ℕ × ℕ)
          (k β : ℕ), k ≤ cutL CH n s →
          coefRet α k β (∑ 𝔭 ∈ univ.filter (𝓜.base.PValid w ρ η), 𝓜.base.wPl w ρ η 𝔭) =
            ∑ h : 𝓜.base.Hd, ((𝓜.base.hLaw ξ h : ℝ) : ℂ) *
              ∑ hits : Fin (t + 1) → Fin (cutL CH n s + 1),
              ((∏ τ : Fin (t + 1), revHitLaw d (cutL CH n s) κ c τ (hits τ) : ℝ) : ℂ) *
              ∑ x : Fin t → Fin (4 + 4) → ReqLab (cutL CQ n s) d,
                ((∏ j, ∏ i, (reqLabLaw d B (cutL CQ n s) (x j i) : ℝ) : ℝ) : ℂ) *
                  coefRet α k β (𝓜.base.Qb w ρ η h x * 𝓜.base.Sb ξ w ρ η h hits *
                    𝓜.Db2 ξ w ρ η h hits)) →
        ∀ (α : ℕ × ℕ × ℕ) (k β : ℕ), ((α.1 + α.2.1 + α.2.2 : ℕ) : ℝ) ≤ Cd * scaleL n s →
          k ≤ cutL Cz n s → β ≤ cutL Cv n s →
          ∃ f : Fn d, InGaugeT P (readTable P (cutL CH n s) κ c B (cutL CQ n s) r₁)
              (gaugeExp C₁ n s) f ∧
            (P.toTree hd).levelNormSq (fun tt w => f tt w -
              levFn t (fun w => (𝓜.base.phiLet w α k β).re) tt w) t ≤
              Real.exp (-D * scaleL n s) ^ 2 :=
  N2.rd11_combine_v2 hd K hK hp₁ hp₀ haH hpa ht₀ ht₀1 rb bexp ε ξ κ c B CH CQ Ccap r₁ hadm ht₀u CS CD CQm CT Cd Cz Cv D hCT hCd hCz hCv hCH hcap

end CritFPTAS.AH

namespace CritFPTAS.AH

open Finset MeasureTheory

/-! ## PHIREAD v2 -/

open Classical in
/-- **PHIREAD v2** (design S4; `readout.md:3`, "We prove that the finite coefficients retained in
combination satisfy the approximation hypothesis of the algorithm"; `readout.md:133–135`): the v1
statement `phiRead` (`AHM2.lean`) for v2 instances (`RDModel2`, `RDHyps2`).  **Proved from the nodes**
RD10 (`readout_params`, formal), RD8v2, RD9v2, RQv2 (at the doubled rate `4 a_H log 2`), RD5v2 and
RD11v2: the per-η moment bounds of RD8v2/RD9v2 are the integrands `r19At`/`b26At` of the integrated
fields `RDHyps2.r19`/`RDHyps2.b26`, whose integrals are `e^{O(L)}` by `poly_exp_le`. -/
theorem phiRead_v2 {d : ℕ} (hd : 2 ≤ d) {m : ℕ} (Qd : Quadrature d m) (R rb bexp : ℕ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ K : RDConst, K.Ok → ∀ (CT Cd Cz Cv D : ℝ), 0 ≤ CT → 0 ≤ Cd → 0 ≤ Cz →
      0 ≤ Cv →
    ∃ (ξ : ℝ) (κ c : ℚ) (B : ℕ) (aA2 CH CQ Ccap : ℝ) (r₁ : ℕ) (C₁ : ℝ),
      ReadoutAdm d K rb ξ κ c B CH CQ Ccap r₁ ∧ 0 < aA2 ∧ (κ : ℝ) * Real.exp aA2 < 1 ∧
      ((d : ℝ) + 2) ^ 2 * Real.exp aA2 < B ∧ Cz ≤ CH ∧ 0 ≤ C₁ ∧
      ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (Dp : V → ℚ) (n t : ℕ)
        (s T : ℝ), 0 < s → s < 1 / 2 → P.S.card ≤ n → P.DampSandwich (fun v => (Dp v : ℝ)) n →
        0 ≤ T → T ≤ CT * scaleL n s →
        ∀ 𝓜 : RDModel2 P Qd t (cutL CH n s) (cutL CQ n s) r₁ κ c B,
          RDHyps2 hd 𝓜 K ε ξ Ccap (fun v => (Dp v : ℝ)) rb bexp n s T R →
          ∀ (α : ℕ × ℕ × ℕ) (k β : ℕ), ((α.1 + α.2.1 + α.2.2 : ℕ) : ℝ) ≤ Cd * scaleL n s →
            k ≤ cutL Cz n s → β ≤ cutL Cv n s →
            ∃ f : Fn d, InGaugeT P (readTable P (cutL CH n s) κ c B (cutL CQ n s) r₁)
                (gaugeExp C₁ n s) f ∧
              (P.toTree hd).levelNormSq (fun tt w => f tt w -
                levFn t (fun w => (𝓜.base.phiLet w α k β).re) tt w) t ≤
                Real.exp (-D * scaleL n s) ^ 2 := by
  -- RD10: the numerical parameters in the order of V3 §4 (`d` only)
  obtain ⟨ϑ, p₀, p₁, aH, hϑ1, hϑ2, hp1, hp01, -, haH, hpa, κ, hκ0, hκ1, hκp, -, c, hc0, hcm, aA2,
    ha0, hκa, ⟨B₀, hB₀⟩, b, hb0, hbθ, ε₀, hε₀, hε⟩ := readout_params hd
  obtain ⟨hε₀b, hε₀q⟩ := hε ε₀ hε₀ le_rfl
  -- RD8 and RD9: the loss thresholds, before the model constants (review H1)
  obtain ⟨εS, hεS, hSK⟩ :=
    rd8_S_v2 hd hϑ1 hϑ2 (by linarith) ⟨hκ0, hκ1⟩ ⟨hc0, hcm⟩ hκp
  obtain ⟨εD, hεD, hDK⟩ :=
    rd9_D_v2 hd haH hb0 hbθ hε₀ hε₀b ⟨hκ0, hκ1⟩ ⟨hc0, hcm⟩ hε₀q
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
  -- RQ at the doubled rate `c₁ = 4 a_H log 2` (R-M2 proof change 4, PARAMS rows 22/26), then the
  -- request base (before `t₀`, since `t₀ ≤ K.ru B`, review H4)
  have hc₁ : (0 : ℝ) ≤ 4 * aH * Real.log 2 := by
    have := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2); positivity
  obtain ⟨B₁, hB₁⟩ := rdQ_moment_v2 hd K hK (4 * aH * Real.log 2) hc₁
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
  set CD : ℝ := 3 * K.C26 + K.C26 * CT + 1 with hCDdef
  set CQe : ℝ := CQm * (1 + CT) with hCQedef
  -- RD11
  obtain ⟨C₁, hC₁, hread⟩ := rd11_combine_v2 hd K hK hp1 hp01 haH hpa ht₀0 ht₀1 rb bexp εl ξ κ c B CH
    CQ Ccap r₁ hadm ht₀u CS CD CQe CT Cd Cz Cv D hCT hCd hCz hCv le_rfl le_rfl
  refine ⟨ξ, κ, c, B, aA2, CH, CQ, Ccap, r₁, C₁, hadm, ha0, hκa, hBa, by linarith, hC₁, ?_⟩
  intro V _ _ P Dp n t s T hs0 hs1 hn hD hT0 hT1 𝓜 hH α k β hα hk hβ
  refine hread P Qd R Dp n t s T hs0 hs1 hn hD hT0 hT1 𝓜 hH
    (𝓜.r19At n T (K.c19 b₀) b₀) (𝓜.b26At n T K.c26)
    (fun η => 𝓜.r19At_nonneg n T _ _ η) (hH.r19 b₀ hb₀).1
    ((hH.r19 b₀ hb₀).2.trans (poly_exp_le hC19 hCT hs0 hs1 hT0 hT1))
    (fun η => 𝓜.b26At_nonneg n T _ η) hH.b26.1
    (hH.b26.2.trans (poly_exp_le h26 hCT hs0 hs1 hT0 hT1))
    (fun η y hy => hS' t₀ ht₀0 ht₀S' P Qd _ rb bexp n t s T R 𝓜 Ccap hH η y hy)
    (fun η y hy => hD' t₀ ht₀0 ht₀D' P Qd _ rb bexp n t s T R 𝓜 Ccap hH η y hy) ?_ ?_ α k β hα hk hβ
  · -- RQ (the doubled rate)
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
    exact rd5_identity_v2 hd 𝓜 K hK εl ξ Ccap _ rb bexp n s T R hH ⟨hξ0, hξ1⟩ ⟨hκ0, hκ1⟩
      ⟨hc0, hcm⟩ (cap_le (by positivity) hs0 hs1)

/-! ## The M2 v2 ledger statement -/

/-- **M2 v2: the v2 readout gives `CoefRead`** (design §3; `readout.md:135`, "Thus the approximation
hypothesis follows from (V8) and (B25)"; `combination.md:120–126`): the v2 readout hypothesis family with
an instance clause `Adm` implies M1's readout interface with the same clause, at the same window.
**Proved from** K2v2 and PHIREAD v2 (the v1 proof of `coefRead_of_readout`, verbatim up to the names). -/
theorem coefReadOn_of_readout_v2 (d : ℕ) (hd : 2 ≤ d) {m : ℕ} (Qd : Quadrature d m) (R : ℕ)
    (Adm : ℕ → ℕ → Prop) (h : ReadoutHyp2On d hd Qd R Adm) : CoefReadOn d hd Qd R Adm := by
  classical
  obtain ⟨rb₀, hrb⟩ := h
  refine ⟨rb₀, fun rb hrb' => ?_⟩
  obtain ⟨bexp₀, hb⟩ := hrb rb hrb'
  refine ⟨bexp₀, fun bexp hbexp => ?_⟩
  -- the static loss first (PHIREAD, review H1), then the model constants at that loss
  obtain ⟨ε, hε0, hread0⟩ := phiRead_v2 hd Qd R rb bexp
  obtain ⟨K, hK, hmod⟩ := hb bexp hbexp ε hε0
  intro CT Cd D₀
  set CT' : ℝ := max CT 0 with hCT'def
  set Cd' : ℝ := max Cd 0 with hCd'def
  have hCT' : 0 ≤ CT' := le_max_right _ _
  have hCd' : 0 ≤ Cd' := le_max_right _ _
  -- K2-CUT at precision `D₀ + 1`
  obtain ⟨Cz, Cv, lam, hCz, hCv, hlam, hcut⟩ := k2_cutoff_v2 hd K hK CT' Cd' (D₀ + 1) hCT' hCd'
  -- PHIREAD at the precision absorbing the number of retained coefficients
  set Dr : ℝ := D₀ + 1 + (Cz + 2) + (Cv + 2) with hDrdef
  obtain ⟨ξ, κ, c, B, aA2, CH, CQ, Ccap, r₁, C₁, hadm, ha, hκa, hBa, -, hC₁, hread⟩ :=
    hread0 K hK CT' Cd' Cz Cv Dr hCT' hCd' hCz hCv
  have hadm' := hadm
  obtain ⟨-, -, hκ, hc, -, -, -, -, -⟩ := hadm'
  refine ⟨κ, c, B, aA2, CH, CQ, r₁, C₁ + (Cz + 2) + (Cv + 2), hκ, hc, ha, hκa, hBa,
    by linarith, ?_⟩
  intro V _ _ P Dp n t s hs0 hs1 hn hAdm hD T hT0 hT1 α hα
  have hL1 : 1 ≤ scaleL n s := one_le_scaleL hs0 hs1
  have hL0 : 0 < scaleL n s := by linarith
  have hT1' : T ≤ CT' * scaleL n s :=
    hT1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hL0.le)
  have hα' : ((α.1 + α.2.1 + α.2.2 : ℕ) : ℝ) ≤ Cd' * scaleL n s :=
    hα.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hL0.le)
  obtain ⟨𝓜, hH⟩ := hmod ξ κ c B CH CQ Ccap r₁ hadm V P Dp n t s T hs0 hs1 hn hAdm hD hT0
  set 𝔗 := readTable P (cutL CH n s) κ c B (cutL CQ n s) r₁ with h𝔗
  set Nz : ℕ := cutL Cz n s with hNz
  set Nv : ℕ := cutL Cv n s with hNv
  -- the readouts of the retained coefficients
  have hex : ∀ kb : ℕ × ℕ, ∃ f : Fn d, InGaugeT P 𝔗 (gaugeExp C₁ n s) f ∧
      (kb.1 ≤ Nz → kb.2 ≤ Nv → (P.toTree hd).levelNormSq (fun tt w => f tt w -
        levFn t (fun w => (𝓜.base.phiLet w α kb.1 kb.2).re) tt w) t ≤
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
      lam Nv β * (𝓜.base.phiLet w α k β).re) with hG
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
          (levFn t (fun w => (𝓜.base.phiLet w α kb.1 kb.2).re) tt w - f kb tt w) := by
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
          levFn t (fun w => (𝓜.base.phiLet w α kb.1 kb.2).re) tt w - f kb tt w) t).trans ?_
      have hterm : ∀ kb ∈ range (Nz + 1) ×ˢ range (Nv + 1),
          |lam Nv kb.2| * Real.sqrt ((P.toTree hd).levelNormSq (fun tt w =>
            levFn t (fun w => (𝓜.base.phiLet w α kb.1 kb.2).re) tt w - f kb tt w) t) ≤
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


/-- At `Adm = admAll`: the v2 readout gives M1's `CoefRead`. -/
theorem coefRead_of_readout_v2 (d : ℕ) (hd : 2 ≤ d) {m : ℕ} (Qd : Quadrature d m) (R : ℕ)
    (h : ReadoutHyp2On d hd Qd R admAll) : CoefRead d hd Qd R :=
  coefRead_of_coefReadOn_all d hd Qd R (coefReadOn_of_readout_v2 d hd Qd R admAll h)

/-- At `Adm = admCard` (`ReadoutHyp2`, the dischargeable form, A5 V4): the card-restricted `CoefRead`. -/
theorem coefReadCard_of_readout_v2 (d : ℕ) (hd : 2 ≤ d) {m : ℕ} (Qd : Quadrature d m) (R : ℕ)
    (h : ReadoutHyp2 d hd Qd R) : CoefReadOn d hd Qd R admCard :=
  coefReadOn_of_readout_v2 d hd Qd R admCard h

/-- The paired form, for every instance clause. -/
theorem v6CoefReadOn_of_v6ReadoutHyp2On (d : ℕ) (hd : 2 ≤ d) {m : ℕ} (Qd : Quadrature d m)
    (Adm : ℕ → ℕ → Prop) (h : V6ReadoutHyp2On d hd Qd Adm) : V6CoefReadOn d hd Qd Adm := by
  obtain ⟨cZ, CZ, hcZ, h⟩ := h
  exact ⟨cZ, CZ, hcZ, fun δ hδ => (h δ hδ).imp fun R hR =>
    ⟨hR.1, coefReadOn_of_readout_v2 d hd Qd R Adm hR.2⟩⟩

/-- **Composition with M1** (`m1_approxHypT_paired`): (I2), (V9) and the paired (V6) + v2 readout
hypothesis (no instance clause) give `ApproxHypT`. -/
theorem approxHypT_of_m2_v2 (d : ℕ) (hd : 2 ≤ d) {m : ℕ} (Qd : Quadrature d m)
    (hI2 : I2Hyp d Qd) (hV9 : V9Hyp d hd) (hV6R : V6ReadoutHyp2On d hd Qd admAll) :
    ApproxHypT d hd :=
  m1_approxHypT_paired d hd Qd hI2 hV9
    (v6CoefRead_of_v6CoefReadOn_all d hd Qd (v6CoefReadOn_of_v6ReadoutHyp2On d hd Qd admAll hV6R))

/-- **Consistency with v1**: the v1 composition is recovered through v2. -/
theorem approxHypT_of_m2_via_v2 (d : ℕ) (hd : 2 ≤ d) {m : ℕ} (Qd : Quadrature d m)
    (hI2 : I2Hyp d Qd) (hV9 : V9Hyp d hd) (hV6R : V6ReadoutHyp d hd Qd) : ApproxHypT d hd :=
  approxHypT_of_m2_v2 d hd Qd hI2 hV9 (v6ReadoutHyp2On_of_v6ReadoutHyp d hd Qd admAll hV6R)

end CritFPTAS.AH

namespace CritFPTAS

/-- **Accuracy of the estimator from (I2), (V9) and (V6) + ReadoutHyp v2 (milestone M2 v2)** (the
statement of `proposition_accuracy_of_m2`, `PropositionM2.lean`, with the v2 readout hypothesis). -/
theorem proposition_accuracy_of_m2_v2 {d : ℕ} (hd : 2 ≤ d) {m : ℕ} (Qd : AH.Quadrature d m)
    (hI2 : AH.I2Hyp d Qd) (hV9 : AH.V9Hyp d hd) (hV6R : AH.V6ReadoutHyp2On d hd Qd AH.admAll) :
    ∃ (r : ℕ) (tab : LocalTable d r) (tabsF : TableCon d) (c : AlgConsts)
      (contactInt : ContactIntProcT d) (compress : CompressProcT d),
      ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
        (nbl : V → List V) (hnbl : ∀ v u, u ∈ nbl v ↔ G.Adj v u) (hnodup : ∀ v, (nbl v).Nodup)
        (hdeg : ∀ v, (nbl v).length ≤ d + 1) (order : List V), (∀ v, v ∈ order) → order.Nodup →
        ∀ ε : ℚ, 0 < ε → ε ≤ 1 →
        |((fptasEstT c tabsF (dampRound (d := d)) compress (LOT.linOracleMin (d := d)) contactInt
            G nbl hnbl hnodup hdeg order ε : ℚ) : ℝ) / Z G (lamc d) Finset.univ - 1| ≤ ε :=
  proposition_accuracy_of_approxHypT_all hd (AH.approxHypT_of_m2_v2 d hd Qd hI2 hV9 hV6R)

end CritFPTAS
