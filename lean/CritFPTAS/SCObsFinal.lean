import CritFPTAS.SCObsDefsPlan
import CritFPTAS.SCObsBasic
import Mathlib.Analysis.MeanInequalitiesPow
import CritFPTAS.SCObsN_done
import CritFPTAS.SCObsN_lr_conj
import CritFPTAS.SCObsN_lr_taylor
import CritFPTAS.SCObsN_lr_means
import CritFPTAS.SCObsN_lr_foc
import CritFPTAS.SCObsN_lr_jump
import CritFPTAS.SCObsN_o4_pin
import CritFPTAS.SCObsN_o4_khas
import CritFPTAS.SCObsN_o4_inj
import CritFPTAS.SCObsN_o4_slots
import CritFPTAS.SCObsN_o4_schur
import CritFPTAS.SCObsN_o4_core
import CritFPTAS.SCObsN_o4_first
import CritFPTAS.SCObsN_o4_sq
import CritFPTAS.SCObsN_o4_q
import CritFPTAS.SCObsN_eRep_le
import CritFPTAS.SCObsN_L0_le
import CritFPTAS.SCObsN_obs_O3_sup
import CritFPTAS.SCObsN_obs_O3_sum
import CritFPTAS.SCObsN_o2_sel
import CritFPTAS.SCObsN_o2_rem
import CritFPTAS.SCObsN_o2_J
import CritFPTAS.SCObsN_obs_O4
import CritFPTAS.SCObsN_qObs_riemann
import CritFPTAS.SCObsN_lr_V0
import CritFPTAS.SCObsN_lr_step

/-!
# SC-OBS (obligation `scobs`): assembly (`SCObsFinal.lean`)

Design report: `formalization/reports/SCOBS-design.md` (§11.5 plan, §13 assembly log). Source:
`proof/observations.md`.

Generated from `scratch/scobs/plan/SCObsFinal.draft.lean` (planner, `gen_plan.py`). This file

* restates the 14 sub-node statements of `SCObsSubNodes.lean` (propositions `<Name>Stmt` of the
  sorry-free `SCObsDefsPlan.lean`) and proves each from its node file `N.<node>` applied to the
  restated `may_assume` entries, in topological order;
* restates the 16 node statements of `SCObsNodes.lean` **verbatim** and proves each from
  `N.<node>` (the five round-0 proofs come from `SCObsN_done.lean`);
* restates the seven targets of `SCObs.lean` (`obs_O2`, `kObs_le`, `obs_lr`, `obs_lr_inst`,
  `obsF_le`, `obs_O1_exp`, `obs_O1`) with statements **and** proofs verbatim.

The node-free lemmas of `SCObs.lean` (`eRep_nonneg`, …, `gronwall_rec_lt`) come verbatim from
`SCObsBasic.lean`. It imports no template (`SCObsNodes`, `SCObsSubNodes`, `SCObs`), so all
statements here are `sorry`-free exactly when all node files are. Frozen identity (text and
elaborated types) is checked in `scratch/scobs/asm/` (report §13).
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace CritFPTAS.SCObs

open Finset SimpleGraph Walks SCGreen SCClock Filter Topology

/-! ## Sub-nodes (restated) -/

/-- **LR-CONJ** (observations.md §3): "On the box the conjugate at `i` has strong convexity at
least `2C/w_i` … Its derivative is the inverse of `x↦θw_i(x³+B_ix)`, whose slope on the inverse
image is at most `w_i(3θ^{1/3}h_0^{2/3}+θB_i)`." -/
theorem lr_conj : LrConjStmt :=
  N.lr_conj

/-- **LR-TAYLOR** (observations.md §3): "For any `h'` in the box the covariance estimate bounds the
log moment above its tangent by half the sum of the analogous differences for the conjugates." -/
theorem lr_taylor : LrTaylorStmt :=
  N.lr_taylor

/-- **LR-MEANS** (observations.md §3): "For a fixed `h` the conditional exponential moment in
`L_t(h)` is a martingale … For the remaining jump increments use `p_z(t,0)L_t^+(h)=p_z(t,h)V_t`." -/
theorem lr_means : LrMeansStmt :=
  N.lr_means

/-- **LR-FOC** (observations.md §3): "The derivatives at the right and left endpoints are strictly
above one and below minus one respectively. By (O4) the maximizing field is unique and interior. It
satisfies `h_i=θw_i(x_i³+B_ix_i)`, `x_i=𝔼_{t,h}X_i`." (Uniqueness is not claimed.) -/
theorem lr_foc : LrFocStmt :=
  N.lr_foc lr_conj

/-- **LR-JUMP** (observations.md §3): "Maximizing the right side over unrestricted `h'` gives
`log(V_t^+/L_t^+(h)) ≤ ½Σ_i(φ_i(x_i+2u_i)−φ_i(x_i)−2u_ih_i)`." -/
theorem lr_jump : LrJumpStmt :=
  N.lr_jump lr_conj lr_taylor

/-- **O4-PIN** (observations.md §2): "`u_i^z(t,h)` for the change of the tilted spin mean at `i` on
observing an occupation at `z`"; clocks.md §2: "The ordered path formula gives each contribution at
length `l>0` as the parent variance times the signed product of the successive child
occupancies." -/
theorem o4_pin : O4PinStmt :=
  N.o4_pin

/-- **O4-KHAS** (observations.md §2): "Under the stopped bare walk the sum of `w` has a bounded
small exponential moment by the restart argument and the hypothesis on `Gw`." -/
theorem o4_khas : O4KhasStmt :=
  N.o4_khas

/-- **O4-INJ** (report §4.3): the descents of the ordered-deletion tree are simple paths
("its node set injects into simple paths"); observations.md §2 uses this for "the hypothesis on
`Gw`" and for "Hölder against the nominal mass to `z`". -/
theorem o4_inj : O4InjStmt :=
  N.o4_inj

/-- **O4-SLOTS** (observations.md §2: "Use the ordered recursion from (C5)"): ordered paths of
`SCGen.opaths` are the live slot words of the ordered-deletion tree. -/
theorem o4_slots : O4SlotsStmt :=
  N.o4_slots

/-- **O4-SCHUR** (observations.md §2): "The covariance bound now follows from symmetry and the Schur
test with test vector `√w` on the positive coordinates." -/
theorem o4_schur : O4SchurStmt :=
  N.o4_schur o4_pin

/-- **O4-CORE** (observations.md §2): "By (C5), for some `a>2` the `a`-powers of the capped factors,
divided by `d`, form a substochastic transition from every noninitial row … The maximum of the
capped products has a bounded moment of any order less than `a` … Hölder gives a bounded moment of
the maximum actual product at some order `a'>2` for small enough `h_0`." -/
theorem o4_core : O4CoreStmt :=
  N.o4_core o4_khas o4_inj

/-- **O4-FIRST** (observations.md §2): "For the first bound of (O4) expand the influence starting at
`z` … Integrate the maximal remaining product times the sum of `w` along the bare walk, bounded by
Hölder." -/
theorem o4_first : O4FirstStmt :=
  N.o4_first o4_pin o4_slots o4_core o4_khas o4_inj

/-- **O4-SQ** (observations.md §2): "For the second bound instead expand from `i` and omit the last
angular factor … Hölder against the nominal mass to `z` gives the square bound, since
`2(1−1/p_*)=1+1/b`." -/
theorem o4_sq : O4SqStmt :=
  N.o4_sq o4_pin o4_slots o4_core o4_inj

/-- **O4-Q** (observations.md §2): "To prove the last bound, the conditional covariance divided by
`√p_z(t,h)` has a positive majorant `C Σ_{γ:i→z} d^{-|γ|}W_γ` on positive lengths … Take `q_i` to be
the square of the sum of the square roots of the right sides." -/
theorem o4_q : O4QStmt :=
  N.o4_q o4_pin o4_slots o4_core o4_inj

/-! ## v0 nodes (restated verbatim) -/

/-- **Boundedness of `e`** (observations.md §1, last line: "use the first estimate in (O3) and
boundedness of `e(v)`"; preamble: "the initial segment to index `a` is followed by a simple cycle.
Bound by twice the sum of `d^{-a} G_a` applied to the cycle weight and use the splice and (C1)").
May assume: none (root: `green_cycle_bound`, `green_square_sum`). -/
theorem eRep_le {d : ℕ} (hd : 2 ≤ d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {V : Type} [Fintype V] [DecidableEq V] (H : SimpleGraph V)
      [DecidableRel H.Adj], (∀ v, H.degree v ≤ d + 1) → ∀ v, eRep H d v ≤ C :=
  N.eRep_le hd

/-- **Boundedness of `L^0`** (observations.md preamble, `L_v^0 = Σ_{x∈B_v} d^{-2 dist_H(v,x)}`: at
most `(d+1)d^{l-1}` vertices at distance `l`). May assume: none. -/
theorem L0_le {d : ℕ} (hd : 2 ≤ d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {V : Type} [Fintype V] [DecidableEq V] (H : SimpleGraph V)
      [DecidableRel H.Adj], (∀ v, H.degree v ≤ d + 1) → ∀ (D : Finset V) (v : V),
        L0 H d D v ≤ C :=
  N.L0_le hd

/-- **(O3), first estimate** (observations.md §1): "`sup_z R(z)^2 ≤ C e(v)` … Indeed each square
is bounded by the sum of weights of pairs of **distinct** paths to the given endpoint … For a
distinct pair keep their common initial segment to its last vertex `u`, say at depth `a`. Follow
the first path from `u` until its first further vertex `w` on the second path. Return from `w` to
`u` backwards on the second path. The resulting route is a first repeat … At a fixed `z` the total
cost of the tails and the choice of cut is bounded by `Σ_w G(w,z)^2 ≤ C`."
May assume: none (root: `Walks.green_square_sum` = (C1)). -/
theorem obs_O3_sup {d : ℕ} (hd : 2 ≤ d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {V : Type} [Fintype V] [DecidableEq V] (H : SimpleGraph V)
      [DecidableRel H.Adj], (∀ v, H.degree v ≤ d + 1) → ∀ v z : V,
        remW H d v z ^ 2 ≤ C * eRep H d v :=
  N.obs_O3_sup hd

/-- **(O3), second estimate** (observations.md §1): "`Σ_z R_{≤m}(z)^2 ≤ C m e(v)` (`m ≥ 1`) … When
summing over all `z` and using lengths at most `m`, each of at most `2m` cuts costs at most
`Σ_z G(w,z)^2 ≤ C`." May assume: none (root: `Walks.green_square_sum`). -/
theorem obs_O3_sum {d : ℕ} (hd : 2 ≤ d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {V : Type} [Fintype V] [DecidableEq V] (H : SimpleGraph V)
      [DecidableRel H.Adj], (∀ v, H.degree v ≤ d + 1) → ∀ (v : V) (m : ℕ), 1 ≤ m →
        ∑ z, remLe H d m v z ^ 2 ≤ C * m * eRep H d v :=
  N.obs_O3_sum hd

/-- **Split of `K_v`** into the selected routes and the remaining paths (observations.md §1: "the
required contribution to (O2)" of the selected routes, and "The resulting norm for the remaining
paths"): `M_k = M_k^sel + M_k^rem`, Minkowski for `N_k` (a weighted `ℓ^{1+b}` norm) and
`(x+y)^{1+1/b} ≤ 2^{1/b}(x^{1+1/b} + y^{1+1/b})`. May assume: none. -/
theorem kObs_le_split {V : Type} [Fintype V] [DecidableEq V] (H : SimpleGraph V)
    [DecidableRel H.Adj] (d : ℕ) (D : Finset V) {b : ℝ} (hb : 0 < b) (v : V) :
    Kobs H d D b v ≤ 2 ^ (1 / b) * (KSel H d D b v + KRem H d D b v) :=
  N.kObs_le_split H d D hb v

/-- **(O2), selected routes** (observations.md §1): "At each reachable site select the route in
the chosen tree. The contribution of selected routes to the sum of `(1+b)`-powers of endpoint
masses is at most `C Σ_{z∈B_v} d^{-(1+b)dist_H(v,z)}`, by grouping according to the first visit and
counting subsequent steps. Raise to `2/b`, sum the geometric dyadic factors at the appropriate
powers, and use monotonicity of sequence norms to get the required contribution to (O2)."
May assume: none. -/
theorem o2_sel {d : ℕ} (hd : 2 ≤ d) {b : ℝ} (hb : 2 < b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {V : Type} [Fintype V] [DecidableEq V] (H : SimpleGraph V)
      [DecidableRel H.Adj], (∀ v, H.degree v ≤ d + 1) → ∀ (D : Finset V) (v : V),
        KSel H d D b v ^ 2 ≤ C * L0 H d D v ^ (1 + 1 / b) :=
  N.o2_sel hd hb

/-- **(O2), remaining paths** (observations.md §1, the `U`/`V` decomposition with repair P-J2
`max_z U(z) ≤ Cℓd^{-ℓ/4}`): "For the remaining paths fix a dyadic length block `[ℓ,2ℓ)` … Average
over every cut at an integer index in `[ℓ/4,ℓ/2]` … `N_k(V)^{1+b} ≤ C(e(v)/ℓ)^{b/2}`,
`N_k(U)^{1+b} ≤ C(ℓ/k)e(v)^{b/2}d^{-ℓ/4}` … The resulting norm for the remaining paths is at most
`C(e(v)/k)^{b/(2+2b)}`. Taking power `1+1/b` and summing over dyadic `k` costs at most
`C√e(v)`, proving the claim for `K_v`." The two (O3) estimates at the vertex `v` are hypotheses
(constant `C₃`, fixed before the graph). May assume: none beyond its hypotheses (root:
`Walks.green_square_sum`). -/
theorem o2_rem {d : ℕ} (hd : 2 ≤ d) {b C₃ : ℝ} (hb : 2 < b) (hC₃ : 0 ≤ C₃) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {V : Type} [Fintype V] [DecidableEq V] (H : SimpleGraph V)
      [DecidableRel H.Adj], (∀ v, H.degree v ≤ d + 1) → ∀ (D : Finset V) (v : V),
        (∀ z, remW H d v z ^ 2 ≤ C₃ * eRep H d v) →
        (∀ m : ℕ, 1 ≤ m → ∑ z, remLe H d m v z ^ 2 ≤ C₃ * m * eRep H d v) →
        KRem H d D b v ^ 2 ≤ C * eRep H d v :=
  N.o2_rem hd hb hC₃

/-- **(O2), the `J_v` part** (observations.md §1): "For `J_v` use the first estimate in (O3) and
boundedness of `e(v)`." (`G(v,z) = d^{-dist(v,z)} + R(z)`; the nearest `D`-vertex on a shortest path
is a first visit, so `d^{-2dist(v,z)} ≤ L_v^0` for `z ∈ D`.) May assume: none beyond its hypotheses. -/
theorem o2_J {d : ℕ} (hd : 2 ≤ d) {b C₃ Ce : ℝ} (hb : 2 < b) (hC₃ : 0 ≤ C₃) (hCe : 0 ≤ Ce) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {V : Type} [Fintype V] [DecidableEq V] (H : SimpleGraph V)
      [DecidableRel H.Adj], (∀ v, H.degree v ≤ d + 1) → ∀ (D : Finset V) (v : V),
        (∀ z, remW H d v z ^ 2 ≤ C₃ * eRep H d v) → eRep H d v ≤ Ce →
        Jobs H d D b v ^ 2 ≤ C * (eRep H d v + L0 H d D v ^ (1 + 1 / b)) :=
  N.o2_J hd hb hC₃ hCe

/-- **(O4)** (observations.md §2), the four bounds at every available set, time and tilt, with one
fixed `b > 2`: "Run independent rate-one exponential clocks only at occupied sites in `D` … On the
available graph, after deleting the announcing sites and their neighbors, the activities are
multiplied by `exp(−t1_D)`. We may additionally multiply by `e^{h_i}` with `|h_i| ≤ h_0 w_i` …
We claim `sup_z Σ_i w_i|u_i^z(t,h)| + ‖diag(√w)C_{t,h}diag(√w)‖_op ≤ C`, `|u_i^z(t,h)|² ≤ CJ_i`
(`z∈D`), `Σ_{z∈D} p_z(t,h)|u_i^z(t,h)|² ≤ q_i(t)` … The bounds will hold for an appropriate fixed
`b>2` in §1." The deterministic `q_i` is `qObs` ("Take `q_i` to be the square of the sum of the
square roots of the right sides"); its integral bound is `qObs_riemann`.
Proof plan (report §4.3): ordered recursion (ORDERED-PATH `op_cov`, sorry-free module
`SCGenOrdPath`), capped (C5) rows (`SCAng.hc_rows_row`, `c5t_common`), maximal moments
(`SCAng.angPower_hc_max`), Khas'minskii for `Σ w` along the stopped walk (reuse
`CriticalCounting.Walks.Prop31.Geom.expMoment_le`), Hölder, Schur test. May assume: none. -/
theorem obs_O4 {d : ℕ} (hd : 2 ≤ d) (C₀ : ℝ) :
    ∃ h₀ b C₁ c C₂ : ℝ, 0 < h₀ ∧ 2 < b ∧ 0 ≤ C₁ ∧ 0 < c ∧ 0 ≤ C₂ ∧
      ∀ {V : Type} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj],
        (∀ v, H.degree v ≤ d + 1) → ∀ (lam : V → ℝ), (∀ v, 0 ≤ lam v ∧ lam v ≤ lamc d) →
        ∀ (D : Finset V) (w : V → ℝ), (∀ i, 0 ≤ w i) →
        (∀ x, ∑ y, greenFn H d x y * w y ≤ C₀) →
          O4Bounds H lam D w h₀ C₁ (Jobs H d D b) (qObs H d D b C₂ c) :=
  N.obs_O4 o4_first o4_schur o4_sq o4_q hd C₀

/-- **`∫ q_i ≤ C K_i`, grid form** (observations.md §2, end: "On integration the kernel in the
cross terms is bounded by `C√(kk')/(k+k')`, with bounded row sums on dyadic scales. This proves
(O4)"). On the grid `t_k = −k log(1−ε)` the Riemann sum costs one extra `ε q_i(0)` (the summand is
decreasing and `t_{k+1} − t_k ≥ ε`). Pure real analysis; no graph hypothesis. May assume: none. -/
theorem qObs_riemann {c C₂ : ℝ} (hc : 0 < c) (hC₂ : 0 ≤ C₂) :
    ∃ C₃ : ℝ, 0 ≤ C₃ ∧ ∀ {V : Type} [Fintype V] [DecidableEq V] (H : SimpleGraph V)
      [DecidableRel H.Adj] (d : ℕ) (D : Finset V) (b : ℝ) (i : V) (ε : ℝ), 0 < ε → ε < 1 →
      ∀ K : ℕ, Qsum ε (qObs H d D b C₂ c) K i ≤
        C₃ * Kobs H d D b i + ε * qObs H d D b C₂ c i 0 :=
  N.qObs_riemann hc hC₂

/-- **Limit identification at `u = 0`** (observations.md §3, end: "In the limit the information
determines `σ_D`, and given these spins its remaining randomness is independent of the other
spins"): at `u = 0` exactly the configurations with `A = I ∩ D` survive, and the posterior with
`D ∖ A` at activity `0` is `π[· | σ_D]`. May assume: none. -/
theorem obsF_zero {V : Type} [Fintype V] [DecidableEq V] (H : SimpleGraph V)
    [DecidableRel H.Adj] (lam : V → ℝ) (hlam : ∀ v, 0 ≤ lam v) (D : Finset V) (w : V → ℝ)
    (c : ℝ) : obsF H lam D w c 0 = obsMoment H lam D w c :=
  N.obsF_zero H lam hlam D w c

/-- **Continuity at `u = 0`** (replaces "Apply Fatou's lemma": a finite sum of rational functions of
`u` whose denominators `Zw ≥ 1` do not vanish). May assume: none. -/
theorem obsF_cont {V : Type} [Fintype V] [DecidableEq V] (H : SimpleGraph V)
    [DecidableRel H.Adj] (lam : V → ℝ) (hlam : ∀ v, 0 ≤ lam v) (D : Finset V) (w : V → ℝ)
    (c : ℝ) : ContinuousWithinAt (fun u => obsF H lam D w c u) (Set.Ioo 0 1) 0 :=
  N.obsF_cont H lam hlam D w c

/-- **The record law is the static realization** at `u = (1−ε)^K` (SCCLOCK `margLaw_eq`,
`sum_recs_recW_mul`, `postE_eq_hcE`: given `σ = I`, each site of `I ∩ D` is announced by step `K`
independently with probability `1 − (1−ε)^K`, and the posterior is hard-core on `V − N[A]` at
`λ(1−ε)^K` on `D`). May assume: none. -/
theorem obsF_eq_rec {V : Type} [Fintype V] [DecidableEq V] (H : SimpleGraph V)
    [DecidableRel H.Adj] (lam : V → ℝ) (hlam : ∀ v, 0 ≤ lam v) (D : Finset V) (w : V → ℝ)
    (c ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (K : ℕ) :
    recMoment H lam D w c ε K = obsF H lam D w c ((1 - ε) ^ K) :=
  N.obsF_eq_rec H lam hlam D w c ε hε0 hε1 K

/-- **Initial value** (observations.md §3: "Initially the maximum is one at the zero field"; WJ
§3.3: "At `t = 0`, `V₀ = 1`, since `Λ₀(h) ≤ (C/2)Σh²/w ≤ φ*(h,0)`"). Uses the covariance bound of
(O4) at `T = V`, `t = 0` and the bound `B_i(0) ≤ A Q̄`. May assume: none beyond its hypotheses. -/
theorem lr_V0 {h₀ C₁ A Qb : ℝ} (hh₀ : 0 < h₀) (hC₁ : 0 ≤ C₁) (hA : 0 ≤ A) (hQb : 0 ≤ Qb) :
    ∃ θ₀ : ℝ, 0 < θ₀ ∧ ∀ θ : ℝ, 0 < θ → θ ≤ θ₀ →
      ∀ {V : Type} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
        (lam : V → ℝ) (D : Finset V) (w J : V → ℝ) (q : V → ℝ → ℝ),
        (∀ v, 0 ≤ lam v) → (∀ i, 0 ≤ w i) → (∀ i t, 0 ≤ q i t) →
        O4Bounds H lam D w h₀ C₁ J q →
        ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ K : ℕ, (∀ i, Qsum ε q K i ≤ Qb) →
          VO (clockOf H lam D ε) (pOcc H lam) w θ A h₀ q K ∅ 0 ≤ 1 :=
  N.lr_V0 lr_conj lr_taylor hh₀ hC₁ hA hQb

/-- **One step of the optimized likelihood ratio** (observations.md §3, jump and drift; discrete
form of SCCLOCK-design §§4.2, 9.6). "At the current maximizing field `h`, the gradient of
`log L_t^+` is `u` … `log(V_t^+/L_t^+(h)) ≤ ½Σ_i(φ_i(x_i+2u_i)−φ_i(x_i)−2u_ih_i) ≤
Cθ Σ_i w_i[(x_i²+B_i)u_i²+u_i⁴]` … For a fixed `h` the conditional exponential moment in `L_t(h)` is
a martingale … The penalty contributes `−½AθΣ_i w_i q_i(t) x_i²` … For the remaining jump
increments use `p_z(t,0)L_t^+(h)=p_z(t,h)V_t`. The drift of `V_t` divided by `V_t` is consequently
at most `CθΣ_i w_i q_i(t)(B_i(t)+J_i)`, where `A` exceeds twice the constant in the second term."
Discrete form: one step of the clock experiment from a record of positive probability, with the
remainder `C' ε^{4/3}` (report §4.4: the mismatch `|y−x|³ ≤ 4Aεq|x|` between the maximizers of the
penalties at `k` and `k+1` is the only source of a non-`O(ε²)` remainder). Constants: `A`, `θ₀`, `Cs`
depend only on `h₀, C₁, Q̄`; `C'`, `ε₀` may depend on the data, never on `ε` or `K`.
May assume: none beyond its hypotheses (planned sub-nodes, report §4.4). -/
theorem lr_step {h₀ C₁ Qb : ℝ} (hh₀ : 0 < h₀) (hC₁ : 0 ≤ C₁) (hQb : 0 ≤ Qb) :
    ∃ A θ₀ Cs : ℝ, 0 < A ∧ 0 < θ₀ ∧ 0 ≤ Cs ∧ ∀ θ : ℝ, 0 < θ → θ ≤ θ₀ →
      ∀ {V : Type} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
        (lam : V → ℝ) (D : Finset V) (w J : V → ℝ) (q : V → ℝ → ℝ) (qbar : ℝ),
        (∀ v, 0 ≤ lam v) → (∀ i, 0 ≤ w i) → (∀ i, 0 ≤ J i) → (∀ i t, 0 ≤ q i t) →
        (∀ i t, 0 ≤ t → q i t ≤ qbar) → O4Bounds H lam D w h₀ C₁ J q →
        ∃ C' ε₀ : ℝ, 0 ≤ C' ∧ 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → ∀ K : ℕ,
          (∀ i, Qsum ε q K i ≤ Qb) →
          ∀ k < K, ∀ r ∈ (clockOf H lam D ε).recs k, (clockOf H lam D ε).recordProb r ≠ 0 →
            ∑ N ∈ (clockOf H lam D ε).B.powerset, (clockOf H lam D ε).transProb (annSet r) k N *
                VO (clockOf H lam D ε) (pOcc H lam) w θ A h₀ q K (annSet (N :: r)) (k + 1) ≤
              Real.exp (stepExp A ε θ Cs C' w J q K k) *
                VO (clockOf H lam D ε) (pOcc H lam) w θ A h₀ q K (annSet r) k :=
  N.lr_step lr_conj lr_taylor lr_foc lr_jump lr_means hh₀ hC₁ hQb

/-- **Terminal bound** (observations.md §3: "Finally `V_t ≥ exp(Σ_i φ_i(E_t X_i,t))` by Jensen and
conjugacy, since the field in this conjugacy formula belongs to the box"): at the horizon the
penalty vanishes, `φ_i(x,K) = θw_i x⁴/4`, and the field `h_i = θ w_i x_i³` lies in the box when
`θ ≤ h₀`. May assume: none. -/
theorem lr_terminal {θ h₀ A : ℝ} (hθ : 0 < θ) (hθh : θ ≤ h₀) :
    ∀ {V : Type} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
      (lam : V → ℝ) (D : Finset V) (w : V → ℝ) (q : V → ℝ → ℝ),
      (∀ v, 0 ≤ lam v) → (∀ i, 0 ≤ w i) →
      ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1 → ∀ (K : ℕ) (S : Finset V), S ∈ indepSets H univ →
        Real.exp (θ / 4 * ∑ i, w i * |(clockOf H lam D ε).postMean S K i - pOcc H lam i| ^ 4) ≤
          VO (clockOf H lam D ε) (pOcc H lam) w θ A h₀ q K S K :=
  N.lr_terminal hθ hθh

/-! ## (O2) -/

/-- **(O2)** (observations.md §1): "We claim `K_v² + J_v² ≤ C_b(e(v) + (L_v^0)^{1+1/b})`", for
every fixed `b > 2`, with `C_b` fixed before the graph. Assembled from `kObs_le_split`, `o2_sel`,
`o2_rem`, `o2_J`, `obs_O3_sup`, `obs_O3_sum`, `eRep_le`. -/
theorem obs_O2 {d : ℕ} (hd : 2 ≤ d) {b : ℝ} (hb : 2 < b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {V : Type} [Fintype V] [DecidableEq V] (H : SimpleGraph V)
      [DecidableRel H.Adj], (∀ v, H.degree v ≤ d + 1) → ∀ (D : Finset V) (v : V),
        Kobs H d D b v ^ 2 + Jobs H d D b v ^ 2 ≤
          C * (eRep H d v + L0 H d D v ^ (1 + 1 / b)) := by
  obtain ⟨Ce, hCe0, hCe⟩ := eRep_le hd
  obtain ⟨C3a, hC3a0, hC3a⟩ := obs_O3_sup hd
  obtain ⟨C3b, hC3b0, hC3b⟩ := obs_O3_sum hd
  have hC₃ : 0 ≤ max C3a C3b := le_max_of_le_left hC3a0
  obtain ⟨Cs, hCs0, hCs⟩ := o2_sel hd hb
  obtain ⟨Cr, hCr0, hCr⟩ := o2_rem hd hb hC₃
  obtain ⟨CJ, hCJ0, hCJ⟩ := o2_J hd hb hC₃ hCe0
  set t : ℝ := (2 : ℝ) ^ (1 / b) with ht
  have ht0 : 0 ≤ t := Real.rpow_nonneg zero_le_two _
  refine ⟨2 * t ^ 2 * (Cs + Cr) + CJ,
    add_nonneg (mul_nonneg (mul_nonneg zero_le_two (sq_nonneg t)) (add_nonneg hCs0 hCr0)) hCJ0, ?_⟩
  intro V _ _ H _ hdeg D v
  have he0 := eRep_nonneg H d v
  have hLp : 0 ≤ L0 H d D v ^ (1 + 1 / b) := Real.rpow_nonneg (L0_nonneg H d D v) _
  have h3a : ∀ z, remW H d v z ^ 2 ≤ max C3a C3b * eRep H d v := fun z =>
    (hC3a H hdeg v z).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) he0)
  have h3b : ∀ m : ℕ, 1 ≤ m → ∑ z, remLe H d m v z ^ 2 ≤ max C3a C3b * m * eRep H d v :=
    fun m hm => (hC3b H hdeg v m hm).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Nat.cast_nonneg m)) he0)
  have hS := hCs H hdeg D v
  have hR := hCr H hdeg D v h3a h3b
  have hJ := hCJ H hdeg D v h3a (hCe H hdeg v)
  have hK := kObs_le_split H d D (by linarith : (0 : ℝ) < b) v
  have hK0 := Kobs_nonneg H d D b v
  have hKS0 := KSel_nonneg H d D b v
  have hKR0 := KRem_nonneg H d D b v
  have hsum2 : (KSel H d D b v + KRem H d D b v) ^ 2 ≤
      2 * (KSel H d D b v ^ 2 + KRem H d D b v ^ 2) := by
    nlinarith [sq_nonneg (KSel H d D b v - KRem H d D b v)]
  have hK2 : Kobs H d D b v ^ 2 ≤
      t ^ 2 * (2 * (Cs * L0 H d D v ^ (1 + 1 / b) + Cr * eRep H d v)) := by
    calc Kobs H d D b v ^ 2 ≤ (t * (KSel H d D b v + KRem H d D b v)) ^ 2 :=
          pow_le_pow_left₀ hK0 hK 2
      _ = t ^ 2 * (KSel H d D b v + KRem H d D b v) ^ 2 := by ring
      _ ≤ t ^ 2 * (2 * (KSel H d D b v ^ 2 + KRem H d D b v ^ 2)) :=
          mul_le_mul_of_nonneg_left hsum2 (by positivity)
      _ ≤ t ^ 2 * (2 * (Cs * L0 H d D v ^ (1 + 1 / b) + Cr * eRep H d v)) := by gcongr
  have e1 := mul_nonneg (mul_nonneg (sq_nonneg t) hCs0) he0
  have e2 := mul_nonneg (mul_nonneg (sq_nonneg t) hCr0) hLp
  nlinarith [hK2, hJ]

/-- **Boundedness of `K_v`** (from (O2), `eRep_le`, `L0_le`): used to bound the penalty
`B_i ≤ A Q̄` with `Q̄` fixed before `θ` ("The `B_i` are bounded by `CA`", observations.md §3). -/
theorem kObs_le {d : ℕ} (hd : 2 ≤ d) {b : ℝ} (hb : 2 < b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {V : Type} [Fintype V] [DecidableEq V] (H : SimpleGraph V)
      [DecidableRel H.Adj], (∀ v, H.degree v ≤ d + 1) → ∀ (D : Finset V) (v : V),
        Kobs H d D b v ≤ C := by
  obtain ⟨C2, hC20, hC2⟩ := obs_O2 hd hb
  obtain ⟨Ce, hCe0, hCe⟩ := eRep_le hd
  obtain ⟨CL, hCL0, hCL⟩ := L0_le hd
  refine ⟨1 + C2 * (Ce + CL ^ (1 + 1 / b)), by positivity, ?_⟩
  intro V _ _ H _ hdeg D v
  have h := hC2 H hdeg D v
  have hJ2 := sq_nonneg (Jobs H d D b v)
  have hL : L0 H d D v ^ (1 + 1 / b) ≤ CL ^ (1 + 1 / b) :=
    Real.rpow_le_rpow (L0_nonneg H d D v) (hCL H hdeg D v) (by positivity)
  have hE : eRep H d v + L0 H d D v ^ (1 + 1 / b) ≤ Ce + CL ^ (1 + 1 / b) :=
    add_le_add (hCe H hdeg v) hL
  have h3 : C2 * (eRep H d v + L0 H d D v ^ (1 + 1 / b)) ≤ C2 * (Ce + CL ^ (1 + 1 / b)) :=
    mul_le_mul_of_nonneg_left hE hC20
  nlinarith [sq_nonneg (Kobs H d D b v - 1)]

/-! ## The optimized likelihood ratio -/

/-- **The discrete optimized likelihood ratio** (observations.md §3), assembled from `lr_V0`,
`lr_step`, `lr_terminal` (nodes), `lr_sum` and `gronwall_rec_lt`. For abstract deterministic
`q ≥ 0` and `J ≥ 0` satisfying the bounds of (O4) (`O4Bounds`): after `K` steps of the clock
experiment, `E exp((θ/4) Σ_i w_i |E_K σ_i − p_i|^4) ≤ exp(C Σ_i w_i (Q_i² + J_i Q_i) + O(ε^{1/3}))`
with `Q_i = Σ_{k<K} ε q_i(t_k)`, the remainder uniform in `K` up to the factor `Kε + 1`. -/
theorem obs_lr {h₀ C₁ Qb : ℝ} (hh₀ : 0 < h₀) (hC₁ : 0 ≤ C₁) (hQb : 0 ≤ Qb) :
    ∃ θ C : ℝ, 0 < θ ∧ 0 ≤ C ∧
      ∀ {V : Type} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
        (lam : V → ℝ) (D : Finset V) (w J : V → ℝ) (q : V → ℝ → ℝ) (qbar : ℝ),
        (∀ v, 0 ≤ lam v) → (∀ i, 0 ≤ w i) → (∀ i, 0 ≤ J i) → (∀ i t, 0 ≤ q i t) →
        (∀ i t, 0 ≤ t → q i t ≤ qbar) → O4Bounds H lam D w h₀ C₁ J q →
        ∃ C' ε₀ : ℝ, 0 ≤ C' ∧ 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → ∀ K : ℕ,
          (∀ i, Qsum ε q K i ≤ Qb) →
          recMoment H lam D w (θ / 4) ε K ≤
            Real.exp (C * ∑ i, w i * (Qsum ε q K i ^ 2 + J i * Qsum ε q K i) +
              C' * ((K : ℝ) * ε + 1) * ε ^ ((1 : ℝ) / 3)) := by
  obtain ⟨A, θ₁, Cs, hA, hθ₁, hCs, hstep⟩ := lr_step hh₀ hC₁ hQb
  obtain ⟨θ₂, hθ₂, hV0⟩ := lr_V0 hh₀ hC₁ hA.le hQb
  set θ := min (min θ₁ θ₂) h₀ with hθdef
  have hθ0 : 0 < θ := lt_min (lt_min hθ₁ hθ₂) hh₀
  have hθ1 : θ ≤ θ₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hθ2 : θ ≤ θ₂ := (min_le_left _ _).trans (min_le_right _ _)
  have hθh : θ ≤ h₀ := min_le_right _ _
  refine ⟨θ, θ * Cs * max A 1, hθ0,
    mul_nonneg (mul_nonneg hθ0.le hCs) (le_max_of_le_right zero_le_one), ?_⟩
  intro V _ _ H _ lam D w J q qbar hlam hw hJ hq hqbar hO4
  obtain ⟨C', ε₀, hC'0, hε₀, hst⟩ := hstep θ hθ0 hθ1 H lam D w J q qbar hlam hw hJ hq hqbar hO4
  refine ⟨C', min ε₀ (1 / 2), hC'0, lt_min hε₀ (by norm_num), ?_⟩
  intro ε hε hεle K hQ
  have hεε₀ : ε ≤ ε₀ := hεle.trans (min_le_left _ _)
  have hε1 : ε < 1 := lt_of_le_of_lt (hεle.trans (min_le_right _ _)) (by norm_num)
  have hMv : (clockOf H lam D ε).Valid := ⟨hlam, hε.le, hε1.le⟩
  set F : List (Finset V) → ℝ := fun r =>
    VO (clockOf H lam D ε) (pOcc H lam) w θ A h₀ q K (annSet r) r.length with hF
  -- terminal step
  have h1 : recMoment H lam D w (θ / 4) ε K ≤
      ∑ r ∈ (clockOf H lam D ε).recs K, (clockOf H lam D ε).recordProb r * F r := by
    unfold recMoment
    refine sum_le_sum fun r hr => ?_
    by_cases h0 : (clockOf H lam D ε).recordProb r = 0
    · simp [h0]
    · refine mul_le_mul_of_nonneg_left ?_ (ClockData.recordProb_nonneg hMv r)
      have hlen := ClockData.length_of_mem_recs hr
      have hval := (ClockData.annSet_valid hMv h0).1
      simp only [hF, hlen]
      exact lr_terminal hθ0 hθh H lam D w q hlam hw ε hε.le hε1.le K (annSet r) hval
  -- discrete Grönwall
  have h2 := gronwall_rec_lt hMv F (fun k => Real.exp (stepExp A ε θ Cs C' w J q K k))
    (fun k => (Real.exp_pos _).le) K (by
      intro k hk r hr h0
      have hlen := ClockData.length_of_mem_recs hr
      have := hst ε hε hεε₀ K hQ k hk r hr h0
      simp only [hF, List.length_cons, hlen]
      exact this)
  have hF0 : F [] = VO (clockOf H lam D ε) (pOcc H lam) w θ A h₀ q K ∅ 0 := rfl
  have h3 : F [] ≤ 1 := by
    rw [hF0]; exact hV0 θ hθ0 hθ2 H lam D w J q hlam hw hq hO4 ε hε hε1 K hQ
  have hprod : ∏ k ∈ range K, Real.exp (stepExp A ε θ Cs C' w J q K k) =
      Real.exp (∑ k ∈ range K, stepExp A ε θ Cs C' w J q K k) := (Real.exp_sum _ _).symm
  have hsum := lr_sum w J q C' K hw hq hA.le hε.le hθ0.le hCs
  -- the final exponent
  have hQ0 : ∀ i, 0 ≤ Qsum ε q K i := fun i => sum_nonneg fun k _ => mul_nonneg hε.le (hq i _)
  have hterm : θ * Cs * ∑ i, w i * (A * Qsum ε q K i ^ 2 + J i * Qsum ε q K i) ≤
      θ * Cs * max A 1 * ∑ i, w i * (Qsum ε q K i ^ 2 + J i * Qsum ε q K i) := by
    have hin : ∑ i, w i * (A * Qsum ε q K i ^ 2 + J i * Qsum ε q K i) ≤
        max A 1 * ∑ i, w i * (Qsum ε q K i ^ 2 + J i * Qsum ε q K i) := by
      rw [mul_sum]
      refine sum_le_sum fun i _ => ?_
      have hA1 : A ≤ max A 1 := le_max_left _ _
      have h11 : (1 : ℝ) ≤ max A 1 := le_max_right _ _
      have hq2 := sq_nonneg (Qsum ε q K i)
      have hJQ := mul_nonneg (hJ i) (hQ0 i)
      have h1 : A * Qsum ε q K i ^ 2 + J i * Qsum ε q K i ≤
          max A 1 * (Qsum ε q K i ^ 2 + J i * Qsum ε q K i) := by
        nlinarith [mul_le_mul_of_nonneg_right hA1 hq2, mul_le_mul_of_nonneg_right h11 hJQ]
      calc w i * (A * Qsum ε q K i ^ 2 + J i * Qsum ε q K i)
          ≤ w i * (max A 1 * (Qsum ε q K i ^ 2 + J i * Qsum ε q K i)) :=
            mul_le_mul_of_nonneg_left h1 (hw i)
        _ = max A 1 * (w i * (Qsum ε q K i ^ 2 + J i * Qsum ε q K i)) := by ring
    calc θ * Cs * ∑ i, w i * (A * Qsum ε q K i ^ 2 + J i * Qsum ε q K i)
        ≤ θ * Cs * (max A 1 * ∑ i, w i * (Qsum ε q K i ^ 2 + J i * Qsum ε q K i)) :=
          mul_le_mul_of_nonneg_left hin (mul_nonneg hθ0.le hCs)
      _ = θ * Cs * max A 1 * ∑ i, w i * (Qsum ε q K i ^ 2 + J i * Qsum ε q K i) := by ring
  have hrem : C' * K * ε ^ ((4 : ℝ) / 3) ≤ C' * ((K : ℝ) * ε + 1) * ε ^ ((1 : ℝ) / 3) := by
    have e43 : ε ^ ((4 : ℝ) / 3) = ε * ε ^ ((1 : ℝ) / 3) := by
      rw [show (4 : ℝ) / 3 = 1 + 1 / 3 by norm_num, Real.rpow_add hε, Real.rpow_one]
    rw [e43]
    have hp : 0 ≤ ε ^ ((1 : ℝ) / 3) := Real.rpow_nonneg hε.le _
    have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
    nlinarith [mul_nonneg hC'0 hp]
  calc recMoment H lam D w (θ / 4) ε K
      ≤ ∑ r ∈ (clockOf H lam D ε).recs K, (clockOf H lam D ε).recordProb r * F r := h1
    _ ≤ (∏ k ∈ range K, Real.exp (stepExp A ε θ Cs C' w J q K k)) * F [] := h2
    _ ≤ (∏ k ∈ range K, Real.exp (stepExp A ε θ Cs C' w J q K k)) * 1 :=
        mul_le_mul_of_nonneg_left h3 (prod_nonneg fun k _ => (Real.exp_pos _).le)
    _ = Real.exp (∑ k ∈ range K, stepExp A ε θ Cs C' w J q K k) := by rw [mul_one, hprod]
    _ ≤ Real.exp (θ * Cs * max A 1 * ∑ i, w i * (Qsum ε q K i ^ 2 + J i * Qsum ε q K i) +
          C' * ((K : ℝ) * ε + 1) * ε ^ ((1 : ℝ) / 3)) := by
        rw [Real.exp_le_exp]
        linarith

/-- **The likelihood-ratio bound with (O4) plugged in**: constants `c = θ/4`, `b`, `C` depend only
on `d, C₀`; the remainder constant `C'` and `ε₀` may depend on the data. Assembled from `obs_O4`,
`qObs_riemann`, `kObs_le`, `obs_lr`. -/
theorem obs_lr_inst {d : ℕ} (hd : 2 ≤ d) (C₀ : ℝ) :
    ∃ c b C : ℝ, 0 < c ∧ 2 < b ∧ 0 ≤ C ∧
      ∀ {V : Type} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj],
        (∀ v, H.degree v ≤ d + 1) → ∀ (lam : V → ℝ), (∀ v, 0 ≤ lam v ∧ lam v ≤ lamc d) →
        ∀ (D : Finset V) (w : V → ℝ), (∀ i, 0 ≤ w i) →
        (∀ x, ∑ y, greenFn H d x y * w y ≤ C₀) →
        ∃ C' ε₀ : ℝ, 0 ≤ C' ∧ 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → ∀ K : ℕ,
          recMoment H lam D w c ε K ≤
            Real.exp (C * ∑ i, w i * (Kobs H d D b i ^ 2 + Jobs H d D b i ^ 2) +
              C' * ((K : ℝ) * ε + 1) * ε ^ ((1 : ℝ) / 3)) := by
  obtain ⟨h₀, b, C₁, c₄, C₂, hh₀, hb, hC₁, hc₄, hC₂, hO4⟩ := obs_O4 hd C₀
  obtain ⟨C₃, hC₃, hRie⟩ := qObs_riemann hc₄ hC₂
  obtain ⟨CK, hCK, hKle⟩ := kObs_le hd hb
  have hQb : (0 : ℝ) ≤ C₃ * CK + 1 := by positivity
  obtain ⟨θ, C, hθ, hC, hlr⟩ := obs_lr hh₀ hC₁ hQb
  have hC₄ : (0 : ℝ) ≤ 3 * (C₃ ^ 2 + 1) := by positivity
  refine ⟨θ / 4, b, C * (3 * (C₃ ^ 2 + 1)), by linarith, hb, mul_nonneg hC hC₄, ?_⟩
  intro V _ _ H _ hdeg lam hlam D w hw hGw
  have hq0 : ∀ i t, 0 ≤ qObs H d D b C₂ c₄ i t := fun i t => qObs_nonneg H d D b C₂ c₄ i t
  have hρq : ∀ i, qObs H d D b C₂ c₄ i 0 ≤ ∑ j, qObs H d D b C₂ c₄ j 0 := fun i =>
    single_le_sum (f := fun j => qObs H d D b C₂ c₄ j 0) (fun j _ => hq0 j 0) (mem_univ i)
  have hqb0 : 0 ≤ ∑ j, qObs H d D b C₂ c₄ j 0 := sum_nonneg fun j _ => hq0 j 0
  have hqb : ∀ i t, 0 ≤ t → qObs H d D b C₂ c₄ i t ≤ ∑ j, qObs H d D b C₂ c₄ j 0 :=
    fun i t ht => (qObs_le_zero H d D b hC₂ hc₄.le i ht).trans (hρq i)
  have hJ0 : ∀ i, 0 ≤ Jobs H d D b i := fun i => Jobs_nonneg H d D b i
  have hlam0 : ∀ v, 0 ≤ lam v := fun v => (hlam v).1
  obtain ⟨C', ε₀, hC'0, hε₀, hmain⟩ :=
    hlr H lam D w (Jobs H d D b) (qObs H d D b C₂ c₄) (∑ j, qObs H d D b C₂ c₄ j 0) hlam0 hw
      hJ0 hq0 hqb (hO4 H hdeg lam hlam D w hw hGw)
  have hS0 : 0 ≤ ∑ i, w i * (2 * qObs H d D b C₂ c₄ i 0 ^ 2 +
      Jobs H d D b i * qObs H d D b C₂ c₄ i 0) := sum_nonneg fun i _ =>
    mul_nonneg (hw i) (add_nonneg (by positivity) (mul_nonneg (hJ0 i) (hq0 i 0)))
  have hden : 0 < 1 / ((∑ j, qObs H d D b C₂ c₄ j 0) + 1) := div_pos one_pos (by linarith)
  refine ⟨C * ∑ i, w i * (2 * qObs H d D b C₂ c₄ i 0 ^ 2 +
      Jobs H d D b i * qObs H d D b C₂ c₄ i 0) + C',
    min ε₀ (min (1 / 2) (1 / ((∑ j, qObs H d D b C₂ c₄ j 0) + 1))),
    add_nonneg (mul_nonneg hC hS0) hC'0, lt_min hε₀ (lt_min (by norm_num) hden), ?_⟩
  intro ε hε hεle K
  have hεε₀ : ε ≤ ε₀ := hεle.trans (min_le_left _ _)
  have hε1 : ε < 1 :=
    lt_of_le_of_lt (hεle.trans ((min_le_right _ _).trans (min_le_left _ _))) (by norm_num)
  have hεq : ε * ∑ j, qObs H d D b C₂ c₄ j 0 ≤ 1 := by
    have h := hεle.trans ((min_le_right _ _).trans (min_le_right _ _))
    have hpos : 0 < (∑ j, qObs H d D b C₂ c₄ j 0) + 1 := by linarith
    rw [le_div_iff₀ hpos] at h
    nlinarith
  -- the Riemann bound and the bound on `Q`
  have hQle : ∀ i, Qsum ε (qObs H d D b C₂ c₄) K i ≤
      C₃ * Kobs H d D b i + ε * qObs H d D b C₂ c₄ i 0 := fun i =>
    hRie H d D b i ε hε hε1 K
  have hQ0 : ∀ i, 0 ≤ Qsum ε (qObs H d D b C₂ c₄) K i := fun i =>
    sum_nonneg fun k _ => mul_nonneg hε.le (hq0 i _)
  have hQb' : ∀ i, Qsum ε (qObs H d D b C₂ c₄) K i ≤ C₃ * CK + 1 := by
    intro i
    have hK := hKle H hdeg D i
    have h1 : C₃ * Kobs H d D b i ≤ C₃ * CK := mul_le_mul_of_nonneg_left hK hC₃
    have h2 : ε * qObs H d D b C₂ c₄ i 0 ≤ 1 :=
      (mul_le_mul_of_nonneg_left (hρq i) hε.le).trans hεq
    linarith [hQle i]
  have hlrK := hmain ε hε hεε₀ K hQb'
  -- `Q² + J Q ≤ C₄ (K² + J²) + ε (2ρ² + Jρ)`
  have hpt : ∀ i, Qsum ε (qObs H d D b C₂ c₄) K i ^ 2 +
      Jobs H d D b i * Qsum ε (qObs H d D b C₂ c₄) K i ≤
      3 * (C₃ ^ 2 + 1) * (Kobs H d D b i ^ 2 + Jobs H d D b i ^ 2) +
        ε * (2 * qObs H d D b C₂ c₄ i 0 ^ 2 + Jobs H d D b i * qObs H d D b C₂ c₄ i 0) := by
    intro i
    have hK0 := Kobs_nonneg H d D b i
    have hQa := hQle i
    have hQ0' := hQ0 i
    have hJi := hJ0 i
    have hρ0 := hq0 i 0
    have hsq : Qsum ε (qObs H d D b C₂ c₄) K i ^ 2 ≤
        (C₃ * Kobs H d D b i + ε * qObs H d D b C₂ c₄ i 0) ^ 2 := pow_le_pow_left₀ hQ0' hQa 2
    have hJQ : Jobs H d D b i * Qsum ε (qObs H d D b C₂ c₄) K i ≤
        Jobs H d D b i * (C₃ * Kobs H d D b i + ε * qObs H d D b C₂ c₄ i 0) :=
      mul_le_mul_of_nonneg_left hQa hJi
    have hε2 : ε * ε ≤ ε := by nlinarith
    nlinarith [sq_nonneg (C₃ * Kobs H d D b i - ε * qObs H d D b C₂ c₄ i 0),
      sq_nonneg (Jobs H d D b i - C₃ * Kobs H d D b i),
      mul_nonneg (sq_nonneg C₃) (sq_nonneg (Kobs H d D b i)),
      mul_nonneg (sq_nonneg C₃) (sq_nonneg (Jobs H d D b i)), sq_nonneg (Jobs H d D b i),
      mul_le_mul_of_nonneg_right hε2 (sq_nonneg (qObs H d D b C₂ c₄ i 0)),
      sq_nonneg (Kobs H d D b i)]
  have hsum : ∑ i, w i * (Qsum ε (qObs H d D b C₂ c₄) K i ^ 2 +
      Jobs H d D b i * Qsum ε (qObs H d D b C₂ c₄) K i) ≤
      3 * (C₃ ^ 2 + 1) * ∑ i, w i * (Kobs H d D b i ^ 2 + Jobs H d D b i ^ 2) +
        ε * ∑ i, w i * (2 * qObs H d D b C₂ c₄ i 0 ^ 2 +
          Jobs H d D b i * qObs H d D b C₂ c₄ i 0) := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    have := mul_le_mul_of_nonneg_left (hpt i) (hw i)
    nlinarith [this]
  have hεp : ε ≤ ((K : ℝ) * ε + 1) * ε ^ ((1 : ℝ) / 3) := by
    have h1 : ε ≤ ε ^ ((1 : ℝ) / 3) := by
      have := Real.rpow_le_rpow_of_exponent_ge hε hε1.le (by norm_num : (1 : ℝ) / 3 ≤ 1)
      rwa [Real.rpow_one] at this
    have hp : 0 ≤ ε ^ ((1 : ℝ) / 3) := Real.rpow_nonneg hε.le _
    have hK0 : (0 : ℝ) ≤ K * ε := mul_nonneg (Nat.cast_nonneg K) hε.le
    nlinarith
  refine hlrK.trans (Real.exp_le_exp.mpr ?_)
  have hCS := mul_le_mul_of_nonneg_left hsum hC
  have hS' := mul_le_mul_of_nonneg_left hεp (mul_nonneg hC hS0)
  nlinarith [hCS, hS']

/-- **The static realization is bounded for every `u ∈ (0,1)`**: the record law at step size
`ε_j = 1 − u^{1/j}` after `j` steps is the static law at `u` (`obsF_eq_rec`, `gridT_hit`), and the
remainder vanishes as `j → ∞` at fixed `u` (CLOCK-DISCRETE LIM). -/
theorem obsF_le {d : ℕ} (hd : 2 ≤ d) (C₀ : ℝ) :
    ∃ c b C : ℝ, 0 < c ∧ 2 < b ∧ 0 ≤ C ∧
      ∀ {V : Type} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj],
        (∀ v, H.degree v ≤ d + 1) → ∀ (lam : V → ℝ), (∀ v, 0 ≤ lam v ∧ lam v ≤ lamc d) →
        ∀ (D : Finset V) (w : V → ℝ), (∀ i, 0 ≤ w i) →
        (∀ x, ∑ y, greenFn H d x y * w y ≤ C₀) →
        ∀ u ∈ Set.Ioo (0 : ℝ) 1, obsF H lam D w c u ≤
          Real.exp (C * ∑ i, w i * (Kobs H d D b i ^ 2 + Jobs H d D b i ^ 2)) := by
  obtain ⟨c, b, C, hc, hb, hC, hmain⟩ := obs_lr_inst hd C₀
  refine ⟨c, b, C, hc, hb, hC, ?_⟩
  intro V _ _ H _ hdeg lam hlam D w hw hGw u hu
  obtain ⟨C', ε₀, hC'0, hε₀, hb'⟩ := hmain H hdeg lam hlam D w hw hGw
  have hτ0 : 0 < -Real.log u := neg_pos.mpr (Real.log_neg hu.1 hu.2)
  -- the bound at the grid-hitting step sizes `ε_j = 1 − e^{−τ/j}`, `τ = −log u`
  have key : ∀ j : ℕ, 1 ≤ j → 1 - Real.exp (-(-Real.log u / j)) < ε₀ →
      obsF H lam D w c u ≤ Real.exp (C * ∑ i, w i * (Kobs H d D b i ^ 2 + Jobs H d D b i ^ 2) +
        C' * (-Real.log u + 1) * (1 - Real.exp (-(-Real.log u / j))) ^ ((1 : ℝ) / 3)) := by
    intro j hj1 hj
    have hjpos : 0 < j := hj1
    have hjR : (0 : ℝ) < j := by exact_mod_cast hjpos
    obtain ⟨hgt, he0, hej, he1⟩ := gridT_hit hτ0.le hjpos
    have hepos : 0 < 1 - Real.exp (-(-Real.log u / j)) := by
      have : Real.exp (-(-Real.log u / j)) < 1 := by
        have h := Real.exp_lt_exp.mpr (neg_neg_of_pos (div_pos hτ0 hjR))
        rwa [Real.exp_zero] at h
      linarith
    have hpow : (1 - (1 - Real.exp (-(-Real.log u / j)))) ^ j = u := by
      rw [one_sub_pow_eq_exp_gridT he1 j, hgt, neg_neg, Real.exp_log hu.1]
    have hje : (j : ℝ) * (1 - Real.exp (-(-Real.log u / j))) ≤ -Real.log u := by
      have := mul_le_mul_of_nonneg_left hej hjR.le
      rwa [mul_div_cancel₀ (-Real.log u) hjR.ne'] at this
    have hrec := obsF_eq_rec H lam (fun v => (hlam v).1) D w c
      (1 - Real.exp (-(-Real.log u / j))) he0 he1.le j
    rw [hpow] at hrec
    rw [← hrec]
    refine (hb' _ hepos hj.le j).trans (Real.exp_le_exp.mpr ?_)
    have hp : 0 ≤ (1 - Real.exp (-(-Real.log u / j))) ^ ((1 : ℝ) / 3) := Real.rpow_nonneg he0 _
    have hm := mul_le_mul_of_nonneg_left hje (mul_nonneg hC'0 hp)
    nlinarith [hm]
  have hlim := tendsto_gridHit (-Real.log u)
  have hev : ∀ᶠ j : ℕ in atTop, obsF H lam D w c u ≤
      Real.exp (C * ∑ i, w i * (Kobs H d D b i ^ 2 + Jobs H d D b i ^ 2) +
        C' * (-Real.log u + 1) * (1 - Real.exp (-(-Real.log u / j))) ^ ((1 : ℝ) / 3)) := by
    have h1 : ∀ᶠ j : ℕ in atTop, 1 - Real.exp (-(-Real.log u / j)) < ε₀ :=
      (tendsto_order.1 hlim).2 ε₀ hε₀
    filter_upwards [h1, eventually_ge_atTop 1] with j hj hj1
    exact key j hj1 hj
  -- the limit `j → ∞`
  have hr : Tendsto (fun j : ℕ => (1 - Real.exp (-(-Real.log u / j))) ^ ((1 : ℝ) / 3)) atTop
      (𝓝 0) := by
    have hc0 := (Real.continuousAt_rpow_const 0 ((1 : ℝ) / 3) (Or.inr (by norm_num))).tendsto
    rw [Real.zero_rpow (by norm_num)] at hc0
    exact hc0.comp hlim
  have h2 : Tendsto (fun j : ℕ => C * ∑ i, w i * (Kobs H d D b i ^ 2 + Jobs H d D b i ^ 2) +
      C' * (-Real.log u + 1) * (1 - Real.exp (-(-Real.log u / j))) ^ ((1 : ℝ) / 3)) atTop
      (𝓝 (C * ∑ i, w i * (Kobs H d D b i ^ 2 + Jobs H d D b i ^ 2))) := by
    simpa using (tendsto_const_nhds
      (x := C * ∑ i, w i * (Kobs H d D b i ^ 2 + Jobs H d D b i ^ 2))).add
        (hr.const_mul (C' * (-Real.log u + 1)))
  exact ge_of_tendsto ((Real.continuous_exp.tendsto _).comp h2) hev

/-! ## (O1) -/

/-- **(O1), exponential form** (observations.md preamble; the form arms.md (A4) consumes):
constants `c, C, η > 0` depending only on `d, C₀`; for every graph of maximum degree `≤ d+1`,
activities in `[0, λ_c]`, every `D` and every `w ≥ 0` with `‖G w‖_∞ ≤ C₀`,
`E_π exp(c Σ_i w_i |π[σ_i|σ_D] − p_i|^4) ≤ exp(C Σ_i w_i (e(i) + (L_i^0)^{1+η}))`.
Assembled from `obsF_le`, `obsF_cont`, `obsF_zero`, `obs_O2` (with `η = 1/b`). -/
theorem obs_O1_exp {d : ℕ} (hd : 2 ≤ d) (C₀ : ℝ) :
    ∃ c C η : ℝ, 0 < c ∧ 0 < C ∧ 0 < η ∧
      ∀ {V : Type} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj],
        (∀ v, H.degree v ≤ d + 1) → ∀ (lam : V → ℝ), (∀ v, 0 ≤ lam v ∧ lam v ≤ lamc d) →
        ∀ (D : Finset V) (w : V → ℝ), (∀ i, 0 ≤ w i) →
        (∀ x, ∑ y, greenFn H d x y * w y ≤ C₀) →
          obsMoment H lam D w c ≤
            Real.exp (C * ∑ i, w i * (eRep H d i + L0 H d D i ^ (1 + η))) := by
  obtain ⟨c, b, C, hc, hb, hC, hF⟩ := obsF_le hd C₀
  obtain ⟨C2, hC20, hC2⟩ := obs_O2 hd hb
  refine ⟨c, C * C2 + 1, 1 / b, hc, by positivity, by
    have : (0 : ℝ) < b := by linarith
    positivity, ?_⟩
  intro V _ _ H _ hdeg lam hlam D w hw hGw
  have hlam0 : ∀ v, 0 ≤ lam v := fun v => (hlam v).1
  have h0 : obsF H lam D w c 0 ≤
      Real.exp (C * ∑ i, w i * (Kobs H d D b i ^ 2 + Jobs H d D b i ^ 2)) := by
    have hcl : (0 : ℝ) ∈ closure (Set.Ioo (0 : ℝ) 1) := by
      rw [closure_Ioo zero_ne_one]; exact ⟨le_rfl, zero_le_one⟩
    exact ContinuousWithinAt.closure_le hcl (obsF_cont H lam hlam0 D w c)
      continuousWithinAt_const (fun u hu => hF H hdeg lam hlam D w hw hGw u hu)
  rw [← obsF_zero H lam hlam0 D w c]
  refine h0.trans (Real.exp_le_exp.mpr ?_)
  have hE0 : 0 ≤ ∑ i, w i * (eRep H d i + L0 H d D i ^ (1 + 1 / b)) :=
    sum_nonneg fun i _ => mul_nonneg (hw i)
      (add_nonneg (eRep_nonneg H d i) (Real.rpow_nonneg (L0_nonneg H d D i) _))
  have hKJ : ∑ i, w i * (Kobs H d D b i ^ 2 + Jobs H d D b i ^ 2) ≤
      C2 * ∑ i, w i * (eRep H d i + L0 H d D i ^ (1 + 1 / b)) := by
    rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    have := mul_le_mul_of_nonneg_left (hC2 H hdeg D i) (hw i)
    linarith
  have := mul_le_mul_of_nonneg_left hKJ hC
  nlinarith

/-- **(O1)** (observations.md preamble), source form: "We prove for constants `c, C, η > 0`
depending only on `d, C_0`, `log E_π exp(c Σ_i w_i |π[σ_i|σ_D]−p_i|^4) ≤ C Σ_i w_i(e(i) +
(L_i^0)^{1+η})`." -/
theorem obs_O1 {d : ℕ} (hd : 2 ≤ d) (C₀ : ℝ) :
    ∃ c C η : ℝ, 0 < c ∧ 0 < C ∧ 0 < η ∧
      ∀ {V : Type} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj],
        (∀ v, H.degree v ≤ d + 1) → ∀ (lam : V → ℝ), (∀ v, 0 ≤ lam v ∧ lam v ≤ lamc d) →
        ∀ (D : Finset V) (w : V → ℝ), (∀ i, 0 ≤ w i) →
        (∀ x, ∑ y, greenFn H d x y * w y ≤ C₀) →
          Real.log (obsMoment H lam D w c) ≤
            C * ∑ i, w i * (eRep H d i + L0 H d D i ^ (1 + η)) := by
  obtain ⟨c, C, η, hc, hC, hη, h⟩ := obs_O1_exp hd C₀
  refine ⟨c, C, η, hc, hC, hη, ?_⟩
  intro V _ _ H _ hdeg lam hlam D w hw hGw
  rw [Real.log_le_iff_le_exp (obsMoment_pos H (fun v => (hlam v).1) D w c)]
  exact h H hdeg lam hlam D w hw hGw

end CritFPTAS.SCObs
