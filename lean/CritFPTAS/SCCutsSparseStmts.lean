import CritFPTAS.SCCutsSparseDefs

/-!
# CUTS-SPARSE (obligation `sccutssparse`): the frozen statements as propositions (sorry-free)

Every frozen node and target of CUTS-SPARSE (`proof/cuts.md` §4) is a `Prop` here, with its source
quotation. The node skeleton `SCCutsSparseNodes.lean` states `theorem X … : XStmt d := sorry`, with
its `may_assume` inputs as explicit hypotheses typed by these props; the assembly
`SCCutsSparse.lean` proves the targets from the nodes (the real assemblies are in
`SCCutsSparseAsm.lean`). Design log `reports/SCCUTSSPARSE-design.md`. The consumer CUTS-P2 imports
**this** module (sorry-free) and takes `SparseP2Stmt d` as an explicit hypothesis
(`LOCAL_WORKFLOW.md` §4c).

## Interface hypotheses (upstream, frozen; used only as hypotheses of nodes and assemblies)

* SC-LARGE (`frozen/sclarge/SCLargeDefs.lean`, sha256 `bb1d5f2d…`): `SCLarge.RegNetStmt d`
  (REG-NET, merge M-8), `SCLarge.LgL2Stmt d` ((L2)).
* CUTS-PRE v1 (`frozen/sccutspre/SCCutsPreStmts.lean`, sha256 `f6a23d61…`):
  `SCCutsPre.P4Stmt d`, `P4ChargeStmt d`, `P6Stmt d`, `P7Stmt d`, `P9NormStmt d`, `P9ColStmt d`,
  `CutMarkovStmt d`, `P1ProfileStmt d`.

Root theorems are used directly (proved): POSITIVE `SCPositive.pos_pot`, `pos_f6_case1_final`
((F7), (F6) case 1); SC-GEN `SCGen.dart_energy_inc` (DART-ENERGY, M-7); TRANSPORT-A
`SCTransport.q2_unit`, `v_bundle`, `v0_bundle`; SC-HEAT `SCHeat.h10`, `heat_H1`, `h12_flip`
(named in node hints).

## Targets

`P16Stmt`, `P17Stmt`, `P18Stmt`, `P19Stmt`, `P20Stmt`, `Q44Stmt` (the `Q_i` part of §4.4) and the
export **`SparseP2Stmt`** ((P2) on the rows excluded from (P11), cuts.md:268).
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset

namespace CritFPTAS.SCCutsSparse

/-! ## (P16) -/

/-- **[P16] A one-sided angular inequality** (target = node; cuts.md:165–171): "Let `F(y)` be an
angular tree update of arity `d` with child angles `y`, vacancy padding and fixed parent activity at
most critical. There are `b>2, c>0, K>0` such that, with `Ψ(u)=e^{Ku}−1`, at each `y` there are
nonnegative `α_i(y)` satisfying `d^{b−1}Σ_iα_i^b≤1`, `Ψ(a)+cΨ(a)^3≤Σ_iα_i(y)Ψ(|y_i−y'_i|)`,
`a=|F(y)−F(y')|` simultaneously at all `y'` in the bounded input box." The update is the angle map
`SCRP.angA λ` on `Fin d` (a vacant slot has angle `0`), the parent activity `λ ∈ [0, λ_c]`, the
input box `[0, arsinh √λ_c]^d` (`am_A0 d`, the largest angle of an occupancy `≤ λ_c/(1+λ_c)`). -/
def P16Stmt (d : ℕ) : Prop :=
  ∃ b c K : ℝ, 2 < b ∧ 0 < c ∧ 0 < K ∧
    ∀ lam : ℝ, 0 ≤ lam → lam ≤ lamc d → ∀ y : Fin d → ℝ, (∀ i, 0 ≤ y i ∧ y i ≤ am_A0 d) →
      ∃ α : Fin d → ℝ, (∀ i, 0 ≤ α i) ∧ (d : ℝ) ^ (b - 1) * ∑ i, α i ^ b ≤ 1 ∧
        ∀ y' : Fin d → ℝ, (∀ i, 0 ≤ y' i ∧ y' i ≤ am_A0 d) →
          psiK K |SCRP.angA lam y - SCRP.angA lam y'| +
              c * psiK K |SCRP.angA lam y - SCRP.angA lam y'| ^ 3 ≤
            ∑ i, α i * psiK K |y i - y' i|

/-! ## (P17) -/

/-- **[P17-MSG] Messages on the balls are dominated by one dart solution** (node; cuts.md:195–205,
215): "Delete pinned sites and neighbors of occupied pins, with activities set to zero. The queried
occupied pins themselves cost their pin probabilities. In the other messages let `d_{az}` be the
expectation of `Ψ` of the absolute angle change on a directed branch inside its ball. On deletion
charge a constant times the deletion probability. Else apply (P16) with the original angles on the
fixed side, then Hölder and Jensen, to bound `d_{az}+cd_{az}^3≤h_z+(d^{−1}Σ_{w≠a,w∼z}d_{zw}^q)^{1/q}`,
`h_z=CΣ_{v∈N[z]}H_v`, `q=b/(b−1)<2` … Fixed border data have zero displacement. All directed
displacements are dominated by a common solution on the graph `u+cu^3=h+(Nu^q)^{1/q}` where `N` is
the substochastic nonreversing walk without padding on darts and `h` is lifted to heads. Iterate
monotonically from zero, bounded by a sufficiently large constant, and compare by induction on tree
height. … A query at the root or its neighbor uses a bounded final update and a local sum of `h` and
`f`." For every envelope `H ∈ [0,1]^V` there is one bounded dart supersolution `u`
(`SCGen.IsDartSuper`, source `h = hEnv C H`) such that on every full ball of radius `s ≥ 1` the
optimal pin bound `pinSup` is at most `C` times the local sum of `H` and `f = SCGen.incMax u` within
distance two of the root. The constants `q, c, U, C` come before the graph. -/
def P17MsgStmt (d : ℕ) : Prop :=
  ∃ q c U C : ℝ, 1 < q ∧ q < 2 ∧ 0 < c ∧ 0 ≤ U ∧ 0 ≤ C ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) → ∀ H : V → ℝ, (∀ z, 0 ≤ H z ∧ H z ≤ 1) →
        ∃ u : V → V → ℝ, (∀ x y, G.Adj x y → 0 ≤ u x y ∧ u x y ≤ U) ∧
          SCGen.IsDartSuper G d q c (hEnv G C H) u ∧
          ∀ (a x : V) (s : ℕ), G.Adj a x → 1 ≤ s → SCCutsPre.FullBall G d x s →
            pinSup G d H a x s ≤ C * ∑ z ∈ nb2 G x, (H z + SCGen.incMax G u z)

/-- **[P17-ENERGY] The energy of the dart solution near `A`** (node; cuts.md:207–215): "Multiply
`u^q−Nu^q+c'u^{q+2}≤Chu^{q−1}` by `u^{2−q}` and sum. … Hence `f(z)=max_{e incident to z}u_e`, zero
at isolated sites, has `𝓔(f)+Σ_zf(z)^4≤CΣ_zh_zf(z)`. Apply (Q2) on `A` and its bounded
enlargement, using edge differences for the extra layers. Cauchy–Schwarz and absorption show
`Σ_{z in the enlargement}f(z)^2≤C(Θ+‖H‖_2^2)`." For every bounded dart supersolution with source
`hEnv C_h H`, `H ∈ [0,1]` supported on `A ∪ N(A)`; the enlargement is `N[N[A]]`. (DART-ENERGY =
root `SCGen.dart_energy_inc`; (Q2) = root `SCTransport.q2_unit`.) -/
def P17EnergyStmt (d : ℕ) : Prop :=
  ∀ q c U Ch Kt : ℝ, 1 < q → q < 2 → 0 < c → 0 ≤ U → 0 ≤ Ch → 1 ≤ Kt → ∃ C : ℝ, 0 ≤ C ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) → ∀ (A : Finset V) (H : V → ℝ), (∀ z, 0 ≤ H z ∧ H z ≤ 1) →
        (∀ z, z ∉ nbSet G A → H z = 0) → ∀ u : V → V → ℝ,
          (∀ x y, G.Adj x y → 0 ≤ u x y ∧ u x y ≤ U) → SCGen.IsDartSuper G d q c (hEnv G Ch H) u →
            ∑ z ∈ nbSet G (nbSet G A), SCGen.incMax G u z ^ 2 ≤
              C * (SCTransport.thetaDy G d Kt A + ∑ z, H z ^ 2)

/-- **[P17] A deterministic bound for random pins** (target; cuts.md:190–194, restricted to full
regular balls, R-8): "At any assignment and in each of the balls for the rows, condition further on a
random collection of spins agreeing with the assignment. Denote the changed projection by
`M_i^{pin}`. Suppose the probability to pin a site is at most `H_z≤1` supported on `A` and its
neighbors. There are deterministic bounds `b_i^*` valid simultaneously for all assignments and all pin
laws with this envelope such that `E_pin|M_i−M_i^{pin}|≤b_i^*`, `Σ_i(b_i^*)^2≤C(Θ+‖H‖_2^2)`." With
`b_i^* = pinSup` (the optimal bound), `Θ = Θ_dy(K_t, A)`, rows on full balls of radius `s ≥ 1` at
roots in `A`, bounded multiplicity. -/
def P17Stmt (d : ℕ) : Prop :=
  ∀ (Kt : ℝ) (m : ℕ), 1 ≤ Kt → ∃ C : ℝ, 0 ≤ C ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) → ∀ (A : Finset V) (ι : Type) [Fintype ι] [DecidableEq ι]
        (B : BallRows V ι) (J : Finset ι),
        (∀ i ∈ J, G.Adj (B.a i) (B.x i) ∧ B.x i ∈ A ∧ 1 ≤ B.s i ∧
          SCCutsPre.FullBall G d (B.x i) (B.s i)) →
        (∀ z, (J.filter (fun i => B.x i = z)).card ≤ m) →
        ∀ H : V → ℝ, (∀ z, 0 ≤ H z ∧ H z ≤ 1) → (∀ z, z ∉ nbSet G A → H z = 0) →
          ∑ i ∈ J, pinSup G d H (B.a i) (B.x i) (B.s i) ^ 2 ≤
            C * (SCTransport.thetaDy G d Kt A + ∑ z, H z ^ 2)

/-! ## (P18) -/

/-- **[P18-SCALAR] The scalar test of `Y_i`** (node; cuts.md:225 "Use the centered observable `Y_i`
… start with the scalar test of `Y_i`, using the shifted linear estimate (F7) as for (L7)"): in the
critical law, for directed rows at roots in `A` with bounded multiplicity,
`log E_μ e^{Σ_iv_iY_i} ≤ C(Θ+‖v‖²)`. (Each row is split into two single-origin rows of POSITIVE,
`RowsKernel` allowing one kernel origin per row: the root at length `0` and the shifted predecessor
at length `0`; then (F6) case 1 and (F7), root `pos_f6_case1_final`, `pos_pot`.) -/
def P18ScalarStmt (d : ℕ) : Prop :=
  ∀ (Kt : ℝ) (m : ℕ), 1 ≤ Kt → ∃ C : ℝ, 0 ≤ C ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) → ∀ (A : Finset V) (ι : Type) [Fintype ι] [DecidableEq ι]
        (a x : ι → V) (J : Finset ι), (∀ i ∈ J, G.Adj (a i) (x i) ∧ x i ∈ A) →
        (∀ z, (J.filter (fun i => x i = z)).card ≤ m) → ∀ v : ι → ℝ,
          SCPositive.logMGF (SCCutsPre.muC G d)
              (fun σ => ∑ i ∈ J, v i * SCCutsPre.Yrow (SCCutsPre.muC G d) (a i) (x i) σ) ≤
            C * (SCTransport.thetaDy G d Kt A + ∑ i ∈ J, v i ^ 2)

/-- **[H10-BALL] (H10) on a pinned full ball, graph form** (node; heat.md (H10) as used at
cuts.md:232 "For the remaining difference condition on the pins and apply (H10) … The additional pins
only restrict available flips"): heat.md: "Let `M_i` be the conditional expectation of a bounded
linear root and neighbor observable `Y_i` given the exterior of a tree interior of depth at most `s`
about `z_i`. For `ν∝e^gμ`, with `Δg=0` at forced spins, (H1) implies
`|E_ν(Y_i−M_i)|^2≤C(1+s)Σ_{u interior}d^{−depth_i(u)}E_ν|Δ_ug|^2`." Here the law is the critical law
conditioned on arbitrary pinned spins (`pinLaw`, positive pinned mass), the tree interior is the full
ball of radius `s` at `x` (`ballInt`, depth = graph distance), `M_i` is the projection on the sphere
in the pinned law, `ν = tilt` of the pinned law by any `g`, and `Δ_u` is the flip difference of the
pinned law (zero at forced spins). (Root `SCHeat.h10`, tree form; the ball↔tree bridge and the
average over the exterior are the proof.) -/
def H10BallStmt (d : ℕ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj], (∀ v, G.degree v ≤ d + 1) → ∀ (a x : V) (s : ℕ), G.Adj a x → 2 ≤ s →
      SCCutsPre.FullBall G d x s → ∀ (S : Finset V) (σ0 : V → Bool),
        0 < pinMass (SCCutsPre.muC G d) S σ0 → ∀ g : (V → Bool) → ℝ,
          (SCCutsPre.Ex (SCProb.tilt (pinLaw (SCCutsPre.muC G d) S σ0) g)
              (fun τ => SCCutsPre.Yrow (SCCutsPre.muC G d) a x τ -
                SCCutsPre.condE (pinLaw (SCCutsPre.muC G d) S σ0) (SCLarge.sphere G x s)
                  (SCCutsPre.Yrow (SCCutsPre.muC G d) a x) τ)) ^ 2 ≤
            C * (1 + (s : ℝ)) * ∑ u ∈ ballInt G x s, ((d : ℝ)⁻¹) ^ G.dist x u *
              SCCutsPre.Ex (SCProb.tilt (pinLaw (SCCutsPre.muC G d) S σ0) g)
                (fun τ => SCCutsPre.flipDiff (pinLaw (SCCutsPre.muC G d) S σ0) g u τ ^ 2)

/-- **[P9-BALL] (P9) for the regular balls** (node; cuts.md:111 "The same proof applies when all the
leaves are at one common depth in the group comparable to `R`, using (H12) directly"; G3 S10 "(P9) is
needed only in its common-depth form"): on the ball rows grouped by `R ≤ s_i < 2R` (retained at
`R`), at every common assignment, `‖Γ_R‖_{2→2} ≤ CR^{−1/2}` with `Γ_{iy}=|Δ_yM_i^0|` (bilinear form,
as `SCCutsPre.P9NormStmt`). (From `P9NormStmt` at balance constant `1`: a full ball of radius `s` is
a cut with all leaves at depth `s`, boundary = sphere, leaf profile `(C₀, s)`; `CutMarkovStmt`.) -/
def P9BallStmt (d : ℕ) : Prop :=
  ∀ (Kt : ℝ) (m : ℕ), 0 < Kt → ∃ C : ℝ, 0 ≤ C ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) → ∀ (A : Finset V) (ι : Type) [Fintype ι] [DecidableEq ι]
        (B : BallRows V ι) (J : Finset ι), BallRowsOK G d Kt A m B J → ∀ R : ℕ, 1 ≤ R →
        ∀ (σ : V → Bool) (u : ι → ℝ) (v : V → ℝ),
          ∑ i ∈ J.filter (fun i => R ≤ B.s i ∧ B.s i < 2 * R), ∑ y,
              |u i| * |SCCutsPre.flipDiff (SCCutsPre.muC G d) (M0 G d (B.a i) (B.x i) (B.s i)) y σ| *
                |v y| ≤
            C / Real.sqrt R * Real.sqrt (∑ i ∈ J.filter (fun i => R ≤ B.s i ∧ B.s i < 2 * R), u i ^ 2) *
              Real.sqrt (∑ y, v y ^ 2)

/-- **[P18] Linear combinations with unrelated depths** (target; cuts.md:220–236, on the full regular
balls of (P20), R-8): "For any retained rows in the original law, including any fixed regular balls
with depth comparable to the group scale and at most the guaranteed regular radius, we have
`log E_μe^{Σ_iv_iM_i}≤C(Θ+‖v‖_2^2)`. Use the centered observable `Y_i`. … Replace `Y_i` by `M_i` one
dyadic group at a time, starting with the **largest** scale. At scale `R` interpolate the exponent
… Given the spins, pin the favored value … independently with probability `1−e^{−|a_z|}` … The
derivative of the log normalizer is the tilted mean of `v_R^⊤(M_R−Y_R)`. Replacing `M_R` there by
`M_R^{pin}` costs, over the entire interpolation, at most `Σ_i|v_i|b_i^*≤C(Θ+‖v‖_2^2)`, by (P17). For
the remaining difference condition on the pins and apply (H10) with the column sum bound in (P9). …
At the common assignment the gradient of `g` is bounded in Euclidean norm by
`CΣ_{S≥R}S^{−1/2}‖v_S‖` by (P9). … Sum over dyadic `R` to prove (P18)." With `M_i = M_i^0` (the
projection on the sphere of radius `s_i`), the critical law, `Θ = Θ_dy(K_t, A)`. -/
def P18Stmt (d : ℕ) : Prop :=
  ∀ (Kt : ℝ) (m : ℕ), 1 ≤ Kt → ∃ C : ℝ, 0 ≤ C ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) → ∀ (A : Finset V) (ι : Type) [Fintype ι] [DecidableEq ι]
        (B : BallRows V ι) (J : Finset ι), BallRowsOK G d Kt A m B J → ∀ v : ι → ℝ,
          SCPositive.logMGF (SCCutsPre.muC G d)
              (fun σ => ∑ i ∈ J, v i * M0 G d (B.a i) (B.x i) (B.s i) σ) ≤
            C * (SCTransport.thetaDy G d Kt A + ∑ i ∈ J, v i ^ 2)

/-! ## (P19) and the bias -/

/-- **[P19] Few sparse rows** (target; cuts.md:240–244): "For any fixed `b_0>0`, choosing `δ>0`
sufficiently small gives `Σ_Re^{−b_0R}N_R≤CB`, since `V(x_i)≥d^{−r_{x_i}}>d^{−2δR}`." Stated as
`Σ_{i sparse} e^{−b₀R_i} ≤ C(Σ_{v∈A}V₀(v) + Σ_iV_i)` over **all** rows violating (P11)
(`Σ_Re^{−b_0R}N_R = Σ_{i∈⋃J_R}e^{−b_0R_i}`; retention is not needed; `Σ_iV_i = ‖W‖₁`). `δ` is chosen
from `b₀` only (and every smaller `δ` works). -/
def P19Stmt (d : ℕ) : Prop :=
  ∀ b₀ : ℝ, 0 < b₀ → ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ → ∀ m : ℕ, ∃ C : ℝ, 0 ≤ C ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) → ∀ (A : Finset V) (ι : Type) [Fintype ι] [DecidableEq ι]
        (F : CutRows V d ι), (∀ i, F.x i ∈ A) → (∀ z, (univ.filter (fun i => F.x i = z)).card ≤ m) →
        (∀ i, 0 < F.Vi i) →
          ∑ i ∈ nonComp G d δ F, Real.exp (-(b₀ * (F.R i : ℝ))) ≤
            C * (∑ v ∈ A, SCCutsPre.V0c G d v + ∑ i, F.Vi i)

/-- **[BALL-BIAS] Exponentially small bias on the regular balls** (node; cuts.md:248 "All directed
descendants at distance at most `s/4` have exponentially small bias in `s` by (P6)–(P7) using
`V_0(x_i)≤Cd^{−R}`"): in the critical law, if `V₀(x) ≤ d·d^{−10s}` then every forward descendant dart
within `⌊s/4⌋` of `a → x` has `|s_{dart}−p| ≤ C_b e^{−κs}` (SC-LARGE `BiasOK` with `c_b = 1/4`), and
in particular `|s_{ax}−p| ≤ C_b e^{−κs}`. (From (P7) at horizon `J ≍ d^{cs}` and (P6) with (P4).) -/
def BallBiasStmt (d : ℕ) : Prop :=
  ∃ κ Cb : ℝ, 0 < κ ∧ 0 ≤ Cb ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) → ∀ (a x : V) (s : ℕ), G.Adj a x → 1 ≤ s →
        SCCutsPre.V0c G d x ≤ (d : ℝ) * ((d : ℝ)⁻¹) ^ (10 * s) →
          SCLarge.BiasOK G d (fun _ => lamc d) a x ⌊(1 / 4 : ℝ) * (s : ℝ)⌋₊
              (Cb * Real.exp (-(κ * s))) ∧
            |SCCutsPre.sRow (SCCutsPre.muC G d) a x - (d : ℝ)⁻¹| ≤ Cb * Real.exp (-(κ * s))

/-! ## (P20) -/

/-- **[P20] The regular-ball projections of the sparse rows** (target; cuts.md:244–248): "Take a full
regular ball at each such row of radius `s=⌊R/10⌋`, possible by (P4) with `V_0(x_i)≤V_i≤Cd^{−R}`. Its
projection of `Y_i` is `M_i^0`. We have `log E_μexp(cΣ_i(M_i^0)^2)≤CB`. In fact apply large §§5.1–5.4
to these regular forward predictions, with scales `s≍R`, unit weights, and (P18) instead of (L7). …
This gives (P20) on returning to `s_{ax}`, with the same bias cost." On all sparse rows
(`sparseSet`; the rows with bounded `R` are charged deterministically by (P19)). `δ` is fixed before
all other data, and every `δ ≤ δ₀` works. -/
def P20Stmt (d : ℕ) : Prop :=
  ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ → ∀ (K C m : ℕ) (Kt : ℝ), 1 ≤ Kt →
    ∃ c C' : ℝ, 0 < c ∧ 0 ≤ C' ∧
      ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        (∀ v, G.degree v ≤ d + 1) → ∀ (P : List V) (ι : Type) [Fintype ι] [DecidableEq ι]
          (F : CutRows V d ι), P2RowsOK G d (SCTransport.setA G P) K C m F →
          SCPositive.logMGF (SCCutsPre.muC G d)
              (fun σ => c * ∑ i ∈ sparseSet G d Kt δ (SCTransport.setA G P) F,
                M0 G d (F.a i) (F.x i) (ballRad (F.R i)) σ ^ 2) ≤
            C' * (zSp G d Kt P + ∑ i, F.Vi i)

/-! ## §4.4: the `Q_i` -/

/-- **[Q-GRAPH] The (H1) representation and the three group bounds for `Q_i`** (node; cuts.md:250–256):
"Now put `Q_i=M_i−M_i^0`, `D_R=Σ_{i∈J_R}Q_i^2`. By (H1) on the two interiors, `Q_i=Σ_zc_{iz}D_z^{hb}`
with the omission property, using superscript `hb` for the single-site heat-bath difference. With
`Γ^Q_{iz}=|Δ_zQ_i|`, in each group at each common assignment, `‖Γ^Q_R‖_{2→2}≤C/√R`,
`‖|c|_R‖_{2→2}≤C√R`, `Σ_{i∈J_R,z}|c_{iz}|Γ^Q_{iz}≤CN_Re^{−c_1R}`. The first bound uses (P9) twice.
For the second apply Cauchy–Schwarz on the levels and then over `O(R)` levels, using (H1) and the
column bound in (P9). The third follows by rowwise Cauchy–Schwarz because (H12) gives an
exponentially small squared row norm on leaves of depth at least `R/10−O(1)`, and (H1) gives a
bounded squared row norm over all levels." On a set `J` of retained rows of a (P2) family with balls
of radius `s_i = ⌊R_i/10⌋ ≥ 2` that are full; groups `k = log₂ n_i` (`R_i = 2^k`); `D^{hb} =
SCProb.hbRes μ`; the rate `c₁` depends on `d` only. The three bounds are required at every **feasible**
common assignment (`μσ > 0`; the tilt argument evaluates them only there, and the coefficients are
not controlled off the support). -/
def QGraphStmt (d : ℕ) : Prop :=
  ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ (K C m : ℕ) (Kt : ℝ), 1 ≤ Kt → ∃ C₁ C₂ C₃ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ 0 ≤ C₃ ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) → ∀ (A : Finset V) (ι : Type) [Fintype ι] [DecidableEq ι]
        (F : CutRows V d ι), P2RowsOK G d A K C m F → ∀ J : Finset ι,
        (∀ i ∈ J, SCCutsPre.Retained G d Kt A (F.R i) (F.x i) ∧ 2 ≤ ballRad (F.R i) ∧
          SCCutsPre.FullBall G d (F.x i) (ballRad (F.R i))) →
        ∃ c : ι → V → (V → Bool) → ℝ,
          (∀ i ∈ J, ∀ σ, 0 < SCCutsPre.muC G d σ →
            Qi G d F i σ = ∑ z, c i z σ * SCProb.hbRes (SCCutsPre.muC G d) z σ) ∧
          (∀ i z σ, c i z (SCProb.flipAt σ z) = c i z σ) ∧
          (∀ σ : V → Bool, 0 < SCCutsPre.muC G d σ → ∀ (k : ℕ) (u : ι → ℝ) (v : V → ℝ),
            ∑ i ∈ J.filter (fun i => Nat.log 2 (F.n i) = k), ∑ z,
                |u i| * |SCCutsPre.flipDiff (SCCutsPre.muC G d) (Qi G d F i) z σ| * |v z| ≤
              C₁ / Real.sqrt (2 ^ k) *
                Real.sqrt (∑ i ∈ J.filter (fun i => Nat.log 2 (F.n i) = k), u i ^ 2) *
                  Real.sqrt (∑ z, v z ^ 2)) ∧
          (∀ σ : V → Bool, 0 < SCCutsPre.muC G d σ → ∀ (k : ℕ) (u : ι → ℝ) (v : V → ℝ),
            ∑ i ∈ J.filter (fun i => Nat.log 2 (F.n i) = k), ∑ z, |u i| * |c i z σ| * |v z| ≤
              C₂ * Real.sqrt (2 ^ k) *
                Real.sqrt (∑ i ∈ J.filter (fun i => Nat.log 2 (F.n i) = k), u i ^ 2) *
                  Real.sqrt (∑ z, v z ^ 2)) ∧
          (∀ σ : V → Bool, 0 < SCCutsPre.muC G d σ → ∀ k : ℕ,
            ∑ i ∈ J.filter (fun i => Nat.log 2 (F.n i) = k), ∑ z,
                |c i z σ| * |SCCutsPre.flipDiff (SCCutsPre.muC G d) (Qi G d F i) z σ| ≤
              C₃ * ((J.filter (fun i => Nat.log 2 (F.n i) = k)).card : ℝ) *
                Real.exp (-(c₁ * 2 ^ k)))

/-- **[Q-TILT] The scale-ordered tilt** (node; generic, graph-free; cuts.md:258–268): "Use the tilt
`g=Σ_{S≥R}t_SD_S`, `0≤t_S≤t`, and denote expectations by `E_g`. The conditional identity after (P15)
and the last display give `E_gD_R≤CN_Re^{−c_1R}+C√(RE_gD_R)√(E_g‖Δg‖_2^2)`. Orient each feasible flip
from the higher `g` as in (P14), bounding each group contribution to the decrease by its positive
part. Thus the final square root is at most `CtΣ_{S≥R}S^{−1/2}(E_gD_S)^{1/2}`. Cauchy–Schwarz with
geometric weights, and absorption for small `t`, give `E_gD_R≤CN_Re^{−c_1R}+C_2t^2Σ_{S>R}(R/S)^{1/2}
E_gD_S`. Increase the coefficients from zero to `t` in decreasing order of scales, decreasing the
previously introduced coefficients at rate `C_2t^2(R/S)^{1/2}` per unit of increase at scale `R`.
Each remains at least `t/2` after its turn because the sum of the decreases is `O(t^3)`. The
derivative of the log normalizer is at most `CN_Re^{−c_1R}` during this step. Summing … proves the
quadratic moment bound for the `Q_i`'s." For any finite law with comparable flip ends, observables
`Q_i` with a heat-bath representation whose coefficients omit the tested spin, grouped by `k_i`
(`R = 2^k`), with the three group bounds of [Q-GRAPH] at every feasible assignment:
`log E_μ exp(t₀Σ_iQ_i^2) ≤ CΣ_ie^{−c₁2^{k_i}}` (`= CΣ_RN_Re^{−c₁R}`). -/
def QTiltStmt : Prop :=
  ∀ cr C₁ C₂ C₃ c₁ : ℝ, 0 < cr → 0 ≤ C₁ → 0 ≤ C₂ → 0 ≤ C₃ → 0 < c₁ →
    ∃ t₀ C : ℝ, 0 < t₀ ∧ 0 ≤ C ∧
      ∀ (Z : Type) [Fintype Z] [DecidableEq Z] (μ : (Z → Bool) → ℝ), (∀ σ, 0 ≤ μ σ) →
        ∑ σ, μ σ = 1 → SCCutsPre.FlipRatio cr μ →
        ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (J : Finset ι) (k : ι → ℕ)
          (Q : ι → (Z → Bool) → ℝ) (c : ι → Z → (Z → Bool) → ℝ),
          (∀ i ∈ J, ∀ σ, 0 < μ σ → Q i σ = ∑ z, c i z σ * SCProb.hbRes μ z σ) →
          (∀ i z σ, c i z (SCProb.flipAt σ z) = c i z σ) →
          (∀ σ : Z → Bool, 0 < μ σ → ∀ (m : ℕ) (u : ι → ℝ) (v : Z → ℝ),
            ∑ i ∈ J.filter (fun i => k i = m), ∑ z,
                |u i| * |SCCutsPre.flipDiff μ (Q i) z σ| * |v z| ≤
              C₁ / Real.sqrt (2 ^ m) * Real.sqrt (∑ i ∈ J.filter (fun i => k i = m), u i ^ 2) *
                Real.sqrt (∑ z, v z ^ 2)) →
          (∀ σ : Z → Bool, 0 < μ σ → ∀ (m : ℕ) (u : ι → ℝ) (v : Z → ℝ),
            ∑ i ∈ J.filter (fun i => k i = m), ∑ z, |u i| * |c i z σ| * |v z| ≤
              C₂ * Real.sqrt (2 ^ m) * Real.sqrt (∑ i ∈ J.filter (fun i => k i = m), u i ^ 2) *
                Real.sqrt (∑ z, v z ^ 2)) →
          (∀ σ : Z → Bool, 0 < μ σ → ∀ m : ℕ,
            ∑ i ∈ J.filter (fun i => k i = m), ∑ z,
                |c i z σ| * |SCCutsPre.flipDiff μ (Q i) z σ| ≤
              C₃ * ((J.filter (fun i => k i = m)).card : ℝ) * Real.exp (-(c₁ * 2 ^ m))) →
            SCPositive.logMGF μ (fun σ => t₀ * ∑ i ∈ J, Q i σ ^ 2) ≤
              C * ∑ i ∈ J, Real.exp (-(c₁ * 2 ^ k i))

/-- **[Q44] The quadratic moment bound for the `Q_i`** (target; cuts.md:250–268): "Summing and using
(P19) proves the quadratic moment bound for the `Q_i`'s." On all sparse rows, with the same
quantifier order as (P20). -/
def Q44Stmt (d : ℕ) : Prop :=
  ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ → ∀ (K C m : ℕ) (Kt : ℝ), 1 ≤ Kt →
    ∃ c C' : ℝ, 0 < c ∧ 0 ≤ C' ∧
      ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        (∀ v, G.degree v ≤ d + 1) → ∀ (P : List V) (ι : Type) [Fintype ι] [DecidableEq ι]
          (F : CutRows V d ι), P2RowsOK G d (SCTransport.setA G P) K C m F →
          SCPositive.logMGF (SCCutsPre.muC G d)
              (fun σ => c * ∑ i ∈ sparseSet G d Kt δ (SCTransport.setA G P) F, Qi G d F i σ ^ 2) ≤
            C' * (zSp G d Kt P + ∑ i, F.Vi i)

/-! ## The export: (P2) on the sparse rows -/

/-- **[SPARSE-P2] (P2) on the rows excluded from (P11)** (target; the export to CUTS-P2;
cuts.md:268): "Combine with (P20) by Cauchy–Schwarz. This proves (P2) on all the rows excluded from
(P11), independently of (P12)–(P13)." (P2) (cuts.md:20): "`log E_μexp(cΣ_i(M_i^2+F_i^2))≤C(Z(P)+Σ_iV_i)`"
on the sparse rows, in the `M_i` form that §4.4 proves (`M_i` on the full cut). The passage to `F_i`
(cuts.md:22 "`M_i=(1−E[σ_a∣σ_{B_i}])F_i` by separation, with the prefactor bounded below") and the
other row classes are CUTS-P2's (R-8: (P2) exports `F_i` only). Constants first: `δ` (from `d` only),
then the (P1) constants `K, C`, the multiplicity `m`, the retention threshold `K_t`, then `c, C'`;
`Z(P) = zSp` (a fixed path cost), all rows and cuts fixed before the spins. -/
def SparseP2Stmt (d : ℕ) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ (K C m : ℕ) (Kt : ℝ), 1 ≤ Kt → ∃ c C' : ℝ, 0 < c ∧ 0 ≤ C' ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) → ∀ (P : List V) (ι : Type) [Fintype ι] [DecidableEq ι]
        (F : CutRows V d ι), P2RowsOK G d (SCTransport.setA G P) K C m F →
        SCPositive.logMGF (SCCutsPre.muC G d)
            (fun σ => c * ∑ i ∈ sparseSet G d Kt δ (SCTransport.setA G P) F, Mi G d F i σ ^ 2) ≤
          C' * (zSp G d Kt P + ∑ i, F.Vi i)

end CritFPTAS.SCCutsSparse
