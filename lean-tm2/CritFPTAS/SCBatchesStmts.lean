import CritFPTAS.SCBatchesDefs
import CritFPTAS.SCCutsPreStmts

/-!
# SC-BATCHES (obligation `scbatches`): the frozen statements as propositions (sorry-free)

Every frozen node and the target of SC-BATCHES is a `Prop` here, with its source quotation
(`proof/batches.md`, sha256 `477b4285…`). The node skeleton `SCBatchesNodes.lean` states
`theorem N.x … : XStmt d := sorry` (its `may_assume` inputs are explicit hypotheses typed by these
props), and `SCBatches.lean` proves the target from the nodes. Downstream workstreams (SC-OVERLAP,
CUTS-UL) import **this** module (sorry-free) and take the statements they need as explicit
hypotheses (`LOCAL_WORKFLOW.md` §4c). Design log `reports/SCBATCHES-design.md`.

## Interface hypotheses (upstream frozen, not in the root)

Used by reference to the frozen upstream `Prop`s (imported sorry-free modules):
* CUTS-PRE (`frozen/sccutspre/`, v1): `SCCutsPre.P4Stmt` ((P4)), `SCCutsPre.P6Stmt` ((P6)),
  `SCCutsPre.P7Stmt` ((P7)), `SCCutsPre.P4ChargeStmt` (node `p4_charge`: the charge `cutCharge` is
  bounded with bounded Green potential); `SCCutsPreStmts.lean` sha256 `f6a23d61…`,
  `SCCutsPreDefs.lean` sha256 `8cce2a32…`.
* SC-LARGE (`frozen/sclarge/`, v1): `SCLarge.LgL1Stmt` ((L1)); `SCLargeDefs.lean` sha256
  `e55a1b18…` (v1 reuses CUTS-PRE's `FullBall`, `condE`, `LamOK`).
* TRANSPORT-B (`frozen/sclarge/`): `SCTransportB.TrBQ6C1Stmt`, `TrBQ6C2Stmt` ((Q6));
  `SCTransportBDefs.lean` sha256 `bf17314a…`.

Root inputs used directly by the open nodes (no hypothesis): SC-HEAT `SCHeat.heat_H1` (and
`heat_H2U`, `h9`, `weak` for SC-OVERLAP's provider), TC `SCAng.critSSMGen_tc_full`, ANG-POWER
`SCAng.angPower_hc_stopped`, `psh_hc`, SC-PROB `SCProb.ost_l2`, `ost_l2_stop`, TRANSPORT-A
`SCTransport.q3`, `q4_bounded`, `q4_overlap`, `v0_bundle`, `v_bundle`, `sop_l1`, `scale_bounds`.

## Conventions (P16)

Constants first (`∃` constants before the graph), in the order of PARAMS-SC rows 9–14 for the
batches: `c₀` (`∃ c₀* ∀ c₀ ≤ c₀*`), then `K` (`∃ K₀ ∀ K ≥ K₀`), then `R₀` (`∃ R₀* ∀ R₀ ≥ R₀*`),
then the output constants. Every object is a fixed definition of `SCBatchesDefs`; the only
quantification over functions is over the (H1) provider `P` (with its validity `HBValid`, which
`hb_exists` shows satisfiable from `SCHeat.heat_H1`) and the slot labelling `sl` (which exists,
`Walks.exists_slotLabel`).
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset

namespace CritFPTAS.SCBatches

/-! ## The setting of (P12) (cuts.md §1, §3.1; batches.md:3) -/

section setting

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ)

/-- **One row of (P12) in either law** (cuts.md:7, :24; batches.md:5–8). The law has activities
in `{0} ∪ [λ₋, λ_c]` and is critical off the obstruction set `O` (`O = ∅` for (P2); `O = P ∪ X` for
(P3)); `W ≥ 0` is the weight of `V = SCCutsPre.Vc G d W`; the row is a dart `a₀ → x` ("In (P3) the
predecessor at the starting row is outside the spin graph and has fixed value zero" = activity
zero at the pivot); and the initial directed test has the bound of (P6), second inequality:
"`b_x^+(J+j)≤C(1+J+j)^6V(x)`" (cuts.md:68; `SCCutsPre.P6Stmt` gives it with `O = ∅` from `V₀ ≤ V`
in (P2) and for singly attached exterior roots in (P3)). -/
structure RowOK (lamLo Cb : ℝ) (lam : V → ℝ) (O : Finset V) (W : V → ℝ) (a₀ x : V) : Prop where
  lam_ok : SCCutsPre.LamOK d lamLo lam
  crit : ∀ v, v ∉ O → lam v = lamc d
  W_nn : ∀ z, 0 ≤ W z
  dart : G.Adj a₀ x
  bplus : ∀ J : ℕ, SCCutsPre.bPlus G d O a₀ x J ≤ Cb * (1 + (J : ℝ)) ^ 6 * SCCutsPre.Vc G d W x

/-- **The rows of (P12)** (cuts.md:7 "Use directed rows `i=(a,x)`, `x∈A`, with bounded
multiplicity"), in one law (activities in `{0} ∪ [λ₋, λ_c]`, critical off `O`) with one weight
`W ≥ 0` (the law and weight conditions are repeated globally so that they hold for the empty row
family too). -/
structure BatSet (lamLo Cb : ℝ) (lam : V → ℝ) (O : Finset V) (W : V → ℝ) (A : Finset V)
    (mult : ℕ) {ι : Type} [Fintype ι] (a x : ι → V) : Prop where
  lam_ok : SCCutsPre.LamOK d lamLo lam
  crit : ∀ v, v ∉ O → lam v = lamc d
  W_nn : ∀ z, 0 ≤ W z
  row : ∀ i, RowOK G d lamLo Cb lam O W (a i) (x i)
  root_A : ∀ i, x i ∈ A
  mult_le : ∀ z, (univ.filter (fun i => x i = z)).card ≤ mult

/-- **A tree region** `(I, r)`: `r ∈ I`, every vertex of `I` is reached from `r` by exactly one
simple path inside `I` (so the induced region is a tree; heat.md first paragraph "Consider a rooted
tree … Allow attached fixed spins"), and the activities on `I` lie in `{0} ∪ [λ₋, λ_c]`. -/
structure TreeReg (lamLo : ℝ) (lam : V → ℝ) (I : Finset V) (r : V) : Prop where
  root_mem : r ∈ I
  conn : ∀ y ∈ I, ∃ γ ∈ ipath G I r, γ.getLastD r = y
  uniq : ∀ γ ∈ ipath G I r, ∀ γ' ∈ ipath G I r, γ.getLastD r = γ'.getLastD r → γ = γ'
  lam_ok : ∀ y ∈ I, lam y = 0 ∨ (lamLo ≤ lam y ∧ lam y ≤ lamc d)

end setting

/-! ## (H1) providers -/

/-- **[HB-EXISTS] Valid providers exist** (heat.md (H1), `SCHeat.heat_H1` at the alphabet
`Fin (d+1)`): for every `b ∈ [2, ρ]` some provider is valid. PROVED (`SCBatchesBasic`). -/
def HbExistsStmt (d : ℕ) : Prop :=
  ∀ lamLo : ℝ, 0 < lamLo → ∃ ρ : ℝ, 2 < ρ ∧ ∀ b : ℝ, 2 ≤ b → b ≤ ρ →
    ∃ C : ℝ, 0 ≤ C ∧ ∃ P : HBProv d, HBValid d lamLo b C P

/-- **[HB-BRIDGE] (H1) on a tree region of the graph** (batches.md:174 "In (J5) apply (H1) to the
centered starting difference, including the incoming neighbor when random. The batch tree rooted
there may include all the previously retained side trees and the initial pin"; :184 "Expand `Z_w`
by (H1) on its descendant tree with parent fixed vacant … They omit the tested spin and give the
correct full heat-bath difference"; cuts.md:3 with heat.md §4, the spatial Markov property): for a
valid provider, on a tree region the graph field `hbField` represents the centered root/neighbour
observable by the heat-bath residuals of the graph law, omits the tested spin, and has the level
bound of the provider. -/
def HbBridgeStmt (d : ℕ) : Prop :=
  ∀ (lamLo b CH : ℝ), 0 < lamLo →
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) → ∀ (sl : Walks.SlotLabel G d) (P : HBProv d),
      HBValid d lamLo b CH P → ∀ lam : V → ℝ, (∀ v, 0 ≤ lam v) →
      ∀ (I : Finset V) (r : V), TreeReg G d lamLo lam I r →
      ∀ (a0 : ℝ) (wv : V → ℝ), (∀ y, wv y ≠ 0 → G.Adj r y) → |a0| + ∑ y, |wv y| ≤ 1 →
      (∀ σ : V → Bool, 0 < SCProb.hcMu G lam σ →
        (a0 * SCCutsPre.occB r σ + ∑ y, wv y * SCCutsPre.occB y σ) -
            piB (SCProb.hcMu G lam) I
              (fun τ => a0 * SCCutsPre.occB r τ + ∑ y, wv y * SCCutsPre.occB y τ) σ =
          ∑ ζ ∈ I, hbField G d sl P lam I r a0 wv σ ζ * SCProb.hbRes (SCProb.hcMu G lam) ζ σ) ∧
      (∀ σ : V → Bool, ∀ ζ ∈ I,
        hbField G d sl P lam I r a0 wv (Function.update σ ζ true) ζ =
          hbField G d sl P lam I r a0 wv (Function.update σ ζ false) ζ) ∧
      (∀ σ : V → Bool, 0 < SCProb.hcMu G lam σ → ∀ k : ℕ,
        ∑ γ ∈ (ipath G I r).filter (fun γ => γ.length = k + 1),
          ((d : ℝ)⁻¹) ^ k * |(d : ℝ) ^ k * hbField G d sl P lam I r a0 wv σ (γ.getLastD r)| ^ b ≤
            CH)

/-! ## (J1)–(J11) -/

/-- **[J2] The nominal probability of a failed check** (batches.md:28): "The nominal probability of
any failed check is at most `C_BV(x)^{4/5}`. Indeed prefix obstructions are covered by (P6), and the
failures of (J1) on simple prefixes cost at most `C_B(1+R)^C(d^{3HR/2}+d^{1006R})V(x)` by (P4) and
(P6). Here take `c₀` sufficiently small once and for all, `H=1/(10c₀)`, and `V(x)≤d^{−R/c₀}`."
At the scale `R = R(x)`. -/
def J2Stmt (d : ℕ) : Prop :=
  ∀ (lamLo Cb : ℝ), 0 < lamLo → 0 ≤ Cb → ∃ c0s : ℝ, 0 < c0s ∧ ∀ c0 : ℝ, 0 < c0 → c0 ≤ c0s →
    ∀ K : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        (∀ v, G.degree v ≤ d + 1) → ∀ (lam : V → ℝ) (O : Finset V) (W : V → ℝ) (a₀ x : V),
        RowOK G d lamLo Cb lam O W a₀ x →
          avgPar c0 K (Rsc G d c0 W x) (fun θ => failMass G d c0 W O (Rsc G d c0 W x) θ a₀ x) ≤
            C * SCCutsPre.Vc G d W x ^ ((4 : ℝ) / 5)

/-- **[J3] The exact recursion** (batches.md:48–52): "`πY_{az}=−Σ_{v forward}A_vπY_{zv}+e_zπ(1−σ_a−σ_z)`.
In fact if `ξ=π(1−σ_z)`, then `πY_{zv}=ξ(s_v−p_v^*)`, `π(1−σ_a−σ_z)=ξ(1−p_a^*)`, and the posterior odds
at `z` are `λ_z(1−p_a^*)∏_w(1−p_w^*)`. Expand the difference of the two products by integrating the
derivative on their interpolating segment. This proves (J3), including the case of an occupied
incoming pin. The formula uses **no** estimate on the reverse cavity in the graph." For any tree
region containing `z` and all neighbours of `z` except possibly `a`, at every assignment in the
support (`A_v = dA_v/d`). -/
def J3Stmt (d : ℕ) : Prop :=
  ∀ (lamLo : ℝ) (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    (∀ v, G.degree v ≤ d + 1) → ∀ lam : V → ℝ, (∀ v, 0 ≤ lam v) →
    ∀ (I : Finset V) (r a z : V), TreeReg G d lamLo lam I r → z ∈ I → G.Adj a z →
      (∀ y, G.Adj z y → y = a ∨ y ∈ I) → ∀ σ : V → Bool, 0 < SCProb.hcMu G lam σ →
        piB (SCProb.hcMu G lam) I (SCCutsPre.Yrow (SCProb.hcMu G lam) a z) σ =
          -(∑ v ∈ kidsF G a z, (d : ℝ)⁻¹ * dAStep G d lam I a z v σ *
              piB (SCProb.hcMu G lam) I (SCCutsPre.Yrow (SCProb.hcMu G lam) z v) σ) +
            eStep G lam a z * piB (SCProb.hcMu G lam) I
              (fun τ => 1 - SCCutsPre.occB a τ - SCCutsPre.occB z τ) σ

/-- **[J4] The residual** (batches.md:56–58): "For the cycle charge `D` of clocks,
`|e_z|≤CD(z)^ν`, `ν>1/2`. For the odds of `s` use the probability all forward children are vacant in
the graph with `z,a` removed. … The stopped powered estimate (C5) along interpolation gives total
effect at most `C` times the `1−1/p_*` power of the bare mass of these paths with `p_*>2`." For every
law with activities in `[0, λ_c]` (`D = CritFPTAS.cycleSum`). -/
def J4Stmt (d : ℕ) : Prop :=
  ∃ ν C : ℝ, 1 / 2 < ν ∧ 0 ≤ C ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) → ∀ lam : V → ℝ, (∀ v, 0 ≤ lam v ∧ lam v ≤ lamc d) →
      ∀ a z : V, G.Adj a z → |eStep G lam a z| ≤ C * cycleSum G d z ^ ν

/-- **[J5] The batch identity** (batches.md:62–66): "Iteration of (J3) gives the pointwise identity
`Y_start=Σ_{|u|=l}a_uY_u+(Y_start−πY_start)−Σ_{|u|=l}a_u(Y_u−πY_u)+𝓔`, with the incoming indices
implicit. Here `𝓔` is the sum of the residual terms of (J3) times the preceding signed products in
this batch." At every live batch start, with `a_u = d^{-l}∏(−dA)` (`partP`), `π` the batch law. This
is the SC-OVERLAP form of (J5) ("Consider the representation (H1) used in (J5)", overlap.md:77). -/
def J5Stmt (d : ℕ) : Prop :=
  ∀ (lamLo Cb c0 : ℝ) (K : ℕ), 0 < lamLo →
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) → ∀ (lam : V → ℝ) (O : Finset V) (W : V → ℝ) (a₀ x : V),
      RowOK G d lamLo Cb lam O W a₀ x → ∀ R : ℕ, 1 ≤ R → ∀ θ ∈ parSet c0 K R,
      ∀ k < nBat R θ, ∀ u ∈ rtPre G a₀ x (batAt R θ k).start,
      liveAt G d c0 W O R θ a₀ x u k → ∀ σ : V → Bool, 0 < SCProb.hcMu G lam σ →
        SCCutsPre.Yrow (SCProb.hcMu G lam) (prd a₀ u (batAt R θ k).start)
            (vtx x u (batAt R θ k).start) σ =
          (SCCutsPre.Yrow (SCProb.hcMu G lam) (prd a₀ u (batAt R θ k).start)
              (vtx x u (batAt R θ k).start) σ -
            piB (SCProb.hcMu G lam) (bInt G R θ a₀ x u k)
              (SCCutsPre.Yrow (SCProb.hcMu G lam) (prd a₀ u (batAt R θ k).start)
                (vtx x u (batAt R θ k).start)) σ) +
          (∑ u' ∈ extSet G a₀ x u (batAt R θ k).len, ((d : ℝ)⁻¹) ^ (batAt R θ k).len *
            partP G d lam R θ a₀ x u' (batAt R θ k).start
              ((batAt R θ k).start + (batAt R θ k).len) σ *
            SCCutsPre.Yrow (SCProb.hcMu G lam) (prd a₀ u' ((batAt R θ k).start + (batAt R θ k).len))
              (vtx x u' ((batAt R θ k).start + (batAt R θ k).len)) σ) -
          (∑ u' ∈ extSet G a₀ x u (batAt R θ k).len, ((d : ℝ)⁻¹) ^ (batAt R θ k).len *
            partP G d lam R θ a₀ x u' (batAt R θ k).start
              ((batAt R θ k).start + (batAt R θ k).len) σ *
            (SCCutsPre.Yrow (SCProb.hcMu G lam)
                (prd a₀ u' ((batAt R θ k).start + (batAt R θ k).len))
                (vtx x u' ((batAt R θ k).start + (batAt R θ k).len)) σ -
              piB (SCProb.hcMu G lam) (bInt G R θ a₀ x u k)
                (SCCutsPre.Yrow (SCProb.hcMu G lam)
                  (prd a₀ u' ((batAt R θ k).start + (batAt R θ k).len))
                  (vtx x u' ((batAt R θ k).start + (batAt R θ k).len))) σ)) +
          ∑ j ∈ range (batAt R θ k).len, ∑ u'' ∈ extSet G a₀ x u j, ((d : ℝ)⁻¹) ^ j *
            partP G d lam R θ a₀ x u'' (batAt R θ k).start ((batAt R θ k).start + j) σ *
            eStep G lam (prd a₀ u'' ((batAt R θ k).start + j)) (vtx x u'' ((batAt R θ k).start + j)) *
            piB (SCProb.hcMu G lam) (bInt G R θ a₀ x u k)
              (fun τ => 1 - SCCutsPre.occB (prd a₀ u'' ((batAt R θ k).start + j)) τ -
                SCCutsPre.occB (vtx x u'' ((batAt R θ k).start + j)) τ) σ

/-- **[J7] The reference messages are small** (batches.md:88): "All these messages are bounded by
`C/√R`, by scalar comparison since incoming side shells are at least `R` steps away and zero is a
fixed point." On the steps of a live batch, at every assignment, for the side inputs `g_w`, the
incoming message `a` and the forward prediction `b`. This is the SC-OVERLAP form of (J7)
(overlap.md:109 "Include at scale `R` the forward side predictions of (J7) along it"). -/
def J7Stmt (d : ℕ) : Prop :=
  ∀ (c0 : ℝ) (K : ℕ), 0 < c0 → ∃ C : ℝ, 0 ≤ C ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) → ∀ (O : Finset V) (W : V → ℝ) (a₀ x : V), G.Adj a₀ x →
      ∀ R : ℕ, 1 ≤ R → ∀ θ ∈ parSet c0 K R, ∀ k < nBat R θ,
      ∀ u ∈ rtPre G a₀ x ((batAt R θ k).start + (batAt R θ k).len),
      liveAt G d c0 W O R θ a₀ x u k → ∀ σ : V → Bool, ∀ s : ℕ, (batAt R θ k).start ≤ s →
        s < (batAt R θ k).start + (batAt R θ k).len →
          (∀ w ∈ kidsF G (prd a₀ u s) (vtx x u s), |gRef d G R θ x u s w σ| ≤ C / Real.sqrt R) ∧
          |aRef d G R θ a₀ x u σ s| ≤ C / Real.sqrt R ∧
          |bRef d G R θ a₀ x u s σ| ≤ C / Real.sqrt R

/-- **[J8] The product comparison** (batches.md:90–93): "At distance `j` from the very start, the
normalized actual incoming message differs from `a` by at most `Cρ^j, 0<ρ<1`. … Use (J1), (P7) and
`qλ_cq^d=p` in (J3). Away from the first step all `s,s_w` there equal `p+O(e^{−κR})`. At the first
step `dA_v` is bounded, with a zero allowed. It follows by multiplying ratios … that on any
successful interval starting at `j`, of length at most `BR`,
`|∏dA_v−∏T_v^0|≤C_B(ρ^j+Re^{−κR})∏T_v^0`." `ρ, κ` are chosen after `c₀` and before `K`
(PARAMS-SC row 11); `R = R(x)`; "successful" = every batch meeting the interval passed its checks.
This is the SC-OVERLAP form of (J8) (overlap.md:109 "The normalized product is bounded by
(J7)–(J8)"). -/
def J8Stmt (d : ℕ) : Prop :=
  ∀ (lamLo Cb : ℝ), 0 < lamLo → 0 ≤ Cb → ∃ c0s : ℝ, 0 < c0s ∧ ∀ c0 : ℝ, 0 < c0 → c0 ≤ c0s →
    ∃ ρ κ : ℝ, 0 < ρ ∧ ρ < 1 ∧ 0 < κ ∧ ∀ K : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        (∀ v, G.degree v ≤ d + 1) → ∀ (lam : V → ℝ) (O : Finset V) (W : V → ℝ) (a₀ x : V),
        RowOK G d lamLo Cb lam O W a₀ x →
        ∀ θ ∈ parSet c0 K (Rsc G d c0 W x), ∀ t₀ t₁ : ℕ, t₀ ≤ t₁ → t₁ ≤ totLen θ →
        t₁ - t₀ ≤ Bc c0 K * Rsc G d c0 W x → ∀ u ∈ rtPre G a₀ x t₁,
        (∀ k < nBat (Rsc G d c0 W x) θ, (batAt (Rsc G d c0 W x) θ k).start < t₁ →
          chkAt G d c0 W O (Rsc G d c0 W x) θ a₀ x u k) →
        ∀ σ : V → Bool, 0 < SCProb.hcMu G lam σ →
          |∏ s ∈ Ico t₀ t₁, (-stepF G d lam (Rsc G d c0 W x) θ a₀ x u s σ) -
              ∏ s ∈ Ico t₀ t₁, T0Ref d G (Rsc G d c0 W x) θ a₀ x u s σ| ≤
            C * (ρ ^ t₀ + (Rsc G d c0 W x : ℝ) * Real.exp (-(κ * (Rsc G d c0 W x : ℝ)))) *
              ∏ s ∈ Ico t₀ t₁, T0Ref d G (Rsc G d c0 W x) θ a₀ x u s σ

/-- **[J9] The compensated power product** (batches.md:99–106): "For any fixed `m>0` put
`α=(1+p)^{-1}`, `β=(1−p)α/2−(d−1)/4`, `H_m(a,b)=1+m(αa+βb)`. For the uniform child, at fixed
assignment and fixed batch depths, `E_v[(T_v^0)^mH_m(a'_v,b'_v)]≤(1+C_m/R)H_m(a,b)`. Indeed
`b=−pΣ_wg_w+O(Σg_w^2)`. The first-order terms … The displayed coefficients make the linear part on
the two sides equal. The remainder is at most `C_m(a^2+Σ_wg_w^2)`." Stated as the two-sided
first-order identity with the quadratic remainder (the form §4.3 also uses: "The first-order
calculation of (J9) gives `|E_jI_j|≤C(h^2+v_j^2+C_j)`"), on `Fin d` inputs. -/
def J9Stmt (d : ℕ) : Prop :=
  ∀ m : ℝ, 0 < m → ∃ δ₀ C : ℝ, 0 < δ₀ ∧ 0 ≤ C ∧
    ∀ (a : ℝ) (g : Fin d → ℝ), |a| ≤ δ₀ → (∀ w, |g w| ≤ δ₀) →
      |(d : ℝ)⁻¹ * ∑ v, T0D d a g v ^ m * Hm d m (aNextD d a g v) (g v) - Hm d m a (Fd d g)| ≤
        C * (a ^ 2 + ∑ w, g w ^ 2)

open Classical in
/-- **[J10] The block product** (batches.md:142–167): "For a fixed spin configuration,
`E_route[1_{all successful}|J_{K+1}|^2]≤C_B((Rh)^{2(K−1)}+E_routeΣ_{successful batches}Σ_jC_j)`. In
the sum stop before the first failed batch." With `h = e^{−ηR}/q`, `η` "from (L1), reducing it if
necessary in terms of `ρ,κ,c₀` in (J8), independently of `K`"; `C_j = (b_j^#)^2+Σ_w(g_{j,w}^#)^2`
"including also the final `(b_l^#)^2` at the end of that batch"; `R = R(x)`; `K ≥ 2`. -/
def J10Stmt (d : ℕ) : Prop :=
  ∀ (lamLo Cb : ℝ), 0 < lamLo → 0 ≤ Cb → ∃ c0s : ℝ, 0 < c0s ∧ ∀ c0 : ℝ, 0 < c0 → c0 ≤ c0s →
    ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η : ℝ, 0 < η → η ≤ η₀ → ∀ K : ℕ, 2 ≤ K → ∃ C : ℝ, 0 ≤ C ∧
      ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        (∀ v, G.degree v ≤ d + 1) → ∀ (lam : V → ℝ) (O : Finset V) (W : V → ℝ) (a₀ x : V),
        RowOK G d lamLo Cb lam O W a₀ x → ∀ σ : V → Bool, 0 < SCProb.hcMu G lam σ →
          avgPar c0 K (Rsc G d c0 W x) (fun θ =>
            ∑ u ∈ rtPre G a₀ x (totLen θ), ((d : ℝ)⁻¹) ^ (totLen θ) *
              (if okBef G d c0 W O (Rsc G d c0 W x) θ a₀ x u (nBat (Rsc G d c0 W x) θ) then
                Jm G d lam (Rsc G d c0 W x) θ a₀ x u K σ ^ 2 else 0)) ≤
          C * (((Rsc G d c0 W x : ℝ) * (Real.exp (-(η * (Rsc G d c0 W x : ℝ))) /
                (1 - (d : ℝ)⁻¹))) ^ (2 * (K - 1)) +
            avgPar c0 K (Rsc G d c0 W x) (fun θ =>
              ∑ k ∈ range (nBat (Rsc G d c0 W x) θ),
                ∑ u ∈ rtPre G a₀ x ((batAt (Rsc G d c0 W x) θ k).start +
                    (batAt (Rsc G d c0 W x) θ k).len),
                  ((d : ℝ)⁻¹) ^ ((batAt (Rsc G d c0 W x) θ k).start +
                    (batAt (Rsc G d c0 W x) θ k).len) *
                  (if liveAt G d c0 W O (Rsc G d c0 W x) θ a₀ x u k then
                    ∑ s ∈ Icc (batAt (Rsc G d c0 W x) θ k).start
                        ((batAt (Rsc G d c0 W x) θ k).start + (batAt (Rsc G d c0 W x) θ k).len),
                      cStep d G (Real.exp (-(η * (Rsc G d c0 W x : ℝ))) / (1 - (d : ℝ)⁻¹))
                        (Rsc G d c0 W x) θ a₀ x u s σ
                  else 0)))

/-- **[J11] The descendant coefficients** (batches.md:182–186): "As `p_w^*≤β_*=λ_c/(1+λ_c)<1`, the
resulting coefficients `d_w` at distance `j` from the batch start satisfy
`|d_w|≤Cβ_*^{l−j}Σ_{|u|=l, u below w}|a_u|`, `Σ_{|w|=j}|d_w|^b≤Cβ_*^{b(l−j)}d^{−(b−1)j}`. Indeed
`Σ_{|u|=l}|a_u|^b≤Cd^{−(b−1)l}` by (J8)–(J9). Apply Hölder over at most `d^{l−j}` endpoints per
`w`." Stated with the endpoint coefficients `cEnd` (the `a_u` with the multiplier) kept explicit
(the `(J8)–(J9)` input is used by [COEF-FORM]); the root coefficient likewise. -/
def J11Stmt (d : ℕ) : Prop :=
  ∀ b : ℝ, 1 ≤ b → ∀ (lamLo Cb c0 : ℝ) (K : ℕ), 0 < lamLo →
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) → ∀ (lam : V → ℝ) (O : Finset V) (W : V → ℝ) (a₀ x : V),
      RowOK G d lamLo Cb lam O W a₀ x → ∀ R : ℕ, 1 ≤ R → ∀ θ ∈ parSet c0 K R,
      ∀ k < nBat R θ, ∀ u ∈ rtPre G a₀ x (batAt R θ k).start,
      liveAt G d c0 W O R θ a₀ x u k → ∀ σ : V → Bool, 0 < SCProb.hcMu G lam σ →
        (∀ i ∈ Icc 1 (batAt R θ k).len, ∀ w ∈ extSet G a₀ x u i,
          |dW G d lam R θ a₀ x u w k σ| ≤ (lamc d / (1 + lamc d))⁻¹ *
            (lamc d / (1 + lamc d)) ^ ((batAt R θ k).len - i) *
              ∑ u' ∈ (extSet G a₀ x u (batAt R θ k).len).filter (fun u' => w <+: u'),
                |cEnd G d lam R θ a₀ x u u' k σ|) ∧
        (∀ i ∈ Icc 1 (batAt R θ k).len,
          ∑ w ∈ extSet G a₀ x u i, |dW G d lam R θ a₀ x u w k σ| ^ b ≤
            (lamc d / (1 + lamc d)) ^ (-b) *
              (lamc d / (1 + lamc d)) ^ (b * (((batAt R θ k).len - i : ℕ) : ℝ)) *
              (d : ℝ) ^ ((b - 1) * (((batAt R θ k).len - i : ℕ) : ℝ)) *
              ∑ u' ∈ extSet G a₀ x u (batAt R θ k).len, |cEnd G d lam R θ a₀ x u u' k σ| ^ b) ∧
        |dRoot G d lam R θ a₀ x u k σ| ≤ (lamc d / (1 + lamc d))⁻¹ *
          (lamc d / (1 + lamc d)) ^ (batAt R θ k).len *
            ∑ u' ∈ extSet G a₀ x u (batAt R θ k).len, |cEnd G d lam R θ a₀ x u u' k σ|

/-! ## The terminals (batches.md §4) and the decomposition -/

/-- **[DECOMP] The decomposition into terminals** (batches.md:62–75 and §5: (J5) on every batch,
(J6) at every block end, (H1) on the last ball, the centered differences by single-site heat-bath
differences "as detailed below"; batches.md:26 "If a check fails keep the current `Y` with its
multiplier and stop"): for `R(x) ≥ R₀`, at every assignment in the support, the remainder `L` of
(P12) is the route average of the failed-check, residual, factor-one and final-projection
terminals. -/
def DecompStmt (d : ℕ) : Prop :=
  ∀ (b CH lamLo Cb c0 : ℝ) (K R0 : ℕ), 0 < lamLo → 0 < c0 → c0 ≤ 1 / 2 →
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) → ∀ (sl : Walks.SlotLabel G d) (P : HBProv d),
      HBValid d lamLo b CH P →
      ∀ (lam : V → ℝ) (O : Finset V) (W : V → ℝ) (a₀ x : V), RowOK G d lamLo Cb lam O W a₀ x →
      R0 ≤ Rsc G d c0 W x → ∀ σ : V → Bool, 0 < SCProb.hcMu G lam σ →
        Lrow G d sl P lam c0 K R0 W O a₀ x σ =
          avgPar c0 K (Rsc G d c0 W x) (fun θ =>
            termFail G d lam c0 W O (Rsc G d c0 W x) θ a₀ x σ +
              termRes G d lam c0 W O (Rsc G d c0 W x) θ a₀ x σ +
              termOne G d lam c0 W O (Rsc G d c0 W x) θ a₀ x σ +
              termFin G d lam c0 W O (Rsc G d c0 W x) θ a₀ x σ)

/-- **[SMALL-R] Bounded scales** (batches.md:5 "Discard bounded `R` at cost `CΣ_AV`"): for
`R(x) < R₀` the whole row is a terminal of size `≤ C√V(x)`. -/
def SmallRStmt (d : ℕ) : Prop :=
  ∀ (c0 : ℝ) (R0 : ℕ), 0 < c0 → ∃ C : ℝ, 0 ≤ C ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) → ∀ (lam : V → ℝ), (∀ v, 0 ≤ lam v) → ∀ (W : V → ℝ),
      (∀ z, 0 ≤ W z) → ∀ a₀ x : V, G.Adj a₀ x → Rsc G d c0 W x < R0 →
      ∀ σ : V → Bool, 0 < SCProb.hcMu G lam σ →
        |SCCutsPre.Yrow (SCProb.hcMu G lam) a₀ x σ| ≤ C * Real.sqrt (SCCutsPre.Vc G d W x)

/-- **[T41] Failures and residuals** (batches.md:110–116, §4.1): "At each origin `x`, (J2) and the
rough pointwise product bound show that all failed-check contributions, including changes on such
events to complete a bare average, have size at most `C_B√V(x)`. For residuals use (J4) and Jensen.
Their sum in absolute value after averaging at this origin is bounded by
`C_{ε,B}d^{εr}Σ_{j≤BR}(G_jD^ν)(x)≤C_{ε,B}d^{εr}(1+r)^CV(x)^ν≤C_B√V(x)`, taking `ε<ν−1/2` by (P4)."
At every assignment in the support, for `R(x) ≥ R₀`. -/
def T41Stmt (d : ℕ) : Prop :=
  ∀ (lamLo Cb : ℝ), 0 < lamLo → 0 ≤ Cb → ∃ c0s : ℝ, 0 < c0s ∧ ∀ c0 : ℝ, 0 < c0 → c0 ≤ c0s →
    ∀ K : ℕ, ∃ R0s : ℕ, ∀ R0 : ℕ, R0s ≤ R0 → ∃ C : ℝ, 0 ≤ C ∧
      ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        (∀ v, G.degree v ≤ d + 1) → ∀ (lam : V → ℝ) (O : Finset V) (W : V → ℝ) (a₀ x : V),
        RowOK G d lamLo Cb lam O W a₀ x → R0 ≤ Rsc G d c0 W x →
        ∀ σ : V → Bool, 0 < SCProb.hcMu G lam σ →
          |avgPar c0 K (Rsc G d c0 W x) (fun θ =>
              termFail G d lam c0 W O (Rsc G d c0 W x) θ a₀ x σ +
                termRes G d lam c0 W O (Rsc G d c0 W x) θ a₀ x σ)| ≤
            C * Real.sqrt (SCCutsPre.Vc G d W x)

/-- **[T42] The terminals with factor one** (batches.md:118–124, §4.2): "In the current block extend
the sum to all simple continuations of that length from that dart, ignoring earlier history. The
change costs only the amount allowed in §4.1. At the terminal dart `a→z`,
`Y_{az}=−δσ_z−s_{az}δσ_a` … By Cauchy–Schwarz and the bounded second moment of `J_h` the square of the
full terminal at this origin is at most `C_B` times the nominal average of the squared kernel values
at block starts. For the first block use (Q6) at the original sources … For each later block the
random sum of the previous lengths has point probabilities at most `C_B/R` … bounded by (Q4). Apply
(Q6) in its second form … This proves the requisite log moment for these terminals." On the
retained rows with `R(x) ≥ R₀`; `Cj` is the fixed-charge constant of (Q6) case 2. -/
def T42Stmt (d : ℕ) : Prop :=
  ∀ (lamLo Kth Cb : ℝ) (mult : ℕ), 0 < lamLo → 0 < Kth → 0 ≤ Cb →
    ∃ c0s : ℝ, 0 < c0s ∧ ∀ c0 : ℝ, 0 < c0 → c0 ≤ c0s → ∀ K : ℕ, ∃ R0s : ℕ, ∀ R0 : ℕ, R0s ≤ R0 →
      ∃ (Cj : ℕ) (c C : ℝ), 0 < c ∧ 0 ≤ C ∧
        ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
          (∀ v, G.degree v ≤ d + 1) → ∀ (Pth : List V) (lam : V → ℝ) (O : Finset V)
          (W : V → ℝ) (ι : Type) [Fintype ι] [DecidableEq ι] (a x : ι → V),
          BatSet G d lamLo Cb lam O W (SCTransport.setA G Pth) mult a x →
          (∀ i, x i ∉ SCTransport.Hset G d Kth (1 / (Rsc G d c0 W (x i) : ℝ))
            (SCTransport.setA G Pth)) →
            SCPositive.logMGF (SCProb.hcMu G lam) (fun σ => c * ∑ i,
              (if R0 ≤ Rsc G d c0 W (x i) then
                avgPar c0 K (Rsc G d c0 W (x i)) (fun θ =>
                  termOne G d lam c0 W O (Rsc G d c0 W (x i)) θ (a i) (x i) σ) else 0) ^ 2) ≤
              C * (zBat G d Kth c0 Cj Pth + ∑ z, W z)

/-- **[T43] The final forward projection** (batches.md:126–167, §4.3): "The last projection has an
additional factor `C/√R`. Its averaged square is therefore bounded by `C/R` times the right side of
(J10). Now fix `K` so large that `(Rh)^{2(K−1)}≤Cd^{−2R/c₀}≤CV(x)`. … The conditions for (L1) hold by
§1, and the bounded overlap condition by (Q4). Apply (L1) with the common depth average. This proves
the quadratic log moment for the last terminal." On the retained rows with `R(x) ≥ R₀`, `K ≥ K₀`;
for every fixed-charge constant `Cj` (the cost of (L1) is `zL ≤ zBat`). -/
def T43Stmt (d : ℕ) : Prop :=
  ∀ (lamLo Kth Cb : ℝ) (mult : ℕ), 0 < lamLo → 0 < Kth → 0 ≤ Cb →
    ∃ c0s : ℝ, 0 < c0s ∧ ∀ c0 : ℝ, 0 < c0 → c0 ≤ c0s → ∃ K0 : ℕ, ∀ K : ℕ, K0 ≤ K →
      ∃ R0s : ℕ, ∀ R0 : ℕ, R0s ≤ R0 → ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧
        ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
          (∀ v, G.degree v ≤ d + 1) → ∀ (Pth : List V) (lam : V → ℝ) (O : Finset V)
          (W : V → ℝ) (ι : Type) [Fintype ι] [DecidableEq ι] (a x : ι → V),
          BatSet G d lamLo Cb lam O W (SCTransport.setA G Pth) mult a x →
          (∀ i, x i ∉ SCTransport.Hset G d Kth (1 / (Rsc G d c0 W (x i) : ℝ))
            (SCTransport.setA G Pth)) → ∀ Cj : ℕ,
            SCPositive.logMGF (SCProb.hcMu G lam) (fun σ => c * ∑ i,
              (if R0 ≤ Rsc G d c0 W (x i) then
                avgPar c0 K (Rsc G d c0 W (x i)) (fun θ =>
                  termFin G d lam c0 W O (Rsc G d c0 W (x i)) θ (a i) (x i) σ) else 0) ^ 2) ≤
              C * (zBat G d Kth c0 Cj Pth + ∑ z, W z)

/-- **[SUM-V] The total of `V` over the rows** (batches.md:116 "The sum of the squares of these
bounds costs `C_BΣ_AV`"; transport §2 "`‖𝒮W‖_1≤C‖W‖_1` by reversal"; `Σ_AV₀` is part of `zL`):
`Σ_iV(x_i) ≤ C(zBat + ‖W‖₁)` for rows in `A` with bounded multiplicity. -/
def SumVStmt (d : ℕ) : Prop :=
  ∀ (Kth : ℝ) (mult : ℕ), 0 < Kth → ∃ C : ℝ, 0 ≤ C ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) → ∀ (Pth : List V) (W : V → ℝ), (∀ z, 0 ≤ W z) →
      ∀ (c0 : ℝ) (Cj : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι] (x : ι → V),
      (∀ i, x i ∈ SCTransport.setA G Pth) → (∀ z, (univ.filter (fun i => x i = z)).card ≤ mult) →
        ∑ i, SCCutsPre.Vc G d W (x i) ≤ C * (zBat G d Kth c0 Cj Pth + ∑ z, W z)

/-- **[COEF-FORM] The level power and length bound of (P12)** (batches.md:186–192, §5): "If a batch
starts at offset `a`, each coefficient at distance `m` from its root is initially indexed by a word of
length `a+m`. Prefix weights are `d^{−a}` times earlier completed differences and the signed partial
product. By the preceding level bound and §3 the `ℓ^b` norm of these coefficients indexed by
unreduced words is at most `C_Bd^{−(1−1/b)(a+m)}`. … Remove `j` consecutive immediate reversals at
the joint of the prefix and the interior route. What remains is simple by the disjointness checks,
with length `k=a+m−2j`. Given `a,m,j`, at most `Cd^j` words reduce to the same path … Thus the
combined coefficients have norm at most `C_Bd^{−(1−1/b)(k+j)}` by Hölder. For fixed `a,k`, sum in
`j` … averaging over lengths and depths preserves the bound by convexity." For one row, at every
assignment in the support, for every valid provider at the exponent `b > 2`; `R₀ ≥ R₀*` (bounded
scales are discarded: for `R(x) ≥ 2`, `R(x) ≤ c₀r_x`, so the paths of length `≤ (B+3)R` have length
`≤ C r_x`; at `R₀ ≤ 1` a row with `V(x) = 1` has `r_x = 0` and the length bound would fail). -/
def CoefFormStmt (d : ℕ) : Prop :=
  ∀ (b CH lamLo Cb : ℝ), 2 < b → 0 ≤ CH → 0 < lamLo → 0 ≤ Cb →
    ∃ c0s : ℝ, 0 < c0s ∧ ∀ c0 : ℝ, 0 < c0 → c0 ≤ c0s → ∀ K : ℕ,
      ∃ R0s : ℕ, ∀ R0 : ℕ, R0s ≤ R0 → ∃ (Cl : ℕ) (Cc : ℝ), 0 ≤ Cc ∧
        ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
          (∀ v, G.degree v ≤ d + 1) → ∀ (sl : Walks.SlotLabel G d) (P : HBProv d),
          HBValid d lamLo b CH P →
          ∀ (lam : V → ℝ) (O : Finset V) (W : V → ℝ) (a₀ x : V), RowOK G d lamLo Cb lam O W a₀ x →
          ∀ σ : V → Bool, 0 < SCProb.hcMu G lam σ →
            SCCutsPre.P12Form G d b Cc Cl (fun _ : Unit => x) (fun _ => SCCutsPre.rx G d W x)
              (fun _ γ => rowCoef G d sl P lam c0 K R0 W O a₀ x γ σ)

/-- **[COEF-OMIT] Omission** (cuts.md:126 "every coefficient omits its tested spin"; batches.md:75
"a successful continuation uses previous multipliers depending on retained shell spins only,
including the initial pin. In particular they omit every current interior spin"; :184 "They omit
the tested spin"; :186 "The omission property is preserved by this summation"): at every feasible
flip of the tested spin. -/
def CoefOmitStmt (d : ℕ) : Prop :=
  ∀ (b CH lamLo Cb c0 : ℝ) (K R0 : ℕ), 0 < lamLo →
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) → ∀ (sl : Walks.SlotLabel G d) (P : HBProv d),
      HBValid d lamLo b CH P →
      ∀ (lam : V → ℝ) (O : Finset V) (W : V → ℝ) (a₀ x : V), RowOK G d lamLo Cb lam O W a₀ x →
      ∀ (γ : List V) (σ : V → Bool),
        0 < SCProb.hcMu G lam (Function.update σ (γ.getLastD x) true) →
        rowCoef G d sl P lam c0 K R0 W O a₀ x γ (Function.update σ (γ.getLastD x) true) =
          rowCoef G d sl P lam c0 K R0 W O a₀ x γ (Function.update σ (γ.getLastD x) false)

/-! ## The target (P12) -/

/-- **(P12) for the batches coefficients, in the two laws** (cuts.md:120–126, the first two lines of
the display; batches.md:3 "We prove (P12) of cuts in the two laws simultaneously"):
`Y_i=L_i+Σ_{γ:x_i→z}c_{iγ}D_z`, `log E exp(cΣ_iL_i^2)≤CB`,
`sup_{i,k}Σ_{|γ|=k}d^{−k}|d^kc_{iγ}|^b≤C`, `|γ|≤Cr_{x_i}`, "Here `D_z` denotes the heat-bath
difference for the law being used, `γ` ranges over simple paths, and every coefficient omits its
tested spin. We can decrease `b>2` as needed."

The coefficients are the fixed definition `rowCoef` (for every valid (H1) provider `P` and slot
labelling `sl`), the remainder is `Lrow = Y − Σ_γ c_γ D_{z(γ)}` (so the identity holds by
definition), the level power and length bound is CUTS-PRE's `SCCutsPre.P12Form` with
`r_i = SCCutsPre.rx G d W (x i)` at every assignment of the support, omission holds at every
feasible flip, and `B = zBat + ‖W‖₁`. Rows: `BatSet` (either law), retained at their own scale
`R(x_i)` (cuts.md:118 "They are required only on retained rows, whose threshold also gives
`t_{x_i}≤1/R(x_i)` for `c₀` small"). Quantifiers: the law and threshold constants, then every
`b > 2` and provider constant `CH`, then `c₀ ≤ c₀*`, `K ≥ K₀`, `R₀ ≥ R₀*`, then the output
constants, then the graph. -/
def P12BatStmt (d : ℕ) : Prop :=
  ∀ (lamLo Kth Cb : ℝ) (mult : ℕ), 0 < lamLo → 0 < Kth → 0 ≤ Cb →
    ∀ (b CH : ℝ), 2 < b → 0 ≤ CH →
    ∃ c0s : ℝ, 0 < c0s ∧ c0s ≤ 1 / 2 ∧ ∀ c0 : ℝ, 0 < c0 → c0 ≤ c0s →
    ∃ K0 : ℕ, ∀ K : ℕ, K0 ≤ K → ∃ R0s : ℕ, ∀ R0 : ℕ, R0s ≤ R0 →
    ∃ (Cl Cj : ℕ) (Cc c C : ℝ), 0 ≤ Cc ∧ 0 < c ∧ 0 ≤ C ∧
      ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        (∀ v, G.degree v ≤ d + 1) → ∀ (sl : Walks.SlotLabel G d) (P : HBProv d),
        HBValid d lamLo b CH P →
        ∀ (Pth : List V) (lam : V → ℝ) (O : Finset V) (W : V → ℝ) (ι : Type) [Fintype ι]
          [DecidableEq ι] (a x : ι → V),
          BatSet G d lamLo Cb lam O W (SCTransport.setA G Pth) mult a x →
          (∀ i, x i ∉ SCTransport.Hset G d Kth (1 / (Rsc G d c0 W (x i) : ℝ))
            (SCTransport.setA G Pth)) →
            (∀ σ : V → Bool, 0 < SCProb.hcMu G lam σ →
              SCCutsPre.P12Form G d b Cc Cl x (fun i => SCCutsPre.rx G d W (x i))
                (fun i γ => rowCoef G d sl P lam c0 K R0 W O (a i) (x i) γ σ)) ∧
            (∀ (i : ι) (γ : List V) (σ : V → Bool),
              0 < SCProb.hcMu G lam (Function.update σ (γ.getLastD (x i)) true) →
              rowCoef G d sl P lam c0 K R0 W O (a i) (x i) γ
                  (Function.update σ (γ.getLastD (x i)) true) =
                rowCoef G d sl P lam c0 K R0 W O (a i) (x i) γ
                  (Function.update σ (γ.getLastD (x i)) false)) ∧
            SCPositive.logMGF (SCProb.hcMu G lam) (fun σ => c * ∑ i,
                Lrow G d sl P lam c0 K R0 W O (a i) (x i) σ ^ 2) ≤
              C * (zBat G d Kth c0 Cj Pth + ∑ z, W z)

end CritFPTAS.SCBatches
