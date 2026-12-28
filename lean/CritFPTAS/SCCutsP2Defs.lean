import CritFPTAS.SCCutsULDefs
import CritFPTAS.SCCutsSparseStmts

/-!
# CUTS-P2 (obligation `cutsp2`): definitions and frozen statements (sorry-free)

Spin-core cluster **CUTS-P2** (`reports/simplify/phase0/CORRECTED-DAG.md` row `CUTS-P2`, split
NEW-1, R-8): `proof/cuts.md` §1 (`:7–22`) full assembly of `(P2)` combining comparable retained
rows (`CUTS-UL`), sparse retained rows (`CUTS-SPARSE`), unretained rows (`CUTS-UL`), the
separation passage `M_i ↔ F_i`, and forward-only cut completion (`SCCutsPre.cut_complete`).
Design report: `formalization/reports/CUTSP2-design.md`.

This module holds **only fixed definitions and `Prop`-valued statements** (P16; sorry-free).
Downstream consumers (`SC-LEVELS`, `CUTS-PIVOT`) and node provers import this module without
importing `SCCutsP2Nodes.lean`.

## Interface hypotheses (upstream frozen, not yet in the root; `LOCAL_WORKFLOW.md` §4c)

* **CUTS-UL** (`frozen-snapshots/cutsul/SCCutsULDefs.lean`, sha256
  `5807bf604924f4989b4dc764ca96202ec2301f22a21125bf536e77e663f4f100`):
  `SCCutsUL.CompP2Stmt d`, `SCCutsUL.DiscP2Stmt d`.
* **CUTS-SPARSE** (`frozen-snapshots/sccutssparse/SCCutsSparseStmts.lean`, sha256
  `c5b2bc6bfec2e882f735f1f0efaf327624e6bba6c4404521b4c8a4c9cbf05bac`; `SCCutsSparseDefs.lean`,
  sha256 `58cf54275d1240013c87d2506527ce36f23560add128a90141ec9cad6c6588db`):
  `SCCutsSparse.SparseP2Stmt d`.

No `INTERFACE-PENDING` hypotheses remain: CUTS-PRE (`SCCutsPreFinal`), SC-LARGE / TRANSPORT-B
(`SCLargeFinal`), TRANSPORT-A / PATHCOUNT-N1 (`SCTransportFinal`), SC-PROB (`SCProbDefs`,
`snprobFinal`), and POSITIVE (`SCPositiveFinal`) are all proved in the root.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open Finset

namespace CritFPTAS.SCCutsP2

/-! ## Fixed definitions (P16) -/

/-- Forward-only `(P2)` cut specification (`proof/cuts.md:22`): `Tf` is a `4`-balanced `(P1)`
forward shortening of an original geodesic balanced full cut `T0` of cap `m0 ≥ rIdx d Vi`. -/
structure FwdSpecOK {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (d C₀ : ℕ)
    (a x : V) (Vi : ℝ) (T0 : SCCutsPre.Cut V d) (m0 : ℕ)
    (Tf : SCCutsPre.Cut V d) : Prop where
  t0_cut : SCCutsPre.IsCut G d x none T0
  t0_geod : SCCutsPre.IsGeod d G x T0
  t0_bal : SCCutsPre.IsBal d none 4 T0
  t0_depth : SCCutsPre.DepthLe d none T0 m0
  t0_mass : SCCutsPre.leafMass d none T0 ≤
    (C₀ : ℝ) * (SCCutsPre.V0c G d x + ((d : ℝ)⁻¹) ^ m0)
  n_le_m0 : SCTransport.rIdx d Vi ≤ m0
  short : SCCutsPre.IsShortening d Tf (SCCutsPre.fwdPart d T0 a)
  adm : SCCutsPre.IsAdmCut G d G 4 C₀ x (some a) (SCTransport.rIdx d Vi) Vi Tf

/-! ## Node statements (6 nodes) -/

/-- **[P2-PART-COST]** Three-way row partition (`compSetP2 ∪ sparseSet ∪ discSetP2 = univ`) and
path-cost domination (`0 ≤ zBat`, `thetaDy ≤ zBat`, `zSp ≤ zBat`) (`cuts.md:89,117,240`). -/
def P2PartCostStmt (d : ℕ) : Prop :=
  (∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (Kt δ : ℝ) (A : Finset V) (ι : Type) [Fintype ι] [DecidableEq ι]
      (F : SCCutsSparse.CutRows V d ι) (f : ι → ℝ),
    ∑ i, f i =
      (∑ i ∈ SCCutsUL.compSetP2 G d Kt δ A F.x F.Vi, f i) +
      (∑ i ∈ SCCutsSparse.sparseSet G d Kt δ A F, f i) +
      (∑ i ∈ SCCutsUL.discSetP2 G d Kt A F.x F.Vi, f i)) ∧
  (∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    (∀ v, G.degree v ≤ d + 1) → ∀ (P : List V) (Kt c0 : ℝ) (Cj : ℕ),
      0 ≤ SCBatches.zBat G d Kt c0 Cj P ∧
      SCTransport.thetaDy G d Kt (SCTransport.setA G P) ≤ SCBatches.zBat G d Kt c0 Cj P ∧
      SCCutsSparse.zSp G d Kt P ≤ SCBatches.zBat G d Kt c0 Cj P)

/-- **[LOGMGF-SPLIT3]** Graph-free three-way log-MGF combination via Cauchy–Schwarz and deterministic
shift (`cuts.md:20,89,268`). -/
def LogMGFSplit3Stmt : Prop :=
  ∀ {Ω : Type} [Fintype Ω] (μ : Ω → ℝ), (∀ ω, 0 ≤ μ ω) → ∑ ω, μ ω = 1 →
    ∀ (A B D : Ω → ℝ) (c1 c2 C1 C2 Cd Bval : ℝ),
      0 < c1 → 0 < c2 → 0 ≤ C1 → 0 ≤ C2 → 0 ≤ Cd → 0 ≤ Bval →
      (∀ ω, 0 ≤ A ω) → (∀ ω, 0 ≤ B ω) →
      Real.log (∑ ω, μ ω * Real.exp (c1 * A ω)) ≤ C1 * Bval →
      Real.log (∑ ω, μ ω * Real.exp (c2 * B ω)) ≤ C2 * Bval →
      (∀ ω, 0 < μ ω → D ω ≤ Cd * Bval) →
      Real.log (∑ ω, μ ω * Real.exp ((min c1 c2 / 2) * (A ω + B ω + D ω))) ≤
        ((min c1 c2 / 2) * Cd + (C1 + C2) / 2) * Bval

/-- **[MROW-SEP-FROW]** Separation identity `M_i = (1 - E[σ_a | σ_{B_i}]) F_i` with vacancy lower
bound `(1 + λ_c)⁻¹` when `a ∉ bdry d T` (`cuts.md:22`). -/
def MrowSepFrowStmt (d : ℕ) : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (a x : V) (T : SCCutsPre.Cut V d),
    G.Adj a x → a ∉ SCCutsPre.bdry d T →
    ∀ σ : V → Bool, 0 < SCCutsPre.muC G d σ →
      SCCutsPre.Mrow (SCCutsPre.muC G d) a x T σ =
        (1 - SCCutsPre.condE (SCCutsPre.muC G d) (SCCutsPre.bdry d T) (SCCutsPre.occB a) σ) *
          SCCutsPre.Frow (SCCutsPre.muC G d) a x T σ ∧
      1 / (1 + lamc d) ≤
        1 - SCCutsPre.condE (SCCutsPre.muC G d) (SCCutsPre.bdry d T) (SCCutsPre.occB a) σ ∧
      |SCCutsPre.Frow (SCCutsPre.muC G d) a x T σ| ≤
        (1 + lamc d) * |SCCutsPre.Mrow (SCCutsPre.muC G d) a x T σ|

/-- **[FROW-SQ-BOUND]** Pointwise full-cut comparison `F_i² ≤ (1 + λ_c)² M_i² + C d² V_i` covering
both interior and depth-1 boundary predecessors (`cuts.md:22`). -/
def FrowSqBoundStmt (d : ℕ) : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (a x : V) (K C : ℕ) (Vi : ℝ) (T : SCCutsPre.Cut V d),
    G.Adj a x → 0 ≤ Vi →
    SCCutsPre.IsAdmCut G d G K C x none (SCTransport.rIdx d Vi) Vi T →
    ∀ σ : V → Bool, 0 < SCCutsPre.muC G d σ →
      SCCutsPre.Frow (SCCutsPre.muC G d) a x T σ ^ 2 ≤
        (1 + lamc d) ^ 2 * SCCutsPre.Mrow (SCCutsPre.muC G d) a x T σ ^ 2 +
          (C : ℝ) * (d : ℝ) ^ 2 * Vi

/-- **[CONDE-SEP-FWD]** Spatial Markov on a forward cut with vacant predecessor (reuses
`SCCutsUL.CutCondESepStmt`, `cuts.md:17,22,280`). -/
abbrev CondESepFwdStmt (d : ℕ) : Prop := SCCutsUL.CutCondESepStmt d

/-- **[FROW-EQ-FWDPART]** Critical-law forward-cut `condE` separation and `Frow` invariance under
full-cut completion (`cuts.md:17,22,280`). -/
def FrowEqFwdPartStmt (d : ℕ) : Prop :=
  (∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (S : Finset V) (a x : V) (Tf : SCCutsPre.Cut V d),
    SCCutsPre.IsCut G d x (some a) Tf →
    (∀ γ ∈ Tf.S, Tf.lab γ ∉ S) →
    ∀ σ : V → Bool, 0 < SCCutsPre.muC G d σ →
      SCCutsPre.condE (SCCutsPre.muC G d) (insert a (SCCutsPre.bdry d Tf ∪ S))
          (SCCutsPre.occB x) (Function.update σ a false) =
        SCCutsPre.condE (SCCutsPre.muC G d) (insert a (SCCutsPre.bdry d Tf))
          (SCCutsPre.occB x) (Function.update σ a false)) ∧
  (∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (a x : V) (T Tf : SCCutsPre.Cut V d),
    G.Adj a x →
    SCCutsPre.IsCut G d x none T →
    SCCutsPre.CutEq d (SCCutsPre.fwdPart d T a) Tf →
    ∀ σ : V → Bool, 0 < SCCutsPre.muC G d σ →
      SCCutsPre.Frow (SCCutsPre.muC G d) a x T σ =
        SCCutsPre.Frow (SCCutsPre.muC G d) a x Tf σ)

/-! ## Target statements of CUTS-P2 -/

/-- **[PC-ZBAT]** `zBat` is a path cost for `Kt ≥ K₀`, `c0 > 0`, `Cj : ℕ` (`cuts.md:26,117`). -/
abbrev PcZBatStmt (d : ℕ) : Prop := SCCutsUL.PcZBatStmt d

/-- **[P2-M-FULL]** Full-cut `(P2)` for `M_i²` with explicit `zBat` (`cuts.md:20`). -/
def P2MFullStmt (d : ℕ) : Prop :=
  ∀ (K C m : ℕ) (Kt : ℝ), 1 ≤ Kt →
    ∃ (c0 : ℝ) (Cj : ℕ) (c C' : ℝ), 0 < c0 ∧ 0 < c ∧ 0 ≤ C' ∧
      ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        (∀ v, G.degree v ≤ d + 1) → ∀ (P : List V) {ι : Type} [Fintype ι]
          (a x : ι → V) (Vi : ι → ℝ) (T : ι → SCCutsPre.Cut V d),
          (∀ i, G.Adj (a i) (x i)) →
          (∀ i, x i ∈ SCTransport.setA G P) →
          (∀ z, (univ.filter (fun i => x i = z)).card ≤ m) →
          (∀ i, SCCutsPre.V0c G d (x i) ≤ Vi i) →
          (∀ i, Vi i ≤ 1) →
          (∀ i, SCCutsPre.IsAdmCut G d G K C (x i) none (SCTransport.rIdx d (Vi i)) (Vi i) (T i)) →
          SCPositive.logMGF (SCCutsPre.muC G d)
            (fun σ => c * ∑ i, SCCutsPre.Mrow (SCCutsPre.muC G d) (a i) (x i) (T i) σ ^ 2) ≤
            C' * (SCBatches.zBat G d Kt c0 Cj P + ∑ i, Vi i)

/-- **[P2-FULL]** Full-cut `(P2)` for `M_i² + F_i²` with explicit `zBat` (`cuts.md:20`). -/
def P2FullStmt (d : ℕ) : Prop :=
  ∀ (K C m : ℕ) (Kt : ℝ), 1 ≤ Kt →
    ∃ (c0 : ℝ) (Cj : ℕ) (c C' : ℝ), 0 < c0 ∧ 0 < c ∧ 0 ≤ C' ∧
      ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        (∀ v, G.degree v ≤ d + 1) → ∀ (P : List V) {ι : Type} [Fintype ι]
          (a x : ι → V) (Vi : ι → ℝ) (T : ι → SCCutsPre.Cut V d),
          (∀ i, G.Adj (a i) (x i)) →
          (∀ i, x i ∈ SCTransport.setA G P) →
          (∀ z, (univ.filter (fun i => x i = z)).card ≤ m) →
          (∀ i, SCCutsPre.V0c G d (x i) ≤ Vi i) →
          (∀ i, Vi i ≤ 1) →
          (∀ i, SCCutsPre.IsAdmCut G d G K C (x i) none (SCTransport.rIdx d (Vi i)) (Vi i) (T i)) →
          SCPositive.logMGF (SCCutsPre.muC G d)
            (fun σ => c * ∑ i,
              (SCCutsPre.Mrow (SCCutsPre.muC G d) (a i) (x i) (T i) σ ^ 2 +
                SCCutsPre.Frow (SCCutsPre.muC G d) (a i) (x i) (T i) σ ^ 2)) ≤
            C' * (SCBatches.zBat G d Kt c0 Cj P + ∑ i, Vi i)

/-- **[P2-FULL-PC]** Full-cut `(P2)` for `M_i² + F_i²` with bundled `(Q1)` path cost (`cuts.md:20,26`). -/
def P2FullPCStmt (d : ℕ) : Prop :=
  ∀ (K C m : ℕ), ∃ (Z : SCTransport.PathFam) (c C' : ℝ),
    SCTransport.IsPathCost d Z ∧ 0 < c ∧ 0 ≤ C' ∧
      ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        (∀ v, G.degree v ≤ d + 1) → ∀ (P : List V) {ι : Type} [Fintype ι]
          (a x : ι → V) (Vi : ι → ℝ) (T : ι → SCCutsPre.Cut V d),
          (∀ i, G.Adj (a i) (x i)) →
          (∀ i, x i ∈ SCTransport.setA G P) →
          (∀ z, (univ.filter (fun i => x i = z)).card ≤ m) →
          (∀ i, SCCutsPre.V0c G d (x i) ≤ Vi i) →
          (∀ i, Vi i ≤ 1) →
          (∀ i, SCCutsPre.IsAdmCut G d G K C (x i) none (SCTransport.rIdx d (Vi i)) (Vi i) (T i)) →
          SCPositive.logMGF (SCCutsPre.muC G d)
            (fun σ => c * ∑ i,
              (SCCutsPre.Mrow (SCCutsPre.muC G d) (a i) (x i) (T i) σ ^ 2 +
                SCCutsPre.Frow (SCCutsPre.muC G d) (a i) (x i) (T i) σ ^ 2)) ≤
            C' * (Z V G P + ∑ i, Vi i)

/-- **[P2-F-FULL]** R-8 `F_i`-only `(P2)` on full cuts with explicit `zBat` (`cuts.md:20`). -/
def P2FFullStmt (d : ℕ) : Prop :=
  ∀ (K C m : ℕ) (Kt : ℝ), 1 ≤ Kt →
    ∃ (c0 : ℝ) (Cj : ℕ) (c C' : ℝ), 0 < c0 ∧ 0 < c ∧ 0 ≤ C' ∧
      ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        (∀ v, G.degree v ≤ d + 1) → ∀ (P : List V) {ι : Type} [Fintype ι]
          (a x : ι → V) (Vi : ι → ℝ) (T : ι → SCCutsPre.Cut V d),
          (∀ i, G.Adj (a i) (x i)) →
          (∀ i, x i ∈ SCTransport.setA G P) →
          (∀ z, (univ.filter (fun i => x i = z)).card ≤ m) →
          (∀ i, SCCutsPre.V0c G d (x i) ≤ Vi i) →
          (∀ i, Vi i ≤ 1) →
          (∀ i, SCCutsPre.IsAdmCut G d G K C (x i) none (SCTransport.rIdx d (Vi i)) (Vi i) (T i)) →
          SCPositive.logMGF (SCCutsPre.muC G d)
            (fun σ => c * ∑ i, SCCutsPre.Frow (SCCutsPre.muC G d) (a i) (x i) (T i) σ ^ 2) ≤
            C' * (SCBatches.zBat G d Kt c0 Cj P + ∑ i, Vi i)

/-- **[P2-F-FULL-PC]** R-8 `F_i`-only `(P2)` on full cuts with bundled `(Q1)` path cost (`cuts.md:20,26`). -/
def P2FFullPCStmt (d : ℕ) : Prop :=
  ∀ (K C m : ℕ), ∃ (Z : SCTransport.PathFam) (c C' : ℝ),
    SCTransport.IsPathCost d Z ∧ 0 < c ∧ 0 ≤ C' ∧
      ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        (∀ v, G.degree v ≤ d + 1) → ∀ (P : List V) {ι : Type} [Fintype ι]
          (a x : ι → V) (Vi : ι → ℝ) (T : ι → SCCutsPre.Cut V d),
          (∀ i, G.Adj (a i) (x i)) →
          (∀ i, x i ∈ SCTransport.setA G P) →
          (∀ z, (univ.filter (fun i => x i = z)).card ≤ m) →
          (∀ i, SCCutsPre.V0c G d (x i) ≤ Vi i) →
          (∀ i, Vi i ≤ 1) →
          (∀ i, SCCutsPre.IsAdmCut G d G K C (x i) none (SCTransport.rIdx d (Vi i)) (Vi i) (T i)) →
          SCPositive.logMGF (SCCutsPre.muC G d)
            (fun σ => c * ∑ i, SCCutsPre.Frow (SCCutsPre.muC G d) (a i) (x i) (T i) σ ^ 2) ≤
            C' * (Z V G P + ∑ i, Vi i)

/-- **[P2-FWD]** R-8 forward-only `(P2)` via completion with explicit `zBat` (`cuts.md:20,22`). -/
def P2FwdStmt (d : ℕ) : Prop :=
  ∀ (C₀ m : ℕ) (Kt : ℝ), 1 ≤ Kt →
    ∃ (c0 : ℝ) (Cj : ℕ) (c C' : ℝ), 0 < c0 ∧ 0 < c ∧ 0 ≤ C' ∧
      ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        (∀ v, G.degree v ≤ d + 1) → ∀ (P : List V) {ι : Type} [Fintype ι]
          (a x : ι → V) (Vi : ι → ℝ) (T0 : ι → SCCutsPre.Cut V d) (m0 : ι → ℕ)
          (Tf : ι → SCCutsPre.Cut V d),
          (∀ i, G.Adj (a i) (x i)) →
          (∀ i, x i ∈ SCTransport.setA G P) →
          (∀ z, (univ.filter (fun i => x i = z)).card ≤ m) →
          (∀ i, SCCutsPre.V0c G d (x i) ≤ Vi i) →
          (∀ i, Vi i ≤ 1) →
          (∀ i, FwdSpecOK G d C₀ (a i) (x i) (Vi i) (T0 i) (m0 i) (Tf i)) →
          SCPositive.logMGF (SCCutsPre.muC G d)
            (fun σ => c * ∑ i, SCCutsPre.Frow (SCCutsPre.muC G d) (a i) (x i) (Tf i) σ ^ 2) ≤
            C' * (SCBatches.zBat G d Kt c0 Cj P + ∑ i, Vi i)

/-- **[P2-FWD-PC]** R-8 forward-only `(P2)` via completion with bundled `(Q1)` path cost (`cuts.md:20,22,26`). -/
def P2FwdPCStmt (d : ℕ) : Prop :=
  ∀ (C₀ m : ℕ), ∃ (Z : SCTransport.PathFam) (c C' : ℝ),
    SCTransport.IsPathCost d Z ∧ 0 < c ∧ 0 ≤ C' ∧
      ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        (∀ v, G.degree v ≤ d + 1) → ∀ (P : List V) {ι : Type} [Fintype ι]
          (a x : ι → V) (Vi : ι → ℝ) (T0 : ι → SCCutsPre.Cut V d) (m0 : ι → ℕ)
          (Tf : ι → SCCutsPre.Cut V d),
          (∀ i, G.Adj (a i) (x i)) →
          (∀ i, x i ∈ SCTransport.setA G P) →
          (∀ z, (univ.filter (fun i => x i = z)).card ≤ m) →
          (∀ i, SCCutsPre.V0c G d (x i) ≤ Vi i) →
          (∀ i, Vi i ≤ 1) →
          (∀ i, FwdSpecOK G d C₀ (a i) (x i) (Vi i) (T0 i) (m0 i) (Tf i)) →
          SCPositive.logMGF (SCCutsPre.muC G d)
            (fun σ => c * ∑ i, SCCutsPre.Frow (SCCutsPre.muC G d) (a i) (x i) (Tf i) σ ^ 2) ≤
            C' * (Z V G P + ∑ i, Vi i)

end CritFPTAS.SCCutsP2
