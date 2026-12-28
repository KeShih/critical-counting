import CritFPTAS.SCOverlapDefs
import CritFPTAS.SCArmsDefs
import CritFPTAS.SCProbTilt
import CritFPTAS.SCForestDefs
import CritFPTAS.SCClockHC

/-!
# CUTS-UL (obligation `cutsul`): definitions and frozen statements (sorry-free)

Spin-core cluster **CUTS-UL** (`reports/simplify/phase0/CORRECTED-DAG.md` row `CUTS-UL`, merge M-6):
`proof/cuts.md` §3.2 assembly given (P12) and (P13) over one law class, exporting the `(P3)`
milestone (`p3_graph`, `p3_word` = `SCInterp.P3Stmt`) and the comparable/unretained rows of `(P2)`
(`comp_p2`, `disc_p2`), plus the path-cost certification `pc_zBat`. Design report:
`formalization/reports/CUTSUL-design.md`.

This module holds **only fixed definitions and `Prop`-valued statements** (P16; sorry-free).
Downstream consumers (`CUTS-P2`, `SC-INTERP`, `SC-CHAIN`) and node provers import this module
without importing `SCCutsULNodes.lean`.

## Interface hypotheses (upstream frozen, not yet in the root; `LOCAL_WORKFLOW.md` §4c)

* **SC-BATCHES** (`frozen-snapshots/scbatches/SCBatchesStmts.lean`, sha256
  `85e723dce5149f42b9403e17f6027b3fe7aec500bbd59665e80ae8eb8b3321e6`; `SCBatchesDefs.lean`
  sha256 `7f0a357f196c29c503271fb6f24a975fba4559d7e476d213d6ed11206b43c571`):
  `SCBatches.P12BatStmt d`.
* **SC-OVERLAP** (`frozen-snapshots/scoverlap/SCOverlapDefs.lean`, sha256
  `ffec48796e08e4e618c0411cecba34f8d48ca72fcf0df64c5e59190d211b36bb`):
  `SCOverlap.P13OvStmt d`.

No `INTERFACE-PENDING` hypotheses remain: CUTS-PRE (`SCCutsPreFinal`), SC-LARGE/TRANSPORT-B
(`SCLargeFinal`), SC-TRANSPORT-A/PATHCOUNT-N1 (`SCTransportFinal`), SC-HEAT (`SCHeatFinal`),
SC-FOREST (`SCForestFinal`), SC-ARMS (`SCArmsDefs`), SC-GREEN (`sngreenFinal`), SC-PROB
(`snprobFinal`, `SCProbDV`, `SCProbTilt`) and SC-CLOCK (`SCClockHC`) are all proved in the root.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open Finset

namespace CritFPTAS.SCCutsUL

/-! ## Fixed definitions (P16) -/

section defs

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Row weight `W(z) = Σ_{i : x_i = z} V_i` for `(P2)` (`cuts.md:115`). -/
def rowW {ι : Type*} [Fintype ι] (x : ι → V) (Vi : ι → ℝ) (z : V) : ℝ :=
  ∑ i ∈ univ.filter (fun i => x i = z), Vi i

/-- `E_π[σ_i | σ_S = ω]` under the vertex-weighted hard-core law on `H` (`cuts.md:26`). -/
def condOcc (H : SimpleGraph V) [DecidableRel H.Adj] (b : V → ℝ) (S ω : Finset V) (i : V) : ℝ :=
  SCClock.hcE H b univ (fun J => if J ∩ S = ω then SCClock.occ i J else 0) /
    SCClock.hcE H b univ (fun J => if J ∩ S = ω then 1 else 0)

variable (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ)

open Classical in
/-- Retained comparable rows of `(P2)`: `t_{x_i} ≤ 1/R_i` and `r_{x_i} ≥ δ n_i` (`cuts.md:89,117`). -/
def compSetP2 {ι : Type*} [Fintype ι] (Kt δ : ℝ) (A : Finset V) (x : ι → V)
    (Vi : ι → ℝ) : Finset ι :=
  univ.filter (fun i =>
    SCCutsPre.Retained G d Kt A (SCCutsPre.dyScale (SCTransport.rIdx d (Vi i))) (x i) ∧
      SCCutsPre.Comparable G d δ (rowW x Vi) (x i) (SCTransport.rIdx d (Vi i)))

open Classical in
/-- Unretained rows of `(P2)`: `t_{x_i} > 1/R_i` (`cuts.md:89`). -/
def discSetP2 {ι : Type*} [Fintype ι] (Kt : ℝ) (A : Finset V) (x : ι → V)
    (Vi : ι → ℝ) : Finset ι :=
  univ.filter (fun i =>
    ¬ SCCutsPre.Retained G d Kt A (SCCutsPre.dyScale (SCTransport.rIdx d (Vi i))) (x i))

end defs

section ulset

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ)

/-- **Unified UL row family** over one law class for `(P2)` and `(P3)` (`cuts.md` §3.2, merge M-6). -/
structure ULSet (lamLo Kth Cb δ : ℝ) (mult Kb Ccut : ℕ) (Pth : List V) (lam : V → ℝ)
    (O : Finset V) (W : V → ℝ) (Gm : SimpleGraph V) {ι : Type} [Fintype ι] [DecidableEq ι]
    (a x : ι → V) (pre : ι → Option V) (n : ι → ℕ) (Vi : ι → ℝ)
    (T : ι → SCCutsPre.Cut V d) : Prop where
  bat : SCBatches.BatSet G d lamLo Cb lam O W (SCTransport.setA G Pth) mult a x
  trow : ∀ i, SCOverlap.TRow G d Kb Ccut δ O W Gm (a i) (x i) (pre i) (n i) (Vi i) (T i)
  pre_vac : ∀ i b, pre i = some b → lam b = 0
  full_O : ∀ i, pre i = none → O = ∅
  lam_int : ∀ i, ∀ γ ∈ (T i).S, lamLo ≤ lam ((T i).lab γ) ∧ lam ((T i).lab γ) ≤ lamc d
  ret : ∀ i, SCCutsPre.Retained G d Kth (SCTransport.setA G Pth) (SCCutsPre.dyScale (n i)) (x i)

end ulset

section subtypeBridge

variable {V : Type*} [DecidableEq V] {d : ℕ}

/-- The problem graph `G[S]` induced on the subtype `↥P.S`, of cardinality `P.S.card` (`cuts.md:24`). -/
def indGS (P : DirectedProblem V d) : SimpleGraph ↥P.S :=
  P.GS.induce (P.S : Set V)

instance instDecidableRelIndGS (P : DirectedProblem V d) : DecidableRel (indGS P).Adj :=
  fun u v => inferInstanceAs (Decidable (P.GS.Adj u.1 v.1))

/-- Lift a vertex list inside `P.S` into `↥P.S` (total via `List.filterMap`; `cuts.md:24`). -/
def liftPath (P : DirectedProblem V d) (l : List V) : List ↥P.S :=
  l.filterMap (fun v => if h : v ∈ P.S then some ⟨v, h⟩ else none)

/-- Lift a BFS parent map on `V` to `↥P.S` (`cuts.md:24`). -/
def liftPar (P : DirectedProblem V d) (par : V → Option V) : ↥P.S → Option ↥P.S :=
  fun v => (par v.1).bind (fun u => if h : u ∈ P.S then some ⟨u, h⟩ else none)

/-- Exterior activities lifted to `↥P.S`, vanishing on the path `l` (`cuts.md:24`). -/
def extLam (P : DirectedProblem V d) (l : List V) (b : V → ℝ) : ↥P.S → ℝ :=
  fun v => if v.1 ∈ l.toFinset then 0 else b v.1

end subtypeBridge

/-! ## Node statements (Group A: graph-free §3.2 tilt & absorption) -/

/-- **[FLIP-COND-ID]** Single-spin conditional identity under tilt (`cuts.md:149-151`). -/
def FlipCondIdStmt : Prop :=
  ∀ (Z : Type) [Fintype Z] [DecidableEq Z] (μ : (Z → Bool) → ℝ),
    (∀ σ, 0 ≤ μ σ) → ∑ σ, μ σ = 1 →
    ∀ (g M c : (Z → Bool) → ℝ) (z : Z),
      (∀ σ, 0 < μ (Function.update σ z true) → 0 < μ (Function.update σ z false) →
        c (Function.update σ z true) = c (Function.update σ z false)) →
      |∑ σ, SCProb.tilt μ g σ * (c σ * SCProb.hbRes μ z σ * M σ)| ≤
        ∑ σ, SCProb.tilt μ g σ *
          (|c σ| * min 1 |SCCutsPre.flipDiff μ g z σ| * |M σ| +
            (1 / 4 : ℝ) * |c σ| * |SCCutsPre.flipDiff μ M z σ|)

/-- **[UL-ABSORB]** Graph-free §3.2 DV + Cauchy–Schwarz + absorption (`cuts.md:149-156`). -/
def ULAbsorbStmt : Prop :=
  ∀ (cL CL cX CX C14 C15 : ℝ),
    0 < cL → 0 ≤ CL → 0 < cX → 0 ≤ CX → 0 ≤ C14 → 0 ≤ C15 →
    ∃ t C : ℝ, 0 < t ∧ 0 ≤ C ∧
      ∀ (Z : Type) [Fintype Z] [DecidableEq Z] (μ : (Z → Bool) → ℝ),
        (∀ σ, 0 ≤ μ σ) → ∑ σ, μ σ = 1 →
        ∀ (ι : Type) [Fintype ι] [DecidableEq ι]
          (M L : ι → (Z → Bool) → ℝ) (Cf : ι → Z → (Z → Bool) → ℝ)
          (rbar : Z → ℝ) (X : (Z → Bool) → ℝ) (B : ℝ),
          (∀ z, 0 ≤ rbar z) → 0 ≤ B →
          (∀ i σ, 0 < μ σ → M i σ = L i σ + ∑ z, Cf i z σ * SCProb.hbRes μ z σ) →
          (∀ i z σ, 0 < μ (Function.update σ z true) → 0 < μ (Function.update σ z false) →
            Cf i z (Function.update σ z true) = Cf i z (Function.update σ z false)) →
          (∀ σ, 0 < μ σ → ∑ i, ∑ z, |Cf i z σ| * |SCCutsPre.flipDiff μ (M i) z σ| ≤ X σ) →
          SCPositive.logMGF μ (fun σ => cL * ∑ i, L i σ ^ 2) ≤ CL * B →
          SCPositive.logMGF μ (fun σ => cX * X σ) ≤ CX * B →
          (∀ s : ℝ, 0 ≤ s →
            ∑ σ, SCProb.tilt μ (fun τ => s * ∑ i, M i τ ^ 2) σ *
                ∑ z, rbar z * SCCutsPre.flipDiff μ (fun τ => s * ∑ i, M i τ ^ 2) z σ ^ 2 ≤
              C14 * s ^ 2 * ∑ σ, SCProb.tilt μ (fun τ => s * ∑ i, M i τ ^ 2) σ *
                ∑ i, M i σ ^ 2) →
          (∀ σ, 0 < μ σ → ∀ f : Z → ℝ, (∀ z, 0 ≤ f z ∧ f z ≤ 1) →
            ∑ i, (∑ z, |Cf i z σ| * f z) ^ 2 ≤ C15 * (B + ∑ z, rbar z * f z ^ 2)) →
          SCPositive.logMGF μ (fun σ => t * ∑ i, M i σ ^ 2) ≤ C * B

/-! ## Node statements (Group B: graph-side §3.2 inputs) -/

/-- **[FLIP-RATIO-LAMOK]** `LamOK` gives comparable flip endpoints (`cuts.md:138`). -/
def FlipRatioLamOKStmt (d : ℕ) : Prop :=
  ∀ lamLo : ℝ, 0 < lamLo →
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      ∀ lam : V → ℝ, SCCutsPre.LamOK d lamLo lam →
        SCCutsPre.FlipRatio (min lamLo (lamc d)⁻¹) (SCProb.hcMu G lam)

/-- **[RET-RSC-OF-DY]** Retention at `dyScale n` implies retention at `Rsc` (`cuts.md:118`). -/
def RetRscStmt (d : ℕ) : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    (∀ v, G.degree v ≤ d + 1) →
    ∀ (Kth c0 : ℝ) (A : Finset V) (W : V → ℝ) (x : V) (n : ℕ),
      0 < c0 → c0 ≤ 1 → (∀ z, 0 ≤ W z) → SCCutsPre.rx G d W x ≤ n →
      SCCutsPre.Retained G d Kth A (SCCutsPre.dyScale n) x →
      x ∉ SCTransport.Hset G d Kth (1 / (SCBatches.Rsc G d c0 W x : ℝ)) A

/-- **[SUM-V-LE-ZBAT]** `Σ_A V` and `Σ_i V(x_i)` bounded by `C(zBat + ‖W‖₁)` (`cuts.md:117`). -/
def SumVBatStmt (d : ℕ) : Prop :=
  ∀ (Kth : ℝ) (mult : ℕ), 0 < Kth → ∃ C : ℝ, 0 ≤ C ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) → ∀ (Pth : List V) (W : V → ℝ), (∀ z, 0 ≤ W z) →
      ∀ (c0 : ℝ) (Cj : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι] (x : ι → V),
        (∀ i, x i ∈ SCTransport.setA G Pth) →
        (∀ z, (univ.filter (fun i => x i = z)).card ≤ mult) →
        (∑ z ∈ SCTransport.setA G Pth, SCCutsPre.Vc G d W z ≤
            C * (SCBatches.zBat G d Kth c0 Cj Pth + ∑ z, W z)) ∧
        (∑ i, SCCutsPre.Vc G d W (x i) ≤
            C * (SCBatches.zBat G d Kth c0 Cj Pth + ∑ z, W z))

/-- **[CUT-BDRY-RX-LE]** Support scale bound `1 + r_z ≤ C' 2^{⌊log₂ n⌋}` for (P14) (`cuts.md:138`). -/
def CutBdryRxStmt (d : ℕ) : Prop :=
  ∀ Ccut : ℕ, ∃ C' : ℝ, 0 ≤ C' ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) → ∀ (W : V → ℝ), (∀ z, 0 ≤ W z) →
      ∀ (a x : V) (pre : Option V) (n : ℕ) (Vi : ℝ) (T : SCCutsPre.Cut V d),
        SCCutsPre.IsCut G d x pre T → SCCutsPre.DepthLe d pre T (n + Ccut) →
        0 < Vi → Vi ≤ SCCutsPre.Vc G d W x → n = SCTransport.rIdx d Vi →
        ∀ (μ : (V → Bool) → ℝ) (σ : V → Bool) (z : V),
          SCCutsPre.flipDiff μ (SCCutsPre.Mrow μ a x T) z σ ≠ 0 →
            1 + (SCCutsPre.rx G d W z : ℝ) ≤ C' * (2 : ℝ) ^ Nat.log 2 n

/-- **[UL-P9-GROUP]** Per-group bilinear norm bound of (P9) for `Mrow` (`cuts.md:138`). -/
def ULP9GroupStmt (d : ℕ) : Prop :=
  ∀ (lamLo Kth : ℝ) (Kb Ccut mult : ℕ), 0 < lamLo → 0 < Kth → 1 ≤ Kb →
    ∃ C₉ : ℝ, 0 ≤ C₉ ∧
      ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        (∀ v, G.degree v ≤ d + 1) →
        ∀ (A : Finset V) (lam : V → ℝ) (Gm : SimpleGraph V) (ι : Type) [Fintype ι] [DecidableEq ι]
          (a x : ι → V) (pre : ι → Option V) (n : ι → ℕ) (Vi : ι → ℝ) (T : ι → SCCutsPre.Cut V d),
          SCCutsPre.LamOK d lamLo lam →
          (∀ i, G.Adj (a i) (x i)) →
          (∀ i, x i ∈ A) →
          (∀ z, (univ.filter (fun i => x i = z)).card ≤ mult) →
          (∀ i, SCCutsPre.IsAdmCut G d Gm Kb Ccut (x i) (pre i) (n i) (Vi i) (T i)) →
          (∀ i, pre i = none ∨ pre i = some (a i)) →
          (∀ i, n i = SCTransport.rIdx d (Vi i)) →
          (∀ i, 0 < Vi i ∧ Vi i ≤ 1) →
          (∀ i, Ccut + 4 ≤ n i) →
          (∀ i, ∀ γ ∈ (T i).S, lamLo ≤ lam ((T i).lab γ) ∧ lam ((T i).lab γ) ≤ lamc d) →
          (∀ i b, pre i = some b → lam b = 0) →
          (∀ i, SCCutsPre.Retained G d Kth A (SCCutsPre.dyScale (n i)) (x i)) →
          ∀ (σ : V → Bool) (m : ℕ) (u : ι → ℝ) (v : V → ℝ),
            ∑ i ∈ univ.filter (fun i => Nat.log 2 (n i) = m), ∑ y,
                |u i| * |SCCutsPre.flipDiff (SCProb.hcMu G lam)
                  (SCCutsPre.Mrow (SCProb.hcMu G lam) (a i) (x i) (T i)) y σ| * |v y| ≤
              C₉ / Real.sqrt (2 ^ m) *
                Real.sqrt (∑ i ∈ univ.filter (fun i => Nat.log 2 (n i) = m), u i ^ 2) *
                Real.sqrt (∑ y, v y ^ 2)

/-- **[CUT-H1-REP]** Interior (H1) representation of `Y_i − M_i` on a cut (`cuts.md:128-132`). -/
def CutH1RepStmt (d : ℕ) : Prop :=
  ∀ (lamLo δ : ℝ) (Ccut : ℕ), 0 < lamLo → 0 < δ →
    ∃ ρ : ℝ, 2 < ρ ∧ ∀ b : ℝ, 2 ≤ b → b ≤ ρ → ∃ (Cl : ℕ) (Cc : ℝ), 0 ≤ Cc ∧
      ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        (∀ v, G.degree v ≤ d + 1) → ∀ (lam : V → ℝ) (W : V → ℝ),
        (∀ v, 0 ≤ lam v) → (∀ z, 0 ≤ W z) →
        ∀ (a x : V) (pre : Option V) (n : ℕ) (Vi : ℝ) (T : SCCutsPre.Cut V d),
          G.Adj a x →
          SCCutsPre.IsCut G d x pre T →
          SCCutsPre.DepthLe d pre T (n + Ccut) →
          SCCutsPre.leafMass d pre T ≤ (Ccut : ℝ) * Vi →
          (pre = none ∨ pre = some a) →
          n = SCTransport.rIdx d Vi →
          0 < Vi → Vi ≤ SCCutsPre.Vc G d W x →
          SCCutsPre.Comparable G d δ W x n →
          max (Ccut + 4) ⌈1 / δ⌉₊ ≤ n →
          (∀ γ ∈ T.S, lamLo ≤ lam (T.lab γ) ∧ lam (T.lab γ) ≤ lamc d) →
          (∀ b', pre = some b' → lam b' = 0) →
          ∃ cInt : List V → (V → Bool) → ℝ,
            (∀ σ : V → Bool, 0 < SCProb.hcMu G lam σ →
              SCCutsPre.Yrow (SCProb.hcMu G lam) a x σ -
                SCCutsPre.Mrow (SCProb.hcMu G lam) a x T σ =
                ∑ γ ∈ Walks.pfrom G x, cInt γ σ *
                  SCProb.hbRes (SCProb.hcMu G lam) (γ.getLastD x) σ) ∧
            (∀ (γ : List V) (σ : V → Bool),
              0 < SCProb.hcMu G lam (Function.update σ (γ.getLastD x) true) →
              0 < SCProb.hcMu G lam (Function.update σ (γ.getLastD x) false) →
              cInt γ (Function.update σ (γ.getLastD x) true) =
                cInt γ (Function.update σ (γ.getLastD x) false)) ∧
            (∀ (γ : List V) (σ : V → Bool), cInt γ σ ≠ 0 →
              γ.getLastD x ∉ SCCutsPre.bdry d T) ∧
            (∀ σ : V → Bool, 0 < SCProb.hcMu G lam σ →
              SCCutsPre.P12Form G d b Cc Cl (fun _ : Unit => x)
                (fun _ => SCCutsPre.rx G d W x) (fun _ γ => cInt γ σ))

/-! ## Node statements (Group C: unretained rows of (P2)) -/

/-- **[DISC-P2]** Deterministic bound for unretained `(P2)` rows via (P8) (`cuts.md:89`). -/
def DiscP2Stmt (d : ℕ) : Prop :=
  ∀ (K C m : ℕ) (Kt : ℝ), 0 < Kt → ∃ C' : ℝ, 0 ≤ C' ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) → ∀ (A : Finset V) (ι : Type) [Fintype ι] [DecidableEq ι]
        (a x : ι → V) (Vi : ι → ℝ) (T : ι → SCCutsPre.Cut V d),
        (∀ i, G.Adj (a i) (x i)) →
        (∀ i, x i ∈ A) →
        (∀ z, (univ.filter (fun i => x i = z)).card ≤ m) →
        (∀ i, SCCutsPre.V0c G d (x i) ≤ Vi i) →
        (∀ i, Vi i ≤ 1) →
        (∀ i, SCCutsPre.IsAdmCut G d G K C (x i) none (SCTransport.rIdx d (Vi i)) (Vi i) (T i)) →
        ∀ σ : V → Bool,
          ∑ i ∈ discSetP2 G d Kt A x Vi,
            SCCutsPre.Mrow (SCCutsPre.muC G d) (a i) (x i) (T i) σ ^ 2 ≤
          C' * SCTransport.thetaDy G d Kt A

/-! ## Node statements (Group D: (P3) separation, bad roots, subtype & charge bridges) -/

/-- **[CUT-CONDE-SEP]** Spatial Markov on a forward cut with vacant pivot (`cuts.md:62,156`). -/
def CutCondESepStmt (d : ℕ) : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    ∀ (lam : V → ℝ), (∀ v, 0 ≤ lam v) →
    ∀ (S : Finset V) (a x : V) (T : SCCutsPre.Cut V d),
      SCCutsPre.IsCut G d x (some a) T →
      lam a = 0 →
      (∀ γ ∈ T.S, T.lab γ ∉ S) →
      ∀ σ : V → Bool, 0 < SCProb.hcMu G lam σ →
        SCCutsPre.condE (SCProb.hcMu G lam) (SCCutsPre.bdry d T ∪ S) (SCCutsPre.occB x) σ =
          SCCutsPre.condE (SCProb.hcMu G lam) (SCCutsPre.bdry d T) (SCCutsPre.occB x) σ

/-- **[P3-CUT-SEP]** Tower property + conditional Jensen for `(P3)` (`cuts.md:156`). -/
def P3CutSepStmt (d : ℕ) : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    ∀ (lam : V → ℝ), (∀ v, 0 ≤ lam v) →
    ∀ (S : Finset V) (ι : Type) [Fintype ι] [DecidableEq ι]
      (a x : ι → V) (T : ι → SCCutsPre.Cut V d),
      (∀ i, SCCutsPre.IsCut G d (x i) (some (a i)) (T i)) →
      (∀ i, lam (a i) = 0) →
      (∀ i, ∀ γ ∈ (T i).S, (T i).lab γ ∉ S) →
      ∀ c : ℝ, 0 ≤ c →
        SCPositive.logMGF (SCProb.hcMu G lam)
          (fun σ => c * ∑ i, (SCCutsPre.condE (SCProb.hcMu G lam) S (SCCutsPre.occB (x i)) σ -
            SCCutsPre.Ex (SCProb.hcMu G lam) (SCCutsPre.occB (x i))) ^ 2) ≤
        SCPositive.logMGF (SCProb.hcMu G lam)
          (fun σ => c * ∑ i, SCCutsPre.Mrow (SCProb.hcMu G lam) (a i) (x i) (T i) σ ^ 2)

open Classical in
/-- **[P3-BAD-ROOTS]** Zero, multiply-attached, crowded, and unretained `(P3)` roots (`cuts.md:62,84`). -/
def P3BadRootsStmt (d : ℕ) : Prop :=
  ∀ (lamLo : ℝ) (L : ℕ), 0 < lamLo → ∃ C : ℝ, 0 ≤ C ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) → ∀ (Pth : List V), SCTransport.IsSimplePath G Pth → Pth ≠ [] →
      ∀ par : V → Option V,
        SCForest.IsBFSForest (Walks.exG G Pth.toFinset) (SCCutsPre.exRoots G Pth) par →
      ∀ (Kt : ℝ), 0 < Kt → ∀ lam : V → ℝ, SCCutsPre.LamExt G d Pth lamLo lam →
      ∀ σ : V → Bool, 0 < SCProb.hcMu G lam σ →
        ∑ x ∈ (SCCutsPre.exRoots G Pth).filter (fun x =>
            ¬ (0 < lam x ∧ (SCCutsPre.pivots G Pth x).card = 1 ∧
               x ∉ SCCutsPre.crowdSet (Walks.exG G Pth.toFinset) (SCCutsPre.exRoots G Pth) par L ∧
               SCCutsPre.Retained G d Kt (SCTransport.setA G Pth)
                 (SCCutsPre.dyScale (SCCutsPre.rx G d (SCCutsPre.Wext G d Pth par L) x)) x)),
          (SCCutsPre.condE (SCProb.hcMu G lam)
              (SCCutsPre.crowdSet (Walks.exG G Pth.toFinset) (SCCutsPre.exRoots G Pth) par L)
              (SCCutsPre.occB x) σ -
            SCCutsPre.Ex (SCProb.hcMu G lam) (SCCutsPre.occB x)) ^ 2 ≤
          C * (SCTransport.thetaDy G d Kt (SCTransport.setA G Pth) +
            ∑ z, SCCutsPre.Wext G d Pth par L z)

/-- **[IND-GRAPH-BRIDGE]** Exterior graph, BFS forest, and `crowdW` lift to `↥P.S` (`cuts.md:24`). -/
def IndGraphBridgeStmt (d : ℕ) : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (l : List V),
    Walks.IsLive P.GS P.root l →
    ∀ par : V → Option V, SCForest.IsBFSForest (SCForest.exH P l) (SCForest.exX P l) par →
      (∀ v : ↥P.S, (indGS P).degree v ≤ d + 1) ∧
      SCTransport.IsSimplePath (indGS P) (liftPath P l).reverse ∧
      (liftPath P l).reverse ≠ [] ∧
      SCForest.IsBFSForest
        (Walks.exG (indGS P) (liftPath P l).reverse.toFinset)
        (SCCutsPre.exRoots (indGS P) (liftPath P l).reverse)
        (liftPar P par) ∧
      (∀ h : ℕ,
        SCForest.crowdW
          (Walks.exG (indGS P) (liftPath P l).reverse.toFinset)
          (SCCutsPre.exRoots (indGS P) (liftPath P l).reverse) d (liftPar P par) h =
        SCForest.crowdW (SCForest.exH P l) (SCForest.exX P l) d par h) ∧
      (∀ (L : ℕ) (v : ↥P.S),
        v ∈ SCCutsPre.crowdSet
            (Walks.exG (indGS P) (liftPath P l).reverse.toFinset)
            (SCCutsPre.exRoots (indGS P) (liftPath P l).reverse) (liftPar P par) L ↔
          v.1 ∈ SCArms.crowdSet (SCForest.exH P l) (SCForest.exX P l) par L) ∧
      (∀ v : ↥P.S,
        v ∈ SCCutsPre.exRoots (indGS P) (liftPath P l).reverse ↔ v.1 ∈ SCForest.exX P l) ∧
      (∀ v ∈ SCForest.exX P l, v ∈ P.S)

/-- **[HCE-EXH-EQ-HCMU]** Hard-core expectation on `exH P l` equals `hcMu` on `↥P.S` (`cuts.md:24-26`). -/
def HcEExHEqStmt (d : ℕ) : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (l : List V),
    Walks.IsLive P.GS P.root l →
    ∀ par : V → Option V, SCForest.IsBFSForest (SCForest.exH P l) (SCForest.exX P l) par →
    ∀ (L : ℕ) (lm : ℝ), 0 < lm →
    ∀ b : V → ℝ,
      (∀ v ∈ SCForest.exX P l, b v = 0 ∨ (lm ≤ b v ∧ b v ≤ lamc d)) →
      (∀ v ∉ SCForest.exX P l, b v = lamc d) →
      SCCutsPre.LamExt (indGS P) d (liftPath P l).reverse (min lm (lamc d)) (extLam P l b) ∧
      ∀ c : ℝ,
        SCClock.hcE (SCForest.exH P l) b univ
          (fun I => Real.exp (c * ∑ i ∈ SCForest.exX P l,
            (condOcc (SCForest.exH P l) b
                (SCArms.crowdSet (SCForest.exH P l) (SCForest.exX P l) par L)
                (I ∩ SCArms.crowdSet (SCForest.exH P l) (SCForest.exX P l) par L) i -
              SCClock.hcE (SCForest.exH P l) b univ (SCClock.occ i)) ^ 2)) =
        Real.exp (SCPositive.logMGF (SCProb.hcMu (indGS P) (extLam P l b))
          (fun σ => c * ∑ i ∈ SCCutsPre.exRoots (indGS P) (liftPath P l).reverse,
            (SCCutsPre.condE (SCProb.hcMu (indGS P) (extLam P l b))
                (SCCutsPre.crowdSet
                  (Walks.exG (indGS P) (liftPath P l).reverse.toFinset)
                  (SCCutsPre.exRoots (indGS P) (liftPath P l).reverse) (liftPar P par) L)
                (SCCutsPre.occB i) σ -
              SCCutsPre.Ex (SCProb.hcMu (indGS P) (extLam P l b)) (SCCutsPre.occB i)) ^ 2))

/-- **[PATHCOST-TO-CHARGE]** Lift a path cost on `↥P.S` to a bare-walk `IsCharge` (`cuts.md:26`). -/
def PathCostToChargeStmt (d : ℕ) : Prop :=
  ∀ Zp : SCTransport.PathFam, SCTransport.IsPathCost d Zp →
    ∃ c C₁ : ℝ, 0 < c ∧
      ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (n : ℕ), P.S.card ≤ n →
        ∀ N : ℕ, ∃ Z : Word d N → ℝ, SCForest.IsCharge d N n c C₁ Z ∧
          ∀ (w : Word d N) (t : ℕ) (ht : t ≤ N), P.bareLiveP t (SCGreen.wpre w t ht) →
            Zp ↥P.S (indGS P) (liftPath P (SCGreen.barePath P (SCGreen.wpre w t ht))).reverse ≤ Z w

/-! ## Target statements of CUTS-UL -/

/-- **[PC-ZBAT]** `zBat` is a path cost for `Kth ≥ K₀`, `c0 > 0`, `Cj : ℕ` (`cuts.md:117`). -/
def PcZBatStmt (d : ℕ) : Prop :=
  ∃ K₀ : ℝ, 1 ≤ K₀ ∧ ∀ Kth : ℝ, K₀ ≤ Kth → ∀ (c0 : ℝ) (Cj : ℕ), 0 < c0 →
    SCTransport.IsPathCost d (fun V _ _ G _ Pth => SCBatches.zBat G d Kth c0 Cj Pth)

/-- **[UL-MAIN]** Unified §3.2 assembly over one law class given (P12) and (P13) (`cuts.md` §3.2, M-6). -/
def ULMainStmt (d : ℕ) : Prop :=
  ∀ (lamLo Kth Cb δ : ℝ) (mult Kb Ccut : ℕ),
    0 < lamLo → 0 < Kth → 0 ≤ Cb → 0 < δ → 1 ≤ Kb →
    ∃ (c0 : ℝ) (Cj : ℕ) (c C : ℝ), 0 < c0 ∧ 0 < c ∧ 0 ≤ C ∧
      ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        (∀ v, G.degree v ≤ d + 1) →
        ∀ (Pth : List V) (lam : V → ℝ) (O : Finset V) (W : V → ℝ) (Gm : SimpleGraph V)
          (ι : Type) [Fintype ι] [DecidableEq ι] (a x : ι → V) (pre : ι → Option V)
          (n : ι → ℕ) (Vi : ι → ℝ) (T : ι → SCCutsPre.Cut V d),
          ULSet G d lamLo Kth Cb δ mult Kb Ccut Pth lam O W Gm a x pre n Vi T →
          SCPositive.logMGF (SCProb.hcMu G lam)
            (fun σ => c * ∑ i, SCCutsPre.Mrow (SCProb.hcMu G lam) (a i) (x i) (T i) σ ^ 2) ≤
            C * (SCBatches.zBat G d Kth c0 Cj Pth + ∑ z, W z)

/-- **[COMP-P2]** `(P2)` on the retained comparable rows (`cuts.md:20,117-156`, export to `CUTS-P2`). -/
def CompP2Stmt (d : ℕ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ (K C m : ℕ) (Kt : ℝ), 1 ≤ Kt →
    ∃ (c0 : ℝ) (Cj : ℕ) (c C' : ℝ), 0 < c0 ∧ 0 < c ∧ 0 ≤ C' ∧
      ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        (∀ v, G.degree v ≤ d + 1) → ∀ (Pth : List V) (ι : Type) [Fintype ι] [DecidableEq ι]
          (a x : ι → V) (Vi : ι → ℝ) (T : ι → SCCutsPre.Cut V d),
          (∀ i, G.Adj (a i) (x i)) →
          (∀ i, x i ∈ SCTransport.setA G Pth) →
          (∀ z, (univ.filter (fun i => x i = z)).card ≤ m) →
          (∀ i, SCCutsPre.V0c G d (x i) ≤ Vi i) →
          (∀ i, Vi i ≤ 1) →
          (∀ i, SCCutsPre.IsAdmCut G d G K C (x i) none (SCTransport.rIdx d (Vi i)) (Vi i) (T i)) →
          SCPositive.logMGF (SCCutsPre.muC G d)
            (fun σ => c * ∑ i ∈ compSetP2 G d Kt δ (SCTransport.setA G Pth) x Vi,
              SCCutsPre.Mrow (SCCutsPre.muC G d) (a i) (x i) (T i) σ ^ 2) ≤
            C' * (SCBatches.zBat G d Kt c0 Cj Pth + ∑ i, Vi i)

/-- **[P3-GRAPH]** Graph-level `(P3)` milestone (`cuts.md:22-28`). -/
def P3GraphStmt (d : ℕ) : Prop :=
  ∀ (lm : ℝ) (L : ℕ) (Kt : ℝ), 0 < lm → 1 ≤ Kt →
    ∃ (c0 : ℝ) (Cj : ℕ) (c C : ℝ), 0 < c0 ∧ 0 < c ∧ 0 ≤ C ∧
      ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        (∀ v, G.degree v ≤ d + 1) → ∀ (Pth : List V), SCTransport.IsSimplePath G Pth → Pth ≠ [] →
        ∀ par : V → Option V,
          SCForest.IsBFSForest (Walks.exG G Pth.toFinset) (SCCutsPre.exRoots G Pth) par →
        ∀ lam : V → ℝ, SCCutsPre.LamExt G d Pth lm lam →
          SCPositive.logMGF (SCProb.hcMu G lam)
            (fun σ => c * ∑ i ∈ SCCutsPre.exRoots G Pth,
              (SCCutsPre.condE (SCProb.hcMu G lam)
                  (SCCutsPre.crowdSet (Walks.exG G Pth.toFinset) (SCCutsPre.exRoots G Pth) par L)
                  (SCCutsPre.occB i) σ -
                SCCutsPre.Ex (SCProb.hcMu G lam) (SCCutsPre.occB i)) ^ 2) ≤
            C * (SCBatches.zBat G d Kt c0 Cj Pth + SCCutsPre.p5Cost G d Pth par L)

/-- **[P3-WORD]** DirectedProblem-level `(P3)` milestone (`cuts.md:22-28`; defeq to `SCInterp.P3Stmt d`). -/
def P3WordStmt (d : ℕ) : Prop :=
  ∀ lm : ℝ, 0 < lm → ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∃ c C c₁ C₁ : ℝ, 0 < c ∧ 0 ≤ C ∧ 0 < c₁ ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (n : ℕ), P.S.card ≤ n →
      ∀ N : ℕ, ∃ Z : Word d N → ℝ, SCForest.IsCharge d N n c₁ C₁ Z ∧
        ∀ (w : Word d N) (t : ℕ) (ht : t ≤ N), P.bareLiveP t (SCGreen.wpre w t ht) →
          ∀ par : V → Option V, SCForest.IsBFSForest
              (SCForest.exH P (SCGreen.barePath P (SCGreen.wpre w t ht)))
              (SCForest.exX P (SCGreen.barePath P (SCGreen.wpre w t ht))) par →
          ∀ b : V → ℝ,
            (∀ v ∈ SCForest.exX P (SCGreen.barePath P (SCGreen.wpre w t ht)),
              b v = 0 ∨ (lm ≤ b v ∧ b v ≤ lamc d)) →
            (∀ v ∉ SCForest.exX P (SCGreen.barePath P (SCGreen.wpre w t ht)), b v = lamc d) →
            SCClock.hcE (SCForest.exH P (SCGreen.barePath P (SCGreen.wpre w t ht))) b univ
                (fun I => Real.exp (c * ∑ i ∈ SCForest.exX P (SCGreen.barePath P (SCGreen.wpre w t ht)),
                  (condOcc (SCForest.exH P (SCGreen.barePath P (SCGreen.wpre w t ht))) b
                      (SCArms.crowdSet (SCForest.exH P (SCGreen.barePath P (SCGreen.wpre w t ht)))
                        (SCForest.exX P (SCGreen.barePath P (SCGreen.wpre w t ht))) par L)
                      (I ∩ SCArms.crowdSet (SCForest.exH P (SCGreen.barePath P (SCGreen.wpre w t ht)))
                        (SCForest.exX P (SCGreen.barePath P (SCGreen.wpre w t ht))) par L) i -
                    SCClock.hcE (SCForest.exH P (SCGreen.barePath P (SCGreen.wpre w t ht))) b univ
                      (SCClock.occ i)) ^ 2)) ≤
              Real.exp (C * Z w)

end CritFPTAS.SCCutsUL
