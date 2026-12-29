import CritFPTAS.SCCutsPreDefs
import CritFPTAS.SCPositiveDefs
import CritFPTAS.SCClockHC
import CritFPTAS.AHBias
import CritFPTAS.SCForestDefs
import CritFPTAS.SCGreenDefs

/-!
# CUTS-PIVOT (obligation `cutspivot`): definitions and statement propositions (sorry-free)

Spin-core cluster **CUTS-PIVOT** (`reports/simplify/phase0/CORRECTED-DAG.md` §2.4, split NEW-1 of
SC-CUTS, simplification R-8): `proof/cuts.md` §5 (`(P21)` folded into `(P22)`), feeding `SC-CHAIN`
(`SCChain.P22Stmt`). Design report: `formalization/reports/CUTSPIVOT-design.md`.

This module contains **only fixed Lean definitions** (P16) and `Prop`-valued statement
abbreviations (`…Stmt`) of the pending interface, the 9 proof-DAG nodes, and the 3 targets. It
imports only sorry-free root modules. Downstream consumers (`SC-CHAIN`) and node provers import
this module without importing `SCCutsPivotNodes.lean`.

## Interface hypothesis (`LOCAL_WORKFLOW.md` §4c)

* `P2FStmt d` — **INTERFACE-PENDING (CUTS-P2)** (`proof/cuts.md:12–22`, R-8): `(P2)` forward-cut
  exponential moment bound for `(P1)`-admissible full cuts on `A = setA G P`. Reconciled at
  CUTS-P2 freeze.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open Finset

namespace CritFPTAS.SCCutsPivot

/-! ## §1. Fixed definitions (P16) -/

section defs

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Exterior-stop squared-mass envelope `∑_{l ≥ 1} d^{-l} b_x^+(l)` on `x ∈ exRoots G P`
(`proof/cuts.md:278–279`). -/
def wpiv (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) (P : List V) (x : V) : ℝ :=
  if x ∈ SCCutsPre.exRoots G P then
    ∑' l : ℕ, ((d : ℝ)⁻¹) ^ (l + 1) * SCCutsPre.bExt G d P x (l + 1)
  else 0

/-- Row weight `V_i = min 1 (V₀(x) + wpiv(x))` for cuts §5 (`proof/cuts.md:279`). -/
def Vpiv (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) (P : List V) (x : V) : ℝ :=
  min 1 (SCCutsPre.V0c G d x + wpiv G d P x)

/-- Graph-level path bias `𝒴(G, P) = ∑_{a ∈ P} ∑_{y ∈ N_G[a]} (μ σ_y − p₀)²`
(`proof/cuts.md:284`). -/
def graphPathBias (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) (P : List V) : ℝ :=
  ∑ a ∈ P.toFinset, ∑ y ∈ insert a (G.neighborFinset a),
    (SCCutsPre.Ex (SCCutsPre.muC G d) (SCCutsPre.occB y) - AH.p0 d) ^ 2

/-- Conditional occupancy `E_{G[T], b}[σ_i | σ_S = ω]` on an explicit vertex set `T`
(`proof/cuts.md:285`; defeq to `SCChain.condOccOn`). -/
def condOccOn (G : SimpleGraph V) [DecidableRel G.Adj] (b : V → ℝ) (T S ω : Finset V) (i : V) :
    ℝ :=
  SCClock.hcE G b T (fun J => if J ∩ S = ω then SCClock.occ i J else 0) /
    SCClock.hcE G b T (fun J => if J ∩ S = ω then 1 else 0)

/-- Total vertex bias along the bare path `∑_{a ∈ P} vertexCost P a`
(`proof/cuts.md:284`; defeq to `SCChain.pathBias`). -/
def pathBias {d : ℕ} (P : DirectedProblem V d) (l : List V) : ℝ :=
  ∑ a ∈ l.toFinset, AH.vertexCost P a

end defs

section pathcost

/-- Explicit path cost for `(P21)`–`(P22)` (`proof/cuts.md:277–279`): pair-path count `pcN1a`,
extra-charge sum `1 + ∑_A cutCharge`, and `1 + ∑_A V₀`. -/
def zPiv {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (d : ℕ) (P : List V) : ℝ :=
  SCPathCount.pcN1a d V G P +
    (1 + ∑ a ∈ SCTransport.setA G P, SCCutsPre.cutCharge G d a) +
    (1 + ∑ a ∈ SCTransport.setA G P, SCCutsPre.V0c G d a)

end pathcost

section subtypeBridge

variable {V : Type*} [DecidableEq V] {d : ℕ}

/-- The problem graph `G[S]` induced on the subtype `↥P.S` (`proof/cuts.md:272`). -/
def indGS (P : DirectedProblem V d) : SimpleGraph ↥P.S :=
  P.GS.induce (P.S : Set V)

instance instDecidableRelIndGS (P : DirectedProblem V d) : DecidableRel (indGS P).Adj :=
  fun u v => inferInstanceAs (Decidable (P.GS.Adj u.1 v.1))

/-- Lift a vertex list inside `P.S` into `↥P.S` (`proof/cuts.md:272`). -/
def liftPath (P : DirectedProblem V d) (l : List V) : List ↥P.S :=
  l.filterMap (fun v => if h : v ∈ P.S then some ⟨v, h⟩ else none)

end subtypeBridge

/-! ## §2. INTERFACE-PENDING hypothesis (CUTS-P2) -/

/-- **INTERFACE-PENDING (CUTS-P2)** (`proof/cuts.md:12–22`, R-8): `(P2)` forward-prediction bound
`log E_μ exp(c ∑_i F_i²) ≤ C(Z(P) + ∑_i V_i)` for full `(P1)`-admissible cuts at roots in
`A = setA G P` with bounded multiplicity and `1 ≤ K`, with a `(Q1)` path cost `Z`. Reconciled at
CUTS-P2 freeze. -/
def P2FStmt (d : ℕ) : Prop :=
  ∀ (K C₁ m₀ : ℕ), 1 ≤ K →
    ∃ (Z : SCTransport.PathFam) (c C : ℝ),
      SCTransport.IsPathCost d Z ∧ 0 < c ∧ 0 ≤ C ∧
      ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        (∀ v, G.degree v ≤ d + 1) → ∀ P : List V, SCTransport.IsSimplePath G P → P ≠ [] →
        ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (a x : ι → V) (Vi : ι → ℝ)
          (T : ι → SCCutsPre.Cut V d),
          (∀ i, G.Adj (a i) (x i)) →
          (∀ i, x i ∈ SCTransport.setA G P) →
          (∀ y, (univ.filter (fun i => x i = y)).card ≤ m₀) →
          (∀ i, SCCutsPre.V0c G d (x i) ≤ Vi i) →
          (∀ i, Vi i ≤ 1) →
          (∀ i, SCCutsPre.IsAdmCut G d G K C₁ (x i) none
            (SCTransport.rIdx d (Vi i)) (Vi i) (T i)) →
          SCPositive.logMGF (SCCutsPre.muC G d)
              (fun σ => c * ∑ i, SCCutsPre.Frow (SCCutsPre.muC G d) (a i) (x i) (T i) σ ^ 2) ≤
            C * (Z V G P + ∑ i, Vi i)

/-! ## §3. Node statement propositions (9 nodes) -/

/-- **[PC-ZPIV]** (`proof/cuts.md:277–279`): `zPiv` is a `(Q1)` path cost. -/
def PcZPivStmt (d : ℕ) : Prop :=
  SCTransport.IsPathCost d (fun V _ _ G _ P => zPiv G d P)

/-- **[WPIV-BOUND]** (`proof/cuts.md:277–279`): `wpiv ≥ 0`, `V₀ ≤ Vpiv ≤ 1`, multiply-attached
root count `≤ C · zPiv`, `∑_X wpiv ≤ C · zPiv`, and `∑_X Vpiv ≤ C · zPiv`. -/
def WpivBoundStmt (d : ℕ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) → ∀ (P : List V),
        (∀ x, 0 ≤ wpiv G d P x) ∧
        (∀ x, SCCutsPre.V0c G d x ≤ Vpiv G d P x ∧ Vpiv G d P x ≤ 1) ∧
        (((SCCutsPre.exRoots G P).filter (fun x => 2 ≤ (SCCutsPre.pivots G P x).card)).card : ℝ) ≤
          C * zPiv G d P ∧
        (∑ x ∈ SCCutsPre.exRoots G P, wpiv G d P x ≤ C * zPiv G d P) ∧
        (∑ x ∈ SCCutsPre.exRoots G P, Vpiv G d P x ≤ C * zPiv G d P)

/-- **[CUT-PIV]** (`proof/cuts.md:277–280`): for every singly attached `x ∈ exRoots G P` with
unique pivot `a`, there is a `(P1)`-admissible full cut `T` at `(rIdx (Vpiv x), Vpiv x)` with
balance constant `K ≥ 1` whose forward part `fwdPart d T a` is a forward cut with interior
disjoint from `P`. -/
def CutPivStmt (d : ℕ) : Prop :=
  ∃ K C : ℕ, 1 ≤ K ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) → ∀ (P : List V) (x a : V),
        x ∈ SCCutsPre.exRoots G P → SCCutsPre.pivots G P x = {a} →
        ∃ T : SCCutsPre.Cut V d,
          SCCutsPre.IsAdmCut G d G K C x none
            (SCTransport.rIdx d (Vpiv G d P x)) (Vpiv G d P x) T ∧
          SCCutsPre.IsCut G d x (some a) (SCCutsPre.fwdPart d T a) ∧
          ∀ γ ∈ (SCCutsPre.fwdPart d T a).S, T.lab γ ∉ P.toFinset

/-- **[HC-MARKOV-SEP]** (`proof/cuts.md:280`): hard-core spatial Markov property across a vertex
separator `B₀ ⊆ S` with `Disjoint I S`, `x ∈ I`, and `N_G(I) ⊆ I ∪ B₀`. -/
def HcMarkovSepStmt : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (lam : V → ℝ), (∀ v, 0 ≤ lam v) →
    ∀ (I B₀ S : Finset V) (x : V),
      B₀ ⊆ S → Disjoint I S → x ∈ I →
      (∀ u ∈ I, ∀ v : V, G.Adj u v → v ∈ I ∪ B₀) →
      ∀ σ : V → Bool, 0 < SCProb.hcMu G lam σ →
        SCCutsPre.condE (SCProb.hcMu G lam) S (SCCutsPre.occB x) σ =
          SCCutsPre.condE (SCProb.hcMu G lam) B₀ (SCCutsPre.occB x) σ

/-- **[PIVOT-TOWER-JENSEN]** (`proof/cuts.md:280–283`): on rows with full cuts `T i` whose forward
parts `fwdPart d (T i) (a i)` are forward cuts with interiors disjoint from `P`, tower + Markov
separation + conditional Jensen give `logMGF μ (c ∑ |E_μ[Y_i | σ_P]|²) ≤ logMGF μ (c ∑ F_i²)`. -/
def PivotTowerJensenStmt (d : ℕ) : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    ∀ (P : List V) (ι : Type) [Fintype ι] [DecidableEq ι]
      (a x : ι → V) (T : ι → SCCutsPre.Cut V d),
      (∀ i, a i ∈ P.toFinset) →
      (∀ i, G.Adj (a i) (x i)) →
      (∀ i, SCCutsPre.IsCut G d (x i) none (T i)) →
      (∀ i, SCCutsPre.IsCut G d (x i) (some (a i)) (SCCutsPre.fwdPart d (T i) (a i))) →
      (∀ i, ∀ γ ∈ (SCCutsPre.fwdPart d (T i) (a i)).S, (T i).lab γ ∉ P.toFinset) →
      ∀ c : ℝ, 0 ≤ c →
        SCPositive.logMGF (SCCutsPre.muC G d)
          (fun σ => c * ∑ i,
            SCCutsPre.condE (SCCutsPre.muC G d) P.toFinset
              (SCCutsPre.Yrow (SCCutsPre.muC G d) (a i) (x i)) σ ^ 2) ≤
        SCPositive.logMGF (SCCutsPre.muC G d)
          (fun σ => c * ∑ i,
            SCCutsPre.Frow (SCCutsPre.muC G d) (a i) (x i) (T i) σ ^ 2)

/-- **[P21-TO-P22-PT]** (`proof/cuts.md:283–289`): pointwise on `0 < muC G d σ`, the `(P22)` sum is
bounded by `2 ∑_{X1} |E_μ[Y_i | σ_P]|² + C (#X2 + graphPathBias G d P)`. -/
def P21ToP22PtStmt (d : ℕ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) → ∀ (P : List V),
        let X1 := (SCCutsPre.exRoots G P).filter (fun x => (SCCutsPre.pivots G P x).card = 1)
        let X2 := (SCCutsPre.exRoots G P).filter (fun x => 2 ≤ (SCCutsPre.pivots G P x).card)
        ∀ (a : ↥X1 → V), (∀ i : ↥X1, SCCutsPre.pivots G P i.1 = {a i}) →
        ∀ σ : V → Bool, 0 < SCCutsPre.muC G d σ →
          (∑ u ∈ P.toFinset, if σ u then 0 else
            ∑ x ∈ (SCCutsPre.exRoots G P).filter (fun x => G.Adj u x),
              (SCCutsPre.condE (SCCutsPre.muC G d) P.toFinset (SCCutsPre.occB x) σ -
                AH.pd d) ^ 2) ≤
            2 * (∑ i : ↥X1,
              SCCutsPre.condE (SCCutsPre.muC G d) P.toFinset
                (SCCutsPre.Yrow (SCCutsPre.muC G d) (a i) i.1) σ ^ 2) +
            C * ((X2.card : ℝ) + graphPathBias G d P)

/-- **[IND-PATH-GEOM]** (`proof/cuts.md:272, 283–288`): lift `P.GS`, a bare-live path `l`, and
`SCForest.exX P l` to the induced graph `indGS P` on `↥P.S`. -/
def IndPathGeomStmt (d : ℕ) : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (l : List V),
    Walks.IsLive P.GS P.root l →
      (∀ v : ↥P.S, (indGS P).degree v ≤ d + 1) ∧
      SCTransport.IsSimplePath (indGS P) (liftPath P l).reverse ∧
      (liftPath P l).reverse ≠ [] ∧
      (∀ v ∈ l.toFinset, v ∈ P.S) ∧
      (∀ v : ↥P.S, v ∈ (liftPath P l).reverse.toFinset ↔ v.1 ∈ l.toFinset) ∧
      (∀ v ∈ SCForest.exX P l, v ∈ P.S) ∧
      (∀ v : ↥P.S,
        v ∈ SCCutsPre.exRoots (indGS P) (liftPath P l).reverse ↔ v.1 ∈ SCForest.exX P l)

/-- **[HCE-P22-BRIDGE]** (`proof/cuts.md:283–288`): exact equality of the `SCClock.hcE` MGF on
`P.S` with `exp (logMGF (muC (indGS P) d) ...)`, and of `graphPathBias` with `pathBias`. -/
def HcEP22BridgeStmt (d : ℕ) : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (l : List V),
    Walks.IsLive P.GS P.root l →
    ∀ c : ℝ,
      SCClock.hcE P.GS (fun _ => lamc d) P.S
          (fun I => Real.exp (c *
            ∑ a ∈ l.toFinset, if a ∈ I then 0 else
              ∑ x ∈ (SCForest.exX P l).filter (fun x => P.GS.Adj a x),
                (condOccOn P.GS (fun _ => lamc d) P.S l.toFinset (I ∩ l.toFinset) x -
                  AH.pd d) ^ 2)) =
        Real.exp (SCPositive.logMGF (SCCutsPre.muC (indGS P) d)
          (fun σ => c *
            ∑ a ∈ (liftPath P l).reverse.toFinset, if σ a then 0 else
              ∑ x ∈ (SCCutsPre.exRoots (indGS P) (liftPath P l).reverse).filter
                  (fun x => (indGS P).Adj a x),
                (SCCutsPre.condE (SCCutsPre.muC (indGS P) d)
                  (liftPath P l).reverse.toFinset (SCCutsPre.occB x) σ - AH.pd d) ^ 2)) ∧
      graphPathBias (indGS P) d (liftPath P l).reverse = pathBias P l

/-- **[PATHCOST-TO-CHARGE]** (`proof/cuts.md:277`): lift any `(Q1)` path cost on `↥P.S` to a
bare-walk charge `SCForest.IsCharge` on `Word d N`. -/
def PathCostToChargeStmt (d : ℕ) : Prop :=
  ∀ Zp : SCTransport.PathFam, SCTransport.IsPathCost d Zp →
    ∃ c C₁ : ℝ, 0 < c ∧
      ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (n : ℕ), P.S.card ≤ n →
        ∀ N : ℕ, ∃ Z : Word d N → ℝ, SCForest.IsCharge d N n c C₁ Z ∧
          ∀ (w : Word d N) (t : ℕ) (ht : t ≤ N), P.bareLiveP t (SCGreen.wpre w t ht) →
            Zp ↥P.S (indGS P) (liftPath P (SCGreen.barePath P (SCGreen.wpre w t ht))).reverse ≤ Z w

/-! ## §4. Target statement propositions -/

/-- **[P22-GRAPH]** (`proof/cuts.md:270–290`, R-8): graph-level `(P22)` (with `(P21)` folded in)
under the critical law `μ` on any finite graph of max degree `≤ d + 1` and simple nonempty path
`P`, with a `(Q1)` path cost `Z`. -/
def P22GraphStmt (d : ℕ) : Prop :=
  ∃ (Z : SCTransport.PathFam) (c C : ℝ),
    SCTransport.IsPathCost d Z ∧ 0 < c ∧ 0 ≤ C ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) → ∀ (P : List V), SCTransport.IsSimplePath G P → P ≠ [] →
        SCPositive.logMGF (SCCutsPre.muC G d)
          (fun σ => c *
            ∑ a ∈ P.toFinset, if σ a then 0 else
              ∑ x ∈ (SCCutsPre.exRoots G P).filter (fun x => G.Adj a x),
                (SCCutsPre.condE (SCCutsPre.muC G d) P.toFinset (SCCutsPre.occB x) σ -
                  AH.pd d) ^ 2) ≤
          C * (Z V G P + graphPathBias G d P)

/-- **[P22-WORD]** (`proof/cuts.md:283–288`): DirectedProblem-level `(P22)` for `SC-CHAIN`
(defeq to `SCChain.P22Stmt d`). -/
def P22WordStmt (d : ℕ) : Prop :=
  ∃ c C c₁ C₁ : ℝ, 0 < c ∧ 0 ≤ C ∧ 0 < c₁ ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (n : ℕ),
      P.S.card ≤ n → Fintype.card V ≤ n →
      ∀ N : ℕ, ∃ Z : Word d N → ℝ, SCForest.IsCharge d N n c₁ C₁ Z ∧
        ∀ (w : Word d N) (t : ℕ) (ht : t ≤ N), P.bareLiveP t (SCGreen.wpre w t ht) →
          let l := SCGreen.barePath P (SCGreen.wpre w t ht)
          SCClock.hcE P.GS (fun _ => lamc d) P.S
              (fun I => Real.exp (c *
                ∑ a ∈ l.toFinset, if a ∈ I then 0 else
                  ∑ x ∈ (SCForest.exX P l).filter (fun x => P.GS.Adj a x),
                    (condOccOn P.GS (fun _ => lamc d) P.S l.toFinset (I ∩ l.toFinset) x -
                      AH.pd d) ^ 2)) ≤
            Real.exp (C * (Z w + pathBias P l))

end CritFPTAS.SCCutsPivot
