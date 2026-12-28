import CritFPTAS.SCCutsPreDefs
import CritFPTAS.SCHeatDefs

/-!
# CUTS-PRE (obligation `sccutspre`): the frozen statements as propositions (sorry-free)

Every frozen node and target of CUTS-PRE is a `Prop` here, with its source quotation; the node
skeleton `SCCutsPreNodes.lean` states `theorem X : XStmt d := sorry` and the assembly
`SCCutsPre.lean` proves the targets from the nodes. Downstream workstreams (SC-BATCHES, SC-OVERLAP,
CUTS-UL, CUTS-SPARSE, SC-LEVELS, SC-GEOMETRY, SC-STOPS) import **this** module (sorry-free) and take
the target they need as an explicit hypothesis (`LOCAL_WORKFLOW.md` §4c). Design log
`reports/SCCUTSPRE-design.md`.

## Interface hypothesis (SC-HEAT; now in the root)

* `HeatH12Stmt d` — verbatim copy of the type of `SCHeat.heat_H12` (`SCHeat.lean`, frozen copy
  `frozen/scheat/SCHeat.lean`, sha256
  `7c61c55353f2b791f1d9deb03e548edd16c7cfadd2fb37fdc116bde11c6e8518`; definitions `SCHeatDefs.lean`
  sha256 `963c82e8…`, `SCRP.lean` sha256 `531e175a…`). SC-HEAT is now in the root
  (`SCHeatFinal`); the node `N.p9_norm` keeps the typed hypothesis, and the target `p9` discharges
  it by `fun {lamLo} hlo => SCHeat.heat_H12 hd hlo` (`SCCutsPreAsm.heatH12`).

## Version v1 (statement review, 2026-12-23; design log §13)

`CutOrigStmt` quantifies caps `n ≥ 1` (it was false at `n = 0`); `P9NormStmt` takes every balance
constant `Kb ≥ 1` (through `RowsOK`); the split of [CUT-ORIG] adds `CutRawGeomStmt`,
`MarkMassStmt`, `CutRawStmt` and `CutBalStmt`.

All other upstream inputs (TC `SCAng.critSSMGen_tc_full`, C5T, PATHCOUNT-N1 `SCPathCount.n1a`,
SC-FOREST `SCForest.forest_F1`, TRANSPORT-A `SCTransport.v0_bundle`, `v_bundle`, `q3`,
`maxPrinciple_ret`, MAXIMAL `SCProb.maximal`) are proved root theorems and are used directly.

## Conventions (P16)

Constants first (`∃ C` before the graph), `V : Type` (as `SCTransport.PathFam`), degree `≤ d+1`,
every object a fixed definition of `SCCutsPreDefs`; the constructions (`cut_orig`, `cut_ext`,
`cut_complete`) are existential over **cuts** (finite data with explicit bounds), never over
procedures.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset

namespace CritFPTAS.SCCutsPre

/-! ## Interface: SC-HEAT (H12), frozen -/

/-- **INTERFACE (SC-HEAT `heat_H12`, frozen v2).** heat.md (H12): "At one common assignment the
absolute single-site changes of the prediction admit weights `T_γ` on occurrences with
`|Δ_zM|≤Σ_{γ→z}T_γ`, `Σ_{|γ|=k}d^{−k}(d^kT_γ)^b≤C`. Here `M` is any of the root or neighbor
predictions above. The full ball may have arbitrary permanently removed sites." The type of
`@SCHeat.heat_H12 d hd`, verbatim. -/
def HeatH12Stmt (d : ℕ) : Prop :=
  ∀ {lamLo : ℝ}, 0 < lamLo →
    ∃ ρ : ℝ, 2 < ρ ∧ ∀ b : ℝ, 2 ≤ b → b ≤ ρ → ∀ Kbal : ℝ, 1 ≤ Kbal → ∀ Δ : ℕ,
      ∃ (C₀ : ℕ) (C C' : ℝ), 0 ≤ C ∧ 0 ≤ C' ∧
        ∀ (α : Type) [Fintype α] [DecidableEq α] (Z : Type*) [DecidableEq Z]
          (S P : Finset (List α)) (lab : List α → Z) (lam : List α → ℝ),
          SCHeat.PinTree d lamLo S P lam → SCHeat.IsBalanced Kbal S P → SCHeat.MultBound Δ P lab →
          ∀ (a0 : ℝ) (w : α → ℝ), |a0| + ∑ i, |w i| ≤ 1 → ∀ τ : Z → Bool,
            (∀ z : Z, |SCHeat.predObs S P lab lam (Function.update τ z true) a0 w -
                SCHeat.predObs S P lab lam (Function.update τ z false) a0 w| ≤
              ∑ γ ∈ P.filter (fun γ => lab γ = z),
                C * SCRP.truncRoute (SCHeat.msgW S P lab lam τ) C₀ γ) ∧
            (∀ k : ℕ, ∑ γ ∈ P.filter (fun γ => γ.length = k), ((d : ℝ)⁻¹) ^ k *
                ((d : ℝ) ^ k * (C * SCRP.truncRoute (SCHeat.msgW S P lab lam τ) C₀ γ)) ^ b ≤ C')

/-! ## §2: cuts — construction, completion, exterior stops, the graph–tree bridge -/

/-- **[CUT-ORIG] The geodesic balanced cut of cuts.md §2** (with Lemma IND). cuts.md:41: "The original
tree may use the stopping rule of monotone §39.1. For completeness, take each cycle of length `g`,
`H_0=⌊g/2⌋`, each arc of length `1≤h≤H_0` on it and a nonreversing stem from the root of length
`l≥b=8(H_0−h)` leading to that arc, with nonreversing concatenation. Mark the prefix at depth
`j=l+h−⌊(l−b)/4⌋`. Stop at the first mark or the cap, including missing slots as formal leaves. …
Thus the induction continues on all interior vertices. This also rules out extra interior edges and
proves the leaf multiplicity using the possible predecessors." cuts.md:43: "For this cut capped at `n`,
even before balancing, the squared leaf mass is at most `C(V_0(x)+d^{-n})`." cuts.md:47: "To ensure
balance … The new squared mass charged to an old closest leaf is at most `C d^{-2ρ(v)}` times its old
weight, summable over ancestors of each leaf … Capping an already balanced tree at any common depth
also preserves balance." For every root, full (`pre = none`) or forward (`pre = some a`), and every
cap `n ≥ 1` (no bounded-depth convention: LAYOUT-VERDICT L5). v1: `1 ≤ n` (at `n = 0` no cut exists,
since the root is interior and some leaf lies at depth `≥ 1`: `Review.cutOrig_false`). -/
def CutOrigStmt (d : ℕ) : Prop :=
  ∃ C : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    (∀ v, G.degree v ≤ d + 1) → ∀ (x : V) (pre : Option V), (∀ a, pre = some a → G.Adj x a) →
      ∀ n : ℕ, 1 ≤ n → ∃ T : Cut V d, IsCut G d x pre T ∧ IsGeod d G x T ∧ UniqGeod d G x T ∧
        IsBal d pre 4 T ∧ DepthLe d pre T n ∧
        leafMass d pre T ≤ (C : ℝ) * (V0c G d x + ((d : ℝ)⁻¹) ^ n)

/-- **[CUT-RAW-GEOM] The stopped tree is a geodesic cut** (cuts.md:41, the geometry and Lemma IND):
"Stop at the first mark or the cap, including missing slots as formal leaves. To see why this gives
the stated geometry, assume the path to a current interior point `v` is its unique geodesic. A next
neighbor at the same distance would give … an odd cycle with a half arc to `v`. This would already
mark the prefix by `v`. A closer neighbor would have to be the predecessor. If the next point at
distance one greater has two geodesics, the even cycle gives a mark by that point. Thus the
induction continues on all interior vertices. This also rules out extra interior edges." For every
cap `n ≥ 1`: a cut, geodesic in `G`, of depth `≤ n`, whose real leaves above the cap are marked
prefixes (`IsMarkPre`). (Unique geodesics then follow: `SCCutsPreLemmas.uniqGeod_of_isGeod`.) -/
def CutRawGeomStmt (d : ℕ) : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    (∀ v, G.degree v ≤ d + 1) → ∀ (x : V) (pre : Option V), (∀ a, pre = some a → G.Adj x a) →
      ∀ n : ℕ, 1 ≤ n → ∃ T : Cut V d, IsCut G d x pre T ∧ IsGeod d G x T ∧ DepthLe d pre T n ∧
        ∀ γ ∈ T.P, γ.length < n → IsMarkPre G x (route d T γ)

/-- **[MARK-MASS] The squared mass of the cycle marks** (cuts.md:45): "For marks use
`d^{-2j}≤d d^{-3l/2-g}d^{-2(H_0-h)}`. Summing over arcs, cycles and nonreversing stems gives at most
`CΣ_l d^{-l/2}G_lD(x)` up to a constant. For repeated stems, split off the first simple cycle at the
earlier occurrence on the first repeat, keep the discounted simple prefix and sum the rest by bounded
`D`, bounded nonreversing row mass and geometric discount." (`G_l` = `Walks.greenLen`, `D` =
`cycleSum`; simple paths have length `< |V|`.) -/
def MarkMassStmt (d : ℕ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj], (∀ v, G.degree v ≤ d + 1) → ∀ x : V,
      markMass G d x ≤ C * ∑ l ∈ range (Fintype.card V), (Real.sqrt d)⁻¹ ^ l *
        ∑ y, Walks.greenLen G d l x y * cycleSum G d y

/-- **[CUT-RAW] The original tree capped at `n`, before balancing** (cuts.md:43–45): "For this cut
capped at `n`, even before balancing, the squared leaf mass is at most `C(V_0(x)+d^{-n})`. Missing
slots cost `CΣ_l d^{-l}G_l m(x)` using simple prefixes, and full cap stops cost `Cd^{-n}`. For marks
use … Apply (P4) with `V_0`." -/
def CutRawStmt (d : ℕ) : Prop :=
  ∃ C : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    (∀ v, G.degree v ≤ d + 1) → ∀ (x : V) (pre : Option V), (∀ a, pre = some a → G.Adj x a) →
      ∀ n : ℕ, 1 ≤ n → ∃ T : Cut V d, IsCut G d x pre T ∧ IsGeod d G x T ∧ DepthLe d pre T n ∧
        leafMass d pre T ≤ (C : ℝ) * (V0c G d x + ((d : ℝ)⁻¹) ^ n)

/-- **[CUT-BAL] Balancing a cut** (cuts.md:47): "To ensure balance, at each old interior vertex `v`
mark all its descendants `4ρ(v)` steps below it, where `ρ(v)` is its shortest old remaining leaf
distance, then stop at the first applicable mark. The new squared mass charged to an old closest leaf
is at most `Cd^{-2ρ(v)}` times its old weight, summable over ancestors of each leaf. At an uncut `v`,
earlier ancestors impose a common cap `a` on the remaining depth, possibly infinite. Descendants
cannot impose stops closer than `ρ(v)`. Thus the new minimum is `min(a,ρ(v))`, and the maximum at
most `min(a,4ρ(v))`." Any cut has a `4`-balanced shortening that is again a cut, keeps every depth
bound and multiplies the squared leaf mass by at most `C`. -/
def CutBalStmt (d : ℕ) : Prop :=
  ∃ C : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    (∀ v, G.degree v ≤ d + 1) → ∀ (x : V) (pre : Option V) (T : Cut V d), IsCut G d x pre T →
      ∃ T' : Cut V d, IsCut G d x pre T' ∧ IsShortening d T' T ∧ IsBal d pre 4 T' ∧
        (∀ m : ℕ, DepthLe d pre T m → DepthLe d pre T' m) ∧
        leafMass d pre T' ≤ (C : ℝ) * leafMass d pre T

/-- **[P1] Admissible cuts exist** (target; cuts.md:12–15): "Choose any `V_i≥V_0(x)` up to one,
`n_i=⌈log_d(1/V_i)⌉`. Use a balanced cut `T_i` at this root such that, counting all leaf
occurrences, `max_{γ leaf}|γ|≤n_i+C`, `Σ_{γ leaf}d^{-2|γ|}≤C V_i`." For full and forward cuts, with
the geodesic condition, balance constant `4` and Lemma IND. -/
def P1Stmt (d : ℕ) : Prop :=
  ∃ C : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    (∀ v, G.degree v ≤ d + 1) → ∀ (x : V) (pre : Option V), (∀ a, pre = some a → G.Adj x a) →
      ∀ Vi : ℝ, V0c G d x ≤ Vi → Vi ≤ 1 →
        ∃ T : Cut V d, IsAdmCut G d G 4 C x pre (SCTransport.rIdx d Vi) Vi T ∧ UniqGeod d G x T

/-- **[P1-PROFILE] (P1) gives the leaf profile of (P9)** (cuts.md:107: "At depth `k=n_i−j` the leaf
mass of a row is at most `C d^{-j}` by (P1), with `j≥−O(1)`"). -/
def P1ProfileStmt (d : ℕ) : Prop :=
  ∀ K C : ℕ, ∃ C₀ : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V] (G Gm : SimpleGraph V)
    [DecidableRel G.Adj] (x : V) (pre : Option V) (Vi : ℝ) (T : Cut V d), 0 < Vi → Vi ≤ 1 →
      IsAdmCut G d Gm K C x pre (SCTransport.rIdx d Vi) Vi T →
        LeafProfile d pre T C₀ (SCTransport.rIdx d Vi)

/-- **[CUT-COMPLETE] Completing a forward specification** (cuts.md:22): "For a forward-only
specification we require it to be a shortening of the original geodesic tree in §2. Complete it with
the predecessor branch of that tree truncated at `n_i`, retaining its own balance shortening. This
preserves (P1), and balance at the root follows from the minimum depth `n_i/2−O(1)` implied by (P1)."
(The balance constant of the completed cut is a constant `K`, fixed after `C₀`: at the root it comes
from the minimum depth, not from the marks.) -/
def CutCompleteStmt (d : ℕ) : Prop :=
  ∀ C₀ : ℕ, ∃ K C : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj], (∀ v, G.degree v ≤ d + 1) → ∀ (x a : V), G.Adj x a →
      ∀ (T0 : Cut V d) (m : ℕ), IsCut G d x none T0 → IsGeod d G x T0 → IsBal d none 4 T0 →
        DepthLe d none T0 m → leafMass d none T0 ≤ (C₀ : ℝ) * (V0c G d x + ((d : ℝ)⁻¹) ^ m) →
        ∀ Vi : ℝ, V0c G d x ≤ Vi → Vi ≤ 1 → SCTransport.rIdx d Vi ≤ m →
        ∀ Tf : Cut V d, IsShortening d Tf (fwdPart d T0 a) →
          IsAdmCut G d G 4 C₀ x (some a) (SCTransport.rIdx d Vi) Vi Tf →
          ∃ T : Cut V d, IsAdmCut G d G K C x none (SCTransport.rIdx d Vi) Vi T ∧
            CutEq d (fwdPart d T a) Tf ∧ IsShortening d T T0

/-- **[CUT-EXT] The cuts of (P3)** (cuts.md:62): "Use `V` of transport with (P5), and
`n_i=r_x=⌈log_d(1/V(x))⌉` for `i=x∈X`. Delete zero rows. Multiply attached roots and roots in `S`
cost `CΣ_A V`. For every other row take the forward part of the original geodesic tree from `x`
excluding the incoming pivot, stopping also at the first subsequent hit of `S∪X`, before balancing.
Its strict interior contains no adjacency to `P` except for the initial edge. The extra terminal
weights cost at most the second term of (P5) and `CΣ_{l≥1}d^{-l}b_x^+(l)≤CV(x)`, respectively.
Balance as above to get (P1) with `V_i=V(x)`. These trees have critical activities throughout the
strict interior except at the initial root." The ambient graph of the geodesic condition is
`H = G − P`; `W` is any nonnegative weight dominating `W` of (P5). -/
def CutExtStmt (d : ℕ) : Prop :=
  ∀ L : ℕ, ∃ C : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj], (∀ v, G.degree v ≤ d + 1) → ∀ P : List V, SCTransport.IsSimplePath G P →
      P ≠ [] → ∀ par : V → Option V,
        SCForest.IsBFSForest (Walks.exG G P.toFinset) (exRoots G P) par →
        ∀ W : V → ℝ, (∀ z, 0 ≤ W z) → (∀ z, Wext G d P par L z ≤ W z) →
        ∀ x a : V, x ∈ exRoots G P → pivots G P x = {a} →
          x ∉ crowdSet (Walks.exG G P.toFinset) (exRoots G P) par L →
          ∃ T : Cut V d, IsAdmCut G d (Walks.exG G P.toFinset) 4 C x (some a) (rx G d W x)
              (Vc G d W x) T ∧
            ∀ γ ∈ T.S, γ ≠ [] → T.lab γ ∉ P.toFinset ∪ exRoots G P ∪
              crowdSet (Walks.exG G P.toFinset) (exRoots G P) par L

/-- **[CUT-MARKOV] The graph–tree bridge** (cuts.md:3 with heat.md §4: "the boundary incidences are
terminal leaves"; the spatial Markov property behind every use of (H1), (H12) on a cut): on a cut whose
interior has positive activities and whose excluded predecessor is vacant, the projection of a bounded
linear root/neighbour observable on the boundary spins is the pinned tree prediction
`SCHeat.predObs` (assignment `τ = σ`), at every assignment whose boundary configuration has positive
mass. -/
def CutMarkovStmt (d : ℕ) : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (lam : V → ℝ), (∀ v, 0 ≤ lam v) → ∀ (x : V) (pre : Option V) (T : Cut V d), IsCut G d x pre T →
      (∀ γ ∈ T.S, 0 < lam (T.lab γ)) → (∀ b, pre = some b → lam b = 0) →
      ∀ (c0 a0 : ℝ) (w : Fin (d + 1) → ℝ), (∀ k, w k ≠ 0 → [k] ∈ T.S) →
      ∀ σ : V → Bool,
        0 < ∑ τ, (if (∀ z ∈ bdry d T, τ z = σ z) then SCProb.hcMu G lam τ else 0) →
        Mcut (SCProb.hcMu G lam) T (rowObs T c0 a0 w) σ =
          c0 + SCHeat.predObs T.S T.P T.lab (fun γ => lam (T.lab γ)) σ a0 w

/-! ## (P4) -/

/-- **[P4-FAIL]** cuts.md:34: "For the nominal bare walk in `G`, the probability `b_j(x)` of a first
failure through step `j` is at most `CΣ_{l<j}G_l(D+m)(x)`. A repeat makes a simple cycle beginning at
the first occurrence of the repeated vertex, and missing slots give the other term." -/
def P4FailStmt (d : ℕ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj], (∀ v, G.degree v ≤ d + 1) → ∀ (j : ℕ) (x : V),
      Walks.failProb G d j x ≤ C * ∑ l ∈ range j, ∑ y, Walks.greenLen G d l x y *
        (cycleSum G d y + SCGen.degDefect G d y)

/-- **[P4-CHARGE] The extra charge is a bounded charge** (cuts.md:34: "Thus `Σ_{j≥1}(1+j)^{-6}b_j` is
charged by `GG_l≤C(1+l)G`. Include this function, `D, m, e, 1/n` in the inputs of `V_0`"): the bounds
`0 ≤ h ≤ C_h`, `Gh ≤ C_h` that `SCTransport.v0_bundle` takes, and `b_j ≤ (1+j)^6 h`. -/
def P4ChargeStmt (d : ℕ) : Prop :=
  ∃ Ch : ℝ, 0 ≤ Ch ∧ ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj], (∀ v, G.degree v ≤ d + 1) →
      (∀ x, 0 ≤ cutCharge G d x ∧ cutCharge G d x ≤ Ch) ∧
      (∀ x, ∑ y, Walks.greenFn G d x y * cutCharge G d y ≤ Ch) ∧
      ∀ (j : ℕ) (x : V), Walks.failProb G d j x ≤ (1 + (j : ℝ)) ^ 6 * cutCharge G d x

/-- **[P4-BALL]** cuts.md:39: "For `V(x)≤d^{-h}`, `h` large, the graph has a full tree ball of radius
`h/5` at `x`, since an extra edge or missing slot there would give a single failing word of length at
most `2h/5+O(1)`." Stated from the failure bounds that (P4) gives at `x`. -/
def P4BallStmt (d : ℕ) : Prop :=
  ∀ C : ℝ, 0 ≤ C → ∃ h₀ : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj], (∀ v, G.degree v ≤ d + 1) → ∀ (x : V) (h : ℕ), h₀ ≤ h →
      (∀ j : ℕ, Walks.failProb G d j x ≤ C * (1 + (j : ℝ)) ^ 6 * ((d : ℝ)⁻¹) ^ h) →
        FullBall G d x (h / 5)

/-- **[P4] (target)** cuts.md:36–39: "`b_j(x)≤C(1+j)^6V_0(x)`, `G_jV≤C(1+j)^5V`" (P4), and "For
`V(x)≤d^{-h}`, `h` large, the graph has a full tree ball of radius `h/5` at `x`" (stated with the
weaker hypothesis `V_0(x) ≤ d^{-h}`; `V_0 ≤ V`). -/
def P4Stmt (d : ℕ) : Prop :=
  ∃ (C : ℝ) (h₀ : ℕ), 0 ≤ C ∧ ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj], (∀ v, G.degree v ≤ d + 1) →
      (∀ (j : ℕ) (x : V), Walks.failProb G d j x ≤ C * (1 + (j : ℝ)) ^ 6 * V0c G d x) ∧
      (∀ W : V → ℝ, (∀ z, 0 ≤ W z) → ∀ (j : ℕ) (x : V),
        ∑ y, Walks.greenLen G d j x y * Vc G d W y ≤ C * (1 + (j : ℝ)) ^ 5 * Vc G d W x) ∧
      ∀ (x : V) (h : ℕ), h₀ ≤ h → V0c G d x ≤ ((d : ℝ)⁻¹) ^ h → FullBall G d x (h / 5)

/-! ## (P5) -/

/-- **[P5] (target)** cuts.md:52–60: "Then the following extra weight, supported on `X`, has
`‖W‖_1≤CZ(P)`: `W(x)=Σ_{J≥1}(1+J)^{-6}b_x^+(J)+Σ_{γ:x→S simple in H, first hit at the end}d^{-2|γ|}`."
Stated pathwise with the explicit cost functional `p5Cost` of the proof (pair paths `pcN1a`, the
charge sum `Σ_A cutCharge`, the crowded-chord sums of SC-FOREST); each summand is a cost by
`SCPathCount.n1a`, `SCTransport.pc_charge` with [P4-CHARGE], and `SCForest.forest_F1` (composition:
`scratch/sccutspre/ConsumerCheck.lean`). For every crowding distance `L`, every simple path and every
breadth-first forest of `H` from `X`. -/
def P5Stmt (d : ℕ) : Prop :=
  ∀ L : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj], (∀ v, G.degree v ≤ d + 1) → ∀ P : List V,
      SCTransport.IsSimplePath G P → P ≠ [] → ∀ par : V → Option V,
        SCForest.IsBFSForest (Walks.exG G P.toFinset) (exRoots G P) par →
        ∑ x, Wext G d P par L x ≤ C * p5Cost G d P par L

/-! ## (P6) -/

/-- **[P6-CMP]** cuts.md:67–71 (first inequality of (P6)): "For prefixes `γ` from `x` of length `j`
with no obstruction before the end, `Σ_γ d^{-j}b^+_{par(z),z}(J)≤b_x^+(J+j)` … The left side uses real
nonreversing prefixes. Any event counted after forgetting earlier history implies an obstruction by
that time in the original experiment." For every obstruction set `O`. -/
def P6CmpStmt (d : ℕ) : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    (∀ v, G.degree v ≤ d + 1) → ∀ (O : Finset V) (a x : V) (J j : ℕ), G.Adj a x → 1 ≤ j →
      ∑ l ∈ survivors G O a x j,
          ((d : ℝ)⁻¹) ^ j * bDart G d O (l.dropLast.getLastD x) (l.getLastD x) J ≤
        bPlus G d O a x (J + j)

/-- **[P6-ORIG]** cuts.md:66: "For the original law in (P2) define `b_x^+(J)` for the chosen start by
just missing slots and repeats, including the predecessor in the initial history. A hit of the
predecessor can be followed by the edge back to `x` to force a repeat, giving `b_x^+(J)≤Cb_{J+1}(x)`." -/
def P6OrigStmt (d : ℕ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj], (∀ v, G.degree v ≤ d + 1) → ∀ (a x : V) (J : ℕ), G.Adj a x →
      bPlus G d ∅ a x J ≤ C * Walks.failProb G d (J + 1) x

/-- **[P6-EXT]** (P6) second inequality in the law of (P3) (cuts.md:62 "`CΣ_{l≥1}d^{-l}b_x^+(l)≤CV(x)`"
and (P5)): for every weight `W ≥ 0` dominating `W` of (P5), `b_x^+(J) ≤ C(1+J)^6 V(x)`. -/
def P6ExtStmt (d : ℕ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj], (∀ v, G.degree v ≤ d + 1) → ∀ (P : List V) (par : V → Option V)
      (L : ℕ) (W : V → ℝ), (∀ z, 0 ≤ W z) → (∀ z, Wext G d P par L z ≤ W z) →
      ∀ x ∈ exRoots G P, ∀ J : ℕ, bExt G d P x J ≤ C * (1 + (J : ℝ)) ^ 6 * Vc G d W x

/-- **[P6] (target)** cuts.md:68: "`Σ_γ d^{-j}b^+_{par(z),z}(J)≤b_x^+(J+j)≤C(1+J+j)^6V(x)`", with
`b_x^+` of the original law bounded by `V_0` (cuts.md:66, (P4)) and that of the exterior law by `V`
((P5)). -/
def P6Stmt (d : ℕ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj], (∀ v, G.degree v ≤ d + 1) →
      (∀ (O : Finset V) (a x : V) (J j : ℕ), G.Adj a x → 1 ≤ j →
        ∑ l ∈ survivors G O a x j,
            ((d : ℝ)⁻¹) ^ j * bDart G d O (l.dropLast.getLastD x) (l.getLastD x) J ≤
          bPlus G d O a x (J + j)) ∧
      (∀ (a x : V) (J : ℕ), G.Adj a x → bPlus G d ∅ a x J ≤ C * (1 + (J : ℝ)) ^ 6 * V0c G d x) ∧
      ∀ (P : List V) (par : V → Option V) (L : ℕ) (W : V → ℝ), (∀ z, 0 ≤ W z) →
        (∀ z, Wext G d P par L z ≤ W z) →
        ∀ x ∈ exRoots G P, ∀ J : ℕ, bExt G d P x J ≤ C * (1 + (J : ℝ)) ^ 6 * Vc G d W x

/-! ## (P7), (P8) -/

/-- **[P7] (target; TC instance, M-3)** cuts.md:73–78: "For a positive directed site let `s_{az}` denote
its true occupancy with predecessor vacant in the law being used, restoring the critical activity at
an exterior starting root with its predecessor absent when specified. Then at a critical or restored
head, `|s_{az}−p|≤C(J^{-1/2}+√(b^+_{az}(J+4)))`, `p=1/d`. … compare the usual ordered deletion
recursion to a critical full tree through depth `J` … Each missing child or changed activity in the
comparison costs a bounded angle discrepancy … This gives (P7)." The law: activities in `[0, λ_c]`,
critical off the obstruction set `O`; `s_{az}` = occupancy of `z` in `G − a`; critical head. -/
def P7Stmt (d : ℕ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj], (∀ v, G.degree v ≤ d + 1) → ∀ (lam : V → ℝ) (O : Finset V),
      (∀ v, 0 ≤ lam v ∧ lam v ≤ lamc d) → (∀ v, v ∉ O → lam v = lamc d) →
      ∀ (a z : V) (J : ℕ), G.Adj a z → lam z = lamc d → 1 ≤ J →
        |SCClock.hcOcc G lam (univ.erase a) z - (d : ℝ)⁻¹| ≤
          C * (1 / Real.sqrt J + Real.sqrt (bPlus G d O a z (J + 4)))

/-- **[P8] (target)** cuts.md:80–84: "In particular at the original root, or with restored activity,
(P7) gives exponential closeness to `p` in `r_x` … For (P2) it gives that closeness also in `n_i`,
using `V_0` in (P4). Thus for all large `n_i`, `|M_i|≤C(1+n_i)^{-1/2}`. Use (P1) to get a complete
regular forward branch through depth `n_i/2−O(1)`, and the scalar angle comparison." The law of (P2),
any (P1) full cut (any balance constant `K`, any `C`), every assignment (`|M_i| ≤ 1` covers bounded
`n_i`). -/
def P8Stmt (d : ℕ) : Prop :=
  ∀ K C : ℕ, ∃ C' : ℝ, 0 ≤ C' ∧ ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj], (∀ v, G.degree v ≤ d + 1) → ∀ (a x : V), G.Adj a x →
      ∀ Vi : ℝ, V0c G d x ≤ Vi → Vi ≤ 1 → ∀ T : Cut V d,
        IsAdmCut G d G K C x none (SCTransport.rIdx d Vi) Vi T → ∀ σ : V → Bool,
          |Mrow (muC G d) a x T σ| ≤ C' / Real.sqrt (1 + (SCTransport.rIdx d Vi : ℝ))

/-- **[P8-EXT] (target)** cuts.md:84 ((P8) for (P3)): "In (P3) the change at the initial activity
applies the same bounded Lipschitz odds transformation to both occupancies." The law of (P3)
(`LamExt`), a singly attached exterior root of positive activity with pivot `a`, a (P1) cut in `H`
with `n_i = r_x`, `V_i = V(x)` whose strict interior avoids `P ∪ X`, and `Y_i = πσ_x − σ_x`. -/
def P8ExtStmt (d : ℕ) : Prop :=
  ∀ lamLo : ℝ, 0 < lamLo → ∀ L K C : ℕ, ∃ C' : ℝ, 0 ≤ C' ∧ ∀ (V : Type) [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj], (∀ v, G.degree v ≤ d + 1) →
      ∀ P : List V, SCTransport.IsSimplePath G P → P ≠ [] → ∀ par : V → Option V,
        SCForest.IsBFSForest (Walks.exG G P.toFinset) (exRoots G P) par →
        ∀ W : V → ℝ, (∀ z, 0 ≤ W z) → (∀ z, Wext G d P par L z ≤ W z) →
        ∀ lam : V → ℝ, LamExt G d P lamLo lam → ∀ x a : V, x ∈ exRoots G P →
          pivots G P x = {a} → 0 < lam x → ∀ T : Cut V d,
            IsAdmCut G d (Walks.exG G P.toFinset) K C x (some a) (rx G d W x) (Vc G d W x) T →
            (∀ γ ∈ T.S, γ ≠ [] → T.lab γ ∉ P.toFinset ∪ exRoots G P) → ∀ σ : V → Bool,
              |Mcut (SCProb.hcMu G lam) T
                  (fun τ => Ex (SCProb.hcMu G lam) (occB x) - occB x τ) σ| ≤
                C' / Real.sqrt (1 + (rx G d W x : ℝ))

/-! ## (P9), (P10), (P11) -/

/-- **[P10-UNRES]** cuts.md:103–105: "First the unrestricted operator `sup_j N_j|f|` is bounded on
`ℓ^s`. Use a stationary walk on directed ports, with transition `Q` as in (L9). The reverse martingale
maximal inequality and conditioning back on the initial dart give `‖sup_j(Q^*)^jQ^j|h|‖_s≤C_s‖h‖_s` by
using the reversed chain. … This dominates the even averages. Prepending a uniform step dominates the
odd averages up to a fixed factor." -/
def P10UnresStmt (d : ℕ) : Prop :=
  ∀ s : ℝ, 1 < s → ∃ C : ℝ, 0 ≤ C ∧ ∀ (V : Type) [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj], (∀ v, G.degree v ≤ d + 1) →
      ∀ (f : V → ℝ) (J : ℕ),
        ∑ x, ((range (J + 1)).sup' nonempty_range_add_one
            (fun j => Matrix.mulVec (SCTransport.nbMat G d j) (fun y => |f y|) x)) ^ s ≤
          C * ∑ x, |f x| ^ s

/-- **[P10] (target)** cuts.md:97–105: "we need for `s>1` the estimate
`Σ_{x∈A: t_x≤1/R}(max_{c_1R≤j≤C_1R}N_j|f|(x))^s≤C_{s,c_1,C_1}R^{-1}‖f‖_s^s` … For `l≤c_1R/2` the
restricted maximum is bounded by `CN_l(sup_jN_j|f|)`, dropping the single joint exclusion. Use Jensen,
average over `l`, and apply (Q3) and the threshold to obtain (P10)." (`t_x ≤ 1/R` is
`x ∉ H_{1/R}` at the threshold `K`.) -/
def P10Stmt (d : ℕ) : Prop :=
  ∀ s : ℝ, 1 < s → ∀ c₁ C₁ K : ℝ, 0 < c₁ → 0 < K → ∃ C : ℝ, 0 ≤ C ∧ ∀ (V : Type) [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj], (∀ v, G.degree v ≤ d + 1) →
      ∀ (A : Finset V) (R : ℕ), 1 ≤ R → ∀ f : V → ℝ,
        ∑ x ∈ A.filter (fun x => x ∉ SCTransport.Hset G d K (1 / (R : ℝ)) A),
            nbMaxR G d f c₁ C₁ R x ^ s ≤
          C / R * ∑ x, |f x| ^ s

/-- **[P9-COL]** (P9), column bound, cuts.md:93–95: "`sup_y Σ_{i∈R}Σ_{k≤C_1R}G_k(x_i,y)≤C_{C_1}` …
The last assertion follows from (Q3), the maximum principle and bounded multiplicity." For all rows
retained at scale `R` (no depth condition needed). -/
def P9ColStmt (d : ℕ) : Prop :=
  ∀ K : ℝ, 0 < K → ∀ C₁ mult : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ (V : Type) [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj], (∀ v, G.degree v ≤ d + 1) →
      ∀ (A : Finset V) (ι : Type) [Fintype ι] [DecidableEq ι] (x : ι → V), (∀ i, x i ∈ A) →
        (∀ z, (univ.filter (fun i => x i = z)).card ≤ mult) → ∀ R : ℕ, 1 ≤ R → ∀ y : V,
          ∑ i ∈ univ.filter (fun i => x i ∉ SCTransport.Hset G d K (1 / (R : ℝ)) A),
              ∑ k ∈ range (C₁ * R + 1), Walks.greenLen G d k (x i) y ≤ C

/-- **[P9-NORM]** (P9), norm bound, cuts.md:90–111: "On each retained group, `‖Γ_R‖_{2→2}≤CR^{-1/2}`,
`Γ_{iy}=|Δ_yM_i|` … Set the gradients to zero at infeasible flips and evaluate them all at the same
assignment. … At depth `k=n_i−j` the leaf mass of a row is at most `Cd^{-j}` by (P1), with `j≥−O(1)`.
Take `2<b'<b` in (H12), `q'=b'/(b'−1)<2`. Hölder first on the terminal subset and then against the
input gives the contribution to `Γ|f|` bounded by `Cd^{-j(1/b'−1/b)}(N_k|f|^{q'}(x_i))^{1/q'}`. All `k`
are comparable to `R`. Sum geometrically and apply (P10) with `s=2/q'` to get (P9). The same proof
applies when all the leaves are at one common depth in the group comparable to `R`, using (H12)
directly." Bilinear form of the operator norm, for every law with activities in `{0} ∪ [λ₋, λ_c]`
and every row family satisfying `RowsOK` (cuts with the leaf profile: (P1) cuts and common-depth
balls). v1: every balance constant `Kb ≥ 1` (the completed full cuts of `cut_complete` have
`K(C₀)`; (H12) holds for every `K_bal ≥ 1`). -/
def P9NormStmt (d : ℕ) : Prop :=
  ∀ lamLo : ℝ, 0 < lamLo → ∀ K : ℝ, 0 < K → ∀ C₀ mult Kb : ℕ, 1 ≤ Kb → ∃ C : ℝ, 0 ≤ C ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) → ∀ (A : Finset V) (lam : V → ℝ), LamOK d lamLo lam →
      ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (F : RowFam V d ι),
        RowsOK G d lamLo lam A Kb C₀ mult F → ∀ R : ℕ, 1 ≤ R →
        ∀ (σ : V → Bool) (u : ι → ℝ) (v : V → ℝ),
          ∑ i ∈ grp G d K A F R, ∑ y, |u i| * Gam d (SCProb.hcMu G lam) F i y σ * |v y| ≤
            C / Real.sqrt R * Real.sqrt (∑ i ∈ grp G d K A F R, u i ^ 2) *
              Real.sqrt (∑ y, v y ^ 2)

/-- **[P9] (target)** = [P9-NORM] ∧ [P9-COL] (cuts.md:90–93). -/
def P9Stmt (d : ℕ) : Prop := P9NormStmt d ∧ P9ColStmt d

/-- **[P11-RN]** cuts.md:118: "Always `r_{x_i}≤n_i`", in the setting of §3.1 ("In (P2) take
`W(z)=Σ_{i:x_i=z}V_i`"): whenever `V_i ≤ W(x)`. -/
def P11RleNStmt (d : ℕ) : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    (∀ v, G.degree v ≤ d + 1) → ∀ W : V → ℝ, (∀ z, 0 ≤ W z) → ∀ (x : V) (Vi : ℝ), 0 < Vi →
      Vi ≤ 1 → Vi ≤ W x → rx G d W x ≤ SCTransport.rIdx d Vi

/-! ## (P14), (P15): generic over the form of (P12) -/

/-- **[P14-TILT]** cuts.md:134–138 (generic tilt): "Tilt the spin law by `e^g`, `g=tΣ_iM_i^2` over these
rows, `t>0` small. Denote this law by `ν` … let `D_*=E_νΣ_iM_i^2` … Orient each feasible flip starting
at the higher `g`, whose tilted mass dominates the other endpoint up to a constant by the fixed
positive activity bounds. There the decrease in `g` is at most `2tΣ_i|M_i|Γ_{iz}`." With the weighted
column bound `Σ_z r̄_z(Σ_i x_iΓ_{iz})^2 ≤ KΣ_ix_i^2` (the output of [P14-GROUPS]) as a parameter:
`E_νΣ_z r̄_z|Δ_zg|^2 ≤ Ct^2D_*`, `C = C(cr, K)`. Any finite law with comparable flip ends. -/
def P14TiltStmt : Prop :=
  ∀ cr K : ℝ, 0 < cr → 0 ≤ K → ∃ C : ℝ, 0 ≤ C ∧
    ∀ (Z : Type) [Fintype Z] [DecidableEq Z] (μ : (Z → Bool) → ℝ), (∀ σ, 0 ≤ μ σ) →
      ∑ σ, μ σ = 1 → FlipRatio cr μ →
      ∀ (ι : Type) [Fintype ι] (M : ι → (Z → Bool) → ℝ) (rbar : Z → ℝ), (∀ z, 0 ≤ rbar z) →
        (∀ (σ : Z → Bool) (x : ι → ℝ), (∀ i, 0 ≤ x i) →
          ∑ z, rbar z * (∑ i, x i * |flipDiff μ (M i) z σ|) ^ 2 ≤ K * ∑ i, x i ^ 2) →
        ∀ t : ℝ, 0 ≤ t →
          ∑ σ, SCProb.tilt μ (fun τ => t * ∑ i, M i τ ^ 2) σ *
              ∑ z, rbar z * flipDiff μ (fun τ => t * ∑ i, M i τ ^ 2) z σ ^ 2 ≤
            C * t ^ 2 * ∑ σ, SCProb.tilt μ (fun τ => t * ∑ i, M i τ ^ 2) σ * ∑ i, M i σ ^ 2

/-- **[P14-GROUPS]** cuts.md:138: "From rows in scale `R`, the map `Γ_R^⊤` with outputs multiplied by
`√r̄_z` on `S≤r̄_z<2S` has norm at most `C√(S/R)` by (P9). It vanishes when `S>C'R` by the neighbor
comparison of `V`. Sum the geometrically decaying bounds by convolution in the dyadic indices."
Groups `k i = m` (scale `R = 2^m`), per-group norm `C₉ 2^{-m/2}`, support `r̄_z ≤ C'2^{k i}`. -/
def P14GroupsStmt : Prop :=
  ∀ C₉ C' : ℝ, 0 ≤ C₉ → 0 ≤ C' → ∃ K : ℝ, 0 ≤ K ∧
    ∀ (Z ι : Type) [Fintype Z] [Fintype ι] [DecidableEq ι] (Γ : ι → Z → ℝ) (k : ι → ℕ)
      (rbar : Z → ℝ), (∀ i z, 0 ≤ Γ i z) → (∀ z, 0 ≤ rbar z) →
      (∀ i z, Γ i z ≠ 0 → rbar z ≤ C' * 2 ^ (k i)) →
      (∀ (m : ℕ) (u : ι → ℝ) (v : Z → ℝ),
        ∑ i ∈ univ.filter (fun i => k i = m), ∑ z, |u i| * Γ i z * |v z| ≤
          C₉ / Real.sqrt (2 ^ m) * Real.sqrt (∑ i ∈ univ.filter (fun i => k i = m), u i ^ 2) *
            Real.sqrt (∑ z, v z ^ 2)) →
      ∀ x : ι → ℝ, (∀ i, 0 ≤ x i) → ∑ z, rbar z * (∑ i, x i * Γ i z) ^ 2 ≤ K * ∑ i, x i ^ 2

/-- **[P14] (target)** cuts.md:134–138: "`E_νΣ_z r̄_z|Δ_zg|^2≤Ct^2D_*`" (P14), for any finite law with
comparable flip ends and any rows grouped by dyadic scale (`k i`) whose gradients `Γ_{iz} = |Δ_zM_i|`
satisfy, at every assignment, the per-group norm bound of (P9) and the support bound
`r̄_z ≤ C'2^{k i}`. -/
def P14Stmt : Prop :=
  ∀ cr C₉ C' : ℝ, 0 < cr → 0 ≤ C₉ → 0 ≤ C' → ∃ C : ℝ, 0 ≤ C ∧
    ∀ (Z : Type) [Fintype Z] [DecidableEq Z] (μ : (Z → Bool) → ℝ), (∀ σ, 0 ≤ μ σ) →
      ∑ σ, μ σ = 1 → FlipRatio cr μ →
      ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (M : ι → (Z → Bool) → ℝ) (k : ι → ℕ)
        (rbar : Z → ℝ), (∀ z, 0 ≤ rbar z) →
        (∀ (σ : Z → Bool) (i : ι) (z : Z), flipDiff μ (M i) z σ ≠ 0 → rbar z ≤ C' * 2 ^ (k i)) →
        (∀ (σ : Z → Bool) (m : ℕ) (u : ι → ℝ) (v : Z → ℝ),
          ∑ i ∈ univ.filter (fun i => k i = m), ∑ z, |u i| * |flipDiff μ (M i) z σ| * |v z| ≤
            C₉ / Real.sqrt (2 ^ m) * Real.sqrt (∑ i ∈ univ.filter (fun i => k i = m), u i ^ 2) *
              Real.sqrt (∑ z, v z ^ 2)) →
        ∀ t : ℝ, 0 ≤ t →
          ∑ σ, SCProb.tilt μ (fun τ => t * ∑ i, M i τ ^ 2) σ *
              ∑ z, rbar z * flipDiff μ (fun τ => t * ∑ i, M i τ ^ 2) z σ ^ 2 ≤
            C * t ^ 2 * ∑ σ, SCProb.tilt μ (fun τ => t * ∑ i, M i τ ^ 2) σ * ∑ i, M i σ ^ 2

/-- **[P15-SMALL]** cuts.md:146: "For a row at `x`, at each length `l≤Cr_x` the nominal mass ending at
sites with `r_z<εr_x` is bounded by `C(1+r_x)^5d^{-(1−ε)r_x}` by (P4). Apply Hölder at exponent `b`
and sum over lengths. This costs `O(√V(x))` since `2(1−ε)(1−1/b)>1` for small `ε`." One row, the
(P12) form at exponent `b > 2`. -/
def P15SmallStmt (d : ℕ) : Prop :=
  ∀ b : ℝ, 2 < b → ∃ ε : ℝ, 0 < ε ∧ ∀ (Cc : ℝ) (Cl : ℕ), 0 ≤ Cc → ∃ C : ℝ, 0 ≤ C ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) → ∀ W : V → ℝ, (∀ z, 0 ≤ W z) → ∀ (x : V) (c : List V → ℝ),
        P12Form G d b Cc Cl (fun _ : Unit => x) (fun _ => rx G d W x) (fun _ => c) →
        (∑ γ ∈ (Walks.pfrom G x).filter
            (fun γ => (rx G d W (γ.getLastD x) : ℝ) < ε * (rx G d W x : ℝ)), |c γ|) ^ 2 ≤
          C * Vc G d W x

/-- **[P15-LARGE]** cuts.md:146–148: "For the others `r̄_z≍R` by (P11) and neighbor comparison.
Cauchy–Schwarz first on each length, then across lengths, bounds the squared sum by
`CRΣ_{l≤CR}G_l(1_{r̄≍R}f^2)(x)`. Apply (P9) and bounded overlap of comparable scales." Rows with the
(P12) form (exponent `b ≥ 2`), (P11), `r_{x_i} ≤ n_i`, retained at the scale of `n_i`; sites with
`r_z ≥ εr_{x_i}`. -/
def P15LargeStmt (d : ℕ) : Prop :=
  ∀ (b Cc δ K ε : ℝ) (Cl mult : ℕ), 2 ≤ b → 0 ≤ Cc → 0 < δ → 0 < K → 0 < ε →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
      [DecidableRel G.Adj], (∀ v, G.degree v ≤ d + 1) → ∀ (P : List V) (W : V → ℝ),
        (∀ z, 0 ≤ W z) → ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (x : ι → V) (n : ι → ℕ)
        (c : ι → List V → ℝ), (∀ i, x i ∈ SCTransport.setA G P) →
        (∀ z, (univ.filter (fun i => x i = z)).card ≤ mult) →
        P12Form G d b Cc Cl x (fun i => rx G d W (x i)) c →
        (∀ i, Comparable G d δ W (x i) (n i)) → (∀ i, rx G d W (x i) ≤ n i) →
        (∀ i, x i ∉ SCTransport.Hset G d K (1 / (dyScale (n i) : ℝ)) (SCTransport.setA G P)) →
        ∀ f : V → ℝ, (∀ z, 0 ≤ f z ∧ f z ≤ 1) →
          ∑ i, (∑ γ ∈ (Walks.pfrom G (x i)).filter
              (fun γ => ε * (rx G d W (x i) : ℝ) ≤ (rx G d W (γ.getLastD (x i)) : ℝ)),
              |c i γ| * f (γ.getLastD (x i))) ^ 2 ≤
            C * ∑ z, (1 + (rx G d W z : ℝ)) * f z ^ 2

/-- **[P15] (target)** cuts.md:140–148: "At any assignment and for any set of coefficients `C_{iγ}` with
the level power and length bound in (P12), one has for `0≤f_z≤1`
`Σ_i(Σ_γ|C_{iγ}|f_{z(γ)})^2≤C(Σ_{x∈A}V(x)+Σ_z r̄_zf_z^2)`." On rows with (P11), `r_{x_i} ≤ n_i`,
bounded multiplicity, retained at the scale of `n_i` ("They are required only on retained rows"),
`b > 2`; `r̄_z = 1 + r_z`. -/
def P15Stmt (d : ℕ) : Prop :=
  ∀ (b Cc δ K : ℝ) (Cl mult : ℕ), 2 < b → 0 ≤ Cc → 0 < δ → 0 < K →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
      [DecidableRel G.Adj], (∀ v, G.degree v ≤ d + 1) → ∀ (P : List V) (W : V → ℝ),
        (∀ z, 0 ≤ W z) → ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (x : ι → V) (n : ι → ℕ)
        (c : ι → List V → ℝ), (∀ i, x i ∈ SCTransport.setA G P) →
        (∀ z, (univ.filter (fun i => x i = z)).card ≤ mult) →
        P12Form G d b Cc Cl x (fun i => rx G d W (x i)) c →
        (∀ i, Comparable G d δ W (x i) (n i)) → (∀ i, rx G d W (x i) ≤ n i) →
        (∀ i, x i ∉ SCTransport.Hset G d K (1 / (dyScale (n i) : ℝ)) (SCTransport.setA G P)) →
        ∀ f : V → ℝ, (∀ z, 0 ≤ f z ∧ f z ≤ 1) →
          ∑ i, (∑ γ ∈ Walks.pfrom G (x i), |c i γ| * f (γ.getLastD (x i))) ^ 2 ≤
            C * ((∑ z ∈ SCTransport.setA G P, Vc G d W z) +
              ∑ z, (1 + (rx G d W z : ℝ)) * f z ^ 2)

end CritFPTAS.SCCutsPre
