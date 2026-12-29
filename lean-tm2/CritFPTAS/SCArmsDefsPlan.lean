import CritFPTAS.SCArmsDefsNodes
import CritFPTAS.SCForestDefsNodes
import CritFPTAS.SCGenOrdPath

/-!
# SC-ARMS (obligation `scarms`), round-1 plan: auxiliary definitions and sub-node statements

Design report: `formalization/reports/SCARMS-design.md` §11 (parallel proving plan, round 1).
This module is **sorry-free**. It adds, without changing any v0 definition or statement:

* auxiliary fixed definitions used by the sub-node statements (all quoted from `proof/arms.md`,
  `sparse.md` and `reports/C2-critical-ssm.md`);
* the propositions `<Name>Stmt` of the 18 sub-nodes of the round-1 plan;
* one proved bookkeeping identity, `s9Lhs_eq` (`rfl`).

The sub-node theorems (with `sorry`) are in the template `SCArmsSubNodes.lean`; provers prove them
in `SCArmsN_<node>.lean` files that import this module (never a template).

Upstream interface statements used by node-file signatures (§4c, never as imports of proofs):
`SCForest.RouteMassStmt` and `SCForest.EarTrajStmt` (frozen `SCForestDefsNodes.lean` v2, sha256
`25dc9a0935cc424c685473555bb4c3f8cc66f87c4d1e524ba88145821e7d69b8`).

## Auxiliary definitions

* `chordEnds` — `W`, the chord endpoints ("use `W` for all incidences of chord endpoints", arms.md:8).
* `forestG` — the forest of `par` inside `H` (arms.md:100 "First remove the surviving chords from
  `J`"; C-2 §2.1 "`J'` is `J` minus the surviving chords. It is a forest").
* `hWt`, `lSub`, `lTil` — `h_z`, `L_u`, `L̃_v` of arms.md:67–71.
* `canonOrd`, `opRootSet`, `ObsBad`, `IsFirstObs`, `wordsLe`, `obsMass` — the ordered-deletion
  (computation) tree of `v` in `H − v⁻` (`H` at roots) with the canonical slot order
  (`SCGen.isSlotOrder_canon`), its first obstructions ("down to a missing step, an unavailable
  child, or a noncritical field", arms.md:42) and their nominal mass up to depth `R` ("the bare
  probability of these obstructions within `R` further steps").
* `pJ`, `bPost`, `ArmPass` — `p(v)` in its `J`-form, `B_1(v)`, and the test (A7).
* `s9Use`, `s9Unus`, `s9Fail` — the usable part, the unusable part, and the failing usable part of
  the left side of (S9).
* `FailSlot` — a failing slot of the bare walk at the head of a live list.
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace CritFPTAS
namespace SCArms

open Finset Walks SimpleGraph SCGreen SCForest SCObs SCClock

/-! ## Geometry of the exterior forest -/

section geo

variable {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V) (X : Finset V)

open Classical in
/-- `W`: the chord endpoints (arms.md:8, "use `W` for all incidences of chord endpoints"). -/
def chordEnds (par : V → Option V) : Finset V :=
  univ.filter (fun z => ∃ e ∈ chords H X par, z ∈ e)

/-- The forest of `par` inside `H`: the edges `x — par x` (arms.md:100 "First remove the surviving
chords from `J`. For this forest law …"; C-2 §2.1 "`J'` is `J` minus the surviving chords. It is a
forest"). On a rooted component of `H[J]` it is `H[J]` minus the surviving chords. -/
def forestG (par : V → Option V) : SimpleGraph V where
  Adj x y := H.Adj x y ∧ (par x = some y ∨ par y = some x)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => H.loopless.irrefl _ h.1⟩

instance (par : V → Option V) [DecidableRel H.Adj] : DecidableRel (forestG H par).Adj :=
  fun x y => inferInstanceAs (Decidable (H.Adj x y ∧ (par x = some y ∨ par y = some x)))

open Classical in
/-- `h_z = 1_{z∈W} d^{−dist_H(z,D)}` (arms.md:68; "a distance to the empty set gives zero in
`h`", arms.md:72). -/
def hWt (d : ℕ) (par : V → Option V) (D : Finset V) (z : V) : ℝ :=
  if z ∈ chordEnds H X par then expDistWt H (Real.log d) z D else 0

open Classical in
/-- `L_u = Σ_{z⪰u} d^{−2(r(z)−r(u))} h_z` (arms.md:69). -/
def lSub (d : ℕ) (par : V → Option V) (D : Finset V) (u : V) : ℝ :=
  ∑ z ∈ univ.filter (fun z => Rooted H X z ∧ depth H X u ≤ depth H X z ∧
      armAt H X par z (depth H X z - depth H X u) = u),
    ((d : ℝ)⁻¹) ^ (2 * (depth H X z - depth H X u)) * hWt H X d par D z

/-- `L̃_v = Σ_{u⪯v} d^{−(r(v)−r(u))} L_u` (arms.md:70), the ancestor `u = armAt v k` at offset
`k = r(v) − r(u)`. -/
def lTil (d : ℕ) (par : V → Option V) (D : Finset V) (v : V) : ℝ :=
  ∑ k ∈ range (depth H X v + 1), ((d : ℝ)⁻¹) ^ k * lSub H X d par D (armAt H X par v k)

end geo

/-! ## The computation tree of an exterior vertex and its first obstructions ([A3]) -/

/-- All words over `Fin d` of length at most `R`. -/
def wordsLe (d R : ℕ) : Finset (List (Fin d)) :=
  (range (R + 1)).biUnion (fun k => (univ : Finset (Fin k → Fin d)).image List.ofFn)

section ord

variable {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
  (X : Finset V)

/-- The canonical slot order of `H` (any fixed enumeration of the alive neighbours; a slot order by
`SCGen.isSlotOrder_canon`). -/
def canonOrd : Finset V → V → List V := fun T v => ((T.erase v).filter (H.Adj v)).toList

/-- The vertex set of the queried subproblem: `H − v⁻` for a nonroot ("For a nonroot, `a^0(v)` is
the occupancy after deleting its parent", arms.md:42), `H` at a root. -/
def opRootSet (par : V → Option V) (v : V) : Finset V :=
  if v ∈ X then univ else univ.erase (parentOf par v)

/-- An obstruction node `γ ≠ []` of the ordered-deletion tree from `(opRootSet v, v)`: a missing slot
(degree deficit, a deleted neighbour, a pivot neighbour) or a vertex of `X` (an adjusted field). arms.md:42:
"In either query the directed cavity expansion agrees with the regular recursion down to a missing
step, an unavailable child, or a noncritical field." -/
def ObsBad {d : ℕ} (par : V → Option V) (v : V) (γ : List (Fin d)) : Prop :=
  γ ≠ [] ∧
    match SCGen.opState (canonOrd H) (opRootSet X par v, v) γ with
    | none => True
    | some p => p.2 ∈ X

/-- A first obstruction: obstructed, with no obstructed proper prefix. -/
def IsFirstObs {d : ℕ} (par : V → Option V) (v : V) (γ : List (Fin d)) : Prop :=
  ObsBad H X par v γ ∧ ∀ γ' : List (Fin d), γ' <+: γ → γ' ≠ γ → ¬ ObsBad H X par v γ'

open Classical in
/-- The nominal mass of the first obstructions within depth `R`: `Σ_{σ ∈ S, |σ| ≤ R} d^{−|σ|}`
(arms.md:42 "the bare probability of these obstructions within `R` further steps"). -/
def obsMass (d : ℕ) (par : V → Option V) (v : V) (R : ℕ) : ℝ :=
  ∑ γ ∈ (wordsLe d R).filter (IsFirstObs H X par v), ((d : ℝ)⁻¹) ^ γ.length

end ord

/-! ## Posterior objects and the test (A7) -/

section hc

variable {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
  (X : Finset V)

/-- `p(v) = π[σ_v∣ω]` in its `J`-form (identified with `SCObs.condOcc` on `J` by [PIN-J]):
the hard-core occupancy in `J` at the exterior activities. -/
def pJ (d : ℕ) (u : V → ℝ) (D ω : Finset V) : V → ℝ :=
  hcOcc H (extAct d X u) (jSet H (extAct d X u) D ω)

/-- `B_1(v) = Δ(v) + Δ(v⁻)` for nonroots, `Δ(v)` at roots, `Δ = |p − p^0|` (arms.md:54). -/
def bPost (d : ℕ) (par : V → Option V) (u : V → ℝ) (D ω : Finset V) (v : V) : ℝ :=
  if v ∈ X then |pJ H X d u D ω v - pOcc H (extAct d X u) v|
  else |pJ H X d u D ω v - pOcc H (extAct d X u) v| +
    |pJ H X d u D ω (parentOf par v) - pOcc H (extAct d X u) (parentOf par v)|

/-- **The test (A7)** at the arm vertex `v` for a target of depth `r` (arms.md:118–121):
`B_0(v) + B_1(v) ≤ ε₀((1+r)^{−U} + t(v))`, `t(v) = d^{−b dist_H(v,D)}`. -/
def ArmPass (d : ℕ) (par : V → Option V) (u : V → ℝ) (D ω : Finset V) (b ε₀ : ℝ) (r : ℕ)
    (v : V) : Prop :=
  bStat H X d par u v + bPost H X d par u D ω v ≤
    ε₀ * (((1 + (r : ℝ)) ^ armsU)⁻¹ + expDistWt H (b * Real.log d) v D)

/-- The usable part of the left side of (S9) (the first sum of `s9Lhs`, verbatim). -/
def s9Use (d : ℕ) (par : V → Option V) (u : V → ℝ) (Y' D : Finset V) (A δ : ℝ)
    (ω : Finset V) : ℝ :=
  haveI := Classical.decPred (Usable H X par (jSet H (extAct d X u) D ω) Y')
  ∑ xy ∈ (chordPairs H X par).filter (Usable H X par (jSet H (extAct d X u) D ω) Y'),
      s9Term H X d par u (hcOcc H (extAct d X u) (jSet H (extAct d X u) D ω))
        (wStar H X par (jSet H (extAct d X u) D ω)) A δ xy

/-- The unusable part of the left side of (S9) (the second sum of `s9Lhs`, verbatim). -/
def s9Unus (d : ℕ) (par : V → Option V) (u : V → ℝ) (Y' Y D : Finset V) (ω : Finset V) : ℝ :=
  haveI := Classical.decPred (Usable H X par (jSet H (extAct d X u) D ω) Y')
  ∑ xy ∈ (chordPairs H X par).filter (fun xy =>
      ¬ Usable H X par (jSet H (extAct d X u) D ω) Y' xy ∧ treeRoot H X par xy.1 ∉ Y \ Y'),
    ((d : ℝ)⁻¹) ^ (2 * depth H X xy.1)

/-- `s9Lhs` is the usable part plus the unusable part (by definition). -/
theorem s9Lhs_eq (d : ℕ) (par : V → Option V) (u : V → ℝ) (Y' Y D : Finset V) (A δ : ℝ)
    (ω : Finset V) :
    s9Lhs H X d par u Y' Y D A δ ω = s9Use H X d par u Y' D A δ ω + s9Unus H X d par u Y' Y D ω :=
  rfl

open Classical in
/-- The usable incidences failing the test (A7) at some arm vertex ("It remains to sum over usable
arms failing (A7)", arms.md:132): their part of the first sum of (S9). -/
def s9Fail (d : ℕ) (par : V → Option V) (u : V → ℝ) (Y' D : Finset V) (A δ b ε₀ : ℝ)
    (ω : Finset V) : ℝ :=
  ∑ xy ∈ (chordPairs H X par).filter (fun xy =>
      Usable H X par (jSet H (extAct d X u) D ω) Y' xy ∧
        ¬ ∀ v ∈ armSet H X par xy.1, ArmPass H X d par u D ω b ε₀ (depth H X xy.1) v),
    s9Term H X d par u (pJ H X d u D ω) (wStar H X par (jSet H (extAct d X u) D ω)) A δ xy

end hc

/-! ## The bare walk: a failing slot -/

/-- The slot `s` at the head of the live list `σ` (newest first; arrival vertex `σ.tail.head?`)
is a failed move of the bare walk: it is empty, or leaves `S`, or returns to `σ`
(`DirectedProblem.bareStep`). -/
def FailSlot {V : Type*} [DecidableEq V] {d : ℕ} (P : DirectedProblem V d) (σ : List V)
    (s : Fin d) : Prop :=
  ∀ x, σ.head? = some x → ∀ y, P.slots x σ.tail.head? s = some y → y ∉ P.S ∨ y ∈ σ

/-! ## Sub-node statements (round-1 plan) -/

/-- **[GEO-SPACE]** (arms.md:16 "Points within that distance of one surviving chord have bounded
total number by bounded degree. Points near different surviving chords are separated by `L` minus
twice the cutoff, since surviving chords are separated already in `H`"; arms.md:102 "In a segment
of length `s` at most `C_ρ+ρs` sites are within a prescribed fixed radius of such endpoints, by the
spacing argument of §1"). (i) Along an arm segment `[k₀, k₁]` at most
`(4R₀+2)(1 + (k₁−k₀)/(L−2R₀))` positions are within `R₀` of a set `Z` of non-crowded chord
endpoints; (ii) the exponential form: `Σ_{k∈[k₀,k₁]} A e^{−δ dist(·,Z)} ≤ C_ρ + ρ(k₁−k₀)` for `L`
large ("for any arm interval of `s+1` vertices the part of `Aα_x` on that interval is at most
`C_ρ+ρs`", arms.md:16). -/
def GeoSpaceStmt : Prop :=
  (∀ R₀ L : ℕ, 2 * R₀ < L →
    ∀ (V : Type) [Fintype V] [DecidableEq V] (H : SimpleGraph V) (X : Finset V)
      (par : V → Option V), IsBFSForest H X par →
      ∀ Z : Finset V, Z ⊆ ncEnds H X par L → ∀ (x : V) (k₀ k₁ : ℕ), k₀ ≤ k₁ →
        k₁ ≤ depth H X x →
        (((Icc k₀ k₁).filter (fun k => setEDist H (armAt H X par x k) Z ≤ (R₀ : ℕ∞))).card : ℝ) ≤
          (4 * (R₀ : ℝ) + 2) * (1 + ((k₁ - k₀ : ℕ) : ℝ) / ((L : ℝ) - 2 * R₀))) ∧
  (∀ A δ ρ : ℝ, 0 < A → 0 < δ → 0 < ρ → ∃ C : ℝ, 0 ≤ C ∧ ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L →
    ∀ (V : Type) [Fintype V] [DecidableEq V] (H : SimpleGraph V) (X : Finset V)
      (par : V → Option V), IsBFSForest H X par →
      ∀ Z : Finset V, Z ⊆ ncEnds H X par L → ∀ (x : V) (k₀ k₁ : ℕ), k₀ ≤ k₁ →
        k₁ ≤ depth H X x →
        ∑ k ∈ Icc k₀ k₁, A * expDistWt H δ (armAt H X par x k) Z ≤ C + ρ * ((k₁ - k₀ : ℕ) : ℝ))

open Classical in
/-- **[GEO-CNT]** (arms.md:20 "It is also at most `C d^{−s+3l} W_{s+l+2}` by counting at most
`C d^{s+l}` choices from each `f` and using `r(x)≥r_f+s−l`"; arms.md:148 "each such `f` supplies at
most `C d^{k+l}` possible vertices `v`, at depth at least `r_f+k−l`"). For a set `F` of chords, the
vertices `v` whose ancestor at offset `k` lies within `l` of an endpoint of some `f ∈ F` weigh
`Σ d^{−2r(v)} ≤ C d^{3l} d^{−k} Σ_{f∈F} d^{−2r_f}`. -/
def GeoCntStmt (d : ℕ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
      (X : Finset V) (par : V → Option V), (∀ v, H.degree v ≤ d + 1) → IsBFSForest H X par →
      ∀ F : Finset (Sym2 V), F ⊆ chords H X par → ∀ k l : ℕ,
        ∑ v ∈ univ.filter (fun v => Rooted H X v ∧ k ≤ depth H X v ∧
            ∃ f ∈ F, ∃ z ∈ f, H.edist (armAt H X par v k) z ≤ (l : ℕ∞)),
          ((d : ℝ)⁻¹) ^ (2 * depth H X v) ≤
        C * (d : ℝ) ^ (3 * l) * ((d : ℝ)⁻¹) ^ k *
          ∑ f ∈ F, ((d : ℝ)⁻¹) ^ (2 * edgeDepth H X f)

open Classical in
/-- **[GEO-DESC]** (arms.md:46 "bounded by a constant by counting descendants"; arms.md:130
"Exceptional roots cost a constant each by counting descendants"): a vertex has at most
`(d+1) d^k` descendants at offset `k` in a breadth-first forest of a graph of maximum degree
`d+1`. -/
def GeoDescStmt (d : ℕ) : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (X : Finset V) (par : V → Option V), (∀ v, H.degree v ≤ d + 1) → IsBFSForest H X par →
    ∀ (u : V) (k : ℕ),
      ((univ.filter (fun x => Rooted H X x ∧ depth H X x = depth H X u + k ∧
          armAt H X par x k = u)).card : ℝ) ≤ ((d : ℝ) + 1) * (d : ℝ) ^ k

/-- **[A4G-ROOT]** (arms.md:64 "We have `G^H 1_X ≤ C` by counting a first attempt to return to the
pivot set immediately after each root visit"): `Σ_{i∈X} G^H(x,i) ≤ C` at every path `l`. -/
def A4GRootStmt (d : ℕ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (l : List V) (x : V),
      ∑ i ∈ exX P l, greenFn (exH P l) d x i ≤ C

/-- **[A4E-ROUTE]** (arms.md:64 with `CORRECTIONS.md` R-A4 / W-J §3.2 P-J1: "use the discounted
kernel `w ≤ CΣ_a θ^a G_a 1_X`, `θ < 1`. Concatenate the pivot step, the forest path of length `r`,
and the lollipop of `e(v)` in `H`, cancelling backtracks against the forest path. This gives a fresh
first-failure route from `v_{k(i)}`. Its repeated vertex has relative index `I ≤ r + b + 1`, and the
extra weight is `d^{−(r+b)}·poly(r) ≤ Cθ^I`. Hence `Σ_v w_v e(v) ≤ C Σ_I θ^I Σ_j P(the first repeat
after j has relative index I | F_j)`"). At a bare-live history, deterministic in the forecasts. -/
def A4ERouteStmt (d : ℕ) : Prop :=
  ∃ C θ : ℝ, 0 ≤ C ∧ 0 ≤ θ ∧ θ < 1 ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) {t : ℕ} (u : Word d t),
      P.bareLiveP t u →
      let l := barePath P u
      eRepSum (exH P l) (exX P l) d ≤
        C * ∑ j : Fin (t + 1), ∑ I ∈ range (P.S.card + 1),
          θ ^ I * fcast (P.S.card + 1) (lagIInd P I) j (wpre u j (Nat.lt_succ_iff.mp j.2))

/-- **[A4L-HIT]** (arms.md:72–77 "Write `L_v^0` for the first-hit weight in (O1). Then
`L_v^0 ≤ C L̃_v` … Take the first hit `z` of `W` along the route. Until then it is a forest path
through a highest ancestor `u`. All possible continuations to `D` in squared weights cost at most
`C h_z` by counting `C d^l` choices at length `l`"; and the counting bound
`L_v^0 ≤ C d^{−dist_H(v,D)}`, which replaces the source's `L̃_v ≥ d^{−2 dist}` in the repaired
exponent, report §11.3 [A4-L]). -/
def A4LHitStmt (d : ℕ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
      (X : Finset V) (par : V → Option V), (∀ v, H.degree v ≤ d + 1) → IsBFSForest H X par →
      ∀ D : Finset V, D ⊆ chordEnds H X par → ∀ v : V, Rooted H X v →
        L0 H d D v ≤ C * lTil H X d par D v ∧
        (setEDist H v D ≠ ⊤ → L0 H d D v ≤ C * ((d : ℝ)⁻¹) ^ (setEDist H v D).toNat)

open Classical in
/-- **[A4L-SUM]** (arms.md:81–89 "The last step uses Jensen on the ancestor sum and counts at most
`d^l` descendants at offset `l`. To bound the right side, pad the children to `d` with zeros and use
`d^{−2}Σ_{v:v^−=u}L_v^ζ ≥ d^{ζ−1}(L_u−h_u)^ζ ≥ d^{ζ−1}L_u^ζ−Ch_u`. Multiply by `d^{−2r(u)}`, sum,
and use `d^{ζ−1}>1`. The result is bounded by `C Σ_i L_i`"): for `ζ > 1`,
`Σ_v d^{−2r(v)} L̃_v^ζ ≤ C Σ_{i∈X} L_i`. -/
def A4LSumStmt (d : ℕ) : Prop :=
  ∀ ζ : ℝ, 1 < ζ → ∃ C : ℝ, 0 ≤ C ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
      (X : Finset V) (par : V → Option V), (∀ v, H.degree v ≤ d + 1) → IsBFSForest H X par →
      ∀ D : Finset V,
        ∑ v ∈ univ.filter (Rooted H X), ((d : ℝ)⁻¹) ^ (2 * depth H X v) * lTil H X d par D v ^ ζ ≤
          C * ∑ i ∈ X, lSub H X d par D i

/-- **[A4L-ROOT]** (arms.md:72 "`Σ_{i∈X}L_i ≤ CZ` by (S2). Indeed every endpoint at distance `l`
from `D` belongs to a chord having a second chord within `l+L+2`"): from the forest bound
`W_h ≤ hM`, `Σ_{i∈X} L_i ≤ C_L M` for `D = crowdSet L`. -/
def A4LRootStmt (d : ℕ) : Prop :=
  ∀ L : ℕ, ∃ C : ℝ, 0 ≤ C ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
      (X : Finset V) (par : V → Option V), IsBFSForest H X par → ∀ M : ℝ,
      (∀ h : ℕ, 1 ≤ h → crowdW H X d par h ≤ h * M) →
        ∑ i ∈ X, lSub H X d par (crowdSet H X par L) i ≤ C * M

/-- **[A4-L′] (repaired `A4LStmt`)** (arms.md:66–89 with the exponent repaired, report §11.3
[A4-L]: the frozen v0 hypothesis `2b < η` is replaced by `4b < η`; with `L^0 ≤ C d^{−dist}`,
`w_v (L_v^0)^{1+η} ≤ C d^{−2r(v)} (L_v^0)^{ζ}`, `ζ = 1+η−4b > 1`). Otherwise verbatim `A4LStmt`.
The v0 statement is false for `η/4 ≤ b < η/2` (report §11.3, counterexample family); this is the
statement `A4LStmt` should become in the round after the statement review. -/
def A4LFixStmt (d : ℕ) : Prop :=
  ∀ η b : ℝ, 0 < b → 4 * b < η → ∀ L : ℕ, ∃ C : ℝ, 0 ≤ C ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
      (X : Finset V) (par : V → Option V),
      (∀ v, H.degree v ≤ d + 1) → IsBFSForest H X par → ∀ M : ℝ,
      (∀ h : ℕ, 1 ≤ h → crowdW H X d par h ≤ h * M) → ∀ Y' : Finset V,
        ∑ v, w4 H X d par (crowdSet H X par L) Y' b v * L0 H d (crowdSet H X par L) v ^ (1 + η) ≤
          C * M

/-- **[FAIL-WIN]** (arms.md:44 "Thus the resulting costs are bounded by the masses of first returns
to the pivot path and of first failures on fresh walks of length at most `a+R+4` from path
vertices"; forest.md §1 "The analogous sum for `j<T≤j+h` has norm at most `h`"). From a bare-live
history `u` at time `j`, distinct failing extensions `(σ, s)` (a live list `σ` of `G[S]` extending
the current path, of length `≤ j + r`, followed by a failing slot `s` at its head) are disjoint
events of conditional probability `d^{−(|σ|−j)}`, so their masses add up to at most the window
forecast `Pr(T ≤ j + r | 𝓕_j) = bareWindow P r j u`. -/
def FailWinStmt (d : ℕ) : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) {j : ℕ} (u : Word d j),
    (P.bareRun u).isSome = true → ∀ (r : ℕ) (R : Finset (List V × Fin d)),
    (∀ σs ∈ R, σs.1 ∈ liveSet P.GS P.root ∧ barePath P u <:+ σs.1 ∧ σs.1.length ≤ j + r ∧
      FailSlot P σs.1 σs.2) →
      ∑ σs ∈ R, ((d : ℝ)⁻¹) ^ (σs.1.length - j) ≤ bareWindow P r j u

/-- **[A3-TC]** (arms.md:42 "A first discrepancy of at least `t` … requires the bare probability of
these obstructions within `R=⌈Ct^{−2}⌉` further steps to be at least `ct²`. … With the earlier
obstructions replaced by the fixed point, the undetermined depth-`R` inputs change the answer by at
most `C/√R` by critical angular contraction. … Hence the change is at most
`C√Pr(obstruction by R)`"; repair TC = `SCAng.critSSMGen_tc_full`; G4 GR-1 the exterior →
angle-tree bridge). Pointwise, every `R`: `B_0(v) ≤ C/√(R+1) + C √(obsMass v R)`. -/
def A3TcStmt (d : ℕ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
      (X : Finset V) (par : V → Option V), (∀ v, H.degree v ≤ d + 1) →
      (∀ i ∈ X, H.degree i ≤ d) → IsBFSForest H X par →
      ∀ u : V → ℝ, (∀ i ∈ X, 0 ≤ u i ∧ u i ≤ 1) → ∀ v : V, Rooted H X v → ∀ R : ℕ,
        bStat H X d par u v ≤ C / Real.sqrt (R + 1) + C * Real.sqrt (obsMass H X d par v R)

open Classical in
/-- **[A3-ROUTE]** (arms.md:44–46 "Prepend to each obstructed route the arm from its pivot through
the root to `v`. Stop at an earlier repeat, missing step or return to the pivot path if necessary.
An unavailable child due to a deleted sibling is followed by the edge to the pivot of its deletion,
giving a repeat. A visit to an adjusted field at another root can similarly be followed by an edge
to the pivot path. … For fixed `a` and a given departure the initial prefixes through `v` are
distinct, with weights comparable to `d^{−a}`. … A route first hitting another pivot is charged in
its orientation from the later pivot, with at most a factor two from the choice of orientation").
At a bare-live history, for every forest and every depth `a` and radius `R`:
`Σ_{r(v)=a} d^{−a} obsMass(v,R) ≤ C Σ_{j≤t} Pr(T ≤ j + a + R + 4 | 𝓕_j)`. -/
def A3RouteStmt (d : ℕ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) {t : ℕ} (u : Word d t),
      P.bareLiveP t u →
      let l := barePath P u
      ∀ par : V → Option V, IsBFSForest (exH P l) (exX P l) par → ∀ a R : ℕ,
        ∑ v ∈ univ.filter (fun v => Rooted (exH P l) (exX P l) v ∧ depth (exH P l) (exX P l) v = a),
            ((d : ℝ)⁻¹) ^ a * obsMass (exH P l) (exX P l) d par v R ≤
          C * ∑ j : Fin (t + 1), bareWindow P (a + R + 4) j (wpre u j (Nat.lt_succ_iff.mp j.2))

/-- **[A5-FOREST]** (arms.md:100 "First remove the surviving chords from `J`. For this forest law the
occupancy of a child with its parent vacant is its forward cavity probability `a`. On each path the
product of `k`'s equals the product of the child `a`'s times the square root of the ratio of the
spin variances at the start and finish. … The product of child `a`'s is itself comparable to the
product of the angular derivatives `√(a_parent a_child)`, by telescoping. Thus the summed squares
cost at most `C d^{−s}` by (C5)"). With the occupancies of the forest `forestG` on `J` and
activities `≥ λ_min` on the tree of `v`: `descSq ≤ C d^{−s}`. -/
def A5ForestStmt (d : ℕ) : Prop :=
  ∀ lmin : ℝ, 0 < lmin → ∃ C : ℝ, 0 ≤ C ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
      (X : Finset V) (par : V → Option V), (∀ v, H.degree v ≤ d + 1) → IsBFSForest H X par →
      ∀ act : V → ℝ, (∀ v, 0 ≤ act v ∧ act v ≤ lamc d) → ∀ (J : Finset V) (v : V), Rooted H X v →
      (∀ x ∈ J, treeRoot H X par x = treeRoot H X par v → lmin ≤ act x) → ∀ s : ℕ,
        descSq H X par (hcOcc (forestG H par) act J) v s ≤ C * ((d : ℝ)⁻¹) ^ s

/-- **[A5-AGREE]** (arms.md:102 "At sites far from the surviving chord endpoints the occupancy
changes uniformly little by the critical angular contraction, since the recursion agrees to that
distance up to one step"; repair R-A5, C-2 §6 Lemma B and Corollary F: "If `dist_H(w, W_*) ≥ R`, the
ordered deletion trees of `J` and of the forest `J'` at `w` coincide through depth `R` … By the
modulus of angles.md §4 on rows with at most `d` slots and activities at most `λ_c`, with one
Lipschitz step at the initial row, `|p_w(J) − p_w(J')| ≤ C_d R^{−1/2}`"). -/
def A5AgreeStmt (d : ℕ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
      (X : Finset V) (par : V → Option V), (∀ v, H.degree v ≤ d + 1) → IsBFSForest H X par →
      ∀ act : V → ℝ, (∀ v, 0 ≤ act v ∧ act v ≤ lamc d) → ∀ (J : Finset V) (w : V), Rooted H X w →
      ∀ R : ℕ, 1 ≤ R → (∀ z ∈ wStar H X par J, (R : ℕ∞) ≤ H.edist w z) →
        |hcOcc H act J w - hcOcc (forestG H par) act J w| ≤ C / Real.sqrt R

/-- **[A7-UNUS]** (arms.md:130 "Broken ordinary arms were already paid in (A1). Exceptional roots
cost a constant each by counting descendants. A chord with a deleted endpoint is either within one
step of `D`, or incident to an initially deleted exceptional root. This adds at most `C_L Z` by (S2)
and the bound on exceptional roots"; arms.md:20 "In particular the nominal cost of all broken
ordinary arms is charged since one of their points has distance at most one from `D`"). The
unusable part of (S9) is at most `C(a1Sum + lowW 1 + #(X∖Y))`, for every `L`, `A ≥ 0`, `δ`. -/
def A7UnusStmt (d : ℕ) : Prop :=
  ∀ a b κ : ℝ, 0 < a → 0 < b → 0 < κ → ∃ C : ℝ, 0 ≤ C ∧
    ∀ (L : ℕ) (A δ : ℝ), 0 ≤ A →
    ∀ (V : Type) [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
      (X : Finset V) (par : V → Option V), (∀ v, H.degree v ≤ d + 1) → IsBFSForest H X par →
      ∀ Y' Y : Finset V, Y' ⊆ Y → Y ⊆ X → ∀ u : V → ℝ, LabelsAdm a X Y' Y u → ∀ ω : Finset V,
        s9Unus H X d par u Y' Y (crowdSet H X par L) ω ≤
          C * (a1Sum H X d par L A b δ κ + lowW H X d par 1 + ((X \ Y).card : ℝ))

/-- **[A7-PASS]** (arms.md:123–130 "When the arm is intact and passes all tests, the root is ordinary
and `|p(i(x))−b_{i(x)}^0| ≤ B_0(i(x))+B_1(i(x))`. By (A6),
`|log(g_x²/(c_{i(x)}²d^{−2r}))| ≤ C(d^{−r}+ε₀(1+r)^{1−U}+ε₀Σ_{v⪯x}t(v))`. Thus the entire left side
of (S9) over these targets costs `CZ` by (A1) and (A2), since the endpoint errors in (A6) have the
same bound as the log error. For instance one may dominate the product of a small sum `s≥0` and
`e^s` by `e^{2s}−1` and choose `2Cε₀≤κ`"). Pointwise: a usable incidence whose arm passes (A7) at
`ε₁` has `s9Term ≤ C d^{−2r}[(1+r)^{1−U} + (exp(Aα_x^{nc} + κΣt) − 1)]`, the bracket being the
summands of `a2Sum` and `a1Sum`. -/
def A7PassStmt (d : ℕ) : Prop :=
  ∀ a A δ b κ : ℝ, 0 < a → 0 < A → 0 < δ → 0 < b → 0 < κ → ∃ ε₁ : ℝ, 0 < ε₁ ∧ ∃ C : ℝ, 0 ≤ C ∧
    ∀ (L : ℕ) (V : Type) [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
      (X : Finset V) (par : V → Option V), (∀ v, H.degree v ≤ d + 1) → IsBFSForest H X par →
      ∀ Y' Y : Finset V, Y' ⊆ Y → Y ⊆ X → ∀ u : V → ℝ, LabelsAdm a X Y' Y u →
      ∀ (ω : Finset V) (xy : V × V), xy ∈ chordPairs H X par →
      Usable H X par (jSet H (extAct d X u) (crowdSet H X par L) ω) Y' xy →
      (∀ v ∈ armSet H X par xy.1,
        ArmPass H X d par u (crowdSet H X par L) ω b ε₁ (depth H X xy.1) v) →
        s9Term H X d par u (pJ H X d u (crowdSet H X par L) ω)
            (wStar H X par (jSet H (extAct d X u) (crowdSet H X par L) ω)) A δ xy ≤
          C * ((d : ℝ)⁻¹) ^ (2 * depth H X xy.1) *
            (((1 + (depth H X xy.1 : ℝ)) ^ (armsU - 1))⁻¹ +
              (Real.exp (A * alphaArm H X par δ (ncEnds H X par L) xy.1 xy.2 +
                  κ * ∑ v ∈ armSet H X par xy.1,
                    expDistWt H (b * Real.log d) v (crowdSet H X par L)) - 1))

/-- **[A7-PREF]** (arms.md:132–133 "Split at the first violation `v`, with `a=r(v)`, `s=r−a`. The
squared product to just before `v`, including the edge entering it at bounded cost, is at most
`C d^{−2a}exp(Cε₀Σ_{u⪯v}t(u))` by (A6). This remains true at a root violation by boundedness").
If every arm vertex strictly above `v` passes (A7) at `ε₀ ≤ ε₁` (any target depth `r ≥ r(v)`),
`g_v² ≤ C d^{−2r(v)} exp(Cε₀ Σ_{u⪯v} t(u))`. -/
def A7PrefStmt (d : ℕ) : Prop :=
  ∀ a b : ℝ, 0 < a → 0 < b → ∃ ε₁ : ℝ, 0 < ε₁ ∧ ∃ C : ℝ, 0 ≤ C ∧
    ∀ (L : ℕ) (V : Type) [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
      (X : Finset V) (par : V → Option V), (∀ v, H.degree v ≤ d + 1) → IsBFSForest H X par →
      ∀ Y' Y : Finset V, Y' ⊆ Y → Y ⊆ X → ∀ u : V → ℝ, LabelsAdm a X Y' Y u →
      ∀ (ω : Finset V) (ε₀ : ℝ), 0 ≤ ε₀ → ε₀ ≤ ε₁ → ∀ (r : ℕ) (v : V), Rooted H X v →
      treeRoot H X par v ∈ Y' → depth H X v ≤ r →
      armSet H X par v ⊆ jSet H (extAct d X u) (crowdSet H X par L) ω →
      (∀ w ∈ armSet H X par v, w ≠ v →
        ArmPass H X d par u (crowdSet H X par L) ω b ε₀ r w) →
        gArm H X par (pJ H X d u (crowdSet H X par L) ω) v ^ 2 ≤
          C * ((d : ℝ)⁻¹) ^ (2 * depth H X v) *
            Real.exp (C * ε₀ * ∑ w ∈ armSet H X par v,
              expDistWt H (b * Real.log d) w (crowdSet H X par L))

/-- **[A7-FAIL]** (arms.md:132–157 "It remains to sum over usable arms failing (A7). Split at the
first violation `v` … The squared products from `v` to possible `x`'s sum to `Ce^{−cs}` by (A5),
including also the nominal products by counting descendants. The part of `exp(Aα_x)` after `v`
costs `C_ρe^{ρs}` as in (A1). … If at every such `u` the distance `l` to the nearest chord `f≠e` is
at least `(a−r(u))/6`, this multiplier is uniformly bounded by a geometric sum, as in (A1).
Otherwise … `C d^{−k+3l} W_{s+k+l+2}` … In the first case only the bounded prefix multiplier remains.
If (A7) fails at `v`, its indicator is bounded by `C_{ε₀}[(1+s)^{UJ}(1+a)^{UJ}B_0(v)^J +
(1+s)^{4U}min{(1+a)^{4U},d^{4b dist_H(v,D)}}B_1(v)^4]`. Sum against `d^{−2a}e^{−(c−ρ)s}` and apply
(A3) and (A4)"). Pointwise in the configuration: the failing usable part of (S9) is at most
`C(M + s3Sum + s4Sum(I))`. -/
def A7FailStmt (d : ℕ) : Prop :=
  ∀ a A δ b : ℝ, 0 < a → 0 < A → 0 < δ → 0 < b → ∃ ε₁ : ℝ, 0 < ε₁ ∧
    ∀ ε₀ : ℝ, 0 < ε₀ → ε₀ ≤ ε₁ → ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∃ C : ℝ, 0 ≤ C ∧
      ∀ (V : Type) [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
        (X : Finset V) (par : V → Option V),
        (∀ v, H.degree v ≤ d + 1) → IsBFSForest H X par → ∀ M : ℝ,
        (∀ h : ℕ, 1 ≤ h → crowdW H X d par h ≤ h * M) →
        ∀ Y' Y : Finset V, Y' ⊆ Y → Y ⊆ X → ∀ u : V → ℝ, LabelsAdm a X Y' Y u →
        ∀ I ∈ indepSets H univ, 0 < ∏ v ∈ I, extAct d X u v →
          s9Fail H X d par u Y' (crowdSet H X par L) A δ b ε₀ I ≤
            C * (M + s3Sum H X d par u Y' + s4Sum H X d par u (crowdSet H X par L) Y' b I)

end SCArms
end CritFPTAS
