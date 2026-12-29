import CritFPTAS.sngreenFinal
import Mathlib.Combinatorics.SimpleGraph.Metric

/-!
# SC-FOREST (obligation `scforest`): definitions (all sorry-free)

Design report: `formalization/reports/SCFOREST-design.md`. Source: `proof/forest.md` (labels written
`forest.(Fk)`; they are distinct from `positive.(Fk)`, `CORRECTED-DAG.md` §9), the consumers
`proof/sparse.md` (S1), (S2), `proof/arms.md` §1, `proof/cuts.md` (P5), and `CORRECTIONS.md` R-P11.

Every object here is a fixed Lean definition. Nothing is hidden: the hypotheses of the nodes and
targets are the predicates `IsBFSForest` and `IsAssignment` (both satisfiable for every prefix:
`exists_bfsForest`, `exists_assignment` in `SCForestCharge.lean`) and bare-liveness of the prefix.

## The bare walk and its prefixes (reused, `SCGreenDefs.lean`, `ScaleLocal.lean`)

A directed problem `P` (`Process.lean`) carries the graph `G[S] = P.GS` (the "original graph" of
the source, `AHBias.lean` docstring). The bare walk runs on words `w : Word d N` (nominal law:
independent uniform letters, `mass`); its prefix at time `t ≤ N` is the word `wpre w t ht` and its
vertex list (newest first) is `barePath P (wpre w t ht) = [v_t, …, v_0]`. "A simple prefix of a
stopped bare path" (forest.md line 3) is a bare-live prefix: `P.bareLiveP t (wpre w t ht)`.

## Charges (forest.md line 3)

"Throughout, a charged quantity is bounded by a random `Z ≥ 1` with `E_bare e^{cZ} ≤ (2n+2)^C`."
`IsCharge d N n c C Z`: `Z : Word d N → ℝ`, `Z ≥ 1`, `Σ_w mass·e^{cZ(w)} ≤ (2n+2)^C` (the nominal
law at horizon `N` is the bare law; `n ≥ |S|`). `Charged adm wt Q`: constants `c, C₁, C₂` first;
then for every problem with `|S| ≤ n` and every horizon `N` one charge `Z` with
`Q ≤ C₂ · wt(h) · Z` at every bare-live prefix, all admissible data and all scales `h ≥ 1`.

## The exterior forest at a prefix (forest.md line 3, sparse.md line 7)

For the vertex set `vs = V(P_t)`: `extG P vs = H = G[S] − V(P_t)`, `extRoots P vs = X = N(P_t) ∖ P_t`.
For any graph `H` and root set `X`: `Rooted H X x` ("components without roots" are ignored),
`depth H X x = r(x)` (distance to `X` in `H`), `IsBFSForest H X par` (a breadth-first forest: every
rooted non-root vertex has a parent neighbour one level closer, roots and unrooted vertices have
none), `IsChord` ("an edge of `H` outside the forest is a chord", rooted components only),
`chords`, `edgeDepth e = r_e` (the smaller depth of its endpoints), `EdgeNear H h e f`
(endpoint-set distance `≤ h` in `H`), `crowdW = W_h` (forest.md §2), `lowW` (all chords with
`r_e ≤ h`; v2), `treeRoot` (the root of the tree of a vertex), `IsAssignment` ("assign each root to
an incident pivot").

The exterior graph `extG P vs` is definitionally WALKS-15's `Walks.exG P.GS vs`
(`SCForestBridge.extG_eq_exG`, `rfl`).

## The classes used in the proof of (F1) (forest.md §§1–2)

`SameOwner` (§1: chords in one tree or between trees assigned to the same pivot), `sameW`;
`shortW K h` (§2.1, short case `r_e ≤ K h`); `MidTest`, `midW` (§2.2, ears with (F3), tested at an
endpoint of the chord, see the docstring); `foreW` (§2.3, the remaining crowded ears); `remW` (the
right side of the last display of §2.3).

## The full trees of §§3–4 and the signed sums

`IsSpineEdge`, `fullChords`, `fullW` (`W_h(t)` of (F8)), `obsSum` ((F10): obstructed chords over
all earlier prefixes and all earlier trees), `fullS` (`S_t` of §4), `edgeSign` (`a^{r(x)+r(y)+1}`,
`a = -1/d`), `DiffTree`, `signedE` (the sum of (F11)), `signedEL` (with the `L`-exclusion),
`NMat` (sparse (S1)).
-/

set_option linter.unusedSectionVars false

namespace CritFPTAS
namespace SCForest

open Finset Walks SimpleGraph SCGreen

/-! ## Charges -/

/-- **A charge at horizon `N`** for a problem with `|S| ≤ n` (forest.md line 3): `Z ≥ 1` and
`E e^{cZ} ≤ (2n+2)^C` under the nominal (= bare) law of words of length `N`. -/
def IsCharge (d N n : ℕ) (c C : ℝ) (Z : Word d N → ℝ) : Prop :=
  (∀ w, 1 ≤ Z w) ∧
    ∑ w : Word d N, mass d N * Real.exp (c * Z w) ≤ (2 * (n : ℝ) + 2) ^ C

/-- Admissibility predicates on prefix data (`α V` is the data type, e.g. a forest and an
assignment). -/
abbrev Adm (d : ℕ) (α : Type → Type) :=
  ∀ (V : Type) [Fintype V] [DecidableEq V], DirectedProblem V d → List V → α V → Prop

/-- Prefix quantities: a real number for every problem, prefix path, datum and scale `h`. -/
abbrev PQ (d : ℕ) (α : Type → Type) :=
  ∀ (V : Type) [Fintype V] [DecidableEq V], DirectedProblem V d → List V → α V → ℕ → ℝ

/-- **`Q` is charged with scale weight `wt`** (forest.md line 3, "a charged quantity is bounded by a
random `Z ≥ 1` with `E_bare e^{cZ} ≤ (2n+2)^C`", and Proposition 2 "simultaneously for every live
prefix, every choice of the forest and assignment, and every integer `h ≥ 1`"). The constants come
first; then, for every problem with `|S| ≤ n` and every horizon `N`, one charge `Z` bounds `Q` by
`C₂ · wt h · Z` at every bare-live prefix of every word, for all admissible data and all `h ≥ 1`. -/
def Charged (d : ℕ) {α : Type → Type} (adm : Adm d α) (wt : ℕ → ℝ) (Q : PQ d α) : Prop :=
  ∃ c C₁ C₂ : ℝ, 0 < c ∧ 0 ≤ C₂ ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (n : ℕ), P.S.card ≤ n →
      ∀ N : ℕ, ∃ Z : Word d N → ℝ, IsCharge d N n c C₁ Z ∧
        ∀ (w : Word d N) (t : ℕ) (ht : t ≤ N), P.bareLiveP t (wpre w t ht) →
          ∀ a : α V, adm V P (barePath P (wpre w t ht)) a →
            ∀ h : ℕ, 1 ≤ h → Q V P (barePath P (wpre w t ht)) a h ≤ C₂ * wt h * Z w

/-! ## Exterior graph and roots -/

section ext

variable {V : Type*} [DecidableEq V] {d : ℕ} (P : DirectedProblem V d)

/-- `H = G[S] − V(P_t)` (forest.md line 3), as a graph on `V`: vertices of `vs` (and outside `S`)
are isolated. -/
def extG (vs : Finset V) : SimpleGraph V where
  Adj x y := P.GS.Adj x y ∧ x ∉ vs ∧ y ∉ vs
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => P.GS.loopless.irrefl _ h.1⟩

instance (vs : Finset V) : DecidableRel (extG P vs).Adj := fun x y =>
  inferInstanceAs (Decidable (P.GS.Adj x y ∧ x ∉ vs ∧ y ∉ vs))

/-- `X = N(P_t) ∖ P_t` (forest.md line 3): the exterior vertices adjacent in `G[S]` to a pivot. -/
def extRoots [Fintype V] (vs : Finset V) : Finset V :=
  univ.filter (fun x => x ∉ vs ∧ ∃ v ∈ vs, P.GS.Adj v x)

end ext

/-! ## Breadth-first forests, chords and `W_h` (generic graph `H`, root set `X`) -/

section forest

variable {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V) (X : Finset V)

/-- `x` lies in a component of `H` that contains a root ("Ignore components without roots"). -/
def Rooted (x : V) : Prop := ∃ i ∈ X, H.Reachable x i

/-- `r(x)`: the distance in `H` from `x` to the root set `X` (forest.md line 3, "The depth `r(x)`
of an exterior vertex is its distance to the nearest root in `H`"); `0` when unrooted. -/
noncomputable def depth (x : V) : ℕ := sInf {r : ℕ | ∃ i ∈ X, ∃ p : H.Walk x i, p.length = r}

/-- **A breadth-first forest of `H` rooted at `X`** (forest.md line 3): a parent map in which every
rooted non-root vertex has a parent that is a neighbour one level closer to `X`, and roots and
vertices of unrooted components have no parent. -/
def IsBFSForest (par : V → Option V) : Prop :=
  ∀ x, ((Rooted H X x ∧ x ∉ X) → ∃ y, par x = some y ∧ H.Adj x y ∧ depth H X y + 1 = depth H X x) ∧
    ((x ∈ X ∨ ¬ Rooted H X x) → par x = none)

/-- A forest edge `{x, par x}`. -/
def IsForestEdge (par : V → Option V) (e : Sym2 V) : Prop := ∃ x y, e = s(x, y) ∧ par x = some y

/-- **A chord** (forest.md line 3): an edge of `H` in a rooted component outside the forest. -/
def IsChord (par : V → Option V) (e : Sym2 V) : Prop :=
  e ∈ H.edgeSet ∧ (∀ x ∈ e, Rooted H X x) ∧ ¬ IsForestEdge par e

open Classical in
/-- The set of chords. -/
noncomputable def chords (par : V → Option V) : Finset (Sym2 V) := univ.filter (IsChord H X par)

/-- `r_e`: the smaller depth of the endpoints of `e` (forest.md §2). -/
noncomputable def edgeDepth (e : Sym2 V) : ℕ :=
  Sym2.lift ⟨fun x y => min (depth H X x) (depth H X y), fun _ _ => min_comm _ _⟩ e

/-- Endpoint-set distance in `H` at most `h` ("Use endpoint-set distance between edges"). -/
def EdgeNear (h : ℕ) (e f : Sym2 V) : Prop := ∃ a ∈ e, ∃ b ∈ f, ∃ p : H.Walk a b, p.length ≤ h

/-- The chord `e` has another chord within endpoint-set distance `h`. -/
def Crowded (par : V → Option V) (h : ℕ) (e : Sym2 V) : Prop :=
  ∃ f ∈ chords H X par, f ≠ e ∧ EdgeNear H h e f

open Classical in
/-- **`W_h`** (forest.md §2): `Σ d^{-2 r_e}` over chords `e` having another chord `f ≠ e` with
`dist_H(e, f) ≤ h`. -/
noncomputable def crowdW (d : ℕ) (par : V → Option V) (h : ℕ) : ℝ :=
  ∑ e ∈ chords H X par,
    if Crowded H X par h e then ((d : ℝ)⁻¹) ^ (2 * edgeDepth H X e) else 0

open Classical in
/-- **Low chords** (forest.md §3: "In fact all chords of depth at most `h+2` cost at most
`C(h+3)Z`"; added in the statement review, v2): `Σ d^{-2 r_e}` over **all** chords with `r_e ≤ h`,
without crowding. Consumers: arms (A2) different-owner chords at each depth (arms.md:26), sparse
(S2) roots within a fixed radius of a chord (sparse.md:76), and (F8). -/
noncomputable def lowW (d : ℕ) (par : V → Option V) (h : ℕ) : ℝ :=
  ∑ e ∈ (chords H X par).filter (fun e => edgeDepth H X e ≤ h), ((d : ℝ)⁻¹) ^ (2 * edgeDepth H X e)

/-- The root of the tree of `x`: follow parents `r(x)` times. -/
noncomputable def treeRoot (par : V → Option V) (x : V) : V :=
  Nat.iterate (fun y => (par y).getD y) (depth H X x) x

/-- `x` and `y` lie in different trees (forest.md §4, "nonforest edges joining different trees"). -/
def DiffTree (par : V → Option V) (e : Sym2 V) : Prop :=
  ∃ x y, e = s(x, y) ∧ treeRoot H X par x ≠ treeRoot H X par y

/-- `a^{r(x)+r(y)+1}` with `a = -1/d` (forest.md §4, (F11)). -/
noncomputable def edgeSign (d : ℕ) (e : Sym2 V) : ℝ :=
  Sym2.lift ⟨fun x y => (-(d : ℝ)⁻¹) ^ (depth H X x + depth H X y + 1),
    fun x y => by simp only [Nat.add_comm (depth H X x) (depth H X y)]⟩ e

open Classical in
/-- **The signed sum of (F11)**: `Σ_{xy ∈ E°} a^{r(x)+r(y)+1}`, `E°` = chords joining different
trees. -/
noncomputable def signedE (d : ℕ) (par : V → Option V) : ℝ :=
  ∑ e ∈ (chords H X par).filter (DiffTree H X par), edgeSign H X d e

open Classical in
/-- (F11) with the exclusion of "the edges at distance at most a fixed `L` from any other
nonforest edge". -/
noncomputable def signedEL (d : ℕ) (par : V → Option V) (L : ℕ) : ℝ :=
  ∑ e ∈ (chords H X par).filter (fun e => DiffTree H X par e ∧ ¬ Crowded H X par L e),
    edgeSign H X d e

open Classical in
/-- **`N_{ij}`** (sparse.md (S1)): `(d²p₀(1−p₀))^{-1} Σ_{xy : i ↔ j} (−1/d)^{r(x)+r(y)+1}` over the
chords directed from the tree of `i` to the tree of `j`; `N_{ii} = 0`; `p₀ = 1/(d+1)`. -/
noncomputable def NMat (d : ℕ) (par : V → Option V) (i j : V) : ℝ :=
  if i = j then 0 else
    (((d : ℝ) ^ 2 * (1 / ((d : ℝ) + 1)) * (1 - 1 / ((d : ℝ) + 1)))⁻¹) *
      ∑ xy ∈ (univ : Finset (V × V)).filter (fun xy => s(xy.1, xy.2) ∈ chords H X par ∧
          treeRoot H X par xy.1 = i ∧ treeRoot H X par xy.2 = j),
        (-(d : ℝ)⁻¹) ^ (depth H X xy.1 + depth H X xy.2 + 1)

end forest

/-! ## Pivots, owners and the classes of the proof of (F1) -/

section classes

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `v_k`: the pivot at chronological index `k` of a newest-first path. -/
def pivAt (l : List V) (k : ℕ) : Option V := l.reverse[k]?

/-- The chronological index of a vertex of a newest-first path. -/
def pivIdx (l : List V) (v : V) : ℕ := l.length - 1 - l.idxOf v

/-- An **assignment** of roots to incident pivots (forest.md line 3, "Assign each root to an incident
pivot"). -/
def IsAssignment (G : SimpleGraph V) (vs X : Finset V) (asg : V → V) : Prop :=
  ∀ i ∈ X, asg i ∈ vs ∧ G.Adj (asg i) i

variable (H : SimpleGraph V) (X : Finset V)

/-- The chronological index of the pivot owning `x` (its tree's assigned pivot). -/
noncomputable def ownIdx (l : List V) (par : V → Option V) (asg : V → V) (x : V) : ℕ :=
  pivIdx l (asg (treeRoot H X par x))

/-- **Same owner** (forest.md §1 and §2.1, "Chords in one tree, and chords between trees assigned
to the same pivot"). -/
def SameOwner (par : V → Option V) (asg : V → V) (e : Sym2 V) : Prop :=
  ∃ x y, e = s(x, y) ∧
    (treeRoot H X par x = treeRoot H X par y ∨ asg (treeRoot H X par x) = asg (treeRoot H X par y))

open Classical in
/-- `Σ d^{-2 r_e}` over the same-owner chords (forest.md §1, third paragraph; arms (A2)). -/
noncomputable def sameW (d : ℕ) (par : V → Option V) (asg : V → V) : ℝ :=
  ∑ e ∈ (chords H X par).filter (SameOwner H X par asg), ((d : ℝ)⁻¹) ^ (2 * edgeDepth H X e)

open Classical in
/-- **Short case** (forest.md §2.1): `Σ d^{-2 r_e}` over chords with different owners and
`r_e ≤ K h` (crowding is not needed by the argument). -/
noncomputable def shortW (d : ℕ) (par : V → Option V) (asg : V → V) (K h : ℕ) : ℝ :=
  ∑ e ∈ (chords H X par).filter (fun e => ¬ SameOwner H X par asg e ∧ edgeDepth H X e ≤ K * h),
    ((d : ℝ)⁻¹) ^ (2 * edgeDepth H X e)

/-- **The middle-pivot test** (forest.md (F2)–(F4)). For the chord `e = xy` with owners at the
chronological indices `i < j` (`ℓ = j − i`) and ear length `N = r(x) + r(y) + 3`: `ℓ ≤ 100 N`, and
some pivot `v_k` of the prefix with `(1/2 − ε)ℓ ≤ k − i ≤ ℓ/2` or, in the reversed orientation,
`(1/2 − ε)ℓ ≤ j − k ≤ ℓ/2` (`ε = 1/20`), lies within `G[S]`-distance `N/2 + C₂ h` of an endpoint of
`e`. (The source tests the ear's midpoint `b`, which is within distance `2` of the endpoints, so
this is the source test with `C₂` changed by `O(1)`; report §2.4, judgment call J-4.) The first
inequality of (F4), `dist_G(b, J) ≥ N/2 − 3`, is not part of this test (statement review v2): for
actual chords it holds automatically, since a vertex `z` of the ear within distance `2` of its middle
edge has `dist_G(z, P_t) = r(z) + 1 ≥ N/2 − 3`, so the set of actual chords passing the test is
unchanged. The completion sums `F_ℓ(J)` that the proof of [F-MID] builds over every simple interval
`J` of the graph must keep that inequality: the uncapping step
`(ℓ'−ℓ)/2 ≤ Ch + max(0, εℓ' − ℓ/2)` uses it. -/
def MidTest (G : SimpleGraph V) (l : List V) (par : V → Option V) (asg : V → V) (C₂ : ℝ) (h : ℕ)
    (e : Sym2 V) : Prop :=
  ∃ x y, e = s(x, y) ∧ ownIdx H X l par asg x < ownIdx H X l par asg y ∧
    (ownIdx H X l par asg y - ownIdx H X l par asg x ≤ 100 * (depth H X x + depth H X y + 3)) ∧
    ∃ k vk, pivAt l k = some vk ∧
      ((ownIdx H X l par asg x ≤ k ∧
          9 * (ownIdx H X l par asg y - ownIdx H X l par asg x) ≤ 20 * (k - ownIdx H X l par asg x) ∧
          2 * (k - ownIdx H X l par asg x) ≤ ownIdx H X l par asg y - ownIdx H X l par asg x) ∨
        (k ≤ ownIdx H X l par asg y ∧
          9 * (ownIdx H X l par asg y - ownIdx H X l par asg x) ≤ 20 * (ownIdx H X l par asg y - k) ∧
          2 * (ownIdx H X l par asg y - k) ≤ ownIdx H X l par asg y - ownIdx H X l par asg x)) ∧
      ∃ z ∈ e, ∃ p : G.Walk z vk,
        (p.length : ℝ) ≤ ((depth H X x + depth H X y + 3 : ℕ) : ℝ) / 2 + C₂ * h

open Classical in
/-- **Middle-pivot ears** (forest.md §2.2): `Σ d^{-2 r_e}` over chords with different owners passing
`MidTest` (crowding is not needed by the argument). -/
noncomputable def midW (G : SimpleGraph V) (d : ℕ) (l : List V) (par : V → Option V)
    (asg : V → V) (C₂ : ℝ) (h : ℕ) : ℝ :=
  ∑ e ∈ (chords H X par).filter (fun e => ¬ SameOwner H X par asg e ∧ MidTest H X G l par asg C₂ h e),
    ((d : ℝ)⁻¹) ^ (2 * edgeDepth H X e)

open Classical in
/-- **The remaining forecasts** (forest.md §2.3): `Σ d^{-2 r_e}` over crowded chords (scale `h`) with
different owners, `r_e > K₁ h`, failing `MidTest` at `C₂`. -/
noncomputable def foreW (G : SimpleGraph V) (d : ℕ) (l : List V) (par : V → Option V)
    (asg : V → V) (C₂ : ℝ) (K₁ h : ℕ) : ℝ :=
  ∑ e ∈ (chords H X par).filter (fun e => Crowded H X par h e ∧ ¬ SameOwner H X par asg e ∧
      K₁ * h < edgeDepth H X e ∧ ¬ MidTest H X G l par asg C₂ h e),
    ((d : ℝ)⁻¹) ^ (2 * edgeDepth H X e)

open Classical in
/-- **The unpaid remainder** (forest.md §2.3, last display): `Σ_{D > A h} d^{-εD} W_{⌈3D⌉}` over
positive half-integers `D = m/2`; a later success is at most `|V|` steps later, so `m ≤ |V|`. -/
noncomputable def remW (d : ℕ) (par : V → Option V) (ε : ℝ) (A h : ℕ) : ℝ :=
  ∑ m ∈ (range (Fintype.card V + 1)).filter (fun m => 2 * A * h < m),
    ((d : ℝ)⁻¹) ^ (ε * (m : ℝ) / 2) * crowdW H X d par ((3 * m + 1) / 2)

end classes

/-! ## Full trees (forest.md §§3–4) -/

section full

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A spine edge `v_{i-1} v_i`: two consecutive vertices of the path. -/
def IsSpineEdge (l : List V) (e : Sym2 V) : Prop := ∃ a b, e = s(a, b) ∧ [a, b] <:+: l

variable (G : SimpleGraph V)

open Classical in
/-- **Chords of a full tree** (forest.md §3): `T_j` = the spine `P_j` plus a breadth-first forest of
`G` from `V(P_j)` (`par`, `IsBFSForest G vs par`); a chord is an edge of the component of `v₀`
outside `T_j`. -/
noncomputable def fullChords (l : List V) (par : V → Option V) : Finset (Sym2 V) :=
  (chords G l.toFinset par).filter (fun e => ¬ IsSpineEdge l e)

open Classical in
/-- **`W_h(j)`** (forest.md §3, before (F8)): `Σ d^{-2 r_j(e)}` over chords of `T_j` having another
chord of `T_j` within distance `h` in the original graph. -/
noncomputable def fullW (d : ℕ) (l : List V) (par : V → Option V) (h : ℕ) : ℝ :=
  ∑ e ∈ fullChords G l par,
    if ∃ f ∈ fullChords G l par, f ≠ e ∧ EdgeNear G h e f then
      ((d : ℝ)⁻¹) ^ (2 * edgeDepth G l.toFinset e) else 0

/-- **`S_j`** (forest.md §4): `Σ_{e ∉ T_j} a^{r_j(x)+r_j(y)+1}`. -/
noncomputable def fullS (d : ℕ) (l : List V) (par : V → Option V) : ℝ :=
  ∑ e ∈ fullChords G l par, edgeSign G l.toFinset d e

/-- The prefix `P_j` of a newest-first path `l = P_t` (`j ≤ t`). -/
def prefixAt (l : List V) (j : ℕ) : List V := l.drop (l.length - 1 - j)

/-- The descending arm of `x` in a full tree: `x, par x, …` down to the spine (`k ≤ r(x)` steps). -/
noncomputable def armAt (X : Finset V) (par : V → Option V) (x : V) (k : ℕ) : V :=
  Nat.iterate (fun y => (par y).getD y) (min k (depth G X x)) x

/-- **Obstructed** (forest.md §3, before (F10)): another chord of the same tree is incident to one of
the two descending arms of `e`, ends included. -/
def Obstructed (l : List V) (par : V → Option V) (e : Sym2 V) : Prop :=
  ∃ x ∈ e, ∃ k ≤ depth G l.toFinset x, ∃ f ∈ fullChords G l par, f ≠ e ∧
    armAt G l.toFinset par x k ∈ f

/-- An edge–depth pair `(e, r)` of (F10): `e` is an obstructed chord of some full tree `T_j`,
`j ≤ t`, with `r_j(e) = r`. Trees at earlier times are arbitrary ("even separately for each pair"). -/
def ObsPair (l : List V) (er : Sym2 V × ℕ) : Prop :=
  ∃ j < l.length, ∃ par : V → Option V,
    IsBFSForest G (prefixAt l j).toFinset par ∧ er.1 ∈ fullChords G (prefixAt l j) par ∧
      edgeDepth G (prefixAt l j).toFinset er.1 = er.2 ∧ Obstructed G (prefixAt l j) par er.1

open Classical in
/-- **The left side of (F10)**: `Σ d^{-2r}` over the pairs `(e, r)`, each counted once (depths are
`< |V|`). -/
noncomputable def obsSum (d : ℕ) (l : List V) : ℝ :=
  ∑ er ∈ (univ ×ˢ range (Fintype.card V + 1)).filter (ObsPair G l), ((d : ℝ)⁻¹) ^ (2 * er.2)

open Classical in
/-- The number of depth-zero chords of a full tree (chords with an endpoint on the spine). -/
noncomputable def depth0Count (l : List V) (par : V → Option V) : ℝ :=
  ((fullChords G l par).filter (fun e => edgeDepth G l.toFinset e = 0)).card

end full

/-! ## The exterior at a prefix path, and admissible data -/

section prefixExt

variable {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}

/-- `H = G[S] − V(P_t)` for the prefix path `l = [v_t, …, v_0]`. -/
abbrev exH (P : DirectedProblem V d) (l : List V) : SimpleGraph V := extG P l.toFinset

/-- `X = N(P_t) ∖ P_t` for the prefix path `l`. -/
abbrev exX (P : DirectedProblem V d) (l : List V) : Finset V := extRoots P l.toFinset

end prefixExt

/-- Exterior data: a breadth-first forest of `H` from `X` and an assignment of roots to pivots. -/
abbrev ExtData (V : Type) := (V → Option V) × (V → V)

/-- Admissible exterior data at the prefix path `l`. -/
def extAdm (d : ℕ) : Adm d ExtData := fun _V _ _ P l a =>
  IsBFSForest (exH P l) (exX P l) a.1 ∧ IsAssignment P.GS l.toFinset (exX P l) a.2

/-- Full-tree data: a breadth-first forest of `G[S]` from the spine. -/
abbrev FullData (V : Type) := V → Option V

/-- Admissible full-tree data at the prefix path `l`. -/
def fullAdm (d : ℕ) : Adm d FullData := fun _V _ _ P l par => IsBFSForest P.GS l.toFinset par

/-- No data. -/
def noAdm (d : ℕ) : Adm d (fun _ => Unit) := fun _ _ _ _ _ _ => True


end SCForest
end CritFPTAS
