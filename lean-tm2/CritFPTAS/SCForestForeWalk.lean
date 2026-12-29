import CritFPTAS.SCForestForeDefs

/-!
# SC-FOREST [F-FORE]: the witness walk of [FD-CLASS], split in two (round 2, sorry-free)

Design report: `formalization/reports/SCFOREST-design.md` §15. [FD-CLASS] (`ForeClassStmt`,
`SCForestForeDefs.lean`) is proved in three parallel steps:

* [FD-CONN] `ForeConnStmt` (generic forest combinatorics): a crowded chord `e` has an endpoint `x̃`, a
  chord `f = s(ỹ, ỹ') ≠ e` and a common ancestor `w` of `x̃` and `ỹ` at depth `δ` (the lowest one: the
  children towards `x̃` and `ỹ` differ) with tree distance `(r(x̃) − δ) + (r(ỹ) − δ) ≤ h`;
* [FD-WALK] `ForeWalkStmt` (may assume [FD-CONN]): the nonbacktracking test walk `γ` from `w`, stated
  on the ear interior `E = (arm y).reverse ++ arm x` (chronological, orientation free), with its
  position `q` near the middle, its length, its first edge, its end at a pivot `v`, and a short
  `G[S]`-walk from an endpoint of `e` to `v`;
* [FD-CLASS] `ForeClassStmt` (may assume [FD-WALK]): positions in the forward and reversed stopped
  paths and the case analysis of (F6) against `¬ MidTest`.

Source (forest.md §2.1 ¶2): "Fix a chord counted in `W_h` and choose another one `f` at minimum
distance among the other chords. A shortest connector from `e` to `f` uses only forest edges … Let
`w` be the closest common ancestor … It lies on the ear within `h+1` of its middle edge. From `w`,
follow the tree to `y`, take `f`, then follow the tree and assignment to a pivot `v_k`. This gives a
nonbacktracking walk of length at most `N/2+C_0h` whose first edge is different from both edges of
the ear at `w`."

Every proposition here is a closed statement on concrete objects (fixed definitions); each is to be
proved, never assumed.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS
namespace SCForest
namespace N

open Finset Walks SimpleGraph SCGreen

/-- **The connector of a crowded chord** (forest.md §2.1 ¶2: "A shortest connector from `e` to `f`
uses only forest edges … Let `w` be the closest common ancestor"). For the chord `e`: an endpoint
`xt ∈ e`, a chord `s(yt, yt') ≠ e`, and a depth `δ` such that the ancestors of `xt` and `yt` at depth
`δ` coincide (this is `w`), the tree distance `(r(xt) − δ) + (r(yt) − δ)` is at most `h`, and `w` is
the *lowest* common ancestor: when both `xt` and `yt` are strictly below `w`, their ancestors at
depth `δ + 1` (the children of `w` towards them) differ. Ancestors are iterated parents
`(fun z => (par z).getD z)^[k]`. -/
def FdConn {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V) (X : Finset V)
    (par : V → Option V) (h : ℕ) (e : Sym2 V) : Prop :=
  ∃ (xt yt yt' : V) (δ : ℕ), xt ∈ e ∧ s(yt, yt') ∈ chords H X par ∧ s(yt, yt') ≠ e ∧
    δ ≤ depth H X xt ∧ δ ≤ depth H X yt ∧
    depth H X xt - δ + (depth H X yt - δ) ≤ h ∧
    (fun z => (par z).getD z)^[depth H X xt - δ] xt =
      (fun z => (par z).getD z)^[depth H X yt - δ] yt ∧
    (δ < depth H X xt → δ < depth H X yt →
      (fun z => (par z).getD z)^[depth H X xt - δ - 1] xt ≠
        (fun z => (par z).getD z)^[depth H X yt - δ - 1] yt)

/-- **[FD-CONN]** Every chord crowded at scale `h` of a breadth-first forest has a connector
(generic graph `H`, root set `X`). forest.md §2.1 ¶2: "Fix a chord counted in `W_h` and choose
another one `f` at minimum distance among the other chords. A shortest connector from `e` to `f`
uses only forest edges". -/
def ForeConnStmt : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (H : SimpleGraph V) (X : Finset V)
    (par : V → Option V), IsBFSForest H X par → ∀ (h : ℕ) (e : Sym2 V),
      e ∈ chords H X par → Crowded H X par h e → FdConn H X par h e

section walk

variable {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}

/-- **The ear interior, chronologically** (orientation `x` = return side): the arm of `y` from its
root up to `y`, then the arm of `x` from `x` down to its root. Index `q` is ear position `q + 1`
after the departure; `|E| = r(x) + r(y) + 2 = N − 1`. In the forward stopped path `fdEarF P l a x y`
it follows `P_j` (`fd_ear_reverse`); in the reversed one `fdEarR P l a x y` it appears reversed. -/
noncomputable def fdEarSeq (P : DirectedProblem V d) (l : List V) (a : ExtData V) (x y : V) :
    List V :=
  (fdArm a.1 (depth (exH P l) (exX P l) y) y).reverse ++ fdArm a.1 (depth (exH P l) (exX P l) x) x

/-- The ear interior with its two pivots: `v_j = asg (treeRoot y)` first, `v_i = asg (treeRoot x)`
last. The two ear neighbours of the interior vertex `E[q]` are `E'[q]` and `E'[q + 2]`. -/
noncomputable def fdEarExt (P : DirectedProblem V d) (l : List V) (a : ExtData V) (x y : V) :
    List V :=
  a.2 (treeRoot (exH P l) (exX P l) a.1 y) ::
    (fdEarSeq P l a x y ++ [a.2 (treeRoot (exH P l) (exX P l) a.1 x)])

/-- **The witness walk of a crowded chord `s(x, y)`** (forest.md §2.1 ¶2, with `N = r(x)+r(y)+3`):
a position `q < N − 1` of the ear interior with `|2q + 2 − N| ≤ 2h + 2` ("It lies on the ear within
`h+1` of its middle edge"); a nonbacktracking walk `γ` of `G[S]` starting at `E[q]` with
`2(|γ| − 1) ≤ N + 4h + 4` ("length at most `N/2+C_0h`"), whose first edge avoids both ear neighbours
`E'[q]`, `E'[q+2]` ("whose first edge is different from both edges of the ear at `w`"), ending at a
pivot `v ∈ l` ("then follow the tree and assignment to a pivot `v_k`"); and a `G[S]`-walk from an
endpoint of `e` to `v` of length `≤ N/2 + 2h + 2` (the (F4) distance used against `MidTest`). -/
def FdWitWalk (P : DirectedProblem V d) (l : List V) (a : ExtData V) (h : ℕ) (x y : V) : Prop :=
  ∃ (q : ℕ) (γ : List V),
    q < depth (exH P l) (exX P l) x + depth (exH P l) (exX P l) y + 2 ∧
    depth (exH P l) (exX P l) x + depth (exH P l) (exX P l) y + 3 ≤ 2 * q + 2 + (2 * h + 2) ∧
    2 * q + 2 ≤ depth (exH P l) (exX P l) x + depth (exH P l) (exX P l) y + 3 + (2 * h + 2) ∧
    γ.head? = (fdEarSeq P l a x y)[q]? ∧ NBChain P.GS γ ∧ 2 ≤ γ.length ∧
    2 * (γ.length - 1) ≤ depth (exH P l) (exX P l) x + depth (exH P l) (exX P l) y + 3 + 4 * h + 4 ∧
    γ[1]? ≠ (fdEarExt P l a x y)[q]? ∧ γ[1]? ≠ (fdEarExt P l a x y)[q + 2]? ∧
    ∃ v ∈ l, γ.getLast? = some v ∧ ∃ z ∈ s(x, y), ∃ W : P.GS.Walk z v,
      2 * W.length ≤ depth (exH P l) (exX P l) x + depth (exH P l) (exX P l) y + 3 + 4 * h + 4

end walk

/-- **[FD-WALK]** Every crowded chord joining two trees has a witness walk (forest.md §2.1 ¶2: "From
`w`, follow the tree to `y`, take `f`, then follow the tree and assignment to a pivot `v_k`. This
gives a nonbacktracking walk of length at most `N/2+C_0h` whose first edge is different from both
edges of the ear at `w`"). Deterministic; both orientations `(x, y)`. -/
def ForeWalkStmt (d : ℕ) : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (l : List V),
    IsLive P.GS P.root l → ∀ a : ExtData V, extAdm d V P l a → ∀ h : ℕ, 1 ≤ h →
    ∀ x y : V, s(x, y) ∈ chords (exH P l) (exX P l) a.1 →
      Crowded (exH P l) (exX P l) a.1 h s(x, y) →
      treeRoot (exH P l) (exX P l) a.1 x ≠ treeRoot (exH P l) (exX P l) a.1 y →
      FdWitWalk P l a h x y

end N
end SCForest
end CritFPTAS
