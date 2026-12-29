import CritFPTAS.Walks15

/-!
# WALKS-15, part (T2): definitions of the path costs

Source: `proof/walks.md` lines 9–16 (the statement of (T2)), §4 lines 259–266 (ears, `h_{i,r}`,
`Y`), §5 lines 324–327 (`b_r`, `J`), §6 lines 445–450 (`e^±_{i,s}`, `a_{i,r}`, `F_{i,r}`) and
line 474; the binding (T2) quantifier convention of `LOCAL_WORKFLOW.md` §6 and
`lastproof-archive/key-reviews/T2-*`. Design report: `reports/WALKS15-design.md`.

## Conventions

* A display from a vertex start is a live list `l = [X_t, …, X_0]` (newest first,
  `l ∈ liveSet G a`, `WalksModel.lean`). The chronological path is `P = l.reverse = [X_0, …, X_t]`;
  all costs below take the chronological list `P`, and `X_i = P.get i`.
* Weights of paths: a simple path `γ = [x, …, y]` (`γ ∈ pfrom G x`, `WalksCycleA.lean`) of length
  `|γ| - 1` has weight `wd d γ = d^{-(|γ|-1)}` (walks.md line 3).
* Dyadic scales are `r = 2^j`, `j ≥ 0` (walks.md line 12: "For dyadic `r ≥ 1`").

## Objects

* `IsPathNbr P i y`: `y` is `X_{i-1}` or `X_{i+1}`.
* `retW G d P i x r = a_{i,r}` (walks.md line 9): "the total weight of simple paths from `X_i` to a
  different member of `P` of lengths `1, …, 2r-1` with interior outside `P`, excluding the two path
  edges". Here `x = X_i`.
* `costF G d P i x r = F_{i,r} = b_r(X_i) + a_{i,r}` with `b_r = failProb G d r` (the probability
  of failure in the next `r` steps from a fresh vertex start, `WalksPhi.lean`).
* `costT2 G d P = Σ_{i ≤ t} Σ_{r dyadic} F_{i,r}² / r` (the exponent of (T2)), with the full
  (infinite) sum over scales as a `tsum`; `costT2N G d N P` is its truncation to `r = 2^j`, `j < N`.
* `Jdy G d N x = Σ_{j < N} b_{2^j}(x)² / 2^j` (walks.md line 326, truncated).
* `earFwd G d P i x r = h_{i,r}`-row entry of §4: weight of ears from `X_i` to later sites `X_j`,
  `j > i`, of length in `[r, 2r)` ("an ear between `X_i, X_j` is a simple path of length at least
  two with interior disjoint from `P_t`"). `earY G d P = Y(P) = Σ_{i, r = 2,4,…} h_{i,r}²/r`. Ears
  have fewer than `|V|` edges, so the scales `r = 2^j` with `1 ≤ j < |V|` are all the nonzero ones
  and `earY` is the full sum of walks.md line 264.
* `chordSum G d l = Σ_{i} |backs(P_i)|/d`: the scale-one charge of §6 (direct edges between
  nonconsecutive vertices; `|backs(P_i)|/d` is the conditional probability that the step after
  `X_i` is a repeat, `backs` from `WalksPaths.lean`). It is computed on the newest-first display.
* `supPref F l = max(0, max_{σ nonempty suffix of l} F(σ))`: the supremum over the live prefixes
  `P_s`, `s ≤ t`, of a display.
-/

namespace CritFPTAS
namespace Walks

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `y` is a path neighbour `X_{i-1}` or `X_{i+1}` of `X_i` in the chronological path `P`. -/
def IsPathNbr (P : List V) (i : ℕ) (y : V) : Prop :=
  (i ≠ 0 ∧ P[i - 1]? = some y) ∨ P[i + 1]? = some y

instance (P : List V) (i : ℕ) (y : V) : Decidable (IsPathNbr P i y) := by
  unfold IsPathNbr; infer_instance

/-- `a_{i,r}` (walks.md line 9): total weight `Σ d^{-|γ|}` of simple paths `γ` from `x = X_i` to a
different member of `P`, of lengths `1, …, 2r-1` (vertex counts `2, …, 2r`), with interior
outside `P`, excluding the two path edges `X_i X_{i±1}`. -/
noncomputable def retW (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) (P : List V) (i : ℕ)
    (x : V) (r : ℕ) : ℝ :=
  ∑ γ ∈ (pfrom G x).filter (fun γ => 2 ≤ γ.length ∧ γ.length ≤ 2 * r ∧ γ.getLastD x ∈ P ∧
      (∀ z ∈ γ.tail.dropLast, z ∉ P) ∧ ¬ (γ.length = 2 ∧ IsPathNbr P i (γ.getLastD x))),
    wd d γ

/-- `F_{i,r} = b_r(X_i) + a_{i,r}` (walks.md lines 12, 450). -/
noncomputable def costF (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) (P : List V) (i : ℕ)
    (x : V) (r : ℕ) : ℝ :=
  failProb G d r x + retW G d P i x r

/-- **The (T2) cost** (walks.md lines 11–13):
`Y(P) = Σ_{i=0}^t Σ_{r ∈ {1,2,4,…}} (b_r(X_i) + a_{i,r})² / r`, all dyadic scales. -/
noncomputable def costT2 (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) (P : List V) : ℝ :=
  ∑ i : Fin P.length, ∑' j : ℕ, costF G d P i (P.get i) (2 ^ j) ^ 2 / (2 : ℝ) ^ j

/-- The (T2) cost truncated to the scales `r = 2^j`, `j < N`. -/
noncomputable def costT2N (G : SimpleGraph V) [DecidableRel G.Adj] (d N : ℕ) (P : List V) : ℝ :=
  ∑ i : Fin P.length, ∑ j ∈ range N, costF G d P i (P.get i) (2 ^ j) ^ 2 / (2 : ℝ) ^ j

/-- `J(x) = Σ_{r = 1,2,4,…} b_r(x)²/r` (walks.md line 326), truncated to `r = 2^j`, `j < N`. -/
noncomputable def Jdy (G : SimpleGraph V) [DecidableRel G.Adj] (d N : ℕ) (x : V) : ℝ :=
  ∑ j ∈ range N, failProb G d (2 ^ j) x ^ 2 / (2 : ℝ) ^ j

/-- The row entry `h_{i,r}(P) = Σ_{i<j≤t} K_{ij,r}` of walks.md §4 (line 263): total weight of ears
from `x = X_i` to later sites `X_j`, `j > i`, of length in `[r, 2r)` (an ear is a simple path of
length at least two with interior disjoint from `P`). -/
noncomputable def earFwd (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) (P : List V) (i : ℕ)
    (x : V) (r : ℕ) : ℝ :=
  ∑ γ ∈ (pfrom G x).filter (fun γ => 3 ≤ γ.length ∧ r + 1 ≤ γ.length ∧ γ.length ≤ 2 * r ∧
      γ.getLastD x ∈ P.drop (i + 1) ∧ ∀ z ∈ γ.tail.dropLast, z ∉ P),
    wd d γ

/-- `Y(P) = Σ_{i ≤ t, r = 2,4,…} h_{i,r}(P)²/r` (walks.md line 264). Ears have at most `|V| - 1`
edges, so only `r = 2^j` with `1 ≤ j < |V|` can contribute: this is the full sum. -/
noncomputable def earY (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) (P : List V) : ℝ :=
  ∑ i : Fin P.length, ∑ j ∈ Ico 1 (Fintype.card V),
    earFwd G d P i (P.get i) (2 ^ j) ^ 2 / (2 : ℝ) ^ j

/-- The scale-one charge of walks.md §6 (line 445): `Σ_j |backs(P_j)|/d` over the live prefixes
`P_j` of the newest-first display `l`, i.e. the number of edges of `G` between nonconsecutive
vertices of the path, divided by `d`. -/
noncomputable def chordSum (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) (l : List V) : ℝ :=
  prefCharge (fun σ => ((backs G σ).card : ℝ) / d) l

end Walks

namespace Walks

variable {W : Type*}

/-- `supPref F l = max(0, max_{σ nonempty suffix of l} F(σ))`: for a display `l` the supremum of
`F` over its live prefixes `P_s`, `s ≤ t` (walks.md (25), line 474). -/
noncomputable def supPref (F : List W → ℝ) : List W → ℝ
  | [] => 0
  | x :: l => max (F (x :: l)) (supPref F l)

end Walks
end CritFPTAS
