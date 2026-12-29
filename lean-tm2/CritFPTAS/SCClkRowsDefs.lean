import CritFPTAS.SCForestDefs
import CritFPTAS.SCGenOrdPath
import CritFPTAS.snclockFinal
import CritFPTAS.snangFinal

/-!
# CLOCKS-ROWS (obligation `scclkrows`): definitions (all sorry-free)

Design report: `formalization/reports/SCCLKROWS-design.md`. Sources: `proof/clocks.md` §§1–5 (the
labels (C1)–(C16) are clocks.md's), with the cleaned-up forms of `paper/parts/exterior.tex`
(Theorem `covrows`, Lemmas `rootcost`, `descend`, `covsum`, (covpath), (covpoint), (cycleapprox),
`detrows`, `blockrows`) and `paper/parts/observing.tex` (Lemma `clockmajor`, the matrix `𝖳`).
Simplifications applied (`reports/simplify/spincore/G1-clocks.md` and its check,
`SPINCORE-SIMPLIFIED.md` §3.1): **R-1** the matching bound (C2) is deleted; **R-2** no activity raise
above `λ_c` (every activity here is in `[0, λ_c]`); **R-3** no occupied pins, no local-score moment,
no changing-exterior square sum.

Every object here is a fixed Lean definition. Nothing is hidden: the hypotheses of the nodes and
targets are only bare-liveness of the prefix, degree bounds, slot-order validity
(`SCGen.IsSlotOrder`) and the model predicate `IsModel` (activities in `[0, λ_c]` on an induced
subgraph of the exterior).

## §1. The exterior of a bare prefix (clocks.md §1, exterior.tex §1)

Reused from SC-FOREST (`SCForestDefs`, frozen `scforest`): `exH P l = H = G[S] − V(P_t)` and
`exX P l = X = N(P_t) ∖ P_t` for the prefix path `l = [v_t, …, v_0]` (newest first, `barePath`),
`IsAssignment` ("an incident pivot index `k(i)` assigned to each root"), `pivIdx`, and the charge
notion `IsCharge` (forest.md line 3 / pathcost.tex (pathcost): `E e^{cZ} ≤ (2n+2)^C`).
* `extV P l = S ∖ V(P_t)`, the vertex set of `H`; `nbH P l i = B_i = N_H[i]`;
* `ballX P l a = 𝓑_a`: vertices within `H`-distance `a` of `X` (exterior.tex Lemma `covsum`);
* `curRoots P l`: the roots adjacent to the current pivot `v_t` (the "children of the current
  pivot" of the changing exterior, clocks.md §1 (C4) paragraph);
* `IsModel P l T b`: an induced vertex set `T ⊆ V(H)` with activities in `[0, λ_c]` ("hard-core
  measures on induced subgraphs of `H` with activities `a_x` between zero and `λ`", exterior.tex §1,
  without the raise R-2).

## The normalized covariance (clocks.md §1, exterior.tex (normcov))

`ncov G b T x y = N(x,y) = Cov(σ_x,σ_y)/(a_x a_y)` on `G[T]` at activities `b`, written as the
rational expression `(Z_{xy} Z − Z_x Z_y)/Z²` with `Z = Z_T`, `Z_x = Z_{T−N[x]}`,
`Z_{xy} = Z_{T−N[x]−N[y]}` (zero if `x ~ y`). This is the continuous extension to zero activities
("If a present site has activity zero, use the continuous extension") and is `0` at absent sites
("Use zero for an absent site") and on the diagonal ("on pairs of distinct sites").
Faithfulness: `ncov_mul_eq_hcCov` (`SCClkRowsNodes`): `b_x b_y N(x,y) = Cov_T(σ_x, σ_y)`.

## The failure probability `b_h` and the (C4) quantities

* `bFail G d h x = b_h(x)`: the probability that the stopped walk from a vertex start at `x`
  (uniform first slot among `d+1`, `Walks.disp`) fails within `h` steps (clocks.md §1: "the bare
  probability of a missing slot or repeat within `h` steps starting from `x` with an unrestricted
  initial slot. Use a uniform first slot among `d+1`, with padding").
* `rootFail`, `rootContact`, `rootLag`: the three left sides of clocks.md (C4) / exterior.tex
  (rootfailure), (rootcontact), (rootlag) in the fixed exterior; `rootFailCur`, `rootContactCur`:
  the changing-exterior versions (sources = roots adjacent to the current pivot), as functions on
  the letter model; `lagCur`: the per-departure lag cost.

## Cost norm and potential norm (clocks.md §1 ¶"For computations…")

The cost norm `‖X‖_* ≤ K` is the main-line `UnifRem P.bareLiveP X K` ("taken as zero from failure
onward": `remSum` counts only bare-live rows). `PotLe G d f K` is `‖f‖_G = sup_x (Gf)(x) ≤ K`.
`curVal P f` is the predictable sequence `f(v_j)`; `ballG G x r`, `ballSum G f r` the fixed
neighbourhood sums.

## §2–§3. Descents, fixed-length transitions, dyadic rows (clocks.md §§2–3, exterior.tex §§2–5)

Descents are the ordered-deletion trees of ORDERED-PATH (`SCGen.opaths`, `SCGen.kids`,
`SCGen.IsSlotOrder`, `SCGen.occf`; frozen `sngen`): a descent path from `(T, x)` to `z` is a list
of nodes `(T_h, v_h)`, `h = 1, …, m`, every step deletes the current vertex, so descent paths are
simple and `opaths ord T x z` lists exactly the descent paths ending at `z`.
* `bDisc b τ = b e^{-τ}` (the activity discount);
* `angProd`: the angular product `∏_h d √(p_{h−1} p_h)` along a path;
* `intW`: the interior weight `d^{-m} ∏_{h=1}^{m-1} d p_h` (exterior.tex (interior), clocks (C10));
* `Mrow ... x l z = M_l(x,z)`: nominal weight `d^{-l}` times the inflated angular product
  `e^{h min(τ,1) l} ∏ d√(p p')` (exterior.tex `Ŵ`, clocks.md (C5) inflation), `M_0 = I`;
* `DescCfg`, `DescCfg.Valid`: a descent configuration (induced set, activities in `[0,λ_c]`,
  discount `τ ≥ 0`, slot order) — the class over which clocks.md §3 takes the supremum ("the
  supremum permits all the queries above");
* `qs G d s x = q_s(x) = s^{-1} sup ‖Σ_{s≤l<2s} M_l(x,·)‖²` (an `sSup`, P16 rule 4), `Vs`, `Vfun`
  (clocks.md (C6)); `V'r`, `V'fun`, `IsLargeRow` (exterior.tex Lemma `blockrows`);
* `greenIco`, `us`, `Ps`, `uId` (clocks.md (C7), (C8));
* `firstHitW`, `angMass`, `blockInt` (exterior.tex (firstholder), Lemma `covsum`, (blockrows)).

## §4. The deterministic majorant `𝖳` (clocks.md (C12), observing.tex Lemma `clockmajor`)

`Qu G d α Cq u = Cq u^{-α} Σ_{m ≤ u^{-α}} G_m` and the discrete ordered exponential
`Tj = e^δ ∏_{k<j} (I + ε_j Q_{t_{k+1}})` on the grid `t_k = kδ/j` (`ε_j = 1 − e^{-δ/j}`, so that
`gridT ε_j k = kδ/j` exactly, `SCClock.gridT_hit`); `Wlim = liminf_j 𝖳_j V'` (the deterministic
large-row cost `𝖳V'` of clocks.md (C13)).
-/

set_option linter.unusedSectionVars false

noncomputable section

namespace CritFPTAS
namespace SCClkRows

open Finset SimpleGraph

/-! ## §1. Exterior geometry -/

section ext

variable {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}

/-- `V(H) = S ∖ V(P_t)` for the prefix path `l` (newest first). -/
def extV (P : DirectedProblem V d) (l : List V) : Finset V := P.S \ l.toFinset

/-- `B_i = N_H[i]`, the closed neighbourhood of the root `i` in the exterior `H` (exterior.tex §1). -/
def nbH (P : DirectedProblem V d) (l : List V) (i : V) : Finset V :=
  insert i ((SCForest.exH P l).neighborFinset i)

open Classical in
/-- `𝓑_a`: the vertices of `H` within `H`-distance `a` of the roots `X` (exterior.tex Lemma
`covsum`; clocks.md §2 "a fixed neighborhood of `X`"). -/
def ballX (P : DirectedProblem V d) (l : List V) (a : ℕ) : Finset V :=
  univ.filter (fun y => ∃ i ∈ SCForest.exX P l, ∃ p : (SCForest.exH P l).Walk y i, p.length ≤ a)

open Classical in
/-- The roots adjacent to the current pivot `v_t = l.head` (the children of the current pivot,
clocks.md §1: "in the changing exterior take one child `i` of the current pivot"). -/
def curRoots (P : DirectedProblem V d) (l : List V) : Finset V :=
  (SCForest.exX P l).filter (fun i => ∃ v ∈ l.head?, P.GS.Adj v i)

/-- A **model on the exterior** (exterior.tex §1, without the raise R-2): an induced vertex set
`T ⊆ V(H)` and activities in `[0, λ_c]` (only their values on `T` matter). -/
def IsModel (P : DirectedProblem V d) (l : List V) (T : Finset V) (b : V → ℝ) : Prop :=
  T ⊆ extV P l ∧ ∀ v, 0 ≤ b v ∧ b v ≤ lamc d

/-- The prefix path at time `t ≤ N` of a word of length `N`. -/
def preP (P : DirectedProblem V d) {N : ℕ} (w : Word d N) (t : ℕ) (ht : t ≤ N) : List V :=
  SCGreen.barePath P (SCGreen.wpre w t ht)

end ext

/-! ## Graph balls, potential norm, approximation by cycles -/

section pot

variable {V : Type*} [Fintype V] [DecidableEq V]

open Classical in
/-- The vertices within `G`-distance `r` of `x`. -/
def ballG (G : SimpleGraph V) (x : V) (r : ℕ) : Finset V :=
  univ.filter (fun y => ∃ p : G.Walk x y, p.length ≤ r)

/-- `Σ_{dist(x,y) ≤ r} f(y)` (clocks.md §1: "also for the sum on a fixed neighborhood"). -/
def ballSum (G : SimpleGraph V) (f : V → ℝ) (r : ℕ) (x : V) : ℝ := ∑ y ∈ ballG G x r, f y

/-- `‖f‖_G = sup_x (G f)(x) ≤ K` (clocks.md §1 "For deterministic vertex functions `f ≥ 0`, put
`‖f‖_G = sup_x (G f)(x)`"). -/
def PotLe (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) (f : V → ℝ) (K : ℝ) : Prop :=
  ∀ x, ∑ y, Walks.greenFn G d x y * f y ≤ K

end pot

/-- **Approximable by cycles** (clocks.md §3, exterior.tex (cycleapprox)), for a family of vertex
functions indexed by the graph and an auxiliary index `ι` (uniformity in `ι` is part of the
property): for every `ε > 0` there are fixed `C_ε, R` such that on every graph of maximum degree
`≤ d+1` and for every index there is `e ≥ 0` with `‖e‖_G ≤ ε` and
`f(x) ≤ C_ε Σ_{dist(x,y) ≤ R} D(y) + e(x)`. -/
def ApproxCyc (d : ℕ) {ι : Type}
    (f : ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      ι → V → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (Cε : ℝ) (R : ℕ), ∀ (V : Type) [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj], (∀ v, G.degree v ≤ d + 1) → ∀ i : ι,
      ∃ e : V → ℝ, (∀ x, 0 ≤ e x) ∧ PotLe G d e ε ∧
        ∀ x, f V G i x ≤ Cε * ∑ y ∈ ballG G x R, cycleSum G d y + e x

/-! ## The restricted graph `G[T]` -/

section restr

variable {V : Type*} [DecidableEq V]

/-- `G[T]` as a graph on `V` (vertices outside `T` isolated). -/
def restr (G : SimpleGraph V) (T : Finset V) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ x ∈ T ∧ y ∈ T
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => G.loopless.irrefl _ h.1⟩

instance (G : SimpleGraph V) [DecidableRel G.Adj] (T : Finset V) : DecidableRel (restr G T).Adj :=
  fun x y => inferInstanceAs (Decidable (G.Adj x y ∧ x ∈ T ∧ y ∈ T))

lemma restr_le (G : SimpleGraph V) (T : Finset V) : restr G T ≤ G := fun _ _ h => h.1

end restr

/-! ## The normalized covariance -/

section ncov

variable {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- **`N(x,y) = Cov(σ_x,σ_y)/(a_x a_y)`** on `G[T]` at activities `b` (clocks.md §1 "the
off-diagonal spin covariance divided by both activities in a current induced subgraph of `H`.
Missing vertices give zero entries"; exterior.tex (normcov) with its continuous extension), as the
rational expression `(Z_{xy} Z − Z_x Z_y)/Z²`. -/
def ncov (b : V → ℝ) (T : Finset V) (x y : V) : ℝ :=
  if x ∈ T ∧ y ∈ T ∧ x ≠ y then
    ((if G.Adj x y then 0 else SCClock.Zw G b (delN G (delN G T x) y)) * SCClock.Zw G b T -
        SCClock.Zw G b (delN G T x) * SCClock.Zw G b (delN G T y)) / SCClock.Zw G b T ^ 2
  else 0

end ncov

/-! ## The failure probability and the (C4) quantities -/

section c4

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **`b_h(x)`** (clocks.md §1): the probability that the stopped walk from a vertex start at `x`
(`Walks.disp`: uniform first slot among `d+1`, then among the `d` non-reversing slots) fails within
`h` steps, i.e. its final display has at most `h` vertices. -/
def bFail (G : SimpleGraph V) [DecidableRel G.Adj] (d h : ℕ) (x : V) : ℝ :=
  ∑ l ∈ (Walks.liveSet G x).filter (fun l => l.length ≤ h), Walks.disp G d l

variable {d : ℕ} (P : DirectedProblem V d)

/-- (C4), first line, left side: `Σ_{i∈X, x} G_{≤w}(i,x) b_h(x)` (original graph `G[S]`). -/
def rootFail (l : List V) (w h : ℕ) : ℝ :=
  ∑ i ∈ SCForest.exX P l, ∑ x, SCGreen.greenLe P.GS d w i x * bFail P.GS d h x

/-- (C4), second line, left side: `Σ_{i∈X, x} G^H_{≤w}(i,x) Σ_{y∈X∖{i}} G^H_{≤h}(x,y)`. -/
def rootContact (l : List V) (w h : ℕ) : ℝ :=
  ∑ i ∈ SCForest.exX P l, ∑ x, SCGreen.greenLe (SCForest.exH P l) d w i x *
    ∑ y ∈ (SCForest.exX P l).erase i, SCGreen.greenLe (SCForest.exH P l) d h x y

/-- (C4), time-difference charge (exterior.tex (rootlag)): `Σ_{i≠y ∈ X, |k(i)−k(y)| = h} G^H(i,y)`,
with `k(i)` the chronological index of the pivot assigned to `i` by `asg`. -/
def rootLag (l : List V) (asg : V → V) (h : ℕ) : ℝ :=
  ∑ i ∈ SCForest.exX P l, ∑ y ∈ (SCForest.exX P l).erase i,
    if SCForest.pivIdx l (asg i) - SCForest.pivIdx l (asg y) +
        (SCForest.pivIdx l (asg y) - SCForest.pivIdx l (asg i)) = h then
      Walks.greenFn (SCForest.exH P l) d i y else 0

/-- (C4), first line, **changing exterior**: at a bare word, sources are the roots adjacent to the
current pivot (exterior.tex Lemma `rootcost`: "we may instead sum over just the roots adjacent to
the current pivot as source `i`"). -/
def rootFailCur (w h : ℕ) : Fn d := fun _ u =>
  ∑ i ∈ curRoots P (SCGreen.barePath P u), ∑ x, SCGreen.greenLe P.GS d w i x * bFail P.GS d h x

/-- (C4), second line, **changing exterior** (targets: all roots of the current exterior). -/
def rootContactCur (w h : ℕ) : Fn d := fun _ u =>
  ∑ i ∈ curRoots P (SCGreen.barePath P u), ∑ x,
    SCGreen.greenLe (SCForest.exH P (SCGreen.barePath P u)) d w i x *
      ∑ y ∈ (SCForest.exX P (SCGreen.barePath P u)).erase i,
        SCGreen.greenLe (SCForest.exH P (SCGreen.barePath P u)) d h x y

/-- The per-departure lag cost (clocks.md §1: "For fixed time difference of the two pivots the
total `G^H(i,j)` over the corresponding pairs is a charge uniform in that difference"): at time
`t`, `Σ_{i ∈ curRoots, y ∈ X ∖ {i}, y ~ v_{t−h}} G^H(i,y)`, the pairs whose later pivot is the
current one and whose earlier pivot is `h` steps back. -/
def lagCur (h : ℕ) : Fn d := fun t u =>
  ∑ i ∈ curRoots P (SCGreen.barePath P u),
    ∑ y ∈ ((SCForest.exX P (SCGreen.barePath P u)).erase i).filter
        (fun y => h ≤ t ∧ ∃ v ∈ SCForest.pivAt (SCGreen.barePath P u) (t - h), P.GS.Adj v y),
      Walks.greenFn (SCForest.exH P (SCGreen.barePath P u)) d i y

/-- The predictable sequence `f(v_j)` along the bare walk (zero on bare-dead words). -/
def curVal (f : V → ℝ) : Fn d := fun _ u =>
  match P.bareRun u with
  | some bs => f bs.cur
  | none => 0

end c4

/-! ## The covrows quantity -/

section rows

variable {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ} (P : DirectedProblem V d)

/-- **The left side of covrows** (clocks.md §1 first bullet, exterior.tex (covrows)) for a model
assignment `mdl` ("Each source may make its own choice"; one common model for the inner sum):
`Σ_{i∈X} Σ_{x∈B_i} Σ_{j∈X∖{i}} Σ_{y∈B_j, y≠x} |N_{mdl x}(x,y)|²`. -/
def rowsQ (l : List V) (mdl : V → Finset V × (V → ℝ)) : ℝ :=
  ∑ i ∈ SCForest.exX P l, ∑ x ∈ nbH P l i, ∑ j ∈ (SCForest.exX P l).erase i,
    ∑ y ∈ (nbH P l j).erase x, ncov P.GS (mdl x).2 (mdl x).1 x y ^ 2

end rows

/-! ## §2–§3. Descents and dyadic rows -/

section desc

variable {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ)

/-- The activity discount `b e^{-τ}` (clocks.md §2 "the activities are multiplied by `e^{-t}`"). -/
def bDisc (b : V → ℝ) (τ : ℝ) : V → ℝ := fun v => b v * Real.exp (-τ)

/-- The angular product `∏_h d √(p_{h−1} p_h)` along an ordered path, `p_0` the occupancy of the
start and `p_h = P_{T_h}(σ_{v_h} = 1)` the occupancy at the node `(T_h, v_h)` (clocks.md §2 "In
angle `artanh √p`, the absolute derivatives are `√(p p_i)`"; exterior.tex `w_i = d√(p p_i)`). -/
def angProd (b : V → ℝ) : ℝ → List (Finset V × V) → ℝ
  | _, [] => 1
  | p0, q :: Γ => (d : ℝ) * Real.sqrt (p0 * SCGen.occf G b q.1 q.2) *
      angProd b (SCGen.occf G b q.1 q.2) Γ

/-- The **interior weight** `d^{-m} ∏_{h=1}^{m-1} d p_h` of an ordered path of length `m`
(exterior.tex (interior); clocks.md (C10) "`W` is `d^{-m}` times the product of `d p_j` over
interior cavity sites only"). -/
def intW (b : V → ℝ) (Γ : List (Finset V × V)) : ℝ :=
  ((d : ℝ)⁻¹) ^ Γ.length * (Γ.dropLast.map (fun q => (d : ℝ) * SCGen.occf G b q.1 q.2)).prod

/-- **`M_l(x,z)`** (clocks.md §2 "A fixed-length transition `M_l` using these products";
exterior.tex before Lemma `descend`): the sum over descent paths of length `l` from `(T, x)` to `z`
of the nominal weight `d^{-l}` times the inflated angular product `e^{h min(τ,1) l} ∏ d√(p p')`
at the discounted activities `b e^{-τ}`; `h = scH d = 1/(2(1+λ_c))` is the C5T inflation rate.
`M_0 = I`. -/
def Mrow (b : V → ℝ) (τ : ℝ) (ord : Finset V → V → List V) (T : Finset V) (x : V) (l : ℕ)
    (z : V) : ℝ :=
  (((SCGen.opaths ord T x z).filter (fun Γ => Γ.length = l)).map (fun Γ =>
    ((d : ℝ)⁻¹) ^ l * Real.exp (SCAng.scH d * min τ 1 * l) *
      angProd G d (bDisc b τ) (SCGen.occf G (bDisc b τ) T x) Γ)).sum

/-- The weight of the descent paths from `(T, x)` that **first hit** `D` at their last vertex,
including the inflated product (exterior.tex (firstholder)). -/
def firstHitW [Fintype V] (b : V → ℝ) (τ : ℝ) (ord : Finset V → V → List V) (T : Finset V)
    (x : V) (D : Finset V) : ℝ :=
  ∑ z ∈ D, (((SCGen.opaths ord T x z).filter
      (fun Γ => (x ∉ D ∨ Γ = []) ∧ ∀ q ∈ Γ.dropLast, q.2 ∉ D)).map (fun Γ =>
    ((d : ℝ)⁻¹) ^ Γ.length * Real.exp (SCAng.scH d * min τ 1 * Γ.length) *
      angProd G d (bDisc b τ) (SCGen.occf G (bDisc b τ) T x) Γ)).sum

/-- The uninflated angular mass `d^{-|Γ|} ∏ d√(p p')` of the descent nodes from `(T, x)` at the
vertex `z` (exterior.tex Lemma `covsum`, proof: "Give a descent node at depth `l` its nominal mass
`d^{-l}` times the product of angular weights to that node, with no inflation"). -/
def angMass (b : V → ℝ) (ord : Finset V → V → List V) (T : Finset V) (x z : V) : ℝ :=
  ((SCGen.opaths ord T x z).map (fun Γ =>
    ((d : ℝ)⁻¹) ^ Γ.length * angProd G d b (SCGen.occf G b T x) Γ)).sum

/-- A descent configuration: induced vertex set, activities, discount, slot order. -/
structure DescCfg (V : Type*) where
  T : Finset V
  b : V → ℝ
  τ : ℝ
  ord : Finset V → V → List V

/-- Validity at the start `x`: `x ∈ T`, activities in `[0, λ_c]`, `τ ≥ 0`, a slot order. -/
def DescCfg.Valid (κ : DescCfg V) (x : V) : Prop :=
  x ∈ κ.T ∧ (∀ v, 0 ≤ κ.b v ∧ κ.b v ≤ lamc d) ∧ 0 ≤ κ.τ ∧ SCGen.IsSlotOrder G κ.ord

variable [Fintype V]

/-- `‖Σ_{s≤l<2s} M_l(x,·)‖₂²` for one configuration (a common descent for all lengths). -/
def blockSq (κ : DescCfg V) (x : V) (s : ℕ) : ℝ :=
  ∑ z, (∑ l ∈ Ico s (2 * s), Mrow G d κ.b κ.τ κ.ord κ.T x l z) ^ 2

/-- **`q_s(x)`** (clocks.md §3): `s^{-1} sup ‖Σ_{s≤l<2s} M_l(x,·)‖₂²`, the supremum over all valid
descent configurations (P16 rule 4: the supremum is a definition). -/
def qs (s : ℕ) (x : V) : ℝ :=
  (1 / (s : ℝ)) * sSup ((fun κ : DescCfg V => blockSq G d κ x s) '' {κ | κ.Valid G d x})

/-- `V_s = q_s 1{q_s ≥ M s^{-A}}` (clocks.md (C6)). -/
def Vs (A M : ℝ) (s : ℕ) (x : V) : ℝ :=
  if M * (s : ℝ) ^ (-A) ≤ qs G d s x then qs G d s x else 0

/-- `V = Σ_s V_s` over dyadic `s = 2^k` (clocks.md (C6)); scales `s ≥ |V|` carry no descent path
of length `≥ s`, so `k ≤ |V|` covers every nonzero term. -/
def Vfun (A M : ℝ) (x : V) : ℝ := ∑ k ∈ range (Fintype.card V + 1), Vs G d A M (2 ^ k) x

/-- `V'_r(x) = Σ_{u~x} (V_{r/2}(u) + V_r(u))` for `r = 2^k ≥ 4`, and `0` on the initial scales
(exterior.tex Lemma `blockrows`, proof; clocks.md (C11) "(C6) applies at the first interior vertex
to at most three neighboring scales"). -/
def V'r (A M : ℝ) (k : ℕ) (x : V) : ℝ :=
  if 2 ≤ k then ∑ u ∈ G.neighborFinset x, (Vs G d A M (2 ^ (k - 1)) u + Vs G d A M (2 ^ k) u)
  else 0

/-- `V' = Σ_r V'_r`. -/
def V'fun (A M : ℝ) (x : V) : ℝ := ∑ k ∈ range (Fintype.card V + 2), V'r G d A M k x

/-- A starting row is **large** at the scale `2^k` iff `V'_{2^k}(x) > 0` (exterior.tex Lemma
`blockrows`: "Call the row large precisely when this sum at its scale is positive"). -/
def IsLargeRow (A M : ℝ) (k : ℕ) (x : V) : Prop := 0 < V'r G d A M k x

instance (A M : ℝ) (k : ℕ) (x : V) : Decidable (IsLargeRow G d A M k x) :=
  inferInstanceAs (Decidable (0 < V'r G d A M k x))

/-- The squared Euclidean row norm of the **positive bound on the main block** `2^k ≤ m < 2^{k+1}`
at the discounted activities (exterior.tex (blockrows), clocks.md (C11)). -/
def blockInt (κ : DescCfg V) (x : V) (k : ℕ) : ℝ :=
  ∑ z, ((((SCGen.opaths κ.ord κ.T x z).filter
      (fun Γ => 2 ^ k ≤ Γ.length ∧ Γ.length < 2 ^ (k + 1))).map
        (intW G d (bDisc κ.b κ.τ))).sum) ^ 2

/-- `G_{[a,b)}(x,y) = Σ_{a ≤ l < b} G_l(x,y)`. -/
def greenIco (a b : ℕ) (x y : V) : ℝ := ∑ l ∈ Ico a b, Walks.greenLen G d l x y

/-- `u_s(x) = ‖G_{I_s}(x,·)‖₂²/s`, `I_s = [s/2, 2s)` (clocks.md (C7)). -/
def us (s : ℕ) (x : V) : ℝ := (1 / (s : ℝ)) * ∑ y, greenIco G d (s / 2) (2 * s) x y ^ 2

/-- `P_s = G_{I_s}/s` (clocks.md (C7)). -/
def Ps (s : ℕ) (x y : V) : ℝ := greenIco G d (s / 2) (2 * s) x y / s

/-- The identical-path part of `u_s` (clocks.md (C8) "The identical paths in `u_s`"):
`s^{-1} Σ_y Σ_{π : x → y, |π| ∈ I_s} (d^{-|π|})²`. -/
def uId (s : ℕ) (x : V) : ℝ :=
  (1 / (s : ℝ)) * ∑ y, ∑ p ∈ (univ : Finset (G.Path x y)).filter
    (fun p => s / 2 ≤ p.1.length ∧ p.1.length < 2 * s), (((d : ℝ)⁻¹) ^ p.1.length) ^ 2

end desc

/-! ## §4. The deterministic majorant `𝖳` -/

section major

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ)

/-- `Q_u = C_q u^{-α} Σ_{m ≤ u^{-α}} G_m` (observing.tex Lemma `clockmajor`, proof; clocks.md
(C12) "take `Q_t = C t^{-α} Σ_{m ≤ t^{-α}} G_m`"). -/
def Qu (α Cq u : ℝ) : Matrix V V ℝ := fun x y =>
  Cq * u ^ (-α) * ∑ m ∈ range (⌊u ^ (-α)⌋₊ + 1), Walks.greenLen G d m x y

/-- The grid step `ε_j = 1 − e^{-δ/j}`, for which the grid times are `t_k = kδ/j`
(`SCClock.gridT_hit`). -/
def epsJ (δ : ℝ) (j : ℕ) : ℝ := 1 - Real.exp (-(δ / j))

/-- **`𝖳`, discrete** (clocks.md (C12) "Take `T` to be `e^δ` times the ordered exponential series
of the `Q_t` up to `δ`"): `𝖳_j = e^δ ∏_{k<j} (I + ε_j Q_{t_{k+1}})`, `t_{k+1} = (k+1)δ/j`, the
product in increasing time order (as `B_{k+1} = B_k(I + εA_k)`). -/
def Tj (α δ Cq : ℝ) (j : ℕ) : Matrix V V ℝ :=
  Real.exp δ • ((List.range j).map (fun k =>
    (1 : Matrix V V ℝ) + epsJ δ j • Qu G d α Cq (((k : ℝ) + 1) * δ / j))).prod

/-- `(𝖳_j V')(x)`. -/
def TV' (α δ Cq A M : ℝ) (j : ℕ) (x : V) : ℝ := ∑ y, Tj G d α δ Cq j x y * V'fun G d A M y

/-- **The large-row cost `𝖳V'`** (clocks.md (C13)), as the pointwise `liminf` of the discrete
majorants `𝖳_j V'` (`j → ∞`): a fixed deterministic function of the original graph. -/
def Wlim (α δ Cq A M : ℝ) (x : V) : ℝ :=
  Filter.liminf (fun j : ℕ => TV' G d α δ Cq A M (j + 1) x) Filter.atTop

/-- The length cutoff `⌊t_{k+1}^{-α}⌋` at the grid time `t_{k+1} = (k+1)δ/j` (clocks.md §4 "split
the ordered path sums in `R_t` into `R_t^s` of lengths at most `t^{-α}`"; check nit: evaluate at
`t_{k+1}`). -/
def cutL (α δ : ℝ) (j k : ℕ) : ℕ := ⌊(((k : ℝ) + 1) * δ / j) ^ (-α)⌋₊

end major

end SCClkRows
end CritFPTAS
