import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.List.Chain
import Mathlib.Data.List.Infix
import Mathlib.Tactic.Linarith

/-!
# node D6d (filters): the cover §4 filter setting and Lemma F's objects (`SCPhiFilter`)

Obligation `d6phi`.  Design log: `reports/SCPHI-design.md` §3, §4 (node FILTER).

## Source

`proof/cover.md` §4 (the filters), as made precise in `reports/simplify/phase0/R04-filter-lemma.md`
(R04, §§1–3) with the four fixes of its independent check `R04-filter-lemma.check.md` §7
(CORRECTIONS R-F, binding decision (3) of the obligation):

* **F1** "(D4*) in place of (D4)": the stop is at most every later issuing/forecast position, at
  most `α_Ω − 1` for the next O/P word or decorated wall, at most the first issuer of a later
  stretch, at most every later obstacle; for a D owner the stop is its pivot.
* **F2** "Star sets are declared over exactly the specified span" (`stop ≤ α_Ω − 1`, stars over
  exactly `[α_Ω, ω_Ω]`).
* **F3** "Star bases are `k′` for an off-path or chord neighbour (the chord is a length-1
  offshoot), `k′ ± 1` for `ω = v_{k′±1}`, and `k′` for `ω = v_{k′}`."
* **F4** "Spans. `[α_Ω, ω_Ω]` is the specified span (words §1, joins included), not the padded
  span π of Convention P."
* **(I2)** with `β = 4B_buf + 3 − B` "as a lemma" (node `i2_buffer` in `SCPhiNodes`).

Everything here is a definition on explicit objects: a backbone path `v 0, …, v N` in a graph `G`,
owners with specified spans and marks, rows with issuing positions, stops and genuine legs
(walks as vertex lists), the natural run `natRun`, the splice routes, the witnesses of R04 §1.4,
and the tests `F_un`, `F_sh`, (G9).  The hypotheses of Lemma F are the Prop-structure `FFacts`
(R04 §2: "three construction invariants of the trajectories, (I1) to (I3), and … placement facts
(D1) to (D7), which are definitions"); R04 recommends exactly this shape ("a structure carrying
(I1a), (I1b), (I1c), (I2), (I3) and (D1)–(D7) as fields over a `Placement` record, and one theorem
`filter_exact`").  (D7) is dropped under F3 (check §3 F3.2: "(D7) can be dropped from Lemma F").
-/

namespace CritFPTAS.SC.Phi

/-- Owner kinds (R04 §1.2: "An owner is either a free word of type O, P or D (W2), or a wall, that
is, a (decorated) permanent obstacle"). -/
inductive OKind
  | O
  | P
  | D
  | wall
  deriving DecidableEq, Repr

namespace Filter

variable {V : Type*}

/-- **The natural run** `n(A)` of a leg `A = (a_0, …, a_m)` issued at `i` (R04 §1.1: "the largest
`n ≤ m` with `a_r = v_{i+r}` for all `0 ≤ r ≤ n` (and `i+r ≤ N`)"), for a leg with `a_0 = v_i`. -/
def natRun [DecidableEq V] (v : ℕ → V) (N : ℕ) : ℕ → List V → ℕ
  | i, _ :: b :: rest => if b = v (i + 1) ∧ i + 1 ≤ N then natRun v N (i + 1) (b :: rest) + 1 else 0
  | _, _ => 0

/-- The natural route between positions `e ≤ l`: `(v_e, v_{e+1}, …, v_l)` (R04 §1.1). -/
def natRoute (v : ℕ → V) (e l : ℕ) : List V := (List.range' e (l + 1 - e)).map v

/-- A walk in `G` given as its vertex list. -/
def IsWalk (G : SimpleGraph V) (κ : List V) : Prop := κ ≠ [] ∧ List.IsChain G.Adj κ

/-- **The splice** `E[0..p] ⋆ κ ⋆ L[0..q]^rev` (R04 §3 (a)), for a walk `κ` from `E_p` to `L_q`. -/
def splice (E κ L : List V) (p q : ℕ) : List V :=
  E.take (p + 1) ++ κ.tail ++ ((L.take (q + 1)).reverse).tail

/-- **The explicit filter record** (R04 §1.2–§1.4, F1–F4): the backbone, the owners with their
specified spans `[α, ω]` (F4) and marks `μ`, the permanent obstacles, the rows (issuing position,
directional or not, stop `s_i` of a D row), the genuine legs of each row (main legs, and legs on the
designated successor slot), and for every owner `Ω` the base range `[i₁, μ_Ω]` of the preceding
stretch of the interval with terminal `Ω` (R04 (D5): "Its stretch set has bases in `[i₁, μ_Θ]`"). -/
structure FGeom (V : Type*) where
  G : SimpleGraph V
  N : ℕ
  v : ℕ → V
  Own : Type
  kind : Own → OKind
  α : Own → ℕ
  ω : Own → ℕ
  μ : Own → ℕ
  Obs : Set ℕ
  Row : Type
  owner : Row → Own
  pos : Row → ℕ
  isD : Row → Prop
  stop : Row → ℕ
  legs : Row → Set (List V)
  main : Row → Set (List V)
  succSlot : Row → Set (List V)
  /-- forecast rows (no legs; a forecast position `j`, R04 (W-fc)) -/
  isFore : Row → Prop
  /-- the stretch members of the interval with terminal `Ω` (R04 §1.2 "Intervals and stretches") -/
  strMem : Own → Set Own
  /-- the first stretch issuer `i₁` of the interval with terminal `Ω` (`> μ_Ω` if the stretch is
  empty) -/
  i₁ : Own → ℕ

namespace FGeom

variable [DecidableEq V] (X : FGeom V)

/-- `n(A)` for a leg of the row `r`. -/
def nrun (r : X.Row) (A : List V) : ℕ := natRun X.v X.N (X.pos r) A

/-- A free word (not a wall). -/
def isFree (W : X.Own) : Prop := X.kind W ≠ OKind.wall

/-- The first test of the shifted witnesses: `E` is a prefix of a genuine leg of `r` or the issuer
itself (R04 §1.4: "A prefix may have length 0, that is, be the issuer itself"). -/
def IsLegPrefix (r : X.Row) (E : List V) : Prop :=
  E = [X.v (X.pos r)] ∨ ∃ A ∈ X.legs r, E <+: A ∧ E ≠ []

/-- **Unshifted witness** (R04 §1.4: "Each is a pair `(E, L)` of a prefix of a genuine leg of a row
at `e` and a prefix of a genuine leg of a row at `l`. The two rows belong to **different** free
words, the issuing positions are distinct, and the endpoints satisfy `dist_G(E_end, L_end) ≤ D_c`"),
covering (W-ball), (W-fc), (W-ph), (W-mx); the distance is witnessed by a walk of at most `D_c`
edges. -/
def IsUnW (Dc : ℕ) (r₁ r₂ : X.Row) (E L : List V) : Prop :=
  X.owner r₁ ≠ X.owner r₂ ∧ X.isFree (X.owner r₁) ∧ X.isFree (X.owner r₂) ∧
    X.pos r₁ ≠ X.pos r₂ ∧ X.IsLegPrefix r₁ E ∧ X.IsLegPrefix r₂ L ∧
    ∃ κ : List V, IsWalk X.G κ ∧ κ.head? = E.getLast? ∧ κ.getLast? = L.getLast? ∧ κ.length ≤ Dc + 1

/-- **(S-star) shifted witness** with the F2/F3 conventions: the tag `z` (the heat-bath endpoint
of the main leg `A` of a physical demand at `r`) lies in the closed star `N[v_{k′}]` of a pivot `k′`
of the **specified** span `[α_Ω, ω_Ω]` of an O or P word or decorated wall `Ω ≠` the row's owner;
the base is `k′ + 1` if `z = v_{k′+1}`, `k′ − 1` if `z = v_{k′−1}`, and `k′` otherwise (an off-path
or chord neighbour: "the chord is a length-1 offshoot"). -/
def IsStarW (r : X.Row) (A : List V) (k : ℕ) (Ω : X.Own) : Prop :=
  A ∈ X.main r ∧ Ω ≠ X.owner r ∧ X.kind Ω ≠ OKind.D ∧
    ∃ k' z, X.α Ω ≤ k' ∧ k' ≤ X.ω Ω ∧ A.getLast? = some z ∧ (z = X.v k' ∨ X.G.Adj (X.v k') z) ∧
      ((z = X.v (k' + 1) ∧ k = k' + 1) ∨ (1 ≤ k' ∧ z = X.v (k' - 1) ∧ k + 1 = k') ∨
        (z ≠ X.v (k' + 1) ∧ (k' = 0 ∨ z ≠ X.v (k' - 1)) ∧ k = k'))

/-- **(S-st) shifted witness** into the stretch set of the interval with terminal `Ω` (R04 §1.4:
"The base is `k = m` if `ω = v_m` with `i₁ ≤ m ≤ μ`. If `ω` lies on a simple side route … from
`v_m` with `i₁ ≤ m < μ` … the base is `k = m`. There is no offshoot at `μ`"). -/
def IsStrW (r : X.Row) (A : List V) (k : ℕ) (Ω : X.Own) : Prop :=
  A ∈ X.main r ∧ X.i₁ Ω ≤ k ∧ k ≤ X.μ Ω ∧ ∃ z, A.getLast? = some z ∧ (z = X.v k ∨ k < X.μ Ω)

/-- **`F_un`** (R04 §1.5; cover §4: "the later nonempty prefix cannot start on its predecessor edge;
the earlier one cannot follow the natural path for `j−i−D_0−1` steps", with `D_0 → D_c`):
(U-a) `L` is empty or `L_1 ≠ v_{l−1}`; (U-b) `n(E) ≤ l − e − D_c − 2`. -/
def Fun (Dc : ℕ) (r₁ r₂ : X.Row) (E L : List V) : Prop :=
  (L.length ≤ 1 ∨ L[1]? ≠ some (X.v (X.pos r₂ - 1))) ∧
    X.nrun r₁ E + Dc + 2 ≤ X.pos r₂ - X.pos r₁

/-- **`F_sh`** (R04 §1.5, the strengthened form: "`k ∉ {i, i+1, …, i + n(A)}`"). -/
def Fsh (r : X.Row) (A : List V) (k : ℕ) : Prop := k < X.pos r ∨ X.pos r + X.nrun r A < k

/-- **The (G9) test** (R04 §1.5: "kept only for an ordinary arriving row with arm length `m` at an
unshifted witness of receiving depth `t`: `t ≤ C_1(1+m)`"). -/
def FG9 (C₁ m t : ℕ) : Prop := t ≤ C₁ * (1 + m)

/-- **The filter indicator** of a finite family of named records (R04 §1.5: "the product of `F`
over the named records of an arrow assignment `𝔞` and over the matrix matches of `T`"), written
as a function of records only (R04 §6 item 6: "define `𝟙_F` as a function of records. Then it is
constant across the (U2), (B22) and (Z4) pieces of a label"): unshifted records `(r₁, r₂, E, L)`
with `pos r₁ < pos r₂`, and shifted records `(r, A, k)`. -/
noncomputable def filterInd (Dc : ℕ) (un : List (X.Row × X.Row × List V × List V))
    (sh : List (X.Row × List V × ℕ)) : ℕ := by
  classical
  exact if (∀ x ∈ un, X.Fun Dc x.1 x.2.1 x.2.2.1 x.2.2.2) ∧ (∀ y ∈ sh, X.Fsh y.1 y.2.1 y.2.2)
    then 1 else 0

/-- **The hypotheses of Lemma F** (R04 §2.1–§2.3 with the check's fixes F1–F4):
* (P) the backbone is a simple path: consecutive positions adjacent, positions injective;
* (Pos) (R04 §1.1–§1.2, statement review v1 P1): "Integers in `[0, N]` are *positions*"; "Each owner
  `Ω` has an integer span `[α_Ω, ω_Ω]`" (so `ω_Ω ≤ N`); "`Obs ⊆ [0, N]` is the set of
  permanent-obstacle positions, with `0, N ∈ Obs`";
* (I0) legs start at the issuer; main legs are legs; successor-slot legs only on D rows;
* (I1a) "`a_1 ≠ v_{i−1}`"; (I1b) "If `A` is a main leg, its heat-bath endpoint satisfies
  `a_m ≠ v_i`"; (I1c) "`A` is a simple walk";
* (I2) "If `A` lies on the designated successor slot of a D row, then `n(A) ≤ s_i − i − β`";
* (I3) "If `A` does not lie on a designated successor slot, then `a_1 ≠ v_{i+1}`";
* (D1) "Spans of distinct owners are disjoint. Every wall span lies in Obs";
* (D2) "For a free word `W`, the distance from `[α_W, ω_W]` to any other owner's span, and to Obs,
  is at least `G_0 + 1`";
* (D3) "Every row of `W` issues at a position in `[α_W, ω_W]`. … Stretch members have no demand and
  no legs"; a D row issues at its owner's mark (its pivot);
* (D4*) (F1/F2): for a D row at `i`: `s_i ≤ j` for every issuing or forecast position `j > i` of
  another free word; `s_i ≤ α_Ω − 1` for every O/P word or wall `Ω` with `α_Ω > i`; `s_i ≤ i₁` for
  the first issuer of a later stretch; `s_i ≤ k` for every `k ∈ Obs`, `k > i`;
* (D5) marks: `α_Ω − 1 ≤ μ_Ω ≤ ω_Ω`, and `μ_W ≤ i` for every issuing position `i` of `W`;
  stretch bases end at the terminal's mark and the interval is a run of consecutive owners
  (every owner that is neither the terminal nor a member lies before `i₁` or after `ω_Ω`);
* constants (R04 §2.3): `D_c ≥ 1`, `G_0 ≥ D_c + 1`, `β ≥ D_c + 2`. -/
structure FFacts (Dc G0 β : ℕ) : Prop where
  path_adj : ∀ k, k < X.N → X.G.Adj (X.v k) (X.v (k + 1))
  path_inj : ∀ k k', k ≤ X.N → k' ≤ X.N → X.v k = X.v k' → k = k'
  obs_le : ∀ k ∈ X.Obs, k ≤ X.N
  obs_end : 0 ∈ X.Obs ∧ X.N ∈ X.Obs
  span_le : ∀ W, X.ω W ≤ X.N
  leg_head : ∀ r A, A ∈ X.legs r → A.head? = some (X.v (X.pos r))
  main_sub : ∀ r, X.main r ⊆ X.legs r
  succ_sub : ∀ r, X.succSlot r ⊆ X.legs r
  succ_D : ∀ r A, A ∈ X.succSlot r → X.isD r
  i1a : ∀ r A, A ∈ X.legs r → 1 ≤ X.pos r → A[1]? ≠ some (X.v (X.pos r - 1))
  i1b : ∀ r A, A ∈ X.main r → A.getLast? ≠ some (X.v (X.pos r))
  i1c : ∀ r A, A ∈ X.legs r → A.Nodup ∧ IsWalk X.G A
  i2 : ∀ r A, A ∈ X.succSlot r → X.nrun r A ≤ X.stop r - X.pos r - β
  i3 : ∀ r A, A ∈ X.legs r → A ∉ X.succSlot r → A[1]? ≠ some (X.v (X.pos r + 1))
  d1 : ∀ W W', W ≠ W' → X.ω W < X.α W' ∨ X.ω W' < X.α W
  d1_wall : ∀ W k, X.kind W = OKind.wall → X.α W ≤ k → k ≤ X.ω W → k ∈ X.Obs
  d2 : ∀ W W', W ≠ W' → X.isFree W → X.ω W + G0 + 1 ≤ X.α W' ∨ X.ω W' + G0 + 1 ≤ X.α W
  d2_obs : ∀ W k, X.isFree W → k ∈ X.Obs → X.ω W + G0 + 1 ≤ k ∨ k + G0 + 1 ≤ X.α W
  d3 : ∀ r, X.α (X.owner r) ≤ X.pos r ∧ X.pos r ≤ X.ω (X.owner r)
  d3_free : ∀ r, X.isFree (X.owner r)
  d3_D : ∀ r, X.isD r → X.kind (X.owner r) = OKind.D ∧ X.pos r = X.μ (X.owner r)
  d3_str : ∀ Ω W r, W ∈ X.strMem Ω → X.owner r = W → X.legs r = ∅
  d4_issue : ∀ r r', X.isD r → X.owner r' ≠ X.owner r → X.pos r < X.pos r' → X.stop r ≤ X.pos r'
  d4_star : ∀ r Ω, X.isD r → X.kind Ω ≠ OKind.D → X.pos r < X.α Ω → X.stop r + 1 ≤ X.α Ω
  d4_str : ∀ r Ω, X.isD r → X.pos r < X.i₁ Ω → X.i₁ Ω ≤ X.μ Ω → X.stop r ≤ X.i₁ Ω
  d4_obs : ∀ r k, X.isD r → k ∈ X.Obs → X.pos r < k → X.stop r ≤ k
  d5_mark : ∀ W, X.α W ≤ X.μ W + 1 ∧ X.μ W ≤ X.ω W
  d5_issue : ∀ r, X.μ (X.owner r) ≤ X.pos r
  d5_run : ∀ Ω W, X.i₁ Ω ≤ X.μ Ω → W ≠ Ω → W ∉ X.strMem Ω → X.ω W < X.i₁ Ω ∨ X.ω Ω < X.α W
  c_Dc : 1 ≤ Dc
  c_G0 : Dc + 1 ≤ G0
  c_β : Dc + 2 ≤ β

end FGeom

end Filter

end CritFPTAS.SC.Phi
