import CritFPTAS.SCArmsDefs
import CritFPTAS.SCClkRowsDefsStmt
import CritFPTAS.InterpLog
import CritFPTAS.SCGenNBWordDefs

/-!
# SPARSE-CORE (obligation `scsparse`): definitions and export statements (all sorry-free)

Design report: `formalization/reports/SCSPARSE-design.md`. Source: `proof/sparse.md` §§1–6, labels
(S1)–(S14) (§7, (S15)–(S17), is SPARSE-EMIT). Node definitions: `reports/simplify/phase0/CORRECTED-DAG.md`
§2.4 row SPARSE-CORE ("sparse §§1-6: (S1)-(S14) (SC35-9); exports PE (M-9)"),
`reports/simplify/SPINCORE-SIMPLIFIED.md` M-9/M-10, `reports/simplify/spincore/G4-sparse-arms-forest-obs-chain.md`
§§4.1, 5 (L1 = Lemma PE, L4 = Schur form of (S7), L7 = logarithm by segment integrals) and its check.

This module is the **interface** of SPARSE-CORE for its consumers SPARSE-EMIT (sparse §7), SC-CHAIN
(chain (R1)–(R9)) and SC-INTERP ((I7)–(I9)), under `LOCAL_WORKFLOW.md` §4c: it imports only sorry-free
modules (`SCArmsDefs`, `SCClkRowsDefsStmt` from the parallel workstreams `scarms`, `scclkrows`; the rest is
the root). Every object is a fixed Lean definition.

## The setting (sparse.md §1)

At a bare-live prefix with path `l`: `H = exH P l`, roots `X = exX P l`, a breadth-first forest `par`,
`D = crowdSet H X par L` ("the endpoints of all chords having another chord at endpoint-set distance at
most `L` in `H`"), labels `u` (`LabelsAdm`), exterior activities `extAct d X u` (root activities
`λ_c(1−u_i)/(1+u_i/(d−1))`), the observation `ω` (occupied set, read on `D`) and
`J = jSet H (extAct d X u) D ω` ("deleting zero activities and all forced sites") — all from SC-ARMS.

* `xSpin d σ = X_i = (1−σ_i)/q − 1` (`−1` occupied, `1/(d−1)` vacant), `ellC d y σ = ℓ_y(σ) = 1 + yX(σ)`.
* `fNum … y = Σ_{I indep. in J} ∏_{v∈I} act_v ∏_{i∈Y'} ℓ_{y_i}(σ_i)/ℓ_{u_i}(σ_i)` and
  `Fw … y = fNum y / fNum u` = **`F_ω(y) = π[∏_{i∈Y} ℓ_{y_i}(σ_i)/ℓ_{u_i}(σ_i) | ω]`**: given the spins
  on `D` the exterior law is the hard-core law on `J` (SC-ARMS [PIN-J]); the identification with the
  conditional expectation is the node `fw_cond` (`FwCondStmt`). The test-label set is `Y'` (the active
  ordinary roots of M-10; `Y' = Y` in sparse.md), with `Y'` at distance `≥ 2` from `D` (`FarFromD`: "We may
  classify every root within distance one of `D` as exceptional, so that the ordinary roots used here are
  all in `J`").
* Partial derivatives of a function multiaffine in the test labels are finite differences:
  `dPart F i y = F(y_i←1) − F(y_i←0)` (`= ∂_i F`), `d2Part` (`= ∂_ij F`), `gradLog F i = ∂_i F/F`
  (`= ∂_i f`), `hessLog F i j` (`= ∂_ij f = (F∂_ijF − ∂_iF∂_jF)/F²`, `∂_ii f = −(∂_i f)²`). The logarithm
  `f_ω = log F_ω` is `logSeg F Y' u y = ∫₀¹ Σ_i ∂_i f(u+θ(y−u)) (y_i−u_i) dθ` (G4 L7: "logarithms along
  segments, with no several-variable holomorphy"); `exp(logSeg) = F` on the domain is the node `log_seg`.
* `InDom τ Y' y`: every test label lies in the closed tube of radius `τ` around `[0,1]`
  (`InterpLog.tube`; sparse.md "the complex domain `max_i dist(y_i,[0,1]) < τ`").
* `NMat` (`SCForest`, sparse (S1)); `KMat … m` the absolute version ("the corresponding nonnegative sum
  with absolute values inside by `K_ij`"), restricted to chords of edge depth `≥ m`; `kStar … m i` its row
  sum over the roots (`k_i^*` at `m = 0`).
* `nbP G d l x y`: `d^{−l}` times the number of nonbacktracking walks of length `l` from `x` to `y`
  ("`P_l` count nonbacktracking walks of length `l` in `H−D` with weight `d^{−l}`, allowing repetitions").
* `actC d b₀ Ch y`: complex activities, `rootActC(y_i)` on the changed roots `Ch`, real `b₀` elsewhere.
* `peBudget`: the deterministic error budget of the path expansion: the left side of (S9) plus
  `Σ_{t≥1} e^{−κt} W_t` (the crowded-chord sums of (S2), sparse.md §5 "`h_t` … has squared norm at most
  `C(B_ω + tZ)` by (S9) and (S2)").

## The export statements

* `SparseCoreStmt d`: (S3) with an error `B_ω`, and at every observation `ω` the conclusions `CoreAt`:
  nonvanishing and the one-site ratio bound of §2, the uniform comparison (S4) (with the explicit
  separated form used by chain (R1)), its consequence (S5), the path expansion PE(a), PE(b) ((S13) and the
  off-diagonal part of chain (R1)); plus PE(c) (chain (R8), G12 (ii)) and (v1) the charged (S6) square
  and lag sums relative to the same `B_ω` (SPARSE-EMIT).
* `SparsePEStmt d`: the PE export (merge M-9) as a projection.
* `SparseS6Stmt d`: (S6) (row bound, depth-resolved square sum, lag sum) with one charge.
* Deterministic exports: `S7Stmt` ((S7)), `RPCStmt` (root-path count), `ZFStmt` (zero-freeness and the
  near-real vacancies of §2), `S8Stmt` ((S8)), `ShortStmt` (roots near chords and short failures, §2),
  `S10Stmt` ((S10)), `FwCondStmt` (`F_ω` is the conditional expectation).

## Interfaces (LOCAL_WORKFLOW §4c)

`SCArms.ArmsStmt d` (frozen `scarms` v0, `SCArmsDefs.lean` sha256
`23a390fdd8896de6f45a8d73b1c315288fed5576248e5340f4c9b87665d2e88a`; (S3), (S9), G12) and
`SCClkRows.RootCostStmt d` (frozen `scclkrows` v1, `SCClkRowsDefsStmt.lean` sha256
`a3bc18364e35ddaa3f9c40fa6bbfd4d4f94859c8dc38120d454b5af931c9d118`; (C4)) are taken as hypotheses of the
targets. SC-FOREST's `SCForest.sparse_S2` ((S2), both halves) is in the root and is used directly.
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace CritFPTAS
namespace SCSparse

open Finset Walks SimpleGraph SCGreen SCForest SCObs SCClock SCArms

/-! ## Labels and root factors (sparse.md §1) -/

/-- `X(σ) = (1−σ)/q − 1`, `q = (d−1)/d`: `−1` at an occupied site, `1/(d−1)` at a vacant one
(sparse.md:9 "`X_i=(1−σ_i)/q−1`"). -/
def xSpin (d : ℕ) (occ : Bool) : ℝ := if occ then -1 else 1 / ((d : ℝ) - 1)

/-- `ℓ_y(σ) = 1 + y X(σ)` (sparse.md:9 "`ℓ_y(σ_i)=1+y X_i`"), at a complex label `y`. -/
def ellC (d : ℕ) (y : ℂ) (occ : Bool) : ℂ := 1 + y * (xSpin d occ : ℂ)

/-- The root activity of a complex label, `λ_c(1−y)/(1+y/(d−1))` (sparse.md:13; `rootAct` at real
labels). -/
def rootActC (d : ℕ) (y : ℂ) : ℂ := (lamc d : ℂ) * (1 - y) / (1 + y / ((d : ℂ) - 1))

/-- The conversion factor of sparse §5, `X(1)/ℓ_y(1) − X(0)/ℓ_y(0) = −1/(1−y) − 1/(d−1+y)`
(= the logarithmic derivative of `rootActC`; sparse.md:206 "the differences of `X_h/ℓ_{u_h}` at the two
spin values"). -/
def kappaC (d : ℕ) (y : ℂ) : ℂ := -(1 / (1 - y)) - 1 / (((d : ℂ) - 1) + y)

/-- Real labels as complex labels. -/
def cl {V : Type*} (u : V → ℝ) : V → ℂ := fun v => (u v : ℂ)

/-- **The complex domain** (sparse.md:47 "on the complex domain `max_i dist(y_i,[0,1]) < τ`"): every
test label lies in the closed tube of radius `τ` around `[0,1]`. -/
def InDom {V : Type*} (τ : ℝ) (Y' : Finset V) (y : V → ℂ) : Prop :=
  ∀ i ∈ Y', y i ∈ InterpLog.tube τ

/-! ## Multiaffine calculus by finite differences (generic) -/

section generic

variable {V : Type*} [DecidableEq V]

/-- `∂_i F`, as the finite difference `F(y_i←1) − F(y_i←0)` (exact for `F` affine in `y_i`). -/
def dPart (F : (V → ℂ) → ℂ) (i : V) (y : V → ℂ) : ℂ :=
  F (Function.update y i 1) - F (Function.update y i 0)

/-- `∂_ij F` (`i ≠ j`). -/
def d2Part (F : (V → ℂ) → ℂ) (i j : V) (y : V → ℂ) : ℂ :=
  dPart F j (Function.update y i 1) - dPart F j (Function.update y i 0)

/-- `∂_i f = ∂_i F / F` (`f = log F`). -/
def gradLog (F : (V → ℂ) → ℂ) (i : V) (y : V → ℂ) : ℂ := dPart F i y / F y

/-- `∂_ij f = (F ∂_ijF − ∂_iF ∂_jF)/F²` for `i ≠ j`, and `∂_ii f = −(∂_i f)²` (sparse.md §6 "using
`∂_ii f_ω = −(∂_i f_ω)²`"; `F` is affine in each label). -/
def hessLog (F : (V → ℂ) → ℂ) (i j : V) (y : V → ℂ) : ℂ :=
  if i = j then -(gradLog F i y) ^ 2 else
    (F y * d2Part F i j y - dPart F i y * dPart F j y) / F y ^ 2

/-- `F` depends only on the coordinates in `Y'` and is affine in each of them ("`F_ω` is a polynomial,
multiaffine in finitely many variables", G4 L7). -/
def IsMultiAffine (Y' : Finset V) (F : (V → ℂ) → ℂ) : Prop :=
  (∀ y y' : V → ℂ, (∀ i ∈ Y', y i = y' i) → F y = F y') ∧
    ∀ i ∈ Y', ∀ y : V → ℂ, F y = F (Function.update y i 0) + y i * dPart F i y

/-- **The logarithm along the segment from `u`** (G4 L7: "Define `f(y) := ∫₀¹⟨∇F/F(u+θ(y−u)), y−u⟩dθ`"). -/
def logSeg (F : (V → ℂ) → ℂ) (Y' : Finset V) (u y : V → ℂ) : ℂ :=
  ∫ θ in (0 : ℝ)..1, ∑ i ∈ Y', gradLog F i (fun v => u v + (θ : ℂ) * (y v - u v)) * (y i - u i)

/-- The remainder `R(y)` of (S5): `f(y) − ⟨μ, y−u⟩ − ½ (y−u)ᵀ N (y−u)` (bilinear pairings). -/
def remQ (F : (V → ℂ) → ℂ) (Y' : Finset V) (u : V → ℂ) (N : V → V → ℝ) (y : V → ℂ) : ℂ :=
  logSeg F Y' u y -
    (∑ i ∈ Y', gradLog F i u * (y i - u i) +
      (1 / 2 : ℂ) * ∑ i ∈ Y', ∑ j ∈ Y', (N i j : ℂ) * (y i - u i) * (y j - u j))

/-- The gradient of the remainder of (S5): `∂_i f(y) − μ_i − (N(y−u))_i`. -/
def gradRemQ (F : (V → ℂ) → ℂ) (Y' : Finset V) (u : V → ℂ) (N : V → V → ℝ) (i : V) (y : V → ℂ) : ℂ :=
  gradLog F i y - gradLog F i u - ∑ j ∈ Y', (N i j : ℂ) * (y j - u j)

/-- **The shape of (S4)** (sparse.md:47–58) for a test-label set `Y'`, reference `u`, nominal matrix
`N`, absolute matrix `K`, domain radius `τ`, constant `C`, error `B_ω`, with
`A_ω = B_ω + Σ_i |μ_i|²`, `μ_i = ∂_i f(u)`: `E` symmetric nonnegative with bounded row sums,
`|∂_ij f − N_ij| ≤ E_ij`, `Σ E ≤ C A`, `|∂_i f| ≤ s_i`, `b_i = Σ_{j≠i}(K_ij+E_ij)`, `b_i + s_i ≤ C`,
`Σ(b_i² + s_i²) ≤ C A`, all on the domain. -/
def S4Shape (Y' : Finset V) (F : (V → ℂ) → ℂ) (u : V → ℂ) (N K : V → V → ℝ) (τ C Bω : ℝ)
    (E : V → V → ℝ) (s : V → ℝ) : Prop :=
  (∀ i j, 0 ≤ E i j) ∧ (∀ i j, E i j = E j i) ∧
    (∀ i ∈ Y', ∑ j ∈ Y', E i j ≤ C) ∧
    (∑ i ∈ Y', ∑ j ∈ Y', E i j ≤ C * (Bω + ∑ i ∈ Y', ‖gradLog F i u‖ ^ 2)) ∧
    (∀ y, InDom τ Y' y → ∀ i ∈ Y', ∀ j ∈ Y', ‖hessLog F i j y - (N i j : ℂ)‖ ≤ E i j) ∧
    (∀ y, InDom τ Y' y → ∀ i ∈ Y', ‖gradLog F i y‖ ≤ s i) ∧
    (∀ i ∈ Y', (∑ j ∈ Y'.erase i, (K i j + E i j)) + s i ≤ C) ∧
    ∑ i ∈ Y', ((∑ j ∈ Y'.erase i, (K i j + E i j)) ^ 2 + s i ^ 2) ≤
      C * (Bω + ∑ i ∈ Y', ‖gradLog F i u‖ ^ 2)

/-- **The shape of (S5)** (sparse.md:60–66): on the domain, `exp(f) = F` and
`f(y) = ⟨μ,y−u⟩ + ½(y−u)ᵀN(y−u) + R(y)` with `|R(y)| ≤ C A ‖y−u‖²_∞`,
`‖∇R(y)‖₁ ≤ C A ‖y−u‖_∞` (written with any `ρ ≥ ‖y−u‖_∞`, `ρ ≥ 0`; v1, statement review F1: without
`0 ≤ ρ` the empty test set admits `ρ < 0` and forces `C A = 0`). -/
def S5Shape (Y' : Finset V) (F : (V → ℂ) → ℂ) (u : V → ℂ) (N : V → V → ℝ) (τ C A : ℝ) : Prop :=
  ∀ y, InDom τ Y' y →
    Complex.exp (logSeg F Y' u y) = F y ∧
      ∀ ρ : ℝ, 0 ≤ ρ → (∀ i ∈ Y', ‖y i - u i‖ ≤ ρ) →
        ‖remQ F Y' u N y‖ ≤ C * A * ρ ^ 2 ∧ ∑ i ∈ Y', ‖gradRemQ F Y' u N i y‖ ≤ C * A * ρ

end generic

/-! ## The labelled function `F_ω` (sparse.md §1) -/

section fw

variable {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
  (X : Finset V)

/-- The numerator of `F_ω`: `Σ_{I ⊆ J indep.} ∏_{v∈I} act_v ∏_{i∈Y'} ℓ_{y_i}(σ_i)/ℓ_{u_i}(σ_i)`, with
`act = extAct d X u`, `J = jSet H act D ω`. -/
def fNum (d : ℕ) (u : V → ℝ) (Y' D ω : Finset V) (y : V → ℂ) : ℂ :=
  ∑ I ∈ indepSets H (jSet H (extAct d X u) D ω),
    ((∏ v ∈ I, extAct d X u v : ℝ) : ℂ) *
      ∏ i ∈ Y', ellC d (y i) (decide (i ∈ I)) / ellC d (u i : ℂ) (decide (i ∈ I))

/-- **`F_ω(y)`** (sparse.md:17 "`F_ω(y)=π[∏_{i∈Y} ℓ_{y_i}(σ_i)/ℓ_{u_i}(σ_i) | ω]`"): the hard-core
expectation on `J` (the conditional law given the spins on `D`), test labels on `Y'`. -/
def Fw (d : ℕ) (u : V → ℝ) (Y' D ω : Finset V) (y : V → ℂ) : ℂ :=
  fNum H X d u Y' D ω y / fNum H X d u Y' D ω (cl u)

/-- The labelled complex activities: `rootActC(y_i)` on `Y'`, the exterior activities elsewhere. -/
def actLab (d : ℕ) (u : V → ℝ) (Y' : Finset V) (y : V → ℂ) (v : V) : ℂ :=
  if v ∈ Y' then rootActC d (y v) else ((extAct d X u v : ℝ) : ℂ)

/-- `Y'` avoids `D` and its neighbours ("We may classify every root within distance one of `D` as
exceptional, so that the ordinary roots used here are all in `J`", sparse.md:23). -/
def FarFromD (D Y' : Finset V) : Prop := ∀ i ∈ Y', ∀ z ∈ D, i ≠ z ∧ ¬ H.Adj i z

end fw

/-- Complex activities of the deterministic §2 statements: `rootActC(y_i)` on the changed roots `Ch`,
the real activities `b₀` elsewhere. -/
def actC {V : Type*} [DecidableEq V] (d : ℕ) (b₀ : V → ℝ) (Ch : Finset V) (y : V → ℂ) (v : V) : ℂ :=
  if v ∈ Ch then rootActC d (y v) else (b₀ v : ℂ)

/-! ## Nominal matrices, geometry, walks -/

section geom

variable {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V) (X : Finset V)

open Classical in
/-- **`K_ij`** restricted to chords of edge depth `≥ m` (sparse.md:31 "Denote the corresponding
nonnegative sum with absolute values inside by `K_ij`"): `(d²p₀(1−p₀))^{−1} Σ d^{−(r(x)+r(y)+1)}` over
the chords `xy` directed from the tree of `i` to that of `j` with `r_{xy} ≥ m`; `K_ii = 0`. -/
def KMat (d : ℕ) (par : V → Option V) (m : ℕ) (i j : V) : ℝ :=
  if i = j then 0 else
    (((d : ℝ) ^ 2 * (1 / ((d : ℝ) + 1)) * (1 - 1 / ((d : ℝ) + 1)))⁻¹) *
      ∑ xy ∈ (univ : Finset (V × V)).filter (fun xy => s(xy.1, xy.2) ∈ chords H X par ∧
          treeRoot H X par xy.1 = i ∧ treeRoot H X par xy.2 = j ∧
          m ≤ edgeDepth H X s(xy.1, xy.2)),
        ((d : ℝ)⁻¹) ^ (depth H X xy.1 + depth H X xy.2 + 1)

/-- `k_i^*` (at `m = 0`): the row sum of `K` over the roots (sparse.md:31 "its row sum by `k_i^*`"). -/
def kStar (d : ℕ) (par : V → Option V) (m : ℕ) (i : V) : ℝ := ∑ j ∈ X, KMat H X d par m i j

/-- The time difference `|k(i) − k(j)|` of the pivots assigned to two roots (sparse.md:79). -/
def lagD (l : List V) (asg : V → V) (i j : V) : ℕ :=
  pivIdx l (asg i) - pivIdx l (asg j) + (pivIdx l (asg j) - pivIdx l (asg i))

/-- Every walk from a test root to an endpoint of an (original) chord has length `≥ m` (chain.md:5 "all
roots within `m+2` of any original chord in the exterior graph" are omitted). -/
def ChordFar (par : V → Option V) (Y' : Finset V) (m : ℕ) : Prop :=
  ∀ i ∈ Y', ∀ e ∈ chords H X par, ∀ x ∈ e, ∀ p : H.Walk i x, m ≤ p.length

/-- All simple paths of `H[T]` from `v` to the changed roots `Ch` have length `≥ m` (sparse.md:98 "when
all simple paths to the changed roots in the subproblem have length at least `m`"). -/
def PathFar (T : Finset V) (v : V) (Ch : Finset V) (m : ℕ) : Prop :=
  ∀ j ∈ Ch, ∀ p : H.Walk v j, p.IsPath → (∀ z ∈ p.support, z ∈ T) → m ≤ p.length

open Classical in
/-- The roots within `H`-distance `r` of an endpoint of a chord (sparse.md:76 "A root within a fixed
radius of a chord is charged at a short failure"). -/
def nearChordRoots (par : V → Option V) (r : ℕ) : Finset V :=
  X.filter (fun i => ∃ e ∈ chords H X par, ∃ x ∈ e, ∃ p : H.Walk i x, p.length ≤ r)

open Classical in
/-- **`P_l(x,y)`** (sparse.md:78 "Let `P_l` count nonbacktracking walks of length `l` in `H−D` with
weight `d^{−l}`, allowing repetitions"), on any graph `G` (applied to `H[T]`, `T ∩ D = ∅`). -/
def nbP (G : SimpleGraph V) [DecidableRel G.Adj] (d l : ℕ) (x y : V) : ℝ :=
  ((d : ℝ)⁻¹) ^ l *
    (((SCGen.nbw G l).filter (fun c => c.head? = some x ∧ c.getLast? = some y)).card : ℝ)

/-- The square-root edge factor `k = √(ab/((1−a)(1−b)))` (sparse.md:111, real numbers). -/
def kFac (a b : ℝ) : ℝ := Real.sqrt (a * b / ((1 - a) * (1 - b)))

variable [DecidableRel H.Adj]

/-- **The path-expansion budget** (sparse.md §§3, 5): the left side of (S9) at `(A, δ)` plus
`Σ_{1≤t≤|V|} e^{−κt} W_t`. The single-crossing errors of (S13) are bounded by the first term ("by
(S9)"), the multiple crossings by `Σ_t e^{−c_*t/2}‖h_t‖²` with `‖h_t‖² ≤ C(B_ω + tZ)` "by (S9) and (S2)". -/
def peBudget (d : ℕ) (par : V → Option V) (u : V → ℝ) (Y' Y D : Finset V) (A δ κ : ℝ)
    (ω : Finset V) : ℝ :=
  s9Lhs H X d par u Y' Y D A δ ω +
    ∑ t ∈ Icc 1 (Fintype.card V), Real.exp (-(κ * t)) * crowdW H X d par t

end geom

/-! ## The per-observation conclusions -/

section core

variable {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
  (X : Finset V)

/-- **The conclusions of sparse §§1–6 at one observation `ω`** (constants `τ, C, c`, error `B_ω`):
* (§2, end) `F_ω ≠ 0` on the domain ("the partition function is nonzero by deletion"); altering one
  root label within the domain changes `F_ω` by a ratio of modulus at most `C` ("a ratio of modulus
  between two positive constants"); every score is bounded ("This also bounds every score
  `|∂_i f_ω|` by a constant");
* (S4) with `E, s` and its **separated form** (chain.md (R1): if every test root is at distance `≥ m`
  from every chord then `b_i ≤ Ce^{−cm}`, `s_i ≤ C(|μ_i| + e^{−cm})`, `Σ b_i² ≤ Ce^{−cm} A`);
* (S5) with `A_ω = B_ω + Σ|μ_i|²`;
* PE(b) `Σ_{i≠j}|∂_ij f(u) − N_ij| ≤ C B_ω` and PE(a): under `ChordFar m`, a variation matrix
  `Ev ≥ 0` with `|∂_ij f(y) − ∂_ij f(u)| ≤ Ev_ij` whenever `y_i = u_i, y_j = u_j`, `Σ Ev ≤ Ce^{−cm}B_ω`,
  row sums `≤ Ce^{−cm}` ((S13) at `m = 0`; chain (R1) "the change … costs at most `Ce^{−cm}`"). -/
def CoreAt (d : ℕ) (par : V → Option V) (u : V → ℝ) (Y' D ω : Finset V) (τ C c Bω : ℝ) : Prop :=
  (∀ y, InDom τ Y' y → Fw H X d u Y' D ω y ≠ 0) ∧
  (∀ y y' : V → ℂ, InDom τ Y' y → InDom τ Y' y' → ∀ i ∈ Y', (∀ v ∈ Y', v ≠ i → y' v = y v) →
    ‖Fw H X d u Y' D ω y'‖ ≤ C * ‖Fw H X d u Y' D ω y‖) ∧
  (∀ y, InDom τ Y' y → ∀ i ∈ Y', ‖gradLog (Fw H X d u Y' D ω) i y‖ ≤ C) ∧
  (∃ (E : V → V → ℝ) (s : V → ℝ),
    S4Shape Y' (Fw H X d u Y' D ω) (cl u) (NMat H X d par) (KMat H X d par 0) τ C Bω E s ∧
    ∀ m : ℕ, ChordFar H X par Y' m →
      (∀ i ∈ Y', ∑ j ∈ Y'.erase i, (KMat H X d par 0 i j + E i j) ≤ C * Real.exp (-(c * m))) ∧
      (∀ i ∈ Y', s i ≤ C * (‖gradLog (Fw H X d u Y' D ω) i (cl u)‖ + Real.exp (-(c * m)))) ∧
      ∑ i ∈ Y', (∑ j ∈ Y'.erase i, (KMat H X d par 0 i j + E i j)) ^ 2 ≤
        C * Real.exp (-(c * m)) * (Bω + ∑ i ∈ Y', ‖gradLog (Fw H X d u Y' D ω) i (cl u)‖ ^ 2)) ∧
  S5Shape Y' (Fw H X d u Y' D ω) (cl u) (NMat H X d par) τ C
    (Bω + ∑ i ∈ Y', ‖gradLog (Fw H X d u Y' D ω) i (cl u)‖ ^ 2) ∧
  (∑ i ∈ Y', ∑ j ∈ Y'.erase i,
    ‖hessLog (Fw H X d u Y' D ω) i j (cl u) - (NMat H X d par i j : ℂ)‖ ≤ C * Bω) ∧
  (∀ m : ℕ, ChordFar H X par Y' m → ∃ Ev : V → V → ℝ, (∀ i j, 0 ≤ Ev i j) ∧
    (∀ i ∈ Y', ∀ j ∈ Y', i ≠ j → ∀ y, InDom τ Y' y → y i = cl u i → y j = cl u j →
      ‖hessLog (Fw H X d u Y' D ω) i j y - hessLog (Fw H X d u Y' D ω) i j (cl u)‖ ≤ Ev i j) ∧
    ∑ i ∈ Y', ∑ j ∈ Y'.erase i, Ev i j ≤ C * Real.exp (-(c * m)) * Bω ∧
    ∀ i ∈ Y', ∑ j ∈ Y'.erase i, Ev i j ≤ C * Real.exp (-(c * m)))

end core

/-! ## The export statements -/

/-- **SPARSE-CORE** (sparse.md §§1–6; CORRECTED-DAG row SPARSE-CORE; merge M-9 (PE) and the active-set
form M-10). Constants first: `a` (the reference labels of ordinary roots lie in `[0, 1−a]`), then the
spacing `L ≥ L₀` ("Choose a sufficiently large fixed `L`"), then `τ` ("There are fixed `τ>0`"), the
charge constants `c, C₁`, the (S3) rate `c'` and constant `C₃`, the comparison constant `C`, the
lag constant `C₄`, the decay rate `κ`. Then for every problem and horizon one charge `Z`; at every
bare-live prefix, every breadth-first forest, every `Y' ⊆ Y ⊆ X` with `Y'` at distance `≥ 2` from
`D`, every admissible labelling: an error `B_ω ≥ Z + #(X∖Y)` ("For this chapter the number of
exceptional roots is included in `Z`"), independent of the test labels, with (S3)
`π exp(c'B_ω) ≤ exp(C₃(Z + #(X∖Y)))`, and at every observation `ω` the conclusions `CoreAt`,
PE(c): `Σ_{i≠j} d^{−|k(i)−k(j)|}|∂_ij f(u)| ≤ C₄ B_ω` for every assignment of roots to pivots (chain.md
(R8), WJ Lemma G12 (ii); G4-check "PE(c) follows from PE(b) at `y = u` plus (S6)"), and (v1, statement
review MEDIUM) the two charged (S6) bounds relative to the same `B_ω`, as SPARSE-EMIT uses them
(sparse.md:258 "`C_l=C Σ_{i:k(i)=l}(|μ_i|+k_i^*)`, with `Σ_l C_l² ≤ C A_ω`", :257 "the lag sum in (S6)
applies"): `Σ_{i∈X}(k_i^{(≥m)})² ≤ C₄(1+m)²d^{−m}B_ω` and `Σ_{i,j∈X} q^{|k(i)−k(j)|}K_ij ≤ C₄/(1−q)·B_ω`. -/
def SparseCoreStmt (d : ℕ) : Prop :=
  ∀ a : ℝ, 0 < a → ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L →
    ∃ τ c C₁ c' C₃ C C₄ κ : ℝ, 0 < τ ∧ 0 < c ∧ 0 < c' ∧ 0 ≤ C₃ ∧ 0 ≤ C ∧ 0 ≤ C₄ ∧ 0 < κ ∧
      ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (n : ℕ), P.S.card ≤ n →
        ∀ N : ℕ, ∃ Z : Word d N → ℝ, IsCharge d N n c C₁ Z ∧
          ∀ (w : Word d N) (t : ℕ) (ht : t ≤ N), P.bareLiveP t (wpre w t ht) →
            let l := barePath P (wpre w t ht)
            ∀ par : V → Option V, IsBFSForest (exH P l) (exX P l) par →
            ∀ Y' Y : Finset V, Y' ⊆ Y → Y ⊆ exX P l →
            FarFromD (exH P l) (crowdSet (exH P l) (exX P l) par L) Y' →
            ∀ u : V → ℝ, LabelsAdm a (exX P l) Y' Y u →
              ∃ B : Finset V → ℝ,
                (∀ ω, Z w + ((exX P l \ Y).card : ℝ) ≤ B ω) ∧
                hcE (exH P l) (extAct d (exX P l) u) univ
                    (fun I => Real.exp (c' * B (I ∩ crowdSet (exH P l) (exX P l) par L))) ≤
                  Real.exp (C₃ * (Z w + ((exX P l \ Y).card : ℝ))) ∧
                ∀ ω : Finset V,
                  CoreAt (exH P l) (exX P l) d par u Y' (crowdSet (exH P l) (exX P l) par L) ω τ C κ
                      (B ω) ∧
                  (∀ asg : V → V, IsAssignment P.GS l.toFinset (exX P l) asg →
                    ∑ i ∈ Y', ∑ j ∈ Y'.erase i, ((d : ℝ)⁻¹) ^ lagD l asg i j *
                      ‖hessLog (Fw (exH P l) (exX P l) d u Y' (crowdSet (exH P l) (exX P l) par L) ω)
                          i j (cl u)‖ ≤ C₄ * B ω) ∧
                  (∀ m : ℕ, ∑ i ∈ exX P l, kStar (exH P l) (exX P l) d par m i ^ 2 ≤
                    C₄ * ((m : ℝ) + 1) ^ 2 * ((d : ℝ)⁻¹) ^ m * B ω) ∧
                  ∀ asg : V → V, IsAssignment P.GS l.toFinset (exX P l) asg →
                    ∀ q : ℝ, 0 ≤ q → q < 1 →
                      ∑ i ∈ exX P l, ∑ j ∈ exX P l,
                          q ^ lagD l asg i j * KMat (exH P l) (exX P l) d par 0 i j ≤
                        C₄ / (1 - q) * B ω

/-- **PE, the path-expansion export** (merge M-9; G4 L1 "Lemma PE"; consumer SC-CHAIN): the same
setting and error `B_ω` as `SparseCoreStmt`, with PE(a) (variation under `ChordFar m`, decay `e^{−κm}`),
PE(b) (reference comparison with `N`) and PE(c) (time-discounted upper bound). -/
def SparsePEStmt (d : ℕ) : Prop :=
  ∀ a : ℝ, 0 < a → ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L →
    ∃ τ c C₁ c' C₃ C C₄ κ : ℝ, 0 < τ ∧ 0 < c ∧ 0 < c' ∧ 0 ≤ C₃ ∧ 0 ≤ C ∧ 0 ≤ C₄ ∧ 0 < κ ∧
      ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (n : ℕ), P.S.card ≤ n →
        ∀ N : ℕ, ∃ Z : Word d N → ℝ, IsCharge d N n c C₁ Z ∧
          ∀ (w : Word d N) (t : ℕ) (ht : t ≤ N), P.bareLiveP t (wpre w t ht) →
            let l := barePath P (wpre w t ht)
            ∀ par : V → Option V, IsBFSForest (exH P l) (exX P l) par →
            ∀ Y' Y : Finset V, Y' ⊆ Y → Y ⊆ exX P l →
            FarFromD (exH P l) (crowdSet (exH P l) (exX P l) par L) Y' →
            ∀ u : V → ℝ, LabelsAdm a (exX P l) Y' Y u →
              ∃ B : Finset V → ℝ,
                (∀ ω, Z w + ((exX P l \ Y).card : ℝ) ≤ B ω) ∧
                hcE (exH P l) (extAct d (exX P l) u) univ
                    (fun I => Real.exp (c' * B (I ∩ crowdSet (exH P l) (exX P l) par L))) ≤
                  Real.exp (C₃ * (Z w + ((exX P l \ Y).card : ℝ))) ∧
                ∀ ω : Finset V,
                  let F := Fw (exH P l) (exX P l) d u Y' (crowdSet (exH P l) (exX P l) par L) ω
                  (∑ i ∈ Y', ∑ j ∈ Y'.erase i,
                    ‖hessLog F i j (cl u) - (NMat (exH P l) (exX P l) d par i j : ℂ)‖ ≤ C * B ω) ∧
                  (∀ m : ℕ, ChordFar (exH P l) (exX P l) par Y' m → ∃ Ev : V → V → ℝ,
                    (∀ i j, 0 ≤ Ev i j) ∧
                    (∀ i ∈ Y', ∀ j ∈ Y', i ≠ j → ∀ y, InDom τ Y' y → y i = cl u i → y j = cl u j →
                      ‖hessLog F i j y - hessLog F i j (cl u)‖ ≤ Ev i j) ∧
                    ∑ i ∈ Y', ∑ j ∈ Y'.erase i, Ev i j ≤ C * Real.exp (-(κ * m)) * B ω ∧
                    ∀ i ∈ Y', ∑ j ∈ Y'.erase i, Ev i j ≤ C * Real.exp (-(κ * m))) ∧
                  ∀ asg : V → V, IsAssignment P.GS l.toFinset (exX P l) asg →
                    ∑ i ∈ Y', ∑ j ∈ Y'.erase i, ((d : ℝ)⁻¹) ^ lagD l asg i j * ‖hessLog F i j (cl u)‖ ≤
                      C₄ * B ω

/-- **(S6), charged part** (sparse.md:69–72 "`Σ_i(k_i^*)² ≤ CZ`, `Σ_{i≠j} e^{−η|k(i)−k(j)|}K_ij ≤ C_ηZ`"),
in the depth-resolved form used by chain.md (R1) ("The nominal `K` has … sum of squared rows at most
`o_m(1)Z'` by summing the depth estimates of (S6) from `m` onwards") and with the lag weight
`q^{|k(i)−k(j)|}` for every `q ∈ [0,1)` (`q = e^{−η}`, `C_η = C₂/(1−q)`): one charge for all `m`, `q`,
forests and assignments. -/
def S6Stmt (d : ℕ) : Prop := ∃ c C₁ C₂ : ℝ, 0 < c ∧ 0 ≤ C₂ ∧
  ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (n : ℕ), P.S.card ≤ n →
    ∀ N : ℕ, ∃ Z : Word d N → ℝ, IsCharge d N n c C₁ Z ∧
      ∀ (w : Word d N) (t : ℕ) (ht : t ≤ N), P.bareLiveP t (wpre w t ht) →
        let l := barePath P (wpre w t ht)
        ∀ par : V → Option V, IsBFSForest (exH P l) (exX P l) par →
          (∀ m : ℕ, ∑ i ∈ exX P l, kStar (exH P l) (exX P l) d par m i ^ 2 ≤
              C₂ * ((m : ℝ) + 1) ^ 2 * ((d : ℝ)⁻¹) ^ m * Z w) ∧
          ∀ asg : V → V, IsAssignment P.GS l.toFinset (exX P l) asg →
            ∀ q : ℝ, 0 ≤ q → q < 1 →
              ∑ i ∈ exX P l, ∑ j ∈ exX P l, q ^ lagD l asg i j * KMat (exH P l) (exX P l) d par 0 i j ≤
                C₂ / (1 - q) * Z w

/-- **(S6), deterministic row bound** (sparse.md:69 "`sup_i k_i^* ≤ C`"; :72 "At depth `r` the
contribution to one row is at most `Cd^{−r}` by counting descendants"), depth-resolved: on every graph of
maximum degree `d+1` with a breadth-first forest, `k_i^{(≥m)} ≤ C d^{−m}`. -/
def KRowStmt (d : ℕ) : Prop := ∃ C : ℝ, 0 ≤ C ∧
  ∀ (V : Type) [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj] (X : Finset V)
    (par : V → Option V), (∀ v, H.degree v ≤ d + 1) → IsBFSForest H X par →
    ∀ (m : ℕ) (i : V), kStar H X d par m i ≤ C * ((d : ℝ)⁻¹) ^ m

/-- **(S6)**, the export: the deterministic row bound and the charged part. -/
def SparseS6Stmt (d : ℕ) : Prop := KRowStmt d ∧ S6Stmt d

/-- **(S7)** (sparse.md:78–82: "For `1<b<∞` fixed, after increasing `L`, `‖P_l‖_{b→b} ≤ C_be^{−c_bl}` …
All estimates persist on further induced subgraphs"), on nonnegative functions (equivalent for the
nonnegative matrix `P_l`), on every induced subgraph `H[T]` of the rooted part of `H − D`. -/
def S7Stmt (d : ℕ) : Prop := ∀ q : ℝ, 1 < q → ∃ L₀ : ℕ, ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧
  ∀ L : ℕ, L₀ ≤ L →
  ∀ (V : Type) [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj] (X : Finset V)
    (par : V → Option V), (∀ v, H.degree v ≤ d + 1) → IsBFSForest H X par →
    ∀ T : Finset V, (∀ v ∈ T, Rooted H X v ∧ v ∉ crowdSet H X par L) →
    ∀ (l : ℕ) (f : V → ℝ), (∀ v, 0 ≤ f v) →
      ∑ x, (∑ y, nbP (SCClkRows.restr H T) d l x y * f y) ^ q ≤
        (C * Real.exp (-(c * l))) ^ q * ∑ y, f y ^ q

/-- **The root-path count** (sparse.md:84 "For simple paths of length `l` from any vertex ending at some
root, the count is at most `Cd^{0.7l}`"), in `H[T]`, `T ⊆ V(H) ∖ D`: `Σ_{i∈X} G_l(v,i) ≤ C d^{−0.3l}`
(`G_l` = `d^{−l}` × number of simple paths, `Walks.greenLen`). -/
def RPCStmt (d : ℕ) : Prop := ∃ L₀ : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ L : ℕ, L₀ ≤ L →
  ∀ (V : Type) [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj] (X : Finset V)
    (par : V → Option V), (∀ v, H.degree v ≤ d + 1) → IsBFSForest H X par →
    ∀ T : Finset V, (∀ v ∈ T, v ∉ crowdSet H X par L) →
    ∀ (v : V) (l : ℕ), ∑ i ∈ X, greenLen (SCClkRows.restr H T) d l v i ≤
      C * ((d : ℝ) ^ (-(3 / 10 : ℝ))) ^ l

/-- **The complex neighbourhood** (sparse.md:88–96: "We prove the required uniform complex neighborhood
directly in the ordered recursion … Choose `τ` small enough that the total stays in the chosen
neighborhood … the partition function is nonzero by deletion, starting from the empty graph"; "Each of
the latter is uniformly close to a real vacancy by the same recursion"): for every `ε > 0`, after the
spacing, there is `τ > 0` such that, with the changed roots `Ch ⊆ X` at labels in the `τ`-tube and real
activities in `[0, λ_c]` elsewhere, every induced subproblem of `H − D` has a nonzero partition function,
and every vacancy is within `ε` of the vacancy at any real labels within `τ` in `[0,1]`. -/
def ZFStmt (d : ℕ) : Prop := ∀ ε : ℝ, 0 < ε → ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∃ τ : ℝ, 0 < τ ∧
  ∀ (V : Type) [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj] (X : Finset V)
    (par : V → Option V), (∀ v, H.degree v ≤ d + 1) → IsBFSForest H X par →
    ∀ T : Finset V, (∀ v ∈ T, v ∉ crowdSet H X par L) →
    ∀ b₀ : V → ℝ, (∀ v, 0 ≤ b₀ v ∧ b₀ v ≤ lamc d) →
    ∀ Ch : Finset V, Ch ⊆ X → ∀ y : V → ℂ, InDom τ Ch y →
      (∀ R ⊆ T, SCGen.Zf H (actC d b₀ Ch y) R ≠ 0) ∧
      ∀ x : V → ℝ, (∀ i ∈ Ch, 0 ≤ x i ∧ x i ≤ 1 ∧ ‖y i - (x i : ℂ)‖ ≤ τ) →
        ∀ R ⊆ T, ∀ v ∈ R,
          ‖SCGen.vacf H (actC d b₀ Ch y) R v - SCGen.vacf H (actC d b₀ Ch (cl x)) R v‖ ≤ ε

/-- **(S8)** (sparse.md:98–100: "If some labels at roots change from their reference values to arbitrary
values in this domain, an occupancy at an unchanged site `v` with positive reference activity changes in
logarithm by at most `Ce^{−cm}`, when all simple paths to the changed roots in the subproblem have length
at least `m`. The estimate also holds for the log variance. … At a changed root we only use an upper
bound for the modulus of its occupancy relative to that at the reference vector, which is constant"). -/
def S8Stmt (d : ℕ) : Prop := ∀ a : ℝ, 0 < a → ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L →
  ∃ τ c C : ℝ, 0 < τ ∧ 0 < c ∧ 0 ≤ C ∧
  ∀ (V : Type) [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj] (X : Finset V)
    (par : V → Option V), (∀ v, H.degree v ≤ d + 1) → IsBFSForest H X par →
    ∀ T : Finset V, (∀ v ∈ T, v ∉ crowdSet H X par L) →
    ∀ b₀ : V → ℝ, (∀ v, 0 ≤ b₀ v ∧ b₀ v ≤ lamc d) →
    ∀ Ch : Finset V, Ch ⊆ X → ∀ u : V → ℝ, (∀ i ∈ Ch, 0 ≤ u i ∧ u i ≤ 1 - a) →
    ∀ y : V → ℂ, InDom τ Ch y →
      (∀ v ∈ T, v ∉ Ch → 0 < b₀ v → ∀ m : ℕ, PathFar H T v Ch m →
        ∃ ℓ₁ ℓ₂ : ℂ, ‖ℓ₁‖ ≤ C * Real.exp (-(c * m)) ∧ ‖ℓ₂‖ ≤ C * Real.exp (-(c * m)) ∧
          SCGen.occf H (actC d b₀ Ch y) T v =
            SCGen.occf H (actC d b₀ Ch (cl u)) T v * Complex.exp ℓ₁ ∧
          SCGen.varf H (actC d b₀ Ch y) T v =
            SCGen.varf H (actC d b₀ Ch (cl u)) T v * Complex.exp ℓ₂) ∧
      ∀ v ∈ T, v ∈ Ch →
        ‖SCGen.occf H (actC d b₀ Ch y) T v‖ ≤ C * ‖SCGen.occf H (actC d b₀ Ch (cl u)) T v‖

/-- **Roots near chords are charged at short failures** (sparse.md:76: "A root within a fixed radius of a
chord is charged at a short failure. Indeed the chord and its two paths to pivots have bounded length.
Either they give a cycle or they connect different pivots. In the first case follow from the assigned
pivot until repetition, in the second follow from the later pivot until repetition. In both cases there
are boundedly many possibilities in a fixed ball per such pivot"): the number of roots within `H`-distance
`r` of a chord endpoint is at most `C` times the number of bare-live prefixes `s ≤ t` at which a bare
failure is possible within `r'` moves (the short-failure flags `J^b`, `DirectedProblem.bareCloseInd`). -/
def ShortStmt (d : ℕ) : Prop := ∀ r : ℕ, ∃ r' : ℕ, ∃ C : ℝ, 0 ≤ C ∧
  ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (t : ℕ) (u : Word d t),
    P.bareLiveP t u → ∀ par : V → Option V,
      IsBFSForest (exH P (barePath P u)) (exX P (barePath P u)) par →
      ((nearChordRoots (exH P (barePath P u)) (exX P (barePath P u)) par r).card : ℝ) ≤
        C * (cumSum P.bareLiveP (P.bareCloseInd r') t u + P.bareCloseInd r' t u)

/-- **(S10)** (sparse.md:150 "Substitution of these latter factors gives positive product
`V(p_i)∏_{h=1}^m p_h^* = √(V(p_i)V(p_j)) ∏_{e∈Γ} k(e)`", `p_h^* = p_{v_h}/(1−p_{v_{h−1}})`): for
occupancies `p_0, …, p_m ∈ (0,1)` along a path. -/
def S10Stmt : Prop :=
  ∀ (m : ℕ) (p : ℕ → ℝ), (∀ k ≤ m, 0 < p k ∧ p k < 1) →
    varB (p 0) * ∏ h ∈ range m, (p (h + 1) / (1 - p h)) =
      Real.sqrt (varB (p 0) * varB (p m)) * ∏ h ∈ range m, kFac (p h) (p (h + 1))

/-- **`F_ω` is the conditional expectation given the spins on `D`** (sparse.md:17; SC-ARMS [PIN-J]):
for every `ω ⊆ D`,
`π[∏_{i∈Y'} ℓ_{y_i}(σ_i)/ℓ_{u_i}(σ_i) ; σ_D = ω] = F_ω(y) · π[σ_D = ω]` (unnormalized sums over the
independent sets of `H`). -/
def FwCondStmt (d : ℕ) : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj] (X : Finset V)
    (u : V → ℝ) (Y' D : Finset V), (∀ v, 0 ≤ extAct d X u v) → (∀ i ∈ Y', 0 < extAct d X u i) →
    (∀ i ∈ Y', 0 ≤ u i ∧ u i < 1) → FarFromD H D Y' → ∀ ω : Finset V, ω ⊆ D → ∀ y : V → ℂ,
      ∑ I ∈ indepSets H univ, (if I ∩ D = ω then
          ((∏ v ∈ I, extAct d X u v : ℝ) : ℂ) *
            ∏ i ∈ Y', ellC d (y i) (decide (i ∈ I)) / ellC d (u i : ℂ) (decide (i ∈ I)) else 0) =
        Fw H X d u Y' D ω y *
          ((∑ I ∈ indepSets H univ, (if I ∩ D = ω then ∏ v ∈ I, extAct d X u v else 0) : ℝ) : ℂ)

end SCSparse
end CritFPTAS
