import CritFPTAS.SCForestStmt
import CritFPTAS.SCObsDefs

/-!
# SC-ARMS (obligation `scarms`): definitions and the export statements (all sorry-free)

Design report: `formalization/reports/SCARMS-design.md`. Source: `proof/arms.md` (labels (A1)–(A7); they
are distinct from algorithm (A1)–(A5), G4 GR-5), which proves `proof/sparse.md` (S3) and (S9) and, in
the active-set form of `SPINCORE-SIMPLIFIED.md` M-10 / `WJ-arms.md` §3.1, the G12 arm estimate used by
chain (R8). Repairs: `CORRECTIONS.md` R-A4 (the first-repeat term of (A4) is paid by the discounted
first-repeat forecast, W-J §3.2) and R-A5 ((A5) by computation-tree agreement and the angles §4
modulus, C-2 §6). Analyses: `reports/simplify/spincore/G4-sparse-arms-forest-obs-chain.md` (+ `.check.md`).

This module is the **interface** of SC-ARMS for its consumers (SPARSE-CORE: (S3), (S9), (S13), (S14);
SC-CHAIN: G12/(R8)), under `LOCAL_WORKFLOW.md` §4c: it imports only the sorry-free upstream definition
modules `SCForestStmt` (→ `SCForestDefs`) and `SCObsDefs`, and every object is a fixed Lean definition.

## The setting (sparse.md §1, §3)

At a bare-live prefix with path `l`, `H = exH P l` (`G[S] − V(P_t)`), `X = exX P l` (the roots), `par`
a breadth-first forest (`IsBFSForest`), `r(x) = depth H X x`, chords `chords H X par`.

* `crowdSet H X par L = D`: "the endpoints of all chords having another chord at endpoint-set distance
  at most `L` in `H`" (sparse.md:7).
* Labels: `rootAct d u = λ_c (1−u)/(1+u/(d−1))` ("root activities `λ_c(1−u_i)/(1+u_i/(d−1))`, and
  critical activities elsewhere", sparse.md:13); `extAct d X u` the exterior activities.
* `LabelsAdm a X Y' Y u` (M-10 active-set form): ordinary active roots `Y'` have `u_i ∈ [0, 1−a]`
  ("for the ordinary roots `Y ⊆ X`, assume that `0 ≤ u_i ≤ 1−a`"); ordinary inactive roots `Y ∖ Y'`
  have activity `0` (`u_i = 1`; WJ §3.1: "`π_I` … activity `λ_c` on `Y_I` and `0` on `Y∖Y_I`");
  exceptional roots `X ∖ Y` have `u_i ∈ [0, 1−a] ∪ {1}` ("Exceptional roots … may also have `u_i = 1`";
  arms.md:4 "activities in a fixed positive compact interval or zero, as suffices here"; G4 L6).
* `jSet H act D ω = J`: "Given the spins `ω` on `D`, denote the remaining graph by `J`, deleting zero
  activities and all forced sites" (sparse.md:15); `ω` is the occupied set, read on `D` only.
* `hcOcc H act J v = p_v`: "the reference occupancies `p_v, p_w` in `J`" (sparse.md:110);
  `kEdge p v w = k(vw) = √(p_v p_w /((1−p_v)(1−p_w)))`; `gArm = g_x = ∏_{vw on Γ_x} k(vw)`, the arm
  `Γ_x` of `x` being the forest path from `x` to its root (`armAt`, `armSet`).
* `wStar H X par J = W_*` (endpoints of surviving chords in `J`), `alphaArm … = α_x =
  Σ_{v∈Γ_x} e^{−δ dist_H(v, W_* ∖ e(x))}` ("Remove both endpoints of `e(x)` in the last sum. A distance
  to the empty set gives zero weight", sparse.md:120); distances are the extended distance
  `SimpleGraph.edist` (an unreachable set gives weight `0`, never `1`).
* `chordPairs` = chord incidences `(x, y)`, `s(x,y)` a chord ("with multiplicity when summing by
  chord"); `Usable`: the chord survives in `J`, the arm of `x` survives in `J`, and its root is an
  active ordinary root ("Call an arm usable if it survives and `i ∈ Y`", "We use only surviving chord
  incidences for the first sum").
* `s9Lhs`: the left side of (S9), with the unusable term summed over every non-usable incidence whose
  root is not an inactive ordinary root (M-10/G4 L2: "the unusable-arm term only when `Y' = Y`").

## The export statements

* `ArmsStmt d` (M-10, the parametrized arms estimate): constants first (`a, A, δ`, then the spacing
  `L ≥ L₀`, then `c, C₁, c', C`), then one charge `Z` per problem and horizon; at every bare-live
  prefix, every breadth-first forest, every `Y' ⊆ Y ⊆ X` and every admissible labelling, there is
  `B_ω ≥ Z + #(X∖Y)` with `π exp(c' B_ω) ≤ exp(C (Z + #(X∖Y)))` ((S3), the number of exceptional roots
  included in the charge, sparse.md:31) and `s9Lhs ≤ C B_ω` ((S9)).
* `SparseS9Stmt d`: the case `Y' = Y` (sparse.md (S3), (S9) verbatim).
* `ArmsG12Stmt d`: active roots at label `0`, inactive at label `1` (WJ §3.1 Lemma G12 (i), with its
  `B^I`; consumer chain (R8)).
* `ObsO1ExpStmt d`: the interface hypothesis, verbatim the statement of `SCObs.obs_O1_exp`
  (frozen `SCObs.lean`, sha256 `5331f7e3b0f42bac242852942e7d4d789b1c131e876e32ed18fec0222fa3c846`).
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace CritFPTAS
namespace SCArms

open Finset Walks SimpleGraph SCGreen SCForest SCObs SCClock

/-! ## Constants, labels and activities -/

/-- `U = 4` (arms.md (A2), (A7): "for `U = 4`"). -/
def armsU : ℕ := 4

/-- `J = 6` (arms.md (A3): "One may take `J > 5`"; G4 §2: "(A3) is used only at `M = UJ` and (A4)
only at `M = 4U`, with `U = 4` and `J = 6`"). -/
def armsJ : ℕ := 6

/-- `p₀ = 1/(d+1)` (sparse.md:9). -/
def pZero (d : ℕ) : ℝ := 1 / ((d : ℝ) + 1)

/-- `V(p) = p(1−p)` (sparse.md:112). -/
def varB (p : ℝ) : ℝ := p * (1 - p)

/-- The root activity of label `u`: `λ_c (1−u)/(1+u/(d−1))` (sparse.md:13). -/
def rootAct (d : ℕ) (u : ℝ) : ℝ := lamc d * (1 - u) / (1 + u / ((d : ℝ) - 1))

/-- `b_i^0 = (1−u_i)/d` (sparse.md:114, arms.md:4). -/
def bRef (d : ℕ) (u : ℝ) : ℝ := (1 - u) / d

/-- `c_i = √(V(b_i^0)/V(p_0))` (sparse.md:114). -/
def cRef (d : ℕ) (u : ℝ) : ℝ := Real.sqrt (varB (bRef d u) / varB (pZero d))

section labels

variable {V : Type*} [DecidableEq V]

/-- The exterior activities: root factors `ℓ_{u_i}` at the roots, critical activity elsewhere
("Use the exterior law `π` with root factors `ℓ_{u_i}`, that is, root activities
`λ_c(1−u_i)/(1+u_i/(d−1))`, and critical activities elsewhere", sparse.md:13). -/
def extAct (d : ℕ) (X : Finset V) (u : V → ℝ) (v : V) : ℝ :=
  if v ∈ X then rootAct d (u v) else lamc d

/-- **Admissible labels** (sparse.md:13; arms.md:4; M-10/WJ §3.1). Active ordinary roots `Y'`:
`0 ≤ u_i ≤ 1 − a`; inactive ordinary roots `Y ∖ Y'`: `u_i = 1` (activity `0`); exceptional roots
`X ∖ Y`: `u_i ∈ [0, 1−a]` or `u_i = 1` ("a fixed positive compact interval or zero"). -/
def LabelsAdm (a : ℝ) (X Y' Y : Finset V) (u : V → ℝ) : Prop :=
  (∀ i ∈ Y', 0 ≤ u i ∧ u i ≤ 1 - a) ∧ (∀ i ∈ Y \ Y', u i = 1) ∧
    (∀ i ∈ X \ Y, (0 ≤ u i ∧ u i ≤ 1 - a) ∨ u i = 1)

end labels

/-! ## Graph objects (generic graph `H`, roots `X`, forest `par`) -/

section graph

variable {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V) (X : Finset V)

/-- The extended distance from `v` to the set `B` (`⊤` if `B` is empty or unreachable). -/
def setEDist (v : V) (B : Finset V) : ℕ∞ := B.inf (fun z => H.edist v z)

/-- `e^{−κ dist_H(v, B)}`, with weight `0` when `B` is empty or unreachable ("A distance to the empty
set gives zero weight", sparse.md:120). -/
def expDistWt (κ : ℝ) (v : V) (B : Finset V) : ℝ :=
  if setEDist H v B = ⊤ then 0 else Real.exp (-κ * ((setEDist H v B).toNat : ℝ))

open Classical in
/-- **`D`** (sparse.md:7): "the endpoints of all chords having another chord at endpoint-set distance
at most `L` in `H`". -/
def crowdSet (par : V → Option V) (L : ℕ) : Finset V :=
  univ.filter (fun x => ∃ e ∈ chords H X par, Crowded H X par L e ∧ x ∈ e)

open Classical in
/-- The endpoints of the chords that are **not** crowded at scale `L` (they are pairwise more than
`L` apart; every surviving chord is one of them; W-J §3.1 step 1). -/
def ncEnds (par : V → Option V) (L : ℕ) : Finset V :=
  univ.filter (fun x => ∃ e ∈ chords H X par, ¬ Crowded H X par L e ∧ x ∈ e)

open Classical in
/-- **Chord incidences** `(x, y)`: `s(x, y)` is a chord (`W` "with multiplicity when summing by
chord", sparse.md:7; "For a chord endpoint `x`", sparse.md:114). -/
def chordPairs (par : V → Option V) : Finset (V × V) :=
  univ.filter (fun xy => s(xy.1, xy.2) ∈ chords H X par)

/-- The arm `Γ_x`: the forest path from `x` to its root, `x = armAt x 0, …, armAt x (r(x)) = i(x)`
(sparse.md:114, "`Γ_x` its arm from `i`"). -/
def armSet (par : V → Option V) (x : V) : Finset V :=
  (range (depth H X x + 1)).image (armAt H X par x)

/-- `k(vw) = √(p_v p_w /((1−p_v)(1−p_w)))` (sparse.md:111). -/
def kEdge (p : V → ℝ) (v w : V) : ℝ := Real.sqrt (p v * p w / ((1 - p v) * (1 - p w)))

/-- `g_x = ∏_{vw on Γ_x} k(vw)` (sparse.md:116). -/
def gArm (par : V → Option V) (p : V → ℝ) (x : V) : ℝ :=
  ∏ k ∈ range (depth H X x), kEdge p (armAt H X par x k) (armAt H X par x (k + 1))

open Classical in
/-- `W_*`: the endpoints of the chords surviving in `J` (sparse.md:110). -/
def wStar (par : V → Option V) (J : Finset V) : Finset V :=
  univ.filter (fun z => ∃ e ∈ chords H X par, (∀ y ∈ e, y ∈ J) ∧ z ∈ e)

/-- `α_x = Σ_{v∈Γ_x} e^{−δ dist_H(v, Wset ∖ e(x))}` with both endpoints of `e(x) = s(x, y)` removed
(sparse.md:117–120; `Wset = W_*` in (S9), the non-crowded endpoints in (A1)). -/
def alphaArm (par : V → Option V) (δ : ℝ) (Wset : Finset V) (x y : V) : ℝ :=
  ∑ v ∈ armSet H X par x, expDistWt H δ v (Wset \ {x, y})

/-- **Usable incidence** (sparse.md:114, 129): the chord `s(x, y)` survives in `J` (both endpoints in
`J`), the arm `Γ_x` survives in `J`, and its root is an active ordinary root. -/
def Usable (par : V → Option V) (J Y' : Finset V) (xy : V × V) : Prop :=
  xy.1 ∈ J ∧ xy.2 ∈ J ∧ armSet H X par xy.1 ⊆ J ∧ treeRoot H X par xy.1 ∈ Y'

/-- The summand of the first sum of (S9) at the incidence `xy = (x, y)`:
`|g_x² − c_i² d^{−2r(x)}| + g_x²(e^{Aα_x} − 1) + d^{−2r(x)}(|p_x − p_0| + |p_i − b_i^0|)`. -/
def s9Term (d : ℕ) (par : V → Option V) (u p : V → ℝ) (Wset : Finset V) (A δ : ℝ) (xy : V × V) : ℝ :=
  |gArm H X par p xy.1 ^ 2 -
      cRef d (u (treeRoot H X par xy.1)) ^ 2 * ((d : ℝ)⁻¹) ^ (2 * depth H X xy.1)| +
    gArm H X par p xy.1 ^ 2 * (Real.exp (A * alphaArm H X par δ Wset xy.1 xy.2) - 1) +
    ((d : ℝ)⁻¹) ^ (2 * depth H X xy.1) *
      (|p xy.1 - pZero d| + |p (treeRoot H X par xy.1) - bRef d (u (treeRoot H X par xy.1))|)

/-- The forest parent `v⁻` (`v` itself at roots). -/
def parentOf (par : V → Option V) (v : V) : V := (par v).getD v

end graph

/-! ## Hard-core objects (the exterior law `π` on `H`, the conditioned graph `J`) -/

section hc

variable {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
  (X : Finset V)

open Classical in
/-- **`J`** (sparse.md:15): the vertices not observed (`∉ D`), of nonzero activity and not forced
vacant by an occupied observed site ("deleting zero activities and all forced sites"). `ω` is the
occupied set and is read on `D` only. -/
def jSet (act : V → ℝ) (D ω : Finset V) : Finset V :=
  univ.filter (fun v => v ∉ D ∧ act v ≠ 0 ∧ ∀ z ∈ D, z ∈ ω → ¬ H.Adj v z)

/-- **The left side of (S9)** at the observation `ω` (sparse.md:121–129), in the active-set form
(M-10): with `act = extAct d X u`, `J = jSet H act D ω`, `p = hcOcc H act J` (the reference
occupancies in `J`),
`Σ_{usable} [|g_x² − c_i²d^{−2r(x)}| + g_x²(e^{Aα_x}−1) + d^{−2r(x)}(|p_x−p_0| + |p_i−b_i^0|)]
 + Σ_{not usable, root ∉ Y∖Y'} d^{−2r(x)}`. -/
def s9Lhs (d : ℕ) (par : V → Option V) (u : V → ℝ) (Y' Y D : Finset V) (A δ : ℝ)
    (ω : Finset V) : ℝ :=
  haveI := Classical.decPred (Usable H X par (jSet H (extAct d X u) D ω) Y')
  (∑ xy ∈ (chordPairs H X par).filter (Usable H X par (jSet H (extAct d X u) D ω) Y'),
      s9Term H X d par u (hcOcc H (extAct d X u) (jSet H (extAct d X u) D ω))
        (wStar H X par (jSet H (extAct d X u) D ω)) A δ xy) +
    ∑ xy ∈ (chordPairs H X par).filter (fun xy =>
        ¬ Usable H X par (jSet H (extAct d X u) D ω) Y' xy ∧ treeRoot H X par xy.1 ∉ Y \ Y'),
      ((d : ℝ)⁻¹) ^ (2 * depth H X xy.1)

end hc

/-! ## The interface hypothesis from SC-OBS -/

/-- **Interface (SC-OBS).** Verbatim the statement of `CritFPTAS.SCObs.obs_O1_exp` (frozen
`lean/CritFPTAS/SCObs.lean`, sha256
`5331f7e3b0f42bac242852942e7d4d789b1c131e876e32ed18fec0222fa3c846`, lines 533–540), with the
hypothesis `hd : 2 ≤ d` supplied at integration: `fun C₀ => SCObs.obs_O1_exp hd C₀`. Source:
observations.md (O1), "the form arms.md (A4) consumes". -/
def ObsO1ExpStmt (d : ℕ) : Prop := ∀ C₀ : ℝ,
    ∃ c C η : ℝ, 0 < c ∧ 0 < C ∧ 0 < η ∧
      ∀ {V : Type} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj],
        (∀ v, H.degree v ≤ d + 1) → ∀ (lam : V → ℝ), (∀ v, 0 ≤ lam v ∧ lam v ≤ lamc d) →
        ∀ (D : Finset V) (w : V → ℝ), (∀ i, 0 ≤ w i) →
        (∀ x, ∑ y, greenFn H d x y * w y ≤ C₀) →
          obsMoment H lam D w c ≤
            Real.exp (C * ∑ i, w i * (eRep H d i + L0 H d D i ^ (1 + η)))

/-! ## The export statements -/

/-- **SC-ARMS, the parametrized arms estimate** (arms.md, proving sparse (S3) and (S9); M-10: "arms
proved once for an active root set `Y′` (gives (S9) and G12)"; WJ §3.1 Lemma G12).

"This proves (S9) with (S3) for every fixed `A, δ > 0`, provided the spacing `L` was then taken
sufficiently large. … The constants and `Z` will be uniform in the chosen real labels at the roots."
(arms.md:3). Constants first: `a, A, δ`, then `L₀`, then for every `L ≥ L₀` the constants
`c, C₁` (of the charge), `c'`, `C`; then for every problem and horizon one charge `Z`; then at every
bare-live prefix, every breadth-first forest, every `Y' ⊆ Y ⊆ X` and every admissible labelling,
an error `B_ω ≥ Z + #(X∖Y)` ("For this chapter the number of exceptional roots is included in `Z`",
sparse.md:31) with
* (S3): `π exp(c' B_ω) ≤ exp(C (Z + #(X∖Y)))`, `π` the exterior law on `H` at the labels, `ω = σ_D`;
* (S9): `s9Lhs … ω ≤ C B_ω` for every `ω`. -/
def ArmsStmt (d : ℕ) : Prop :=
  ∀ a : ℝ, 0 < a → ∀ A δ : ℝ, 0 < A → 0 < δ → ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L →
    ∃ c C₁ c' C : ℝ, 0 < c ∧ 0 < c' ∧ 0 ≤ C ∧
      ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (n : ℕ), P.S.card ≤ n →
        ∀ N : ℕ, ∃ Z : Word d N → ℝ, IsCharge d N n c C₁ Z ∧
          ∀ (w : Word d N) (t : ℕ) (ht : t ≤ N), P.bareLiveP t (wpre w t ht) →
            let l := barePath P (wpre w t ht)
            ∀ par : V → Option V, IsBFSForest (exH P l) (exX P l) par →
            ∀ Y' Y : Finset V, Y' ⊆ Y → Y ⊆ exX P l →
            ∀ u : V → ℝ, LabelsAdm a (exX P l) Y' Y u →
              ∃ B : Finset V → ℝ,
                (∀ ω, Z w + ((exX P l \ Y).card : ℝ) ≤ B ω) ∧
                hcE (exH P l) (extAct d (exX P l) u) univ
                    (fun I => Real.exp (c' * B (I ∩ crowdSet (exH P l) (exX P l) par L))) ≤
                  Real.exp (C * (Z w + ((exX P l \ Y).card : ℝ))) ∧
                ∀ ω : Finset V,
                  s9Lhs (exH P l) (exX P l) d par u Y' Y (crowdSet (exH P l) (exX P l) par L) A δ ω ≤
                    C * B ω

/-- **sparse (S3) and (S9)** (sparse.md:40–43 and 121–129, the case `Y' = Y` of `ArmsStmt`): ordinary
roots `Y` with labels in `[0, 1−a]`, exceptional roots `X ∖ Y` with labels in `[0, 1−a] ∪ {1}`,
`B_ω ≥ Z` ("an error `B_ω ≥ Z`, independent of the test labels `y`, with `π exp(cB_ω) ≤ e^{CZ}`"),
and the full left side of (S9) including the unusable incidences. -/
def SparseS9Stmt (d : ℕ) : Prop :=
  ∀ a : ℝ, 0 < a → ∀ A δ : ℝ, 0 < A → 0 < δ → ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L →
    ∃ c C₁ c' C : ℝ, 0 < c ∧ 0 < c' ∧ 0 ≤ C ∧
      ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (n : ℕ), P.S.card ≤ n →
        ∀ N : ℕ, ∃ Z : Word d N → ℝ, IsCharge d N n c C₁ Z ∧
          ∀ (w : Word d N) (t : ℕ) (ht : t ≤ N), P.bareLiveP t (wpre w t ht) →
            let l := barePath P (wpre w t ht)
            ∀ par : V → Option V, IsBFSForest (exH P l) (exX P l) par →
            ∀ Y : Finset V, Y ⊆ exX P l →
            ∀ u : V → ℝ, (∀ i ∈ Y, 0 ≤ u i ∧ u i ≤ 1 - a) →
              (∀ i ∈ exX P l \ Y, (0 ≤ u i ∧ u i ≤ 1 - a) ∨ u i = 1) →
              ∃ B : Finset V → ℝ,
                (∀ ω, Z w + ((exX P l \ Y).card : ℝ) ≤ B ω) ∧
                hcE (exH P l) (extAct d (exX P l) u) univ
                    (fun I => Real.exp (c' * B (I ∩ crowdSet (exH P l) (exX P l) par L))) ≤
                  Real.exp (C * (Z w + ((exX P l \ Y).card : ℝ))) ∧
                ∀ ω : Finset V,
                  s9Lhs (exH P l) (exX P l) d par u Y Y (crowdSet (exH P l) (exX P l) par L) A δ ω ≤
                    C * B ω

/-- **G12, the I-uniform arm estimate** (WJ §3.1 Lemma G12 (i); chain.md §4.2; consumer chain (R8)):
for a pivot configuration with retained roots `Y`, active roots `Y' = Y_I` at label `0` (activity
`λ_c`), inactive retained roots `Y ∖ Y'` at activity `0`, omitted roots `X ∖ Y` at fixed labels
(`[0, 1−a] ∪ {1}`), every quantity computed in `J_I = J(ω) − (Y∖Y_I)` ("every quantity is computed in
`J_I`; `c_*² = V(1/d)/V(p₀)`, because an active root has label 0"), the usable sum over the active
trees plus the unusable incidences outside the inactive trees is `≤ C B^I`, with
`B^I ≥ Z + #(X∖Y)` and `π_I exp(c' B^I) ≤ exp(C (Z + #(X∖Y)))`; `c, C` independent of `Y'`. -/
def ArmsG12Stmt (d : ℕ) : Prop :=
  ∀ a : ℝ, 0 < a → a ≤ 1 → ∀ A δ : ℝ, 0 < A → 0 < δ → ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L →
    ∃ c C₁ c' C : ℝ, 0 < c ∧ 0 < c' ∧ 0 ≤ C ∧
      ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (n : ℕ), P.S.card ≤ n →
        ∀ N : ℕ, ∃ Z : Word d N → ℝ, IsCharge d N n c C₁ Z ∧
          ∀ (w : Word d N) (t : ℕ) (ht : t ≤ N), P.bareLiveP t (wpre w t ht) →
            let l := barePath P (wpre w t ht)
            ∀ par : V → Option V, IsBFSForest (exH P l) (exX P l) par →
            ∀ Y' Y : Finset V, Y' ⊆ Y → Y ⊆ exX P l →
            ∀ u : V → ℝ, (∀ i ∈ Y', u i = 0) → (∀ i ∈ Y \ Y', u i = 1) →
              (∀ i ∈ exX P l \ Y, (0 ≤ u i ∧ u i ≤ 1 - a) ∨ u i = 1) →
              ∃ B : Finset V → ℝ,
                (∀ ω, Z w + ((exX P l \ Y).card : ℝ) ≤ B ω) ∧
                hcE (exH P l) (extAct d (exX P l) u) univ
                    (fun I => Real.exp (c' * B (I ∩ crowdSet (exH P l) (exX P l) par L))) ≤
                  Real.exp (C * (Z w + ((exX P l \ Y).card : ℝ))) ∧
                ∀ ω : Finset V,
                  s9Lhs (exH P l) (exX P l) d par u Y' Y (crowdSet (exH P l) (exX P l) par L) A δ ω ≤
                    C * B ω

/-- The sparse form is the case `Y' = Y` of the parametrized statement. -/
theorem sparseS9_of_arms {d : ℕ} (h : ArmsStmt d) : SparseS9Stmt d := by
  intro a ha A δ hA hδ
  obtain ⟨L₀, hL⟩ := h a ha A δ hA hδ
  refine ⟨L₀, fun L hL₀ => ?_⟩
  obtain ⟨c, C₁, c', C, hc, hc', hC, H⟩ := hL L hL₀
  refine ⟨c, C₁, c', C, hc, hc', hC, fun V _ _ P n hn N => ?_⟩
  obtain ⟨Z, hZ, HZ⟩ := H V P n hn N
  refine ⟨Z, hZ, fun w t ht hlive par hpar Y hY u hu hex => ?_⟩
  exact HZ w t ht hlive par hpar Y Y subset_rfl hY u
    ⟨hu, fun i hi => absurd (mem_sdiff.1 hi).1 (mem_sdiff.1 hi).2, hex⟩

/-- The G12 form is the case of labels `0` on `Y'` and `1` on `Y ∖ Y'`. -/
theorem armsG12_of_arms {d : ℕ} (h : ArmsStmt d) : ArmsG12Stmt d := by
  intro a ha ha1 A δ hA hδ
  obtain ⟨L₀, hL⟩ := h a ha A δ hA hδ
  refine ⟨L₀, fun L hL₀ => ?_⟩
  obtain ⟨c, C₁, c', C, hc, hc', hC, H⟩ := hL L hL₀
  refine ⟨c, C₁, c', C, hc, hc', hC, fun V _ _ P n hn N => ?_⟩
  obtain ⟨Z, hZ, HZ⟩ := H V P n hn N
  refine ⟨Z, hZ, fun w t ht hlive par hpar Y' Y hY' hY u hu0 hu1 hex => ?_⟩
  exact HZ w t ht hlive par hpar Y' Y hY' hY u
    ⟨fun i hi => by rw [hu0 i hi]; constructor <;> linarith, hu1, hex⟩

end SCArms
end CritFPTAS
