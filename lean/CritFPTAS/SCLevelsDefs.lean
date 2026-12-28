import CritFPTAS.Probe3LEVELSRecord
import CritFPTAS.SCPhi3Geom
import CritFPTAS.SCCutsPreStmts
import CritFPTAS.SCN10Defs

/-!
# SC-LEVELS, definitions (sorry-free): the objects of `levels.md` (N2)–(N18)

Obligation `sclevels` (B-side cluster SC-LEVELS, interface-first; design log
`formalization/reports/SCLEVELS-design.md`).  This module holds **only fixed definitions** (and a few
proved facts about them).  The frozen statements are in `SCLevelsStmts.lean`, the open nodes in
`SCLevelsNodes.lean`, the targets (assembled from the nodes) in `SCLevels.lean`.

Source: `proof/levels.md` (all), in the probe round-3 frozen-lemma form of
`reports/simplify/probe3/LEVELS-VERDICT.md` §5.1 (LV-N5, LV-N6 strong, LV-N9W, LV-N13, LV-N14, LV-N15,
LV-BK, LV-N17, LV-CAPRET, LV-MONO) and `PROBE3-SYNTHESIS.md` §§1.2, 2.3, 4.3.

## The objects (all fixed definitions)

* **Backbone.** `v : ℕ → V` with last position `N` (`IsBackbone`: consecutive pivots adjacent,
  injective on `0..N`); `bbList v N` is the chronological vertex list (the path `P`).
* **Caps (N4)** are d6phi3's `Geo3.aMinus`, `Geo3.aPlus`, `Geo3.capHi`, `Geo3.capFi`, `Geo3.rhoN4`
  (D6-LV3, frozen `SCPhi3Geom.lean`; common to all slots by typing).  `capCntM`, `capCntP` are the
  pivot counts of (N5).
* **Arms, strong form (N6)** (LEVELS-VERDICT §1.1: "An arm is any simple path from the pivot whose
  first step is not the incoming edge"): `IsLvArm` (body identical to schrel's `SC.Hrel.IsArm`, on
  `(G, v)` instead of an `FGeom`), `arms G v i r` (arms of length `r`, as vertex lists of length
  `r+1`), `armT G d v i r z = d^{-r}·#{arms of length r from v_i ending at z}` (`levels.md:59`).
* **Cuts and forecasts (§3).** On SC-CUTS-PRE's `Cut V d` (words over `Fin (d+1)`):
  `truncCut T r` (the common truncation at cap `r`: interior words of depth `< r`, real leaves of depth
  `≤ r`, interior words of depth `r` become pins), `promCut T pm` (the incidence promotions of (K3):
  a real terminal occurrence `(lab γ, lab γ.dropLast)` with status `pm = true` moves the cut to its
  parent; a higher stop supersedes the stops below it, `projection.md:104`), `subCut T y` (the subtree
  below the word `y`, depth still measured in the original cut, `levels.md:69`), and the forecast
  `fcCut G d a T σ = μ[σ_x | σ_a = 0, σ_B]` (`x` the root label, `a` the vacant predecessor, `B` the
  boundary labels; cuts.md:17's `F_i` term; an empty interior gives the explicit spin).
* **Nested changes.** `nestS G d a T₁ T₂ = fcCut T₁ − fcCut T₂` (shallower first, `levels.md:69`);
  `chg3` the three nested changes of one level (`levels.md:69`: "Consecutive depths can be compared in
  at most three nested changes by using the unpromoted trees between them"), with
  `Σ_k chg3 k = t(r) − t(r+1)` (`chg3_sum`, proved).
* **(N8) majorants.** `qW` (`Q`: "the sum for both frontiers of the entries `d^{-l}` at each real
  leaf"), `lW` (`Q Σ_{j≤J} N_j`, with `N_j = SCTransport.nbMat G d j`), `xiW` (the coupling-error
  majorant `Σ_{b shallow terminal} d^{-2|b|}`), `LeafWin` (the depth window of `levels.md:69`).
* **Rows** (`LvRows`): pivot position, slot root, predecessor, the slot's original cut, the
  prescription (a word of that cut, D6-LV2) and its graph route from the pivot, and the status table
  of the row (`pm`, D6-LV1: keyed by the terminal occurrence only, **no depth or window coordinate** by
  typing).  `rowS` is the level-`r` change family of a row system (`ι × Fin 3`), `rowA`, `rowE` the
  (N15) level quantities (the probe's `Aval`, `Eval` at the concrete caps).
* **Rates.** `c1N9`, `c2N9`, `epsN9` (LEVELS-VERDICT §1.2), `b5N5 = 3 log d` (the (N5) exponent through
  `Probe3LEVELS.n5_exp_of_poly` at `ε = log d`).

Reused (exact names): `SC.Phi.Geo3.{ballLv, aMinus, aPlus, capHi, capFi, rhoN4}` (d6phi3, frozen);
`SCCutsPre.{Cut, IsCut, IsGeod, IsBal, IsShortening, IsAdmCut, bdry, condE, occB, muC, V0c, sRow}`
(sccutspre, frozen); `SCTransport.{nbMat, rIdx}`, `SCPathCount.pcN1a`, `Walks.pfrom` (root);
`SCProb.{hbRes, flipAt, kl, entR}` (root); `Probe3LEVELS.{ind, capH, Aval, Eval, Dlev, rhoCap}`
(probe round 3, sorry-free).

No `sorry`, `admit`, `native_decide`, `axiom`, `opaque`, `implemented_by`, `extern`, `unsafe`.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open Finset Real

namespace CritFPTAS.SCLevels

open CritFPTAS.SCCutsPre (Cut)

/-! ## 1. Backbone, caps, pivot counts -/

section Backbone

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- **The backbone** `v_0, …, v_N` (`levels.md:7` "the simple backbone"): consecutive pivots are
adjacent and the pivots `v_0..v_N` are distinct. -/
def IsBackbone (v : ℕ → V) (N : ℕ) : Prop :=
  (∀ k, k < N → G.Adj (v k) (v (k + 1))) ∧ ∀ i j, i ≤ N → j ≤ N → v i = v j → i = j

/-- The chronological vertex list `[v_0, …, v_N]` of the backbone (the path `P`). -/
def bbList (v : ℕ → V) (N : ℕ) : List V := (List.range (N + 1)).map v

open Classical in
/-- **(N5) count, `a⁻`**: `#{i ≤ N : a_i^- ≤ h}` (`levels.md:55`). -/
def capCntM (v : ℕ → V) (N h : ℕ) : ℕ :=
  ((range (N + 1)).filter (fun i => SC.Phi.Geo3.aMinus G v i ≤ (h : ℕ∞))).card

open Classical in
/-- **(N5) count, `a⁺`**: `#{i ≤ N : a_i^+ ≤ h}` (`levels.md:55`). -/
def capCntP (v : ℕ → V) (N h : ℕ) : ℕ :=
  ((range (N + 1)).filter (fun i => SC.Phi.Geo3.aPlus G v N i ≤ (h : ℕ∞))).card

/-- **The path cost of (N5)** (explicit functional of the source proof, as for (P5) in CUTS-PRE):
the (N1a) pair cost `pcN1a` (lag part, `levels.md:57` "covered by (N1)") plus the backbone sum of `V₀`
of the cuts (cycle part, `levels.md:57` "Use (P4) and the sum of `V₀` on the backbone"). -/
def zN5 (d : ℕ) (P : List V) : ℝ :=
  SCPathCount.pcN1a d V G P + ∑ x ∈ P.toFinset, SCCutsPre.V0c G d x

end Backbone

/-! ## 2. Arms (strong form of (N6)) -/

section Arms

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- **An arm** from the pivot `v_i` (LEVELS-VERDICT §1.1: "An arm is any simple path from the pivot
whose first step is not the incoming edge"; `levels.md:59` "always omitting the incoming edge").
The body is that of schrel's `SC.Hrel.IsArm X i A` at `X.G = G`, `X.v = v`. -/
def IsLvArm (v : ℕ → V) (i : ℕ) (A : List V) : Prop :=
  A.head? = some (v i) ∧ A.Nodup ∧ List.IsChain G.Adj A ∧ (1 ≤ i → A[1]? ≠ some (v (i - 1)))

open Classical in
/-- The arms of length `r` (`r` edges) from `v_i`, as a finite set of vertex lists. -/
def arms (v : ℕ → V) (i r : ℕ) : Finset (List V) :=
  (Walks.pfrom G (v i)).filter (fun A => A.length = r + 1 ∧ (1 ≤ i → A[1]? ≠ some (v (i - 1))))

open Classical in
/-- **`T_r(i,z)`** (`levels.md:59`, strong form): `d^{-r}` times the number of arms of length `r` from
`v_i` ending at `z`. -/
def armT (d : ℕ) (v : ℕ → V) (i r : ℕ) (z : V) : ℝ :=
  (((arms G v i r).filter (fun A => A.getLast? = some z)).card : ℝ) * ((d : ℝ)⁻¹) ^ r

theorem mem_arms {v : ℕ → V} {i r : ℕ} {A : List V} :
    A ∈ arms G v i r ↔ IsLvArm G v i A ∧ A.length = r + 1 := by
  classical
  unfold arms IsLvArm
  rw [mem_filter, Walks.mem_pfrom]
  tauto

theorem armT_nonneg (d : ℕ) (v : ℕ → V) (i r : ℕ) (z : V) : 0 ≤ armT G d v i r z := by
  unfold armT; positivity

end Arms

/-! ## 3. Cuts: truncation, promotion, subtrees, forecasts, nested changes -/

section Cuts

variable {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}

/-- Words of a cut. -/
abbrev Wd (d : ℕ) : Type := List (Fin (d + 1))

/-- **The common truncation at cap `r`** (`levels.md:69` "At depth cap `r` take a common truncation of
the balanced tree"): interior words of depth `< r`; real leaves of depth `≤ r`; interior words of
depth exactly `r` become pins with their own labels. -/
def truncCut (T : Cut V d) (r : ℕ) : Cut V d where
  S := T.S.filter (fun γ => γ.length < r)
  P := T.P.filter (fun γ => γ.length ≤ r) ∪ T.S.filter (fun γ => γ.length = r)
  lab := T.lab

/-- The parents of the promoted pins (`projection.md:104`: "For each real terminal occurrence
`(v,a)`, promote the cut to `a`"): `pm (lab γ) (lab γ.dropLast) = true`. -/
def promPar (T : Cut V d) (pm : V → V → Bool) : Finset (Wd d) :=
  (T.P.filter (fun γ => γ ≠ [] ∧ pm (T.lab γ) (T.lab γ.dropLast) = true)).image List.dropLast

/-- **The incidence promotions of (K3)** (`levels.md:69` "and then the incidence promotions of
(K3)"; `projection.md:104` "A higher stop supersedes any stops below it"): sites below a promoted
parent leave the interior, pins below it are dropped, and the highest promoted parents become pins. -/
def promCut (T : Cut V d) (pm : V → V → Bool) : Cut V d where
  S := T.S.filter (fun γ => ∀ q ∈ promPar T pm, ¬ q <+: γ)
  P := T.P.filter (fun γ => ∀ q ∈ promPar T pm, ¬ q <+: γ) ∪
    (promPar T pm).filter (fun q => ∀ q' ∈ promPar T pm, q' <+: q → q' = q)
  lab := T.lab

/-- **The subtree below the word `y`** (`levels.md:69`: "Use the subtree below `y` with absolute depth
still measured in the original cut"), re-rooted at `y` (words relative to `y`). -/
def subCut (T : Cut V d) (y : Wd d) : Cut V d where
  S := (T.S.filter (fun γ => y <+: γ)).image (fun γ => γ.drop y.length)
  P := (T.P.filter (fun γ => y <+: γ)).image (fun γ => γ.drop y.length)
  lab := fun δ => T.lab (y ++ δ)

/-- The unpromoted tree of a row at cap `r` below the prescription `y`. -/
def treeU (T : Cut V d) (y : Wd d) (r : ℕ) : Cut V d := subCut (truncCut T r) y

/-- The promoted tree of a row at cap `r` below the prescription `y` (statuses `pm`, shared across
depths: D6-LV1). -/
def treeP (T : Cut V d) (y : Wd d) (pm : V → V → Bool) (r : ℕ) : Cut V d :=
  promCut (treeU T y r) pm

/-- **The depth window** (`levels.md:69`: "has all terminal depths between `cr` and `Cr` from `y`"):
real leaves at depth in `[lo, hi]`, interior words of depth `≤ hi`. -/
def LeafWin (T : Cut V d) (lo hi : ℝ) : Prop :=
  (∀ γ ∈ T.P, lo ≤ (γ.length : ℝ) ∧ (γ.length : ℝ) ≤ hi) ∧ ∀ γ ∈ T.S, (γ.length : ℝ) ≤ hi

end Cuts

section Forecast

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ)

/-- **The forecast on a cut** (`levels.md:69` "Write `t_i(r)` for its forecast at `x` with `v_i`
vacant"; cuts.md:17 "`μ[σ_x | σ_a = 0, σ_{B_i}]` … needs just the forward part"): the conditional
probability under the critical law `μ` that the root label is occupied, given the predecessor `a`
vacant and the boundary spins.  On an empty interior (the root is a pin) this is the explicit spin
("Use the explicit spin on an empty cut"). -/
def fcCut (a : V) (T : Cut V d) (σ : V → Bool) : ℝ :=
  SCCutsPre.condE (SCCutsPre.muC G d) (insert a (SCCutsPre.bdry d T)) (SCCutsPre.occB (T.lab []))
    (Function.update σ a false)

/-- **A nested change** `S = t(T₁) − t(T₂)`, shallower prediction first (`levels.md:69`). -/
def nestS (a : V) (T₁ T₂ : Cut V d) (σ : V → Bool) : ℝ := fcCut G d a T₁ σ - fcCut G d a T₂ σ

/-- **The three nested changes of one level** (`levels.md:69`): `k = 0`: promoted vs unpromoted at
`r`; `k = 1`: unpromoted `r` vs unpromoted `r+1`; `k = 2`: unpromoted `r+1` vs promoted `r+1` (the
negative of a shallower-first change; (N7)–(N9) are sign-symmetric). -/
def chg3 (a : V) (T : Cut V d) (y : Wd d) (pm : V → V → Bool) (r : ℕ) (k : Fin 3)
    (σ : V → Bool) : ℝ :=
  match k with
  | 0 => fcCut G d a (treeP T y pm r) σ - fcCut G d a (treeU T y r) σ
  | 1 => fcCut G d a (treeU T y r) σ - fcCut G d a (treeU T y (r + 1)) σ
  | 2 => fcCut G d a (treeU T y (r + 1)) σ - fcCut G d a (treeP T y pm (r + 1)) σ

/-- **The level value** `t(r) − t(r+1)` is the sum of the three nested changes (**proved**). -/
theorem chg3_sum (a : V) (T : Cut V d) (y : Wd d) (pm : V → V → Bool) (r : ℕ) (σ : V → Bool) :
    ∑ k : Fin 3, chg3 G d a T y pm r k σ =
      fcCut G d a (treeP T y pm r) σ - fcCut G d a (treeP T y pm (r + 1)) σ := by
  rw [Fin.sum_univ_three]
  simp only [chg3]
  ring

/-! ### (N8) majorants -/

/-- **`Q`** (`levels.md:77`: "let `Q` be the sum for both frontiers of the entries `d^{-l}` at each real
leaf, with `l` measured from `y`"); the vacant predecessor `a` carries no entry. -/
def qW (a : V) (T₁ T₂ : Cut V d) (z : V) : ℝ :=
  if z = a then 0 else
    (∑ b ∈ T₁.P.filter (fun b => T₁.lab b = z), ((d : ℝ)⁻¹) ^ b.length) +
      ∑ b ∈ T₂.P.filter (fun b => T₂.lab b = z), ((d : ℝ)⁻¹) ^ b.length

/-- **`Q Σ_{j≤J} N_j`** (`levels.md:80`), `N_j = SCTransport.nbMat G d j` (the nonreversing averages,
identity at `j = 0`; entries taken in absolute value, which changes nothing since `N_j ≥ 0`
(`SCTransport.nbMat_walk`) and makes `lW ≥ 0` by definition). -/
def lW (a : V) (T₁ T₂ : Cut V d) (J : ℕ) (z : V) : ℝ :=
  ∑ j ∈ range (J + 1), ∑ w, qW d a T₁ T₂ w * |SCTransport.nbMat G d j w z|

/-- **The coupling-error majorant** of `ξ` (`levels.md:86`: "Disagreement at a shallow terminal inside
the deeper tree costs `C_τ e^{τr} d^{-l}` … Multiply by the derivative bound for `f` and sum"):
`Σ_{b ∈ T₁.P} d^{-2|b|}`. -/
def xiW (T₁ : Cut V d) : ℝ := ∑ b ∈ T₁.P, ((d : ℝ)⁻¹) ^ (2 * b.length)

theorem qW_nonneg (a : V) (T₁ T₂ : Cut V d) (z : V) : 0 ≤ qW d a T₁ T₂ z := by
  unfold qW; split_ifs
  · exact le_rfl
  · exact add_nonneg (sum_nonneg fun _ _ => by positivity) (sum_nonneg fun _ _ => by positivity)

theorem lW_nonneg (a : V) (T₁ T₂ : Cut V d) (J : ℕ) (z : V) : 0 ≤ lW G d a T₁ T₂ J z :=
  sum_nonneg fun _ _ => sum_nonneg fun w _ => mul_nonneg (qW_nonneg d a T₁ T₂ w) (abs_nonneg _)

theorem xiW_nonneg (T₁ : Cut V d) : 0 ≤ xiW d T₁ := sum_nonneg fun _ _ => by positivity

end Forecast

/-! ## 4. Rows -/

/-- **A levels row system** (data only; `levels.md` §§2–5): rows `ι` at pivot positions `pos`, each
with the slot's **original** cut `T` (rooted at the slot root, D6-LV2: prescriptions are words of this
tree), the prescription word `y`, the row's `W_i` of (N2), and the row's status table `pm` (D6-LV1:
keyed by the terminal occurrence `(lab γ, lab γ.dropLast)` only — **no depth or window coordinate**,
by typing; the auxiliary promotion randomness of `levels.md:3`).  The slot root, the vacant
predecessor of the prescribed vertex and the prescribed route are derived (`LvRows.x`, `apre`, `yR`). -/
structure LvRows (V : Type) (d : ℕ) (ι : Type) where
  pos : ι → ℕ
  T : ι → Cut V d
  y : ι → Wd d
  W : ι → ℝ
  pm : ι → V → V → Bool

section Rows

variable {V : Type} [Fintype V] [DecidableEq V] {d : ℕ} {ι : Type}

/-- The slot root `x_i` (the root label of the original cut). -/
def LvRows.x (F : LvRows V d ι) (i : ι) : V := (F.T i).lab []

/-- `R_i = ⌈log_d(1/W_i)⌉` (N2). -/
def LvRows.R (F : LvRows V d ι) (i : ι) : ℕ := SCTransport.rIdx d (F.W i)

/-- The vacant predecessor of the prescribed vertex (`levels.md:69` "given its predecessor vacant"):
the pivot for the slot root itself, the tree parent otherwise. -/
def LvRows.apre (F : LvRows V d ι) (v : ℕ → V) (i : ι) : V :=
  if F.y i = [] then v (F.pos i) else (F.T i).lab (F.y i).dropLast

/-- The prescribed route from the pivot to the prescribed vertex (`levels.md:69` "reached through a
prescribed packet of `k ≤ g+O(1)` steps from the pivot"): `v_i` followed by the tree route of `y`. -/
def LvRows.yR (F : LvRows V d ι) (v : ℕ → V) (i : ι) : List V :=
  v (F.pos i) :: SCCutsPre.route d (F.T i) (F.y i)

variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- **The level-`r` change family** `S_{(i,k)}` (`levels.md:69`), `k : Fin 3`. -/
def rowS (v : ℕ → V) (F : LvRows V d ι) (r : ℕ) (x : ι × Fin 3) (σ : V → Bool) : ℝ :=
  chg3 G d (F.apre v x.1) (F.T x.1) (F.y x.1) (F.pm x.1) r x.2 σ

/-- The nested pair of the change `(i,k)` at level `r` (shallower first). -/
def rowPair (F : LvRows V d ι) (r : ℕ) (x : ι × Fin 3) : Cut V d × Cut V d :=
  match x.2 with
  | 0 => (treeP (F.T x.1) (F.y x.1) (F.pm x.1) r, treeU (F.T x.1) (F.y x.1) r)
  | 1 => (treeU (F.T x.1) (F.y x.1) r, treeU (F.T x.1) (F.y x.1) (r + 1))
  | 2 => (treeP (F.T x.1) (F.y x.1) (F.pm x.1) (r + 1), treeU (F.T x.1) (F.y x.1) (r + 1))

/-- The sign of the change `k` relative to its shallower-first nested pair (`k = 2` is negated). -/
def rowSign (k : Fin 3) : ℝ := if k = 2 then -1 else 1

/-- Every change is `±` the nested change of its pair (**proved**). -/
theorem rowS_eq (v : ℕ → V) (F : LvRows V d ι) (r : ℕ) (x : ι × Fin 3) (σ : V → Bool) :
    rowS G v F r x σ =
      rowSign x.2 * nestS G d (F.apre v x.1) (rowPair F r x).1 (rowPair F r x).2 σ := by
  obtain ⟨i, k⟩ := x
  fin_cases k <;> simp [rowS, rowPair, rowSign, chg3, nestS]

/-- **`A_i(r)`** at the concrete caps (`levels.md:223`; the probe's `Aval` at
`H_i = Geo3.capHi`), with the first retained level `ell` (an interface object of §4.3/§5). -/
def rowA (v : ℕ → V) (Cm : ℕ) (F : LvRows V d ι) (r : ℕ) (ell : ι → (V → Bool) → ℕ) (i : ι)
    (σ : V → Bool) : ℝ :=
  Probe3LEVELS.Aval r F.R (fun j => SC.Phi.Geo3.capHi G v Cm (F.pos j)) ell (rowS G v F r) i σ

/-- **`E_i(r)`** at the concrete caps (`levels.md:224`; the probe's `Eval`). -/
def rowE (v : ℕ → V) (N Cm Cp : ℕ) (F : LvRows V d ι) (r : ℕ) (i : ι) (σ : V → Bool) : ℝ :=
  Probe3LEVELS.Eval r F.R (fun j => SC.Phi.Geo3.capHi G v Cm (F.pos j))
    (fun j => SC.Phi.Geo3.capFi G v Cp N (F.pos j)) (rowS G v F r) i σ

/-- The forecast `t_i(r)` of a row at cap `r` (promoted, at the prescribed vertex). -/
def rowT (v : ℕ → V) (F : LvRows V d ι) (i : ι) (r : ℕ) (σ : V → Bool) : ℝ :=
  fcCut G d (F.apre v i) (treeP (F.T i) (F.y i) (F.pm i) r) σ

end Rows

/-! ## 5. Rates (LEVELS-VERDICT §1.2, §1.3) -/

/-- `c₁ = c_t log d − 3ε` (the individual-row rate of (N9w)). -/
def c1N9 (d : ℕ) (ct ε : ℝ) : ℝ := ct * Real.log d - 3 * ε

/-- `c₂(β) = min(β/(4C₋), c_t) log d − 3ε` (the KL rate of (N9w)). -/
def c2N9 (d : ℕ) (ct : ℝ) (Cm : ℕ) (β ε : ℝ) : ℝ := min (β / (4 * Cm)) ct * Real.log d - 3 * ε

/-- `ε(β) = min(c_t log d/6, β log d/(24C₋))` (LEVELS-VERDICT §1.2). -/
def epsN9 (d : ℕ) (ct : ℝ) (Cm : ℕ) (β : ℝ) : ℝ :=
  min (ct * Real.log d / 6) (β * Real.log d / (24 * Cm))

/-- The (N5) exponent `b₅ = 3 log d` (`levels.md:235`: `b_± = 3 log d/C_±`). -/
def b5N5 (d : ℕ) : ℝ := 3 * Real.log d

/-- **The a-priori bounds** (PARAMS rows 29b, 30a): for `ε ≤ ε(β)`, `c₁ ≥ c_t log d/2` and
`c₂(β) ≥ β log d/(8C₋)` (**proved**). -/
theorem c1N9_apriori {d : ℕ} (hd : 2 ≤ d) {ct ε : ℝ} (hε : ε ≤ ct * Real.log d / 6) :
    ct * Real.log d / 2 ≤ c1N9 d ct ε := by
  unfold c1N9; linarith

theorem c2N9_apriori {d : ℕ} (hd : 2 ≤ d) {ct : ℝ} {Cm : ℕ} (hCm : 1 ≤ Cm) {β ε : ℝ}
    (hβ1 : β ≤ 1) (hct : 1 / 4 ≤ ct) (hε : ε ≤ β * Real.log d / (24 * Cm)) :
    β * Real.log d / (8 * Cm) ≤ c2N9 d ct Cm β ε := by
  unfold c2N9
  have hCm' : (1 : ℝ) ≤ Cm := by exact_mod_cast hCm
  have hlog : 0 < Real.log d := Real.log_pos (by exact_mod_cast (by omega : 1 < d))
  have hmin : min (β / (4 * Cm)) ct = β / (4 * Cm) := by
    apply min_eq_left
    have : β / (4 * Cm) ≤ 1 / 4 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    linarith
  rw [hmin]
  have e : β / (4 * Cm) * Real.log d = 3 * (β * Real.log d / (8 * Cm)) - β * Real.log d / (8 * Cm) := by
    field_simp; ring
  have e2 : β * Real.log d / (24 * Cm) = (β * Real.log d / (8 * Cm)) / 3 := by field_simp; ring
  rw [e2] at hε
  nlinarith

end CritFPTAS.SCLevels
