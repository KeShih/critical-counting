import CritFPTAS.SCClkRowsDefsStmt
import CritFPTAS.AHPivotData

/-!
# SC-SCORES (obligation `scclkhard`): definitions and statement propositions (sorry-free)

Design report: `formalization/reports/SCCLKHARD-design.md`. Sources: `proof/scores.md` ((B9),
(B10)), `paper/parts/scores.tex` (Lemma `score`, Proposition `independent`, (Scompare),
(Sderivative), (redraw), (shift)); the simplification `reports/simplify/SPINCORE-SIMPLIFIED.md`
R-15 ("(B9) only Bernoulli at the nodes") and R-32 (DANSKIN for (B10)); the consumer analysis
`reports/simplify/spincore/G5-interp-v6-static-scores.md` §2.4, §4.6, §5.4.

This module contains **only definitions** (no theorem with `sorry`; the proved lemmas at the end
are faithfulness facts about the definitions).

## §1. Multiaffine functions (generic)

`scores.md` works with `F(u) = E_H ∏_{i∈X} [1 + u_i((1−σ_i)/q − 1)]`, a multiaffine polynomial in the
labels. Everything in (B9)/(B10) uses only multiaffinity, positivity on the cube and the bounds of
(scorebound); so the analytic core is stated for a general multiaffine polynomial
`maEval X c u = Σ_{D ⊆ X} c_D ∏_{i∈D} u_i` with real coefficients `c`:
* `maDer X c A u = ∂_A F(u) = Σ_{D ⊇ A} c_D ∏_{i ∈ D∖A} u_i` (the mixed derivative; proved below:
  `hasDerivAt_maDer`);
* `maT X c A u = ∂_A F(u)/F(u)` (clocks.md §10 `T_D(u)`), `maZ X c u i = z_i(u)` (the score),
  `maZsq = ‖z(u)‖²`;
* `maH X c u i j = (H₂)_{ij} = ∂_i∂_j log F` (`−z_i²` on the diagonal by multiaffinity, scores.md:
  "The diagonal label Hessian entry is `−z_i²` by multiaffinity");
* `cube X` (labels in `[0,1]` on `X`), `maR X c j = r_j = sup_u ‖((H₂)_{ij})_{i≠j}‖₂` (an `sSup`,
  P16 rule 4), `MABounds X c C₀` (positivity and (scorebound) with one constant);
* `indL U` (the zero-one label vector of `U`), `bernW X ū U` (product Bernoulli weight),
  `bernExp X ū g = E g(Y)` for independent Bernoulli labels `Y_j` of means `ū_j`.

## §2. The redraw function `S` of (B9) (generic)

`vmap u h`, `hbox X`, `sObj X c A ρ u h = ρ(f(v)−f(u)) − A‖h‖²/2`, `sFun X c A u = S(u)` (a sum of two
`sSup`s), `IsSMax` (a maximizer), `dS` (the derivative formula (Sderivative) at given maximizers),
`qRedraw` (`Q_j(u)`, (Qredraw)).

## §3. The hard-core instance

`labCoef P l D = E_H[∏_{i∈D} X_i]` with `X_i = (1−σ_i)/q − 1` (the main-line `AH.Xsp`, the same
object as in `AH.Hpoly`), `labF P l u` (the source's `F(u)`, proved equal to `maEval` with these
coefficients: `labF_eq_maEval`), `hcT`, `hcZsq`, the label activities `labAct` (`a_i(u) =
λ_c(1−u_i)/b_i` on `X`, `λ_c` elsewhere, `b_i = 1 + u_i/(d−1)`) and their derivative `labActD`.

## §4. Statement propositions

The target `ScoresStmt` ((B9), consumer form of `interpolation.md` §3) and one proposition per node
(`<Node>Stmt`) so that node proofs may assume other nodes without importing a file with `sorry`.
-/

set_option linter.unusedSectionVars false

noncomputable section

namespace CritFPTAS
namespace SCScores

open Finset

/-! ## §1. Multiaffine functions -/

section ma

variable {ι : Type*} [DecidableEq ι]

/-- The multiaffine polynomial `F(u) = Σ_{D ⊆ X} c_D ∏_{i ∈ D} u_i`. -/
def maEval (X : Finset ι) (c : Finset ι → ℝ) (u : ι → ℝ) : ℝ :=
  ∑ D ∈ X.powerset, c D * ∏ i ∈ D, u i

/-- The mixed derivative `∂_A F(u) = Σ_{A ⊆ D ⊆ X} c_D ∏_{i ∈ D ∖ A} u_i` (`A ⊆ X`; proved to be the
iterated partial derivative in `hasDerivAt_maDer`). -/
def maDer (X : Finset ι) (c : Finset ι → ℝ) (A : Finset ι) (u : ι → ℝ) : ℝ :=
  ∑ D ∈ X.powerset.filter (fun D => A ⊆ D), c D * ∏ i ∈ D \ A, u i

/-- `T_A(u) = ∂_A F(u) / F(u)` (clocks.md §10: "`T_D(u)=∂_D F(u)/F(u)` for distinct coordinates
`D`"). -/
def maT (X : Finset ι) (c : Finset ι → ℝ) (A : Finset ι) (u : ι → ℝ) : ℝ :=
  maDer X c A u / maEval X c u

/-- The score `z_i(u) = ∂_i log F(u)` (clocks.md §10 "`z(u)=∇log F(u)`"; scores.md "`z=∇f`"). -/
def maZ (X : Finset ι) (c : Finset ι → ℝ) (u : ι → ℝ) (i : ι) : ℝ := maT X c {i} u

/-- `‖z(u)‖² = Σ_{i ∈ X} z_i(u)²`. -/
def maZsq (X : Finset ι) (c : Finset ι → ℝ) (u : ι → ℝ) : ℝ := ∑ i ∈ X, maZ X c u i ^ 2

/-- The label Hessian `(H₂)_{ij} = ∂_i∂_j log F`: `T_{ij} − z_iz_j` off the diagonal and `−z_i²` on it
(scores.md "The diagonal label Hessian entry is `−z_i²` by multiaffinity"). -/
def maH (X : Finset ι) (c : Finset ι → ℝ) (u : ι → ℝ) (i j : ι) : ℝ :=
  if i = j then -(maZ X c u i ^ 2) else maT X c {i, j} u - maZ X c u i * maZ X c u j

/-- The real cube: labels in `[0,1]` on `X` (other coordinates are not read). -/
def cube (X : Finset ι) : Set (ι → ℝ) := {u | ∀ i ∈ X, 0 ≤ u i ∧ u i ≤ 1}

/-- `r_j = sup_u ‖((H₂(u))_{ij})_{i ≠ j}‖₂` over the cube (scores.md: "`r_j=sup_u‖((H₂)_{ij})_{i≠j}‖₂`"),
an optimum as a definition (P16 rule 4). -/
def maR (X : Finset ι) (c : Finset ι → ℝ) (j : ι) : ℝ :=
  sSup ((fun u => Real.sqrt (∑ i ∈ X.erase j, maH X c u i j ^ 2)) '' cube X)

/-- **The analytic input of (B9) with one constant** (scores.md: "The required analytic input on
the entire real cube is `‖z‖_∞+‖H₂‖_op ≤ C`"): `F > 0` on the cube, `|z_i| ≤ C₀`, and the absolute
row sums of `H₂` are at most `C₀` (the source proves `‖H₂‖_op ≤ C` from row and column sums: "Use
the row and column sums in its §2"; for the symmetric `H₂` the row sums give the operator bound by
the Schur test). -/
def MABounds (X : Finset ι) (c : Finset ι → ℝ) (C₀ : ℝ) : Prop :=
  (∀ u ∈ cube X, 0 < maEval X c u) ∧ (∀ u ∈ cube X, ∀ i ∈ X, |maZ X c u i| ≤ C₀) ∧
    ∀ u ∈ cube X, ∀ i ∈ X, ∑ j ∈ X, |maH X c u i j| ≤ C₀

/-- The zero-one label vector of `U` (labels one on `U`, zero elsewhere). -/
def indL (U : Finset ι) (i : ι) : ℝ := if i ∈ U then 1 else 0

/-- Product Bernoulli weight of the zero-one labels `indL U` (`U ⊆ X`) when the labels `Y_j`,
`j ∈ X`, are independent Bernoulli with means `ū_j` (scores.md "let `Y_j∈[0,1]` be independent with
means `ū_j`. Some labels may be deterministic"; SPINCORE R-15 "(B9) only Bernoulli"). -/
def bernW (X : Finset ι) (ub : ι → ℝ) (U : Finset ι) : ℝ :=
  (∏ i ∈ U, ub i) * ∏ i ∈ X \ U, (1 - ub i)

/-- `E g(Y)` for independent Bernoulli labels `Y` on `X` with means `ū` (`Y = indL U`). -/
def bernExp (X : Finset ι) (ub : ι → ℝ) (g : Finset ι → ℝ) : ℝ :=
  ∑ U ∈ X.powerset, bernW X ub U * g U

end ma

/-! ## §2. The redraw function `S` -/

section S

variable {ι : Type*} [DecidableEq ι]

/-- `v_i = u_i + (1−u_i)h_{i,+} − u_i h_{i,−}` (scores.md (B9) proof). -/
def vmap (u : ι → ℝ) (h : ι → ℝ × ℝ) : ι → ℝ :=
  fun i => u i + (1 - u i) * (h i).1 - u i * (h i).2

/-- The box `h ∈ [0,1]^{2|X|}` (coordinates off `X` are pinned to zero, so the box is compact). -/
def hbox (X : Finset ι) : Set (ι → ℝ × ℝ) :=
  {h | ∀ i, (i ∈ X → 0 ≤ (h i).1 ∧ (h i).1 ≤ 1 ∧ 0 ≤ (h i).2 ∧ (h i).2 ≤ 1) ∧ (i ∉ X → h i = 0)}

/-- The objective `ρ(f(v) − f(u)) − A‖h‖²/2`, `f = log F`. -/
def sObj (X : Finset ι) (c : Finset ι → ℝ) (A ρ : ℝ) (u : ι → ℝ) (h : ι → ℝ × ℝ) : ℝ :=
  ρ * (Real.log (maEval X c (vmap u h)) - Real.log (maEval X c u)) -
    A / 2 * ∑ i ∈ X, ((h i).1 ^ 2 + (h i).2 ^ 2)

/-- **`S(u) = Σ_{ρ=±1} max_h {ρ(f(v)−f(u)) − A‖h‖²/2}`** (scores.md), the two maxima as `sSup`s. -/
def sFun (X : Finset ι) (c : Finset ι → ℝ) (A : ℝ) (u : ι → ℝ) : ℝ :=
  sSup (sObj X c A 1 u '' hbox X) + sSup (sObj X c A (-1) u '' hbox X)

/-- `h` maximizes the `ρ`-objective at `u` over the box. -/
def IsSMax (X : Finset ι) (c : Finset ι → ℝ) (A ρ : ℝ) (u : ι → ℝ) (h : ι → ℝ × ℝ) : Prop :=
  h ∈ hbox X ∧ ∀ h' ∈ hbox X, sObj X c A ρ u h' ≤ sObj X c A ρ u h

/-- The derivative formula (Sderivative) at the maximizers `hp` (`ρ = 1`) and `hm` (`ρ = −1`):
`∂_j S(u) = Σ_ρ ρ[(1 − h^ρ_{j,+} − h^ρ_{j,−}) z_j(v^ρ) − z_j(u)]`. -/
def dS (X : Finset ι) (c : Finset ι → ℝ) (j : ι) (u : ι → ℝ) (hp hm : ι → ℝ × ℝ) : ℝ :=
  ((1 - (hp j).1 - (hp j).2) * maZ X c (vmap u hp) j - maZ X c u j) -
    ((1 - (hm j).1 - (hm j).2) * maZ X c (vmap u hm) j - maZ X c u j)

/-- `Q_j(u) = r_j + |z_j(u)| + Σ_ρ |z_j(v^ρ)|` (scores.md, (Qredraw)), at the maximizers `hp, hm`. -/
def qRedraw (X : Finset ι) (c : Finset ι → ℝ) (j : ι) (u : ι → ℝ) (hp hm : ι → ℝ × ℝ) : ℝ :=
  maR X c j + |maZ X c u j| + |maZ X c (vmap u hp) j| + |maZ X c (vmap u hm) j|

end S

/-! ## §3. The hard-core instance -/

section hc

variable {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}

/-- The coefficients `c_D = E_H[∏_{i∈D} X_i]`, `X_i = (1−σ_i)/q − 1` (`AH.Xsp`, interpolation.md:17),
`E_H` the hard-core law at `λ_c` on the exterior `H = G[S] − V(P_t)` (vertex set `extV P l`). -/
def labCoef (P : DirectedProblem V d) (l : List V) (D : Finset V) : ℝ :=
  SCClock.hcE P.GS (fun _ => lamc d) (SCClkRows.extV P l)
    (fun J => ∏ i ∈ D, AH.Xsp (d := d) J (some i))

/-- **The source's `F(u)`** (scores.md: "`F(u)=E_H∏_{i∈X}[1+u_i((1−σ_i)/q−1)]`"; clocks.md §10 with
`c = 1/q`). Proved equal to `maEval (exX P l) (labCoef P l)` in `labF_eq_maEval`. -/
def labF (P : DirectedProblem V d) (l : List V) (u : V → ℝ) : ℝ :=
  SCClock.hcE P.GS (fun _ => lamc d) (SCClkRows.extV P l)
    (fun J => ∏ i ∈ SCForest.exX P l, (1 + u i * AH.Xsp (d := d) J (some i)))

/-- `T_D(u) = ∂_D F(u)/F(u)` for the exterior label function. -/
def hcT (P : DirectedProblem V d) (l : List V) (D : Finset V) (u : V → ℝ) : ℝ :=
  maT (SCForest.exX P l) (labCoef P l) D u

/-- `‖z(u)‖²` for the exterior label function. -/
def hcZsq (P : DirectedProblem V d) (l : List V) (u : V → ℝ) : ℝ :=
  maZsq (SCForest.exX P l) (labCoef P l) u

/-- `b(x) = 1 + x/(d−1)` (scores.md "`b_i=1+u_i/(d−1)`"; clocks.md §10 `b_i=1+(c−1)u_i`). -/
def labB (d : ℕ) (x : ℝ) : ℝ := 1 + x / ((d : ℝ) - 1)

/-- **Label activities** (scores.md "`a_i=λ_c(1−u_i)/b_i`"; clocks.md §10 "`a_i(u)=λ_c(1−u_i)/b_i` on
`X` and critical activities elsewhere"). -/
def labAct (P : DirectedProblem V d) (l : List V) (u : V → ℝ) (v : V) : ℝ :=
  if v ∈ SCForest.exX P l then lamc d * (1 - u v) / labB d (u v) else lamc d

/-- `a'(x) = −λ_c c / b(x)²`, `c = 1/q = d/(d−1)`: the derivative of `x ↦ λ_c(1−x)/b(x)`. -/
def labActD (d : ℕ) (x : ℝ) : ℝ := -(lamc d * ((d : ℝ) / ((d : ℝ) - 1))) / labB d x ^ 2

/-- One charge bound for **every** model assignment of covrows at the prefix `l` (the deterministic
form of `CovRowsStmt` at one prefix, with `ZZ = C₂ Z(w)`). -/
def RowsLe (P : DirectedProblem V d) (l : List V) (ZZ : ℝ) : Prop :=
  ∀ mdl : V → Finset V × (V → ℝ), (∀ x, SCClkRows.IsModel P l (mdl x).1 (mdl x).2) →
    SCClkRows.rowsQ P l mdl ≤ ZZ

end hc

/-! ## §4. Statement propositions -/

/-- **TARGET (B9)** (`scores.md` (B9); `interpolation.md` §3 first bullet: "The independent label
estimate (B9) bounds `E exp(δ‖z(Y′)‖²)` by `2e^{C(Z+‖z(Ȳ′)‖²)}` for independent labels in the real
cube of means `Ȳ′`. Fixed coordinates are allowed"). Constants `c, C` and the charge constants
`cZ, C₁` come first; in every problem one charge `Z` (`SCForest.IsCharge`, the path charge of
covrows) works at every bare-live prefix and for every mean vector `ū` in the cube. Labels are
independent Bernoulli with means `ū` (SPINCORE R-15: the consumer uses Bernoulli marks at the
quadrature nodes and fixed exceptional labels, i.e. `ū_j ∈ {0,1}`). -/
def ScoresStmt (d : ℕ) : Prop :=
  ∃ c C cZ C₁ : ℝ, 0 < c ∧ 0 ≤ C ∧ 0 < cZ ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (n : ℕ), P.S.card ≤ n →
      ∀ N : ℕ, ∃ Z : Word d N → ℝ, SCForest.IsCharge d N n cZ C₁ Z ∧
        ∀ (w : Word d N) (t : ℕ) (ht : t ≤ N), P.bareLiveP t (SCGreen.wpre w t ht) →
          ∀ ub : V → ℝ, ub ∈ cube (SCForest.exX P (SCClkRows.preP P w t ht)) →
            bernExp (SCForest.exX P (SCClkRows.preP P w t ht)) ub
                (fun U => Real.exp (c * hcZsq P (SCClkRows.preP P w t ht) (indL U))) ≤
              Real.exp (C * (Z w + hcZsq P (SCClkRows.preP P w t ht) ub))

/-! ### Generic nodes (multiaffine core of (B9)/(B10)) -/

/-- Node `s_max`: existence and uniqueness of the maximizers (scores.md: "By the Hessian bound each
objective is strongly concave, so the maximizing `h^ρ` is unique"), for `A ≥ 2C₀ + 1` (the "fixed
large constant `A`"). -/
def SMaxStmt : Prop :=
  ∀ C₀ A : ℝ, 0 ≤ C₀ → 2 * C₀ + 1 ≤ A →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (X : Finset ι) (c : Finset ι → ℝ), MABounds X c C₀ →
      ∀ u ∈ cube X, ∀ ρ : ℝ, (ρ = 1 ∨ ρ = -1) → ∃! h, IsSMax X c A ρ u h

/-- Node `s_compare` ((Scompare)): "`c‖z(u)‖² ≤ S(u) ≤ C‖z(u)‖²` … Also `‖h^ρ‖ ≤ C‖z(u)‖`". -/
def SCompareStmt : Prop :=
  ∀ C₀ A : ℝ, 0 ≤ C₀ → 2 * C₀ + 1 ≤ A → ∃ cS CS : ℝ, 0 < cS ∧ 0 ≤ CS ∧
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (X : Finset ι) (c : Finset ι → ℝ), MABounds X c C₀ →
      ∀ u ∈ cube X,
        cS * maZsq X c u ≤ sFun X c A u ∧ sFun X c A u ≤ CS * maZsq X c u ∧
        ∀ ρ : ℝ, (ρ = 1 ∨ ρ = -1) → ∀ h, IsSMax X c A ρ u h →
          ∑ i ∈ X, ((h i).1 ^ 2 + (h i).2 ^ 2) ≤ CS * maZsq X c u

/-- Node `s_deriv` ((Sderivative) via DANSKIN, along segments of the cube; the form used by the
redraw interpolation `u(t) = ū + t(Y − ū)`): "Differentiating the maximum gives `∂_jS(u)=…`. The
formula also holds one-sided at the boundary, by comparing the two maxima at the two optimizers
and using continuity from uniqueness." -/
def SDerivStmt : Prop :=
  ∀ C₀ A : ℝ, 0 ≤ C₀ → 2 * C₀ + 1 ≤ A →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (X : Finset ι) (c : Finset ι → ℝ), MABounds X c C₀ →
      ∀ u₀ ∈ cube X, ∀ u₁ ∈ cube X, ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ∀ hp hm : ι → ℝ × ℝ,
        IsSMax X c A 1 (u₀ + t • (u₁ - u₀)) hp → IsSMax X c A (-1) (u₀ + t • (u₁ - u₀)) hm →
          HasDerivWithinAt (fun s : ℝ => sFun X c A (u₀ + s • (u₁ - u₀)))
            (∑ j ∈ X, (u₁ j - u₀ j) * dS X c j (u₀ + t • (u₁ - u₀)) hp hm) (Set.Icc 0 1) t

/-- Node `q_sq` (scores.md: "`Q_j ≤ C`, `Σ_j Q_j² ≤ C(Z+S(u))`. Here we used the Lipschitz bound on
`z`"), with `Σ_j r_j²` in place of `CZ`. -/
def QSqStmt : Prop :=
  ∀ C₀ A : ℝ, 0 ≤ C₀ → 2 * C₀ + 1 ≤ A → ∃ C : ℝ, 0 ≤ C ∧
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (X : Finset ι) (c : Finset ι → ℝ), MABounds X c C₀ →
      ∀ u ∈ cube X, ∀ hp hm : ι → ℝ × ℝ, IsSMax X c A 1 u hp → IsSMax X c A (-1) u hm →
        (∀ j ∈ X, qRedraw X c j u hp hm ≤ C) ∧
          ∑ j ∈ X, qRedraw X c j u hp hm ^ 2 ≤ C * (∑ j ∈ X, maR X c j ^ 2 + sFun X c A u)

/-- Node `b10` (**(B10)**, scores.md: "If `u′` differs only at coordinate `j`, we have
`|S(u′)−S(u)|+|∂_jS(u)| ≤ CQ_j(u)`, `|∂_jS(u′)−∂_jS(u)| ≤ CQ_j(u)²`"), with `∂_jS` the formula
(Sderivative) at the maximizers (unique by `SMaxStmt`). -/
def B10Stmt : Prop :=
  ∀ C₀ A : ℝ, 0 ≤ C₀ → 2 * C₀ + 1 ≤ A → ∃ C : ℝ, 0 ≤ C ∧
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (X : Finset ι) (c : Finset ι → ℝ), MABounds X c C₀ →
      ∀ u ∈ cube X, ∀ j ∈ X, ∀ hp hm : ι → ℝ × ℝ, IsSMax X c A 1 u hp → IsSMax X c A (-1) u hm →
        ∀ s : ℝ, 0 ≤ s → s ≤ 1 → ∀ hp' hm' : ι → ℝ × ℝ,
          IsSMax X c A 1 (Function.update u j s) hp' →
          IsSMax X c A (-1) (Function.update u j s) hm' →
            |sFun X c A (Function.update u j s) - sFun X c A u| + |dS X c j u hp hm| ≤
                C * qRedraw X c j u hp hm ∧
              |dS X c j (Function.update u j s) hp' hm' - dS X c j u hp hm| ≤
                C * qRedraw X c j u hp hm ^ 2

/-- Node `ma_b9` (**(B9), multiaffine core**; scores.md (B9) and its proof "Write `u(t)=ū+t(Y−ū)` …
Integrating the remaining logarithmic derivative proves (B9)"), with `Σ_j r_j²` in place of `CZ`
(the only place `Z` enters: "`Σ_j r_j² ≤ CZ`"). -/
def MAB9Stmt : Prop :=
  ∀ C₀ : ℝ, 0 ≤ C₀ → ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (X : Finset ι) (cf : Finset ι → ℝ), MABounds X cf C₀ →
      ∀ ub ∈ cube X,
        bernExp X ub (fun U => Real.exp (c * maZsq X cf (indL U))) ≤
          Real.exp (C * (∑ j ∈ X, maR X cf j ^ 2 + maZsq X cf ub))

/-! ### Hard-core instance nodes (Lemma `score` of scores.tex) -/

/-- Node `lab_pos`: `F > 0` on the cube. -/
def LabPosStmt (d : ℕ) : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (l : List V),
    ∀ u ∈ cube (SCForest.exX P l), 0 < maEval (SCForest.exX P l) (labCoef P l) u

/-- Node `lab_score` (scores.md: "The activity score is the vacancy probability on the closed
neighborhood and is at most one", whence `‖z‖_∞ ≤ C`). -/
def LabScoreStmt (d : ℕ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (l : List V),
    ∀ u ∈ cube (SCForest.exX P l), ∀ i ∈ SCForest.exX P l,
      |maZ (SCForest.exX P l) (labCoef P l) u i| ≤ C

/-- Node `lab_hess_eq` (scores.md: "the off-diagonal ones are `a'_i a'_j N(i,j)` with the normalized
covariance of clocks"; "All bounds extend by continuity when some sites have zero activity" — here
`ncov` is the rational expression, valid at zero activities). -/
def LabHessEqStmt (d : ℕ) : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (l : List V),
    ∀ u ∈ cube (SCForest.exX P l), ∀ i ∈ SCForest.exX P l, ∀ j ∈ SCForest.exX P l, i ≠ j →
      maH (SCForest.exX P l) (labCoef P l) u i j =
        labActD d (u i) * labActD d (u j) *
          SCClkRows.ncov P.GS (labAct P l u) (SCClkRows.extV P l) i j

/-- Node `lab_hess_row` (scores.md: "Use the row and column sums in its §2", i.e. covsum at the
roots), at every bare-live prefix. -/
def LabHessRowStmt (d : ℕ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (t : ℕ)
    (w : Word d t), P.bareLiveP t w →
      ∀ u ∈ cube (SCForest.exX P (SCGreen.barePath P w)), ∀ i ∈ SCForest.exX P (SCGreen.barePath P w),
        ∑ j ∈ SCForest.exX P (SCGreen.barePath P w),
          |maH (SCForest.exX P (SCGreen.barePath P w)) (labCoef P (SCGreen.barePath P w)) u i j| ≤ C

/-- Node `lab_rj` (scores.md: "the squared-row estimates in §5"; scores.tex: "Theorem covrows with a
separate model for each `j` for the last estimate"): `Σ_j r_j² ≤ C·ZZ` whenever `ZZ` bounds covrows
for every model assignment at the prefix. -/
def LabRjStmt (d : ℕ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (l : List V)
    (ZZ : ℝ), RowsLe P l ZZ →
      ∑ j ∈ SCForest.exX P l, maR (SCForest.exX P l) (labCoef P l) j ^ 2 ≤ C * ZZ

/-! ## Faithfulness lemmas (proved) -/

section facts

variable {ι : Type*} [DecidableEq ι]

/-- `∂_∅ F = F`. -/
theorem maDer_empty (X : Finset ι) (c : Finset ι → ℝ) (u : ι → ℝ) :
    maDer X c ∅ u = maEval X c u := by
  unfold maDer maEval
  rw [Finset.filter_true_of_mem (fun D _ => Finset.empty_subset D)]
  simp

/-- **`maDer` is the mixed partial derivative**: for `i ∈ X ∖ A`, `t ↦ ∂_A F(u[i ↦ t])` has
derivative `∂_{A ∪ {i}} F(u)` (it is affine in `t`). -/
theorem hasDerivAt_maDer (X : Finset ι) (c : Finset ι → ℝ) (A : Finset ι) (u : ι → ℝ) {i : ι}
    (hiA : i ∉ A) (t : ℝ) :
    HasDerivAt (fun s => maDer X c A (Function.update u i s)) (maDer X c (insert i A) u) t := by
  classical
  set F0 : ℝ := ∑ D ∈ (X.powerset.filter (fun D => A ⊆ D)).filter (fun D => i ∉ D),
      c D * ∏ j ∈ D \ A, u j with hF0
  have key : ∀ s : ℝ, maDer X c A (Function.update u i s) = F0 + s * maDer X c (insert i A) u := by
    intro s
    unfold maDer
    rw [← Finset.sum_filter_add_sum_filter_not (X.powerset.filter (fun D => A ⊆ D))
      (fun D => i ∉ D)]
    congr 1
    · refine Finset.sum_congr rfl fun D hD => ?_
      have hiD : i ∉ D := (Finset.mem_filter.1 hD).2
      congr 1
      refine Finset.prod_congr rfl fun j hj => ?_
      have hji : j ≠ i := fun h => hiD (h ▸ (Finset.mem_sdiff.1 hj).1)
      simp [Function.update_of_ne hji]
    · rw [Finset.mul_sum]
      have hfilt : (X.powerset.filter (fun D => A ⊆ D)).filter (fun D => ¬ i ∉ D) =
          X.powerset.filter (fun D => insert i A ⊆ D) := by
        ext D
        simp only [Finset.mem_filter, Finset.mem_powerset, not_not, Finset.insert_subset_iff]
        tauto
      rw [hfilt]
      refine Finset.sum_congr rfl fun D hD => ?_
      have hiD : i ∈ D := Finset.insert_subset_iff.1 (Finset.mem_filter.1 hD).2 |>.1
      have hiDA : i ∈ D \ A := Finset.mem_sdiff.2 ⟨hiD, hiA⟩
      rw [← Finset.mul_prod_erase (D \ A) _ hiDA]
      have hset : (D \ A).erase i = D \ insert i A := by
        ext j
        simp only [Finset.mem_erase, Finset.mem_sdiff, Finset.mem_insert]
        tauto
      rw [hset, Function.update_self]
      have hprod : ∏ j ∈ D \ insert i A, Function.update u i s j = ∏ j ∈ D \ insert i A, u j := by
        refine Finset.prod_congr rfl fun j hj => ?_
        have hji : j ≠ i := fun h => (Finset.mem_sdiff.1 hj).2 (h ▸ Finset.mem_insert_self i A)
        simp [Function.update_of_ne hji]
      rw [hprod]
      ring
  have hfun : (fun s => maDer X c A (Function.update u i s)) =
      fun s => F0 + s * maDer X c (insert i A) u := funext key
  rw [hfun]
  simpa using ((hasDerivAt_id t).mul_const (maDer X c (insert i A) u)).const_add F0

end facts

section hcfacts

variable {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}

/-- **Faithfulness of the coefficient form**: the source's `F(u) = E_H∏_{i∈X}(1 + u_iX_i)` equals
the multiaffine polynomial with coefficients `c_D = E_H[∏_{i∈D}X_i]` (expand the product). -/
theorem labF_eq_maEval (P : DirectedProblem V d) (l : List V) (u : V → ℝ) :
    labF P l u = maEval (SCForest.exX P l) (labCoef P l) u := by
  unfold labF maEval labCoef SCClock.hcE
  simp_rw [Finset.prod_one_add, Finset.prod_mul_distrib, Finset.mul_sum, Finset.sum_div]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun D _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun J _ => ?_
  ring

end hcfacts

end SCScores
end CritFPTAS
