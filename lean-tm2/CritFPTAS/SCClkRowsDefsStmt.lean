import CritFPTAS.SCClkRowsDefs

/-!
# CLOCKS-ROWS (obligation `scclkrows`): statement propositions and v1 definitions (sorry-free)

Design report: `formalization/reports/SCCLKROWS-design.md` (§10 statement review v1, §11 the
parallel proving plan). This module contains **only definitions** (no theorem, no `sorry`):

* the five named **target statements** `CostBallStmt`, `RootCostStmt`, `CovRowsStmt`, `CovSumStmt`,
  `RowStmt` and the **interface statement** `OpCovStmt`, moved verbatim (bodies unchanged; v1 changes
  only in the docstrings of `CovRowsStmt` (review P5) and `OpCovStmt` (review P4)) from the round-0
  skeleton `SCClkRowsNodes.lean`, so that node proof files can use them without importing a file
  that contains `sorry`;
* the v1 definitions `intRow` (the fixed-length rows of interior weights, review P1) and `Tlim`
  (the `liminf` of the discrete majorants applied to a function, for the ROW split, review P2), and
  the discrete row statement `RowDiscStmt` (ROW at a fixed grid, review P2);
* one proposition `<Node>Stmt` per frozen node that another node's proof may assume (`may_assume`,
  report §11.3). Each body is the frozen conclusion of that node (`SCClkRowsNodes.lean`), with the
  node's own binders other than `d` (and `hd`, `hop`) quantified in the same order; the assembly
  test checks every one of them by `exact`.
-/

set_option linter.unusedSectionVars false

noncomputable section

namespace CritFPTAS
namespace SCClkRows

open Finset SimpleGraph

/-! ## The named target statements (moved verbatim from the round-0 skeleton) -/

/-- **Cost norm on a fixed neighbourhood** (clocks.md §1: "Then `‖f(v_j)‖_* ≤ C‖f‖_G`, also for the
sum on a fixed neighborhood with constants depending on its radius"). -/
def CostBallStmt (d : ℕ) : Prop :=
  ∀ r : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d)
    (f : V → ℝ), (∀ y, 0 ≤ f y) → ∀ K : ℝ, PotLe P.GS d f K →
      UnifRem P.bareLiveP (curVal P (ballSum P.GS f r)) (C * K)

/-- **(C4), fixed exterior, one charge for all lengths** (clocks.md (C4) "For fixed exteriors a
single `Z` works for all lengths"; exterior.tex Lemma `rootcost`, (rootfailure), (rootcontact),
(rootlag) "There is one path cost `Z ≥ 1` such that for all integers `w, l ≥ 0`"). The charge is in
the sense of `SCForest.IsCharge` (`E_bare e^{cZ} ≤ (2n+2)^C`), on the stopped path at horizon `N`,
bounding the three left sides at every bare-live prefix; (rootlag) holds for every assignment
`k(i)` of roots to incident pivots. -/
def RootCostStmt (d : ℕ) : Prop :=
  ∃ c C₁ C₂ : ℝ, 0 < c ∧ 0 ≤ C₂ ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (n : ℕ), P.S.card ≤ n →
      ∀ N : ℕ, ∃ Z : Word d N → ℝ, SCForest.IsCharge d N n c C₁ Z ∧
        ∀ (w : Word d N) (t : ℕ) (ht : t ≤ N), P.bareLiveP t (SCGreen.wpre w t ht) →
          (∀ a h : ℕ, rootFail P (preP P w t ht) a h ≤
              C₂ * ((a : ℝ) + 1) * ((h : ℝ) + 1) * Z w) ∧
          (∀ a h : ℕ, rootContact P (preP P w t ht) a h ≤
              C₂ * ((a : ℝ) + h + 2) ^ 2 * Z w) ∧
          (∀ asg : V → V,
              SCForest.IsAssignment P.GS (preP P w t ht).toFinset (SCForest.exX P (preP P w t ht))
                asg →
            ∀ h : ℕ, rootLag P (preP P w t ht) asg h ≤ C₂ * Z w)

/-- **covrows** (clocks.md §1 first bullet, proved in §§3–5; exterior.tex Theorem `covrows`):
"There is a path cost `Z = Z(P)` such that `Σ_{i∈X} Σ_{x∈B_i} sup Σ_{j∈X∖{i}, y∈B_j, y≠x}
|N(x,y)|² ≤ CZ`. The supremum permits all induced subgraphs and all the activities above … with a
common model for the inner sum. Each source may make its own choice." The supremum is realized as
"for every model assignment `mdl : V → (T, b)`" (no `sSup`); activities in `[0, λ_c]` (no raise,
R-2). **v1 wording (review P5):** this form is *not* literally equivalent to the source's supremum
per pair `(i, x)`: here the model depends on the source `x` only. It implies the per-`(i, x)` form up
to the factor `d+2` (each `x` lies in at most `d+2` of the `B_i`), and models depending on
`(i, U, x)` with `U ⊆ B_i` (CLOCKS-HARD, hard.tex: "The measure here is the same for all targets `y`
with `i,U,x` fixed") reduce to at most `(d+2)·2^{d+2}` applications by nonnegativity; this
reduction is proved in the consumer check (`Check.hard_rows_slots`, report §10.4). -/
def CovRowsStmt (d : ℕ) : Prop :=
  ∃ c C₁ C₂ : ℝ, 0 < c ∧ 0 ≤ C₂ ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (n : ℕ), P.S.card ≤ n →
      ∀ N : ℕ, ∃ Z : Word d N → ℝ, SCForest.IsCharge d N n c C₁ Z ∧
        ∀ (w : Word d N) (t : ℕ) (ht : t ≤ N), P.bareLiveP t (SCGreen.wpre w t ht) →
          ∀ mdl : V → Finset V × (V → ℝ),
            (∀ x, IsModel P (preP P w t ht) (mdl x).1 (mdl x).2) →
              rowsQ P (preP P w t ht) mdl ≤ C₂ * Z w

/-- **covsum** (clocks.md §2 "For later use, the absolute normalized off-diagonal covariance on a
fixed neighborhood of `X` has bounded row and column sums"; exterior.tex Lemma `covsum`:
"`sup_{x∈H} Σ_{y∈𝓑_a, y≠x} |N(x,y)| ≤ C_a`. The bound holds also in the other direction"),
uniformly over the models of covrows, at every bare-live prefix. -/
def CovSumStmt (d : ℕ) : Prop :=
  ∀ a : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d)
    (t : ℕ) (u : Word d t), P.bareLiveP t u → ∀ (T : Finset V) (b : V → ℝ),
      IsModel P (SCGreen.barePath P u) T b →
        (∀ x : V, ∑ y ∈ (ballX P (SCGreen.barePath P u) a).erase x, |ncov P.GS b T x y| ≤ C) ∧
        (∀ y : V, ∑ x ∈ (ballX P (SCGreen.barePath P u) a).erase y, |ncov P.GS b T x y| ≤ C)

/-- **The row lemma** (ROW; clocks.md §5 and observing.tex §`clockrest`, the deterministic bound per
source before the supremum over models: "This gives a deterministic bound for each source before
taking a supremum over models" and "These estimates hold with a single deterministic upper bound
per source, uniform over the model and extending to zero activities by continuity of (normcov)").
For fixed parameters `0 < α < 1/2`, `0 < δ ≤ 1`, `C_q`, `A`, `M`: the large-row cost
`W = Wlim = liminf_j 𝖳_j V'` (clocks.md (C13) `𝖳V'`) is nonnegative, has `‖W‖_G ≤ C_W` and is
approximable by cycles, and for every model on the exterior, every source `v ∈ 𝓑_1` and every
target set `U ⊆ 𝓑_1 ∖ {v}`:
`Σ_{x∈U} N(v,x)² ≤ C W(v) + C Σ_r r^{-8} Σ_{x∈U} G^H_{≤10r}(v,x)` (dyadic `r = 2^k`; scales with
`10r ≥ |V|` only repeat `G^H`, so `k ≤ |V|` loses only a constant). -/
def RowStmt (d : ℕ) : Prop :=
  ∃ α δ Cq A M C CW : ℝ, 0 < α ∧ α < 1 / 2 ∧ 0 < δ ∧ δ ≤ 1 ∧ 0 ≤ Cq ∧ 0 < A ∧ 0 < M ∧ 0 ≤ C ∧
    (∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) →
        (∀ x, 0 ≤ Wlim G d α δ Cq A M x) ∧ PotLe G d (Wlim G d α δ Cq A M) CW) ∧
    ApproxCyc d (fun _V _ _ G _ (_ : Unit) => Wlim G d α δ Cq A M) ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (t : ℕ) (u : Word d t),
      P.bareLiveP t u → ∀ (T : Finset V) (b : V → ℝ), IsModel P (SCGreen.barePath P u) T b →
        ∀ v ∈ ballX P (SCGreen.barePath P u) 1,
          ∀ U ⊆ (ballX P (SCGreen.barePath P u) 1).erase v,
            ∑ x ∈ U, ncov P.GS b T v x ^ 2 ≤
              C * Wlim P.GS d α δ Cq A M v +
                C * ∑ k ∈ range (Fintype.card V + 1), (((2 : ℝ) ^ k)⁻¹) ^ 8 *
                  ∑ x ∈ U, SCGreen.greenLe (SCForest.exH P (SCGreen.barePath P u)) d (10 * 2 ^ k) v x

/-- **INTERFACE (ORDERED-PATH, workstream `sngen`).** The statement of `SCGen.op_cov`, copied from
the frozen `frozen/sngen/SCGenOrdPath.lean`. **v1 citation (review P4):** the current frozen file
is sngen **v1**, sha256 `4c4e35681a777ac32b2455ba6a3bed1148f9ae6f89c7c234e6f404aa06fbd5fb`
(frozen 13:12; v0 sha256 `0996449605aff3cc011611b5315c66f5fa1fc9bb3ca1a0ffeb43fd67055def2f` is in
`frozen/sngen-v0/`); `op_cov` and every definition it uses are byte-identical in v0, the pre-v1
module `f1ee707e…` and v1. Closed over its section variables at `K = ℝ`, `V : Type`:
"`theorem op_cov (b : V → K) {ord : Finset V → V → List V} (hord : IsSlotOrder G ord)
{T : Finset V} {i : V} (hi : i ∈ T) (j : V) (hZ : ∀ R ⊆ T, Zf G b R ≠ 0) :
covf G b T i j = varf G b T i * ((opaths ord T i j).map (opathW G b)).sum`".
The nodes `covpoint`, `covsum_row`, `row_disc` and `covrow_le` take it as a hypothesis (interface
rule (ii)); the targets discharge it with the proved `SCGen.op_cov` (`opCov_holds` in
`SCClkRows.lean`). -/
def OpCovStmt : Prop :=
  ∀ {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] (b : V → ℝ)
    {ord : Finset V → V → List V} (_hord : SCGen.IsSlotOrder G ord) {T : Finset V} {i : V}
    (_hi : i ∈ T) (j : V) (_hZ : ∀ R ⊆ T, SCGen.Zf G b R ≠ 0),
    SCGen.covf G b T i j = SCGen.varf G b T i * ((SCGen.opaths ord T i j).map (SCGen.opathW G b)).sum

/-! ## v1 definitions -/

section v1defs

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ)

/-- **The fixed-length row of interior weights** (review P1; clocks.md §4 "For each fixed length
the rows with weights `W` have the squared action bound and the two operator estimates of §2, with
the additional decay `C e^{-ctm}`"; (C10) "`W` is `d^{-m}` times the product of `d p_j` over
interior cavity sites only"): `IW_l(x,z) = Σ_{Γ : x → z, |Γ| = l} intW(Γ)` over the descent paths of
the configuration `κ`, at the discounted activities `b e^{-τ}`. -/
def intRow (κ : DescCfg V) (x : V) (l : ℕ) (z : V) : ℝ :=
  (((SCGen.opaths κ.ord κ.T x z).filter (fun Γ => Γ.length = l)).map
    (intW G d (bDisc κ.b κ.τ))).sum

/-- **`liminf_j 𝖳_j f`** (review P2, the ROW split): the pointwise `liminf` of the discrete
majorants `𝖳_{j+1}` (`Tj`) applied to a vertex function `f`. `Wlim G d α δ Cq A M` is
`Tlim G d α δ Cq (V'fun G d A M)` by definition (`N.wlim_eq_tlim`). -/
def Tlim (α δ Cq : ℝ) (f : V → ℝ) (x : V) : ℝ :=
  Filter.liminf (fun j : ℕ => ∑ y, Tj G d α δ Cq (j + 1) x y * f y) Filter.atTop

end v1defs

/-- **The row lemma on a fixed grid** (ROW-DISC; review P2, the first split of ROW): clocks.md §§4–5
on the discrete clocks with `j+1` steps of size `ε_{j+1}` up to time `δ` (CLOCK-DISCRETE), at a
model with **positive** activities on `T` ("Delete zero-activity vertices first, and write
`Λ = diag(a_x)` for the positive initial activities"): for one fixed admissible tuple
`α, δ, C_q, A, M` (with the (C11) properties of `V'` at `A, M`, so that `covrow_le` can pass to
`W`), every source `v ∈ 𝓑_1` and target set `U ⊆ 𝓑_1 ∖ {v}`,
`Σ_{x∈U} N(v,x)² ≤ C (𝖳_{j+1}V')(v) + C Σ_r r^{-8} Σ_{x∈U} G^H_{≤10r}(v,x) + C_n/(j+1)`,
where `C_n` depends on the instance but not on `j` (the `O_n(ε)` remainder of the discrete (C9),
`SCClock.C9.c9_sum_le`; the limit `j → ∞` is `covrow_le`'s). Source: clocks.md §5 "Split only the
source of the long product in (C9). At a row `v` the part with the large source has squared row norm
on `𝓑` bounded by `C(TV')(v)` … the total squared norm of the remaining entries of row `v` on a
target set `U ⊂ 𝓑∖{v}` is at most `C Σ_r r^{-8} Σ_{x∈U} G^H_{≤10r}(v,x)`". -/
def RowDiscStmt (d : ℕ) : Prop :=
  ∃ α δ Cq A M C : ℝ, 0 < α ∧ α < 1 / 2 ∧ 0 < δ ∧ δ ≤ 1 ∧ 0 ≤ Cq ∧ 0 < A ∧ 0 < M ∧ 0 ≤ C ∧
    (∃ CJ : ℝ, ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) → (∀ x, 0 ≤ V'fun G d A M x) ∧ PotLe G d (V'fun G d A M) CJ) ∧
    ApproxCyc d (fun _V _ _ G _ (_ : Unit) => V'fun G d A M) ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (t : ℕ) (u : Word d t),
      P.bareLiveP t u → ∀ (T : Finset V) (b : V → ℝ), IsModel P (SCGreen.barePath P u) T b →
        (∀ x ∈ T, 0 < b x) →
        ∀ v ∈ ballX P (SCGreen.barePath P u) 1,
          ∀ U ⊆ (ballX P (SCGreen.barePath P u) 1).erase v,
            ∃ Cn : ℝ, ∀ j : ℕ,
              ∑ x ∈ U, ncov P.GS b T v x ^ 2 ≤
                C * TV' P.GS d α δ Cq A M (j + 1) v +
                  C * ∑ k ∈ range (Fintype.card V + 1), (((2 : ℝ) ^ k)⁻¹) ^ 8 *
                    ∑ x ∈ U, SCGreen.greenLe (SCForest.exH P (SCGreen.barePath P u)) d (10 * 2 ^ k)
                      v x +
                  Cn / ((j : ℝ) + 1)

/-! ## Node statements as propositions (for `may_assume`; bodies = frozen conclusions) -/

/-- `N.costNorm_pot` at `V : Type`. -/
def CostPotStmt (d : ℕ) : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (f : V → ℝ),
    (∀ y, 0 ≤ f y) → ∀ {K : ℝ}, PotLe P.GS d f K → UnifRem P.bareLiveP (curVal P f) K

/-- `N.charge_union` (review P7). -/
def ChargeUnionStmt (d : ℕ) : Prop :=
  ∀ {M C₀ : ℝ}, 0 < M → 0 ≤ C₀ →
    ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (n N : ℕ) (ι : Type)
      [Fintype ι], (Fintype.card ι : ℝ) ≤ (2 * (n : ℝ) + 2) ^ C₀ →
      ∀ a : ι → Fn d, (∀ i t w, 0 ≤ a i t w) → (∀ i, UnifRem P.bareLiveP (a i) M) →
        ∃ Z : Word d N → ℝ,
          SCForest.IsCharge d N n (1 / (2 * M)) (C₀ + (1 + 1 / (2 * M * Real.log 2))) Z ∧
          ∀ i w, 1 + cumSum P.bareLiveP (a i) N w ≤ Z w

/-- `N.bFail_le`. -/
def BFailStmt (d : ℕ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) → ∀ (h : ℕ) (x : V),
        bFail G d h x ≤
          C * ∑ y, SCGreen.greenLe G d h x y * (SCGreen.missFrac G d y + cycleSum G d y)

/-- `N.qs_bddAbove` at `V : Type` (`1 ≤ d` as a premise). -/
def QsBddStmt (d : ℕ) : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    1 ≤ d → ∀ (x : V) (s : ℕ),
      BddAbove ((fun κ : DescCfg V => blockSq G d κ x s) '' {κ | κ.Valid G d x})

/-- `N.mrow_sq_le`. -/
def MrowSqStmt (d : ℕ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) → ∀ (κ : DescCfg V) (x : V), κ.Valid G d x →
        ∀ (l : ℕ) (f : V → ℝ),
          (∑ z, Mrow G d κ.b κ.τ κ.ord κ.T x l z * f z) ^ 2 ≤
            C * ∑ z, Walks.greenLen G d l x z * f z ^ 2

/-- `N.intW_sq_le` (review P1). -/
def IntWSqStmt (d : ℕ) : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) → ∀ (κ : DescCfg V) (x : V), κ.Valid G d x →
        ∀ (l : ℕ) (f : V → ℝ),
          (∑ z, intRow G d κ x l z * f z) ^ 2 ≤
            C * Real.exp (-(c * min κ.τ 1 * l)) * ∑ z, Walks.greenLen G d l x z * f z ^ 2

/-- `N.mrow_allLen`. -/
def MrowAllLenStmt (d : ℕ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) → ∀ (κ : DescCfg V) (x : V), κ.Valid G d x →
        ∑ z, (∑ l ∈ range (Fintype.card V), Mrow G d κ.b κ.τ κ.ord κ.T x l z) ^ 2 ≤ C

/-- `N.firstHolder`. -/
def FirstHolderStmt (d : ℕ) : Prop :=
  ∃ β C : ℝ, 1 / 2 < β ∧ β ≤ 1 ∧ 0 ≤ C ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) → ∀ (κ : DescCfg V) (x : V), κ.Valid G d x → ∀ D : Finset V,
        firstHitW G d κ.b κ.τ κ.ord κ.T x D ≤
          C * min 1 ((∑ y ∈ D, Walks.greenFn (restr G κ.T) d x y) ^ β)

/-- `N.covpoint` (after `hop`). -/
def CovPointStmt (d : ℕ) : Prop :=
  ∃ β C : ℝ, 1 / 2 < β ∧ β ≤ 1 ∧ 0 ≤ C ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) → ∀ (b : V → ℝ), (∀ v, 0 ≤ b v ∧ b v ≤ lamc d) →
        ∀ T : Finset V,
          (∀ x y : V, |ncov G b T x y| ≤ C * min 1 (Walks.greenFn (restr G T) d x y ^ β)) ∧
          (∀ x : V, ∑ y ∈ univ.erase x, ncov G b T x y ^ 2 ≤ C)

/-- `N.descMass_ball` (all radii `a`). -/
def DescMassStmt (d : ℕ) : Prop :=
  ∀ a : ℕ, ∃ C : ℝ, 0 ≤ C ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (t : ℕ) (u : Word d t),
      P.bareLiveP t u → ∀ (T : Finset V) (b : V → ℝ), IsModel P (SCGreen.barePath P u) T b →
        ∀ ord : Finset V → V → List V, SCGen.IsSlotOrder P.GS ord → ∀ x ∈ T,
          ∑ z ∈ ballX P (SCGreen.barePath P u) a, angMass P.GS d b ord T x z ≤ C

/-- `N.covsum_row` (after `hop`, all radii `a`). -/
def CovSumRowStmt (d : ℕ) : Prop :=
  ∀ a : ℕ, ∃ C : ℝ, 0 ≤ C ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (t : ℕ) (u : Word d t),
      P.bareLiveP t u → ∀ (T : Finset V) (b : V → ℝ), IsModel P (SCGreen.barePath P u) T b →
        ∀ x : V, ∑ y ∈ (ballX P (SCGreen.barePath P u) a).erase x, |ncov P.GS b T x y| ≤ C

/-- `N.c7`. -/
def C7Stmt (d : ℕ) : Prop :=
  ∃ η C : ℝ, 0 < η ∧ 0 ≤ C ∧ ∀ B : ℝ, 1 ≤ B →
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) → ∀ k : ℕ, 2 ≤ k → ∀ x : V,
        qs G d (2 ^ k) x ≤ C * B ^ 2 * us G d (2 ^ k) x +
          C * B ^ (-η) * ∑ y, Ps G d (2 ^ k) x y * qs G d (2 ^ (k - 2)) y

/-- `N.c8`. -/
def C8Stmt (d : ℕ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) → ∀ x : V,
        (∀ k : ℕ, 2 ≤ k → uId G d (2 ^ k) x ≤ C * ((d : ℝ)⁻¹) ^ (2 ^ k / 2)) ∧
        ∑ k ∈ Ico 2 (Fintype.card V + 2), (us G d (2 ^ k) x - uId G d (2 ^ k) x) ≤
          C * ∑ m ∈ range (Fintype.card V), ((d : ℝ)⁻¹) ^ m *
            ∑ y, Walks.greenLen G d m x y * cycleSum G d y

/-- `N.gPs_le`. -/
def GPsStmt (d : ℕ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) → ∀ (k : ℕ) (x z : V),
        ∑ y, Walks.greenFn G d x y * Ps G d (2 ^ k) y z ≤ C * Walks.greenFn G d x z

/-- `N.c6` (all `A > 0`). -/
def C6Stmt (d : ℕ) : Prop :=
  ∀ A : ℝ, 0 < A → ∃ M C : ℝ, 0 < M ∧ 0 ≤ C ∧
    (∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) → (∀ x, 0 ≤ Vfun G d A M x) ∧ PotLe G d (Vfun G d A M) C) ∧
    ApproxCyc d (fun _V _ _ G _ (_ : Unit) => Vfun G d A M)

/-- `N.c11`. -/
def C11Stmt (d : ℕ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ J : ℝ, 0 < J →
    ∃ A M C CJ : ℝ, 0 < A ∧ 0 < M ∧ 0 ≤ C ∧ 0 ≤ CJ ∧
      (∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        (∀ v, G.degree v ≤ d + 1) → (∀ x, 0 ≤ V'fun G d A M x) ∧ PotLe G d (V'fun G d A M) CJ) ∧
      ApproxCyc d (fun _V _ _ G _ (_ : Unit) => V'fun G d A M) ∧
      ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        (∀ v, G.degree v ≤ d + 1) → ∀ (κ : DescCfg V) (x : V), κ.Valid G d x → ∀ k : ℕ,
          blockInt G d κ x k ≤
            if IsLargeRow G d A M k x then
              C * Real.exp (-(c * min κ.τ 1 * 2 ^ k)) * 2 ^ k * V'r G d A M k x
            else CJ * Real.exp (-(c * min κ.τ 1 * 2 ^ k)) * ((2 : ℝ) ^ k) ^ (-(2 * J))

/-- `N.c12_GT` (all admissible `α, δ, C_q`). -/
def C12GTStmt (d : ℕ) : Prop :=
  ∀ {α δ Cq : ℝ}, 0 < α → α < 1 / 2 → 0 < δ → δ ≤ 1 → 0 ≤ Cq → ∃ C : ℝ, 0 ≤ C ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) → ∀ j : ℕ, 0 < j →
        (∀ x z, 0 ≤ Tj G d α δ Cq j x z) ∧
        ∀ x z, ∑ y, Walks.greenFn G d x y * Tj G d α δ Cq j y z ≤ C * Walks.greenFn G d x z

/-- `N.c12_approx` (v1 form, review P6; all admissible `α, δ, C_q`). -/
def C12ApproxStmt (d : ℕ) : Prop :=
  ∀ {α δ Cq : ℝ}, 0 < α → α < 1 / 2 → 0 < δ → δ ≤ 1 → 0 ≤ Cq →
    ∀ (f : ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      Unit → V → ℝ),
    (∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) → ∀ x : V, 0 ≤ f V G () x) →
    ApproxCyc d f →
    ApproxCyc d (fun V _ _ G _ (j : ℕ) x => ∑ y, Tj G d α δ Cq (j + 1) x y * f V G () y)

/-- `N.c12_act` at `V : Type` (the ordered-product Cauchy–Schwarz on nonnegative majorants). -/
def C12ActStmt (d : ℕ) : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {α δ Cq : ℝ}, 0 ≤ Cq → 0 < δ → ∀ {j : ℕ}, 0 < j → ∀ (At : ℕ → Matrix V V ℝ),
    (∀ k x y, 0 ≤ At k x y) →
    (∀ k, k < j → ∀ (g : V → ℝ) (x : V),
      (∑ y, At k x y * g y) ^ 2 ≤ ∑ y, Qu G d α Cq (((k : ℝ) + 1) * δ / j) x y * g y ^ 2) →
    ∀ m : ℕ, m ≤ j → ∀ (f : V → ℝ) (x : V),
      (∑ y, ((List.range m).map (fun k => (1 : Matrix V V ℝ) + epsJ δ j • At k)).prod x y * f y) ^ 2
        ≤ ∑ y, Tj G d α δ Cq j x y * f y ^ 2

/-- `N.dyadic_cs` (no graph data). -/
def DyadicCSStmt : Prop :=
  ∀ {J D₀ p C : ℝ}, 0 < p → p < 2 → D₀ + 10 < J * (2 - p) → 0 ≤ C →
    ∃ C' : ℝ, 0 ≤ C' ∧ ∀ (n : ℕ) (D g : ℕ → ℝ), (∀ k, 0 ≤ D k) → (∀ k, 0 ≤ g k) →
      (∀ k, D k ≤ C * ((2 : ℝ) ^ k) ^ (-J)) → (∀ k, D k ^ p ≤ C * ((2 : ℝ) ^ k) ^ D₀ * g k) →
        (∑ k ∈ range n, D k) ^ 2 ≤ C' * ∑ k ∈ range n, (((2 : ℝ) ^ k)⁻¹) ^ 8 * g k

/-- `N.tlim_pot` (all admissible `α, δ, C_q`). -/
def TlimPotStmt (d : ℕ) : Prop :=
  ∀ {α δ Cq : ℝ}, 0 < α → α < 1 / 2 → 0 < δ → δ ≤ 1 → 0 ≤ Cq → ∃ C : ℝ, 0 ≤ C ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) → ∀ f : V → ℝ, (∀ y, 0 ≤ f y) → ∀ K : ℝ, PotLe G d f K →
        (∀ (j : ℕ) (x : V), 0 ≤ ∑ y, Tj G d α δ Cq (j + 1) x y * f y ∧
            ∑ y, Tj G d α δ Cq (j + 1) x y * f y ≤ C * K) ∧
        (∀ x, 0 ≤ Tlim G d α δ Cq f x) ∧ PotLe G d (Tlim G d α δ Cq f) (C * K)

/-- `N.tlim_approx` (all admissible `α, δ, C_q`). -/
def TlimApproxStmt (d : ℕ) : Prop :=
  ∀ {α δ Cq : ℝ}, 0 < α → α < 1 / 2 → 0 < δ → δ ≤ 1 → 0 ≤ Cq →
    ∀ (f : ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      Unit → V → ℝ),
    (∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) → ∀ x : V, 0 ≤ f V G () x) →
    ApproxCyc d f →
    ApproxCyc d (fun V _ _ G _ (_ : Unit) => Tlim G d α δ Cq (f V G ()))

/-- `N.row_cont` at `V : Type`. -/
def RowContStmt (d : ℕ) : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (T U : Finset V) (v : V) (R : ℝ) {b : V → ℝ}, (∀ x, 0 ≤ b x ∧ b x ≤ lamc d) →
    (∀ b' : V → ℝ, (∀ x, 0 ≤ b' x ∧ b' x ≤ lamc d) → (∀ x ∈ T, 0 < b' x) →
      ∑ x ∈ U, ncov G b' T v x ^ 2 ≤ R) →
    ∑ x ∈ U, ncov G b T v x ^ 2 ≤ R

end SCClkRows
end CritFPTAS
