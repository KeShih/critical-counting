import CritFPTAS.SCClkRowsRd

/-!
# CLOCKS-SIB (obligation `scclksib`): definitions and statement propositions (all sorry-free)

Design report: `formalization/reports/SCCLKSIB-design.md`. Sources: `proof/clocks.md` §§6–9 and §11
((C3), (C17)–(C35), (C40)), in the cleaned-up form of `paper/parts/exterior.tex` (Theorem
`covpair`: (star), (pair)) and `paper/parts/pathpairs.tex` (Lemma `pairmajor`, Lemma
`neighborcharge`: (neighbormoment), (neighbordamp)). Node definitions:
`reports/simplify/phase0/CORRECTED-DAG.md` §2.4 CLOCKS-SIB; `reports/simplify/SPINCORE-SIMPLIFIED.md`
M-1 (**EXPORT-SIB**: (C3) and (C40) from one sibling-pair theorem along the bare path, "in the two
norms"), M-2 ((C34) = the residue-class supermartingale with its running maximum, moved here from
SC-GREEN, `SCGREEN-design.md` C-2), R-1 ((C2) deleted), R-2 (no activity raise above `λ_c`), R-3 (no
occupied pins).

This module contains **only definitions** (no theorem, no `sorry`). Every object is a fixed Lean
definition; the only optimum (`B^*`) is an `sSup` (P16 rule 4), shown bounded in
`SCClkSibBasic.lean` (`|N| ≤ 1`, so no `sSup` junk value is possible).

## §1. The sibling supremum `B^*(v,P)` (exterior.tex before Theorem `covpair`)

"For the next two statements use a pivot `v` in `P`. Keep `H` fixed and give the roots arbitrary
activities in `[0,λ]`, with all other activities critical. Write `B^*(v,P)` for the supremum of
`|N(i,i')|` over these choices and distinct neighbors `i,i'` of `v` in `H`, with empty supremum zero.
This allows vacancy conditions at any subset of the other roots."
* `SibAdm d T X b`: activities in `[0, λ_c]` everywhere (R-2: no raise), equal to `λ_c` on
  `T ∖ X` ("all other activities critical");
* `sibVals G d T X v`, `Bsup G d T X v = sSup …` (`sSup ∅ = 0`: "empty supremum zero");
* `hStar G d v = B^*(v,{v})` ("With just one pivot put `h(v) = B^*(v,{v})`"): `H = G − v`,
  roots `N(v)`;
* `sibB P` = `B_j^* = B^*(v_j, P_j)` along the bare path ("For the exterior changing at each step
  set `B_j^* = B^*(v_j,P_j)`, removing the prefix through `v_j`"): `H = exH`, roots `exX`, on
  `T = extV = S ∖ V(P_j)`; `0` on bare-dead words.

## §2. Charges along the bare path

* `ballD P a` = `Σ_{dist_G(v_j,y) ≤ a} c_G(y)` at the current vertex (clocks.md (C33), (C34);
  pathpairs.tex `M_a(c_G,u)`), with `c_G = cycleSum P.GS d` (walks.md `D`);
* `sibR P r` = `𝓡_r(P_u) = Σ_{j<u}(c_G(v_j) + J_r(P_j))` (balance.tex (charge); clocks.md (C3)
  "`C_A Σ_{j<u}(D(v_j)+J_j^b(r))`"), as `cumSum` over the bare-live strict prefixes, with
  `J_r = P.bareCloseInd r` ("`J_j^b(r)` indicates that some possible continuation from the prefix
  fails within `r` steps");
* `preMax F` = `max_{0 ≤ u ≤ N} F(P_u)` over all prefixes of a word of length `N`. Since `cumSum`
  counts live prefixes only, the sums inside `C3Stmt`/`C34Stmt` are frozen from the first bare
  failure `T` on, so `preMax` at horizon `N ≥ T` is exactly the source's `max_{0 ≤ u ≤ T}`.

## §3. The cycle tail `c_{>M}` and `Y_l` (clocks.md §9 after (C34); pathpairs.tex proof of
Lemma `neighborcharge`)

* `Dgt G d M v` = `D_{>M}(v)`: the part of `cycleSum` from cycles of length `> M`
  (`cycleSum` counts a cycle of length `L` through a neighbour `u` and a simple path of length
  `L − 1 ≥ 2`; here the path length is `≥ max 2 M`);
* `Ygt P M` = `Y_l = 1_{l<T} D_{>M}(v_l)`; `μ_{l,h} = condE (Ygt P M) h l`.

## §4. The pair pieces of the discrete (C9) (clocks.md §4 (C9), §8; reused from CLOCKS-ROWS)

The experiment `NP.rdM G T b δ j` and the pieces `NP.rdTerm`, `NP.rdSS`, `NP.rdLL` are CLOCKS-ROWS's
(`SCClkRowsRd.lean`, frozen plan v2). New here:
* `rdLLpp` = `Σ_{k≤j} E[ε (B_kR^{l,+}_k)(B_kR^{l,+}_k)ᵀ]`: "the two-large-row part of the long-long
  integral" (clocks.md §8), both main pieces on large starting rows;
* `rdLargeSq` = `Σ_{k≤j} E[ε ‖(B_kR^{l,+}_k)(v,·)‖²]`, the left side of `NP.RdC13Stmt`;
* `sibRest` = terminal − short–short + long–long − two-large: everything that §§7–8 bound by arms.

## §5. Statement propositions

Targets: `ExportSibStmt` (M-1, pathpairs.tex Lemma `pairmajor`), `C40Stmt` ((C40) = exterior.tex
(star): `‖G h‖_∞ ≤ C`), `C40CostStmt` (its cost-norm form along the bare path, static.md (Y2)'s use),
`C34Stmt` ((C34) = pathpairs.tex (neighbordamp)), `C3Stmt` ((C3) = exterior.tex (pair)).
Nodes: `SibContStmt`, `SibRestStmt`, `SibRestNodeStmt`, `DgtLeStmt`, `C35Stmt`, `ClassMaxStmt`,
`AmgmStmt`. INTERFACE copy: `PotLeBallStmt` (CLOCKS-ROWS frozen node `N.potLe_ball`, verbatim
conclusion).

## §6. v1 additions (statement review 2026-12-23, report §11)

* §6 helper node statements of the deep node `sib_rest` (its `may_assume`): `RootFailPotStmt`,
  `RootContactPotStmt` (review P2: the single-pivot `‖·‖_G` forms of (C4), which CLOCKS-ROWS does
  not export), `SibSpliceStmt` ((armsplice)/(C31)), `SibCycleStmt` ((rootcycle) and the
  bounded-cycle lower bound), `armR`, `ArmFarStmt` ((armfar), (armalt)/(C28)).
* `SibRestStmt` (review P4): the instance error is `η → 0` instead of the rate `C_n/(j+1)`.
* Review P1 (upstream inputs of `sib_rest`): CLOCKS-ROWS is now in the root (official build
  2026-12-23 18:50: `SCClkRowsDefs` … `scclkrowsFinal`, all sorry-free), so node proofs use its
  proved theorems directly (`SCClkRows.N.rootFailCur_unifRem`, `…rootContactCur_unifRem`,
  `…lagCur_unifRem`, `…unifRem_sqrt`, `…c16_disc`, `…bFail_le`, `…intW_sq_le`, `…mrow_sq_le`,
  `SCClkRows.covpoint`, `SCClkRows.costNorm_ball`, …); no signature change is needed for them.
-/

set_option linter.unusedSectionVars false

noncomputable section

namespace CritFPTAS
namespace SCClkSib

open Finset SimpleGraph SCClkRows

/-! ## §1. The sibling supremum -/

section bstar

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Admissible activities** on an exterior with vertex set `T` and roots `X` (exterior.tex before
Theorem `covpair`: "give the roots arbitrary activities in `[0,λ]`, with all other activities
critical"; without the raise R-2): activities in `[0, λ_c]` everywhere (values off `T` never enter
`ncov`), and `= λ_c` on `T ∖ X`. -/
def SibAdm (d : ℕ) (T X : Finset V) (b : V → ℝ) : Prop :=
  (∀ x, 0 ≤ b x ∧ b x ≤ lamc d) ∧ ∀ x ∈ T, x ∉ X → b x = lamc d

variable (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ)

/-- The values `|N(i,i')|` over admissible activities and distinct neighbours `i, i' ∈ T` of `v`
(exterior.tex: "the supremum of `|N(i,i')|` over these choices and distinct neighbors `i,i'` of `v`
in `H`"). -/
def sibVals (T X : Finset V) (v : V) : Set ℝ :=
  {s | ∃ b : V → ℝ, SibAdm d T X b ∧ ∃ i ∈ T, ∃ i' ∈ T, i ≠ i' ∧ G.Adj v i ∧ G.Adj v i' ∧
      s = |ncov G b T i i'|}

/-- **`B^*(v,P)`** on the exterior with vertex set `T` and roots `X` (`sSup`; `sSup ∅ = 0`, "with
empty supremum zero"). -/
def Bsup (T X : Finset V) (v : V) : ℝ := sSup (sibVals G d T X v)

/-- **`h(v) = B^*(v,{v})`** (exterior.tex Theorem `covpair`: "With just one pivot put
`h(v)=B^*(v,\{v\})`"; clocks.md §11: "the maximum `h(v)` of the absolute covariance of distinct
neighbors in the graph with `v` deleted and any subset of the other neighbors deleted. All surviving
activities are critical"): `H = G − v`, roots `X = N(v)`. -/
def hStar (v : V) : ℝ := Bsup G d (univ.erase v) (univ.filter (G.Adj v)) v

end bstar

/-! ## §2. The bare path: `B_j^*`, the neighbourhood cycle charge, `𝓡_r`, running maxima -/

section path

variable {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ} (P : DirectedProblem V d)

/-- **`B_j^* = B^*(v_j, P_j)`** at a bare-live word (exterior.tex Theorem `covpair`: "For the
exterior changing at each step set `B_j^*=B^*(v_j,P_j)`, removing the prefix through `v_j`";
interpolation.md §2: "the supremum `B_j^*` of normalized covariances of two children after deleting
all pivots up to the current one. Activities at the exterior neighbors of those pivots may take any
values between zero and `λ_c`"); `0` on bare-dead words. -/
def sibB : Fn d := fun _ w =>
  match P.bareRun w with
  | some bs => Bsup P.GS d (extV P (SCGreen.barePath P w)) (SCForest.exX P (SCGreen.barePath P w))
      bs.cur
  | none => 0

/-- `Σ_{dist_G(v_j,y) ≤ a} c_G(y)` at the current vertex of a bare-live word (clocks.md (C33),
(C34); pathpairs.tex `M_a(c_G,u)` summand). -/
def ballD (a : ℕ) : Fn d := curVal P (ballSum P.GS (cycleSum P.GS d) a)

/-- **`𝓡_r(P_u) = Σ_{j<u}(c_G(v_j) + J_r(P_j))`** (balance.tex (charge); clocks.md (C3)), summed
over the bare-live strict prefixes (`cumSum`), `J_r = bareCloseInd r`. -/
def sibR (r : ℕ) : Fn d :=
  cumSum P.bareLiveP (fun t w => P.bareCycleCharge t w + P.bareCloseInd r t w)

end path

section premax

variable {d : ℕ}

/-- **`max_{0 ≤ u ≤ N} F(P_u)`** over all prefixes of a word of length `N` (clocks.md (C3), (C34):
"`E max_{u ≤ T}`"). -/
def preMax (F : Fn d) : Fn d := fun N w =>
  (range (N + 1)).sup' ⟨0, mem_range.2 (Nat.succ_pos N)⟩ (fun m => SCGreen.preVal F w m)

end premax

/-! ## §3. The cycle tail and `Y_l` -/

section tail

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **`D_{>M}(v)`** (clocks.md §9: "Let `D_{>M}` count only cycles of length greater than `M`";
pathpairs.tex "`c_{>M}` counting only simple cycles of length greater than `M`"), written like
`cycleSum`: a neighbour `u` and a simple path `u → v` of length `≥ max 2 M`. -/
def Dgt (G : SimpleGraph V) [DecidableRel G.Adj] (d M : ℕ) (v : V) : ℝ :=
  (1 / 2) * ∑ u ∈ univ.filter (G.Adj v), (d : ℝ)⁻¹ * Walks.greenTail G d (max 2 M) u v

variable {d : ℕ} (P : DirectedProblem V d)

/-- **`Y_l = 1_{l<T} D_{>M}(v_l)`** (clocks.md §9: "Put `Y_l = 1_{l<T} D_{>M}(v_l)`, with zero after
failure"). -/
def Ygt (M : ℕ) : Fn d := fun _ w =>
  match P.bareRun w with
  | some bs => Dgt P.GS d M bs.cur
  | none => 0

end tail

/-! ## §4. Pair pieces of the discrete (C9) -/

section pair

open Matrix

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj] (T : Finset V) (b : V → ℝ) (α δ : ℝ) (d : ℕ)
  (A M' : ℝ) (j : ℕ)

/-- **The two-large-row part** `Σ_{k≤j} E[ε (B_kR^{l,+}_k)(B_kR^{l,+}_k)ᵀ](v,x)` (clocks.md §8: "The
two-large-row part of the long-long integral … costs at most `C[(TV')(i)+(TV')(j)]` by (C13)";
pathpairs.tex "In the long product, all terms in which both main pieces start on large rows"). -/
def rdLLpp (v x : V) : ℝ :=
  ∑ k ∈ range (j + 1), ∑ r ∈ (NP.rdM G T b δ j).recs k, (NP.rdM G T b δ j).recordProb r *
    ((NP.rdM G T b δ j).ε • (NP.rdBm G T b α δ j r *
      (NP.rdRlp G T b α δ d A M' j r * (NP.rdRlp G T b α δ d A M' j r)ᵀ) *
        (NP.rdBm G T b α δ j r)ᵀ)) v x

/-- The large-source factor `Σ_{k≤j} E[ε ‖(B_kR^{l,+}_k)(v,·)‖²]`: the left side of
`NP.RdC13Stmt` (clocks.md (C13)). -/
def rdLargeSq (v : V) : ℝ :=
  ∑ k ∈ range (j + 1), ∑ r ∈ (NP.rdM G T b δ j).recs k,
    (NP.rdM G T b δ j).recordProb r * (NP.rdM G T b δ j).ε *
      ∑ z, ((NP.rdBm G T b α δ j r * NP.rdRlp G T b α δ d A M' j r) v z) ^ 2

/-- **The rest at a pair** `(i, i')`: terminal − short–short + long–long − two-large (clocks.md §8:
"In the remaining terms with a bad arm …"; pathpairs.tex §`armsum`: two arms passing all tests, a
failed test, and the bounded remainder). -/
def sibRest (i i' : V) : ℝ :=
  NP.rdTerm G T b α δ j i i' - NP.rdSS G T b α δ j i i' + NP.rdLL G T b α δ j i i' -
    rdLLpp G T b α δ d A M' j i i'

end pair

/-! ## §5. Statement propositions -/

/-- **INTERFACE** (CLOCKS-ROWS, frozen v1 `SCClkRowsNodes.lean` sha256 `9cf16fa6…612466`, node
`N.potLe_ball`, conclusion copied verbatim with its binder `r` quantified first): "also for the sum
on a fixed neighborhood with constants depending on its radius" (clocks.md §1; exterior.tex
(neighbors)). Discharged at integration by `SCClkRows.NP.potLe_ball` (proved,
`scclkrowsN_potLe_ball.lean`). -/
def PotLeBallStmt (d : ℕ) : Prop :=
  ∀ r : ℕ, ∃ C : ℝ, 0 ≤ C ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) → ∀ f : V → ℝ, (∀ y, 0 ≤ f y) → ∀ K : ℝ, PotLe G d f K →
        PotLe G d (ballSum G f r) (C * K)

/-- **EXPORT-SIB** (SPINCORE-SIMPLIFIED M-1; pathpairs.tex Lemma `pairmajor`: "For every `ε>0` there
are fixed `a, C_ε` such that `B^*(v,P) ≤ C_ε Σ_{dist_G(v,y)≤a} c_G(y) + E(v,P)`, where the
nonnegative remainder has bound `ε` in the two norms"; pathpairs.tex: "an estimate in the two norms
means a bound … in `‖·‖_G` on vertices `v` with `P={v}` and in `‖·‖_*` at the current `v=v_j` with
`P=P_j`"; clocks.md (C33)). First conjunct: the single-pivot exterior, potential norm, on every graph
of maximum degree `≤ d+1`. Second conjunct: the changing exterior along the bare path, cost norm
(`UnifRem`, "taken as zero from failure onward"). -/
def ExportSibStmt (d : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (a : ℕ) (Cε : ℝ), 0 ≤ Cε ∧
    (∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) →
        ∃ E : V → ℝ, (∀ v, 0 ≤ E v) ∧ PotLe G d E ε ∧
          ∀ v, hStar G d v ≤ Cε * ballSum G (cycleSum G d) a v + E v) ∧
    (∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d),
        ∃ E : Fn d, (∀ t w, 0 ≤ E t w) ∧ UnifRem P.bareLiveP E ε ∧
          ∀ t (w : Word d t), P.bareLiveP t w → sibB P t w ≤ Cε * ballD P a t w + E t w)

/-- **(C40)** (clocks.md §11: "Then `G h ≤ C 1`"; exterior.tex (star): "`‖G h‖_∞ ≤ C`"), on every
graph of maximum degree `≤ d+1` at critical activities (`h = hStar`). -/
def C40Stmt (d : ℕ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj], (∀ v, G.degree v ≤ d + 1) → PotLe G d (hStar G d) C

/-- **(C40), cost-norm form** (static.md §1: "Then `𝒢h ≤ C` by the single-star estimate (C40) … We
have a uniform conditional remaining expectation bound on the bare path"; G1-clocks.md X9: "used only
as a uniform remaining-expectation (cost-norm) bound for `Σ_i h(v_i)` along the bare path"). -/
def C40CostStmt (d : ℕ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d),
    UnifRem P.bareLiveP (curVal P (hStar P.GS d)) C

/-- **(C34)** (clocks.md §9: "for fixed `R` and any `A>0` there are `r,C` with
`E max_{u≤T} exp(A Σ_{j<u} Σ_{dist(v_j,y)≤R} D(y) − C Σ_{j<u}(D(v_j)+J_j^b(r))) ≤ C`";
pathpairs.tex (neighbordamp)), with the running maximum (SC-GREEN C-2, moved here). -/
def C34Stmt (d : ℕ) : Prop :=
  ∀ a : ℕ, ∀ A : ℝ, 0 < A → ∃ (r : ℕ) (C : ℝ), 0 ≤ C ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (N : ℕ),
      nomE (preMax (fun t w => Real.exp (A * cumSum P.bareLiveP (ballD P a) t w -
        C * sibR P r t w))) N ≤ C

/-- **(C3)** (clocks.md §1 "Siblings": "Given any `A>0`, there are a fixed radius `r` and constant
`C_A` such that, with `T` the first bare failure, `E max_{u≤T} exp(A Σ_{j<u} B_j^* − C_A Σ_{j<u}
(D(v_j)+J_j^b(r))) ≤ C_A`"; exterior.tex (pair)). -/
def C3Stmt (d : ℕ) : Prop :=
  ∀ A : ℝ, 0 < A → ∃ (r : ℕ) (C : ℝ), 0 ≤ C ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (N : ℕ),
      nomE (preMax (fun t w => Real.exp (A * cumSum P.bareLiveP (sibB P) t w -
        C * sibR P r t w))) N ≤ C

/-- **[SIB-CONT]** zero activities by continuity, inside the admissible class (pathpairs.tex proof
of Lemma `pairmajor`: "We may take the supremum before applying the two norms and include zero
activities by continuity"; exterior.tex (normcov): "If a present site has activity zero, use the
continuous extension"). -/
def SibContStmt (d : ℕ) : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (T X : Finset V) (i i' : V) (K : ℝ) {b : V → ℝ}, SibAdm d T X b →
    (∀ b' : V → ℝ, SibAdm d T X b' → (∀ x ∈ T, 0 < b' x) → |ncov G b' T i i'| ≤ K) →
    |ncov G b T i i'| ≤ K

/-- **The rest at one parameter tuple, in the two norms** (pathpairs.tex proof of Lemma `pairmajor`,
the paragraphs "Two arms passing all tests", "A failed test" and the last paragraph: "We may
therefore remove tails of the main scales at arbitrarily small cost in both norms … Hence it is at
most `C_ε c_G(v)`"; clocks.md §8, §9 "(C31) costs at most `C D(v_j)` … these terms cost at most
`C_ε D(v_j)`"). For every `ε > 0`: a remainder of potential norm `≤ ε` (single pivot) resp. cost
norm `≤ ε` (bare path) bounds `|sibRest|` at every positive admissible model and pair of distinct
children, up to an instance error `η` for all large grids. **v1 (statement review P4):** the
instance error is "every `η > 0` for all grids `j ≥ j₀(η)`" (it tends to zero) instead of the
round-0 rate `C_n/(j+1)`; this is weaker, and the glue only takes the limit `j → ∞`. -/
def SibRestStmt (d : ℕ) (α δ A M' : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (a : ℕ) (Cε : ℝ), 0 ≤ Cε ∧
    (∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) →
        ∃ E : V → ℝ, (∀ v, 0 ≤ E v) ∧ PotLe G d E ε ∧
          ∀ (v : V) (b : V → ℝ), SibAdm d (univ.erase v) (univ.filter (G.Adj v)) b →
            (∀ x ∈ univ.erase v, 0 < b x) → ∀ i i' : V, i ≠ i' → G.Adj v i → G.Adj v i' →
              ∀ η : ℝ, 0 < η → ∃ j₀ : ℕ, ∀ j : ℕ, j₀ ≤ j →
                |sibRest G (univ.erase v) b α δ d A M' j i i'| ≤
                  Cε * ballSum G (cycleSum G d) a v + E v + η) ∧
    (∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d),
        ∃ E : Fn d, (∀ t w, 0 ≤ E t w) ∧ UnifRem P.bareLiveP E ε ∧
          ∀ (t : ℕ) (w : Word d t) (bs : BareState V), P.bareRun w = some bs →
            ∀ b : V → ℝ, SibAdm d (extV P (SCGreen.barePath P w))
                (SCForest.exX P (SCGreen.barePath P w)) b →
              (∀ x ∈ extV P (SCGreen.barePath P w), 0 < b x) →
              ∀ i ∈ extV P (SCGreen.barePath P w), ∀ i' ∈ extV P (SCGreen.barePath P w),
                i ≠ i' → P.GS.Adj bs.cur i → P.GS.Adj bs.cur i' →
                ∀ η : ℝ, 0 < η → ∃ j₀ : ℕ, ∀ j : ℕ, j₀ ≤ j →
                  |sibRest P.GS (extV P (SCGreen.barePath P w)) b α δ d A M' j i i'| ≤
                    Cε * ballD P a t w + E t w + η)

/-- **[SIB-REST] with the order of constants** (pathpairs.tex: "We choose `δ ≤ s_0` …, then `α` small
and the power `J` for classifying rows large"; clocks.md §8 "Choosing `J` last"): for the decay rate
`c` of `c11` there are admissible `α, δ` and then `J > 0` such that for every output `A, M', C₁₁, C_J`
of `c11` at `J` (its `V'` properties and block bounds) the rest bound `SibRestStmt d α δ A M'` holds. -/
def SibRestNodeStmt (d : ℕ) : Prop :=
  ∀ c : ℝ, 0 < c → ∃ α δ J : ℝ, 0 < α ∧ α < 1 / 2 ∧ 0 < δ ∧ δ ≤ 1 ∧ 0 < J ∧
    ∀ A M' C11 CJ : ℝ, 0 < A → 0 < M' → 0 ≤ C11 → 0 ≤ CJ →
      (∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        (∀ v, G.degree v ≤ d + 1) → (∀ x, 0 ≤ V'fun G d A M' x) ∧ PotLe G d (V'fun G d A M') CJ) →
      ApproxCyc d (fun _V _ _ G _ (_ : Unit) => V'fun G d A M') →
      (∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        (∀ v, G.degree v ≤ d + 1) → ∀ (κ : DescCfg V) (x : V), κ.Valid G d x → ∀ k : ℕ,
          blockInt G d κ x k ≤
            if IsLargeRow G d A M' k x then
              C11 * Real.exp (-(c * min κ.τ 1 * 2 ^ k)) * 2 ^ k * V'r G d A M' k x
            else CJ * Real.exp (-(c * min κ.τ 1 * 2 ^ k)) * ((2 : ℝ) ^ k) ^ (-(2 * J))) →
      SibRestStmt d α δ A M'

/-- **[DGT]** (clocks.md §9: "Its supremum is `O(1/M)`, by taking the first edge of the cycle and
using the simple path tail estimate after (C1)"): `0 ≤ D_{>M} ≤ D` and `D_{>M} ≤ C/M`. -/
def DgtLeStmt (d : ℕ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ M : ℕ, 1 ≤ M → ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj], (∀ v, G.degree v ≤ d + 1) → ∀ v,
      0 ≤ Dgt G d M v ∧ Dgt G d M v ≤ cycleSum G d v ∧ Dgt G d M v ≤ C / M

/-- **(C35)** (clocks.md §9: "`Σ_{j<u}Σ_{dist(v_j,y)≤R} D(y) ≤ C_R + C_R Σ_{l<u}(J_l^b(R+M) +
Σ_{h=0}^R μ_{l,h})`. In particular `C_R` here is independent of `M`"), pathwise at every word (the
sums run over the bare-live strict prefixes), with `μ_{l,h} = E[Y_{l+h} | 𝓕_l] = condE (Ygt P M) h l`. -/
def C35Stmt (d : ℕ) : Prop :=
  ∀ a : ℕ, ∃ K : ℝ, 0 ≤ K ∧ ∀ M : ℕ, 1 ≤ M →
    ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (N : ℕ) (w : Word d N),
      cumSum P.bareLiveP (ballD P a) N w ≤
        K + K * cumSum P.bareLiveP (fun t w' => P.bareCloseInd (a + M) t w' +
          ∑ h ∈ range (a + 1), condE (Ygt P M) h t w') N w

/-- **[CLASS-MAX]** (clocks.md §9: "For each residue class of `l mod h`, multiply these factors in
order. The resulting nonnegative supermartingale sampled at the successive endpoints has the
expectation of the square root of its maximum bounded by 2, by the `1/y` crossing bound";
pathpairs.tex: "The products at successive endpoints are nonnegative supermartingales starting at
one. The expectation of the square root of each maximum is at most two by the first crossing
bound"). The class product is SC-GREEN's `classSum` (the factor of the start `s` is
`exp(X_{s+ℓ} − A_s)` with `E[e^{X_{s+ℓ}} | 𝓕_s] ≤ e^{A_s}`, as in `SCGreen.class_supermart`). -/
def ClassMaxStmt (d : ℕ) : Prop :=
  ∀ (ℓ c : ℕ) (X A : Fn d),
    (∀ s (w : Word d s), condE (fun m w' => Real.exp (X m w')) ℓ s w ≤ Real.exp (A s w)) →
    ∀ N : ℕ, nomE (preMax (fun t w => Real.exp (SCGreen.classSum ℓ c X A t w / 2))) N ≤ 2

/-- **[AMGM]** (clocks.md §9: "There are only `Σ_{h=1}^R h` such classes in total. Hölder therefore
bounds the expectation of the maximum of the products"; pathpairs.tex "Hölder therefore bounds the
expectation of the maximum of the combined products with `θ/(2b)` in place of `θ`"): the maximum of a
geometric mean of nonnegative sequences is at most the arithmetic mean of their maxima. -/
def AmgmStmt (d : ℕ) : Prop :=
  ∀ {ι : Type} (s : Finset ι) (F : ι → Fn d), s.Nonempty → (∀ i t w, 0 ≤ F i t w) →
    ∀ (N : ℕ) (K : ℝ), (∀ i ∈ s, nomE (preMax (F i)) N ≤ K) →
      nomE (preMax (fun t w => ∏ i ∈ s, F i t w ^ ((1 : ℝ) / s.card))) N ≤ K

/-! ## §6. v1: helper node statements of `sib_rest` (may_assume; split of the deep node)

Leaves of the source proof of Lemma `pairmajor` that are statable on existing objects. Review P2:
the single-pivot potential-norm forms of the (C4) costs have no frozen upstream statement; they are
CLOCKS-SIB nodes here (`RootFailPotStmt`, `RootContactPotStmt`). The single-pivot exterior `G − v`
is `restr G (univ.erase v)` (simple paths avoiding `v`), its roots are `N(v)`. -/

/-- **[C4A-POT]** (exterior.tex Lemma `rootcost`, (rootfailure) "`Σ_{i∈X,x} G_{≤w}(i,x)b_l(x) ≤
C(w+1)(l+1)Z` … In the first two inequalities we may instead sum over just the roots adjacent to the
current pivot as source `i` … For the single pivot or changing exterior of Theorem `covpair`, the left
sides so restricted have the same bounds in `‖·‖_G` or `‖·‖_*` respectively, with `Z` replaced by
one"; clocks.md §11 "The first estimate of (C4) holds as stated in this norm"): the single pivot
`v`, sources `i ∈ N(v)`, in the potential norm. -/
def RootFailPotStmt (d : ℕ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) → ∀ w h : ℕ,
        PotLe G d (fun v => ∑ i ∈ univ.filter (G.Adj v), ∑ x,
            SCGreen.greenLe G d w i x * bFail G d h x)
          (C * ((w : ℝ) + 1) * ((h : ℝ) + 1))

/-- **[C4B-POT]** (exterior.tex Lemma `rootcost`, (rootcontact) "`Σ_{i∈X,x} G^H_{≤w}(i,x)
Σ_{y∈X∖{i}} G^H_{≤l}(x,y) ≤ C(w+l+2)²Z`", restricted to the roots adjacent to the pivot, "the same
bounds in `‖·‖_G` … with `Z` replaced by one"; clocks.md §11 "For the second, splice and bound every
`G^H(i,j)` between distinct roots by `d²D(v)` after adding the two edges to `v`"): single pivot `v`,
`H = G − v`, roots `X = N(v)`, potential norm. -/
def RootContactPotStmt (d : ℕ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) → ∀ w h : ℕ,
        PotLe G d (fun v => ∑ i ∈ univ.filter (G.Adj v), ∑ x,
            SCGreen.greenLe (restr G (univ.erase v)) d w i x *
              ∑ y ∈ (univ.filter (G.Adj v)).erase i,
                SCGreen.greenLe (restr G (univ.erase v)) d h x y)
          (C * ((w : ℝ) + h + 2) ^ 2)

/-- **[ARM-SPLICE]** (pathpairs.tex (armsplice): "`Σ_{z,h,h'} G^H_h(i,z)G^H_{h'}(i',z)/(1+h+h') ≤
C G^H(i,i')`. For (armsplice), splice at the first common vertex along the first path. The two
discarded tails to `z` cost at most `B_*` after summing `z`. For a retained path of length `l` there
are `l+1` possible splice positions, and the denominator is at least `l+1`"; clocks.md (C31)), on
every graph of maximum degree `≤ d+1` (applied to the exteriors, which are subgraphs). Simple paths
have length `< |V|`, so the length sums run over `range |V|`. -/
def SibSpliceStmt (d : ℕ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) → ∀ i i' : V,
        ∑ z, ∑ h ∈ range (Fintype.card V), ∑ h' ∈ range (Fintype.card V),
            Walks.greenLen G d h i z * Walks.greenLen G d h' i' z / ((h : ℝ) + h' + 1) ≤
          C * Walks.greenFn G d i i'

/-- **[ROOT-CYCLE]** (exterior.tex (rootcycle): "For a single pivot `v`, adjoining the two edges gives
`G^{G−v}(i,i') ≤ d² c_G(v)` for distinct neighbors"; clocks.md §9 "For distinct children `i,i'` of a
pivot `v_j`, adjoining their edges to the pivot gives `G^{H_j}(i,i') ≤ d²D(v_j)`"; pathpairs.tex
last paragraph of the proof of Lemma `pairmajor`: "All remaining nonzero products require a walk of
bounded length in `H` from `i` to `i'`. Removing loops and adjoining the two edges to `v` gives a
bounded-length simple cycle through `v`"): (1) the Green function of `G − v` between distinct
neighbours of `v` is `≤ C c_G(v)`; (2) a walk of length `≤ L` between them in `G − v` forces
`c_G(v) ≥ c_L > 0`. The changing exterior `H ≤ G − v_t` follows by `SCGreen.greenFn_mono_graph`. -/
def SibCycleStmt (d : ℕ) : Prop :=
  (∃ C : ℝ, 0 ≤ C ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (v i i' : V), i ≠ i' → G.Adj v i → G.Adj v i' →
        Walks.greenFn (restr G (univ.erase v)) d i i' ≤ C * cycleSum G d v) ∧
  ∀ L : ℕ, ∃ c : ℝ, 0 < c ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (v i i' : V), i ≠ i' → G.Adj v i → G.Adj v i' →
        ∀ p : (restr G (univ.erase v)).Walk i i', p.length ≤ L → c ≤ cycleSum G d v

/-- The test radius `R = C₁(⌊log₂ S⌋ + 1)` of the arm tests (pathpairs.tex §`armtests`:
"`R = ⌈C_1 log_d(2S)⌉`"; a fixed multiple of `log S`, written in base 2 with natural numbers since
`C₁` is chosen large anyway). The other test parameter is `N = S^D`. -/
def armR (C₁ S : ℕ) : ℕ := C₁ * (Nat.log 2 S + 1)

/-- **[ARM-FAR]** (pathpairs.tex Lemma `armtests`, (armfar) and (armalt): "For a vertex `x` passing
(armtests) we have `G(x,y) ≤ S^{-A}` if `dist_G(x,y) ≥ R−2`, `Σ_{π:x→y, π≠π_0} d^{-|π|} ≤ S^{-A}` if
`π_0` is a given simple path of length at most `R+1`. The sum is over simple paths in `G`";
clocks.md (C28); "Fix `A` …, and choose large constants `C_1, D, D'` in this order depending only on
`d, A`"). Only the first test `b_{2N}(x) ≤ S^{-D'}` is used (as in the source proof). The constants
are monotone (every larger `C₁`, then `D`, then `D'` works), so the arm analysis may enlarge them for
its other requirements. -/
def ArmFarStmt (d : ℕ) : Prop :=
  ∀ A : ℕ, ∃ C₁₀ : ℕ, ∀ C₁ : ℕ, C₁₀ ≤ C₁ → ∃ D₀ : ℕ, ∀ D : ℕ, D₀ ≤ D → ∃ D'₀ : ℕ, ∀ D' : ℕ,
    D'₀ ≤ D' → ∀ S : ℕ, 2 ≤ S →
      ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        (∀ v, G.degree v ≤ d + 1) → ∀ x : V, bFail G d (2 * S ^ D) x ≤ ((S : ℝ) ^ D')⁻¹ →
          (∀ y : V, (∀ p : G.Walk x y, armR C₁ S - 2 ≤ p.length) →
              Walks.greenFn G d x y ≤ ((S : ℝ) ^ A)⁻¹) ∧
          (∀ (y : V) (π₀ : G.Path x y), π₀.1.length ≤ armR C₁ S + 1 →
              Walks.greenFn G d x y - ((d : ℝ)⁻¹) ^ π₀.1.length ≤ ((S : ℝ) ^ A)⁻¹)

end SCClkSib
end CritFPTAS
