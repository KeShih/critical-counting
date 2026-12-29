import CritFPTAS.SCLevelsDefs
import CritFPTAS.SCCutsP2Defs

/-!
# SC-LEVELS, frozen statements as `Prop`s (sorry-free)

Obligation `sclevels`; design log `formalization/reports/SCLEVELS-design.md`.  Every frozen target,
node and interface hypothesis of the cluster is a `Prop`-valued definition here (`XStmt d`), so that
node files and consumers can take them as explicit hypotheses (LOCAL_WORKFLOW §4c).  Nothing here
asserts anything: these are statement shapes only.

## Interfaces (upstream statements; §4c)
| name | upstream | status |
|---|---|---|
| `P4Iface` | `SCCutsPre.P4Stmt` (CUTS-PRE, `SCCutsPreStmts.lean`, frozen sha256 `f6a23d61…`) | FROZEN, verbatim (same constant) |
| `CutMarkovIface` | `SCCutsPre.CutMarkovStmt` (same file) | FROZEN, verbatim (same constant) |
| `N10ExpIface` | the type of `SCN10.n10_exp` at universe `0` (`SCN10.lean`, frozen sha256 `2084547c…`) | FROZEN, restated verbatim |
| `K3Iface` | (K3) of `projection.md:62` with the (K6) first bound, on cuts (consumer form) | bridge from SC-PROJ `k3_graph`: frozen node `N.k3_bridge : K3BridgeStmt d` (`SCLevelsK3Stmts.lean`) |
| `P2Iface` | `SCCutsP2.P2FFullPCStmt` (CUTS-P2, `SCCutsP2Defs.lean`, frozen sha256 `05a704f0…`) | FROZEN, verbatim (same constant) |
| `FrowFwdIface` | `SCCutsP2.FrowEqFwdPartStmt` (same file) | FROZEN, verbatim (same constant) |
| (N3) second estimate | `levels.md:37`, on the row system's `W` of (N2) | **INTERFACE-PENDING** instance hypothesis of `LVN17Stmt` (the (N2) marks are a row-construction object, not yet defined) |
| (P1) at the actual caps, completed | `levels.md:253`, `cuts.md:22` | **INTERFACE-PENDING** instance hypothesis of `LVN17Stmt` |

Statement repair 2026-12-25 noon (`reports/SCLEVELS-design.md`): `WinStmt`, `LVN15Stmt`, `N3SumStmt`,
`LVN17Stmt`, `N17GlueStmt`, `P2Iface` re-frozen; new `vAct`, `FrowFwdIface`.

(N1) is consumed directly from the root (`SCPathCount.pcN1a`, `SCTransport.n1a_path`); (F10)(II) is
the root's `SCPositive.pos_nl` (used only by the round-1 node (N14)).

## Targets (`SCLevels.lean`)
`LVN5Stmt`, `LVN6Stmt`, `LVCapRetStmt`, `LVN9WStmt`, `LVN15Stmt`, `LVN17Stmt`, `LVMonoStmt`,
`N3SumStmt`; the engine targets LV-N13, LV-N14, LV-BK are the probe theorems
`Probe3LEVELS.n13_hyp`, `n14_hyp`, `n14_rows_of_labels`, `bk_level_sum`, `n15_windows` (reused verbatim,
proved).  LV-N16 is `Probe3LEVELS.n16_telescope`; LV-N18's record-to-count step is
`SCLevels.n18_count_of_record`.

## Nodes (`SCLevelsNodes.lean`)
`N5CycStmt`, `N5LagStmt`, `N6NceStmt`, `N6ColStmt`, `N6RowStmt`, `CapRetStmt`, `TreeStmt`,
`NormStmt`, `IndStmt`, `WinStmt`, `N3SumStmt`, `N17GlueStmt`; and `K3BridgeStmt`
(`SCLevelsK3Stmts.lean`).
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open Finset Real

namespace CritFPTAS.SCLevels

open CritFPTAS.SCCutsPre (Cut)

/-! ## 0. Interfaces -/

/-- (P4), CUTS-PRE (frozen): `SCCutsPre.P4Stmt` itself. -/
abbrev P4Iface (d : ℕ) : Prop := SCCutsPre.P4Stmt d

/-- The graph–tree bridge, CUTS-PRE (frozen): `SCCutsPre.CutMarkovStmt` itself. -/
abbrev CutMarkovIface (d : ℕ) : Prop := SCCutsPre.CutMarkovStmt d

/-- **(N10), exponential form** — verbatim the statement of `SCN10.n10_exp` (scn10, frozen, sha256
`2084547c1a7320be0489aff7d48d3bfad323f31162164b8dd1b138d21f1dbcee`) at universe `0`, with the
statement guard `C t^{-B}`, `B = B(d)` (no `e^{C/t}` form is admissible). Consumed by the round-1
node (N11). -/
def N10ExpIface (d : ℕ) : Prop :=
  ∃ B : ℕ, ∃ C : ℝ, 0 < C ∧
    ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) →
      ∀ (S : Finset V) (t : ℝ), 0 < t → t ≤ 1 → ∀ (F : Finset V → ℝ) (s : ℝ), 0 ≤ s →
        SCN10.hcEnt G (fun _ => lamc d * Real.exp (-t)) S (fun J => Real.exp (s * F J)) ≤
          C * t ^ (-(B : ℤ)) * s ^ 2 *
            SCClock.hcE G (fun _ => lamc d * Real.exp (-t)) S
              (fun J => Real.exp (s * F J) * SCN10.gradPlus G S F J)

/-- **(K3)** with the (K6) first bound, in the consumer's cut vocabulary (source form of
`projection.md:62`, "`Y_{u,x} = (p − t_x)V_u + Σ_z C_z D_z` … The sum runs over the interior", with
`|A_s| ≤ d^{-αL}` per block, `projection.md` (K1), "For any `α < 1` as close to one as desired", and
`projection.md:83` "`|K| ≤ C_α d^{−α|Γ|}`"): on a `K`-balanced geodesic forward cut, at `σ_u = 0`,
`t_x − σ_x = Σ_z C_z D_z` with `D_z = hbRes μ z`, coefficients omitting `σ_z` and bounded by
`C d^{-α·depth}` at the interior occurrence of `z`.  **The bound is carried here** (repair 2026-12-25
noon): (N7)/(N8) consume it at cuts (`levels.md:91` "Apply (K3) from `w` with an arbitrarily small
loss in the exponent").  The passage from SC-PROJECTION's layout form is the frozen node
`N.k3_bridge : K3BridgeStmt d` (`SCLevelsK3Stmts.lean`): `k3_graph` plus the (K6) first bound at
balance constant `K`. -/
def K3Iface (d : ℕ) : Prop :=
  ∀ (K : ℕ) (α : ℝ), α < 1 → ∃ C : ℝ, 0 ≤ C ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) → ∀ (u x : V) (T : Cut V d), G.Adj u x →
        SCCutsPre.IsCut G d x (some u) T → SCCutsPre.IsGeod d G x T →
        SCCutsPre.IsBal d (some u) K T →
        ∃ Cz : V → (V → Bool) → ℝ,
          (∀ σ, 0 < SCCutsPre.muC G d σ → σ u = false →
            fcCut G d u T σ - SCCutsPre.occB x σ =
              ∑ z, Cz z σ * SCProb.hbRes (SCCutsPre.muC G d) z σ) ∧
          (∀ z σ, Cz z (SCProb.flipAt σ z) = Cz z σ) ∧
          (∀ z σ, 0 < SCCutsPre.muC G d σ →
            |Cz z σ| ≤ C * ∑ γ ∈ T.S.filter (fun γ => T.lab γ = z),
              (d : ℝ) ^ (-(α * (γ.length : ℝ))))

/-- **(P2)**, `F_i` form on full cuts with bundled (Q1) path cost: **verbatim the CUTS-P2 frozen
statement `SCCutsP2.P2FFullPCStmt`** (`SCCutsP2Defs.lean`, frozen sha256
`05a704f027e8cb42d6c4ffeb9bc95f6f234224a524da6aa6652c85e019dfbb50`; produced by the CUTS-P2 target
`p2_f_full_pc`; source `cuts.md:5–21`): for every constant triple `(K, C, m)` there is a (Q1) path
cost `Z` with `log E_μ exp(c Σ_i F_i²) ≤ C'(Z(P) + Σ_i V_i)` for directed rows `(a_i, x_i)`,
`x_i ∈ A`, multiplicity `≤ m`, `V_i ∈ [V₀(x_i), 1]` and (P1) full cuts of balance `K` at
`n_i = ⌈log_d 1/V_i⌉`.  Repair 2026-12-25 noon: the path cost is existential per constant triple,
as CUTS-P2 delivers it (INTERFACES.md blocking mismatch 3).  The full form is used, not CUTS-P2's
forward form `P2FwdPCStmt`: the latter fixes balance `4` (`FwdSpecOK.adm`), while the actual-cap
trees of (N17) are balanced only up to a constant (`levels.md:253` "promoting a parent … preserves
balance up to a constant"); the forward-to-full passage is `FrowFwdIface` plus the completion
hypothesis of `LVN17Stmt`. -/
abbrev P2Iface (d : ℕ) : Prop := SCCutsP2.P2FFullPCStmt d

/-- **Forward-part invariance of `F_i`**: verbatim the CUTS-P2 frozen statement
`SCCutsP2.FrowEqFwdPartStmt` (same file and sha256; produced by the CUTS-P2 export `frow_fwdPart`;
`cuts.md:17` "The latter needs just the forward part", `cuts.md:22`). -/
abbrev FrowFwdIface (d : ℕ) : Prop := SCCutsP2.FrowEqFwdPartStmt d

/-! ## 1. (N5), CAP-RET -/

/-- **LV-N5** (`levels.md:55`, sharpened in LEVELS-VERDICT §1.4 / §5.1: "#{p : a^±_p ≤ h} ≤
C(1+h)⁶d^{2h+1}Z, per pivot"; inputs (N1a), (P4), `D ≤ CV₀`): with the explicit path cost
`Z = zN5` (pair cost of (N1a) plus the backbone sum of `V₀`). -/
def LVN5Stmt (d : ℕ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj], (∀ v, G.degree v ≤ d + 1) → ∀ (v : ℕ → V) (N : ℕ), IsBackbone G v N →
      ∀ h : ℕ,
        ((capCntM G v N h : ℕ) : ℝ) ≤ C * (1 + (h : ℝ)) ^ 6 * (d : ℝ) ^ (2 * h + 1) *
          zN5 G d (bbList v N) ∧
        ((capCntP G v N h : ℕ) : ℝ) ≤ C * (1 + (h : ℝ)) ^ 6 * (d : ℝ) ^ (2 * h + 1) *
          zN5 G d (bbList v N)

open Classical in
/-- **[N5-CYC] the cycle part of (N5)** (`levels.md:57`: "in a breadth-first tree with an extra edge we
get a simple stem of length `k` to a cycle of length `l` with `2k+l ≤ 2h+1`. The indicator is at
most `d^{2h+1}Σ_{k≤h}G_kD(v_i)`. Use (P4) and the sum of `V₀` on the backbone"): the pivots whose
induced ball of some radius `h' ∈ [1, h]` contains a cycle (the cycle half of `a_i^± ≤ h`). -/
def N5CycStmt (d : ℕ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj], (∀ v, G.degree v ≤ d + 1) → ∀ (v : ℕ → V) (N : ℕ), IsBackbone G v N →
      ∀ h : ℕ,
        (((range (N + 1)).filter (fun i => ∃ h', 1 ≤ h' ∧ h' ≤ h ∧
            ¬ (G.induce (SC.Phi.Geo3.ballLv G (v i) h')).IsAcyclic)).card : ℝ) ≤
          C * (1 + (h : ℝ)) ^ 6 * (d : ℝ) ^ (2 * h + 1) *
            ∑ x ∈ (bbList v N).toFinset, SCCutsPre.V0c G d x

open Classical in
/-- **[N5-LAG] the lag part of (N5)** (`levels.md:57`: "The second test gives a nonnatural geodesic to
a different pivot, covered by (N1)"): the pivots whose ball of some radius `h' ∈ [1, h]` contains a
pivot at lag `> h'` (the lag half of `a_i^± ≤ h`, both sides), counted by the (N1a) pair cost. -/
def N5LagStmt (d : ℕ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj], (∀ v, G.degree v ≤ d + 1) → ∀ (v : ℕ → V) (N : ℕ), IsBackbone G v N →
      ∀ h : ℕ,
        (((range (N + 1)).filter (fun i => ∃ h', 1 ≤ h' ∧ h' ≤ h ∧ ∃ j, j ≤ N ∧
            (j + h' < i ∨ i + h' < j) ∧ v j ∈ SC.Phi.Geo3.ballLv G (v i) h')).card : ℝ) ≤
          C * (1 + (h : ℝ)) ^ 6 * (d : ℝ) ^ (2 * h + 1) * SCPathCount.pcN1a d V G (bbList v N)

/-- **LV-CAPRET** (LEVELS-VERDICT §1.4: "The same two facts give `V₀(v_i) ≥ c(1+a)^{−5}d^{−(2a+1)}`, so
`R_i ≤ R* ≤ 2a + 5log_d(1+a) + C < H_i ≤ F_i` for `C₋ ≥ C₀(d)`"; inputs (P4) and `D ≤ CV₀`): a cycle
in the induced ball of radius `a` about a pivot `c` caps `R* = ⌈log_d 1/V₀(x)⌉` at every slot `x` of
`c` by `C₋(1+a)`, for all `C₋ ≥ C₀`. -/
def LVCapRetStmt (d : ℕ) : Prop :=
  ∃ C₀ : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    (∀ v, G.degree v ≤ d + 1) → ∀ (c x : V) (a : ℕ), G.Adj c x →
      ¬ (G.induce (SC.Phi.Geo3.ballLv G c a)).IsAcyclic →
      ∀ Cm : ℕ, C₀ ≤ Cm → SCTransport.rIdx d (SCCutsPre.V0c G d x) ≤ Cm * (1 + a)

/-! ## 2. (N6), strong form (shared with SC-GEOMETRY (G1)) -/

/-- **[N6-NCE] no common arm endpoint** (LEVELS-VERDICT §1.1, steps 1–2: "Let `j < i` be in `J` with
length-`h` arms ending at a common `z` … both arms lie in the induced ball `B(v_i, 2h)`. Since
`a_i⁻ > 2h`, that ball is a tree … the arm `v_j → z` passes through `v_i` and has length
`(i−j)+h > h`. Contradiction."): distinct pivots with `a⁻ ≥ 2h+1` have no common endpoint of arms of
length `h`. -/
def N6NceStmt (d : ℕ) : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    (∀ v, G.degree v ≤ d + 1) → ∀ (v : ℕ → V) (N : ℕ), IsBackbone G v N →
      ∀ (h i j : ℕ), i ≤ N → j ≤ N → i ≠ j →
        (((2 * h + 1 : ℕ) : ℕ∞) ≤ SC.Phi.Geo3.aMinus G v i) →
        (((2 * h + 1 : ℕ) : ℕ∞) ≤ SC.Phi.Geo3.aMinus G v j) →
        ∀ A ∈ arms G v i h, ∀ B ∈ arms G v j h, A.getLast? ≠ B.getLast?

/-- **[N6-COL] the column bound** (LEVELS-VERDICT §1.1 step 4: "Group the length-`r` arms by their
`h`-prefix endpoint `w`. There are at most `(d+1)d^{r−h−1}` reversed suffixes from `z`, and each `w`
carries at most one pivot of `J` by step 2. This gives the column bound"; `levels.md:62`): for
`J ⊆ {a⁻ ≥ 2h+1}`, `Σ_{i∈J} T_r(i,z) ≤ ((d+1)/d) d^{-h}` for every `r ≥ h` (the source's `m₀ = 1`;
rows carrying several prescriptions per pivot multiply by `m₀`). -/
def N6ColStmt (d : ℕ) : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    (∀ v, G.degree v ≤ d + 1) → ∀ (v : ℕ → V) (N : ℕ), IsBackbone G v N →
      ∀ (h : ℕ) (J : Finset ℕ),
        (∀ i ∈ J, i ≤ N ∧ ((2 * h + 1 : ℕ) : ℕ∞) ≤ SC.Phi.Geo3.aMinus G v i) →
        ∀ r : ℕ, h ≤ r → ∀ z : V,
          ∑ i ∈ J, armT G d v i r z ≤ ((d : ℝ) + 1) / d * ((d : ℝ)⁻¹) ^ h

/-- **[N6-ROW] the row bound** (`levels.md:59`: "The row and column sums are bounded by forward and
reverse enumeration"): `Σ_z T_r(i,z) ≤ (d+1)/d` (the first step avoids the incoming edge or has
`≤ d+1` choices at `i = 0`; every later step `≤ d`). -/
def N6RowStmt (d : ℕ) : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    (∀ v, G.degree v ≤ d + 1) → ∀ (v : ℕ → V) (i r : ℕ),
      ∑ z, armT G d v i r z ≤ ((d : ℝ) + 1) / d

/-- **LV-N6, strong form** (LEVELS-VERDICT §1.1 / §5.1 LV-N6; PROBE3-SYNTHESIS §2.3: "(G1) is an
instance of LEVELS's strong-form (N6)"; `levels.md:62` (N6)): arms are **all** simple paths from the
pivot avoiding the incoming edge; for `J ⊆ {i ≤ N : a⁻ ≥ 2h+1}`: (a) no common arm endpoint at length
`h`; (b) column sums `≤ ((d+1)/d)d^{-h}` for every `r ≥ h`; (c) row sums `≤ (d+1)/d`; (d) the Schur
bound `‖T_r|_J‖_{2→2} ≤ ((d+1)/d) d^{-h/2}` in bilinear form, `Σ_{i∈J}Σ_z x_i T_r(i,z) y_z ≤
((d+1)/d) d^{-h/2}·(Σ_J x² + Σ y²)/2` for all real `x, y` (equivalent to the norm bound by scaling).
At `h = 0` this is the trivial bound. -/
def LVN6Stmt (d : ℕ) : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    (∀ v, G.degree v ≤ d + 1) → ∀ (v : ℕ → V) (N : ℕ), IsBackbone G v N →
      ∀ (h : ℕ) (J : Finset ℕ),
        (∀ i ∈ J, i ≤ N ∧ ((2 * h + 1 : ℕ) : ℕ∞) ≤ SC.Phi.Geo3.aMinus G v i) →
        (∀ i ∈ J, ∀ j ∈ J, i ≠ j → ∀ A ∈ arms G v i h, ∀ B ∈ arms G v j h,
            A.getLast? ≠ B.getLast?) ∧
        (∀ r : ℕ, h ≤ r → ∀ z : V,
            ∑ i ∈ J, armT G d v i r z ≤ ((d : ℝ) + 1) / d * ((d : ℝ)⁻¹) ^ h) ∧
        (∀ i r : ℕ, ∑ z, armT G d v i r z ≤ ((d : ℝ) + 1) / d) ∧
        (∀ r : ℕ, h ≤ r → ∀ (x : ℕ → ℝ) (y : V → ℝ),
            ∑ i ∈ J, ∑ z, |x i| * armT G d v i r z * |y z| ≤
              ((d : ℝ) + 1) / d * ((Real.sqrt d)⁻¹) ^ h *
                ((∑ i ∈ J, x i ^ 2) + ∑ z, y z ^ 2) / 2)

/-! ## 3. Nested pairs: (N7)/(N8), the norm and individual inputs, (N9w) -/

section Pairs

variable {V : Type} [Fintype V] [DecidableEq V]

/-- **A cut or an explicit pin** at the root (`levels.md:69` "Use the explicit spin on an empty cut";
`projection.md:62` "When a cut promoted to `x`, `t_x = σ_x` and there are no residuals"). -/
def IsCutOrPin (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) (x a : V) (T : Cut V d) : Prop :=
  SCCutsPre.IsCut G d x (some a) T ∨ (T.S = ∅ ∧ T.P = {[]} ∧ T.lab [] = x)

/-- **The hypotheses of a nested change** (`levels.md:69`; LEVELS-VERDICT §1.2 (H2)): the deeper tree
`T₂` is a geodesic forward cut at `x = T₂.lab []` with vacant predecessor `a`; the shallower `T₁` is a
shortening of `T₂` (a cut or the explicit pin at `x`); both are balanced with constant `K`; both
have their real leaves at depth in `[c_t r − C₀, C₁ r]` and interior depth `≤ C₁ r`. -/
def TreePairOK (G : SimpleGraph V) [DecidableRel G.Adj] (d K : ℕ) (ct C0 C1 : ℝ) (r : ℕ) (a : V)
    (T₁ T₂ : Cut V d) : Prop :=
  G.Adj a (T₂.lab []) ∧ IsCutOrPin G d (T₂.lab []) a T₁ ∧
    SCCutsPre.IsCut G d (T₂.lab []) (some a) T₂ ∧ SCCutsPre.IsGeod d G (T₂.lab []) T₂ ∧
    SCCutsPre.IsShortening d T₁ T₂ ∧ SCCutsPre.IsBal d (some a) K T₁ ∧
    SCCutsPre.IsBal d (some a) K T₂ ∧ LeafWin T₁ (ct * r - C0) (C1 * r) ∧
    LeafWin T₂ (ct * r - C0) (C1 * r)

end Pairs

/-- **[TREE] (N7)+(N8) for one nested change** (`levels.md:71–94`: "There are functions `c_{iz}`
omitting `σ_z` and nonnegative deterministic matrices `L, B` such that `S_i = Σ_z c_{iz}D_z + ξ_i`,
`|c_{iz}| ≤ L_{iz}`, `|ξ_i| ≤ Ce^{−cr}`, `δ_zS_i ≤ B_{iz}` … One can take `B ≤ C_ε e^{εr}Q`,
`L ≤ C_ε e^{εr}QΣ_{j≤Cr}N_j`"; the coupling error at the shallow terminals, `levels.md:86`): for every
nested pair with the hypotheses `TreePairOK`, `D_z` the full-graph heat-bath residual of the critical
law.  Inputs: (K3) (INTERFACE-PENDING) and the cut Markov bridge (CUTS-PRE, frozen); planned reuse in
the docstring of the node. -/
def TreeStmt (d : ℕ) : Prop :=
  ∀ (K : ℕ) (ct C0 C1 : ℝ), 0 < ct → ∃ C2 : ℕ, ∀ ε : ℝ, 0 < ε → ∃ Ce : ℝ, 0 ≤ Ce ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) → ∀ (a : V) (T₁ T₂ : Cut V d) (r : ℕ), 1 ≤ r →
        TreePairOK G d K ct C0 C1 r a T₁ T₂ →
        ∃ (cz : V → (V → Bool) → ℝ) (ξ : (V → Bool) → ℝ),
          (∀ σ, 0 < SCCutsPre.muC G d σ →
            nestS G d a T₁ T₂ σ = ∑ z, cz z σ * SCProb.hbRes (SCCutsPre.muC G d) z σ + ξ σ) ∧
          (∀ z σ, cz z (SCProb.flipAt σ z) = cz z σ) ∧
          (∀ z σ, 0 < SCCutsPre.muC G d σ →
            |cz z σ| ≤ Ce * Real.exp (ε * r) * lW G d a T₁ T₂ (C2 * r) z) ∧
          (∀ σ, 0 < SCCutsPre.muC G d σ → |ξ σ| ≤ Ce * Real.exp (ε * r) * xiW d T₁) ∧
          (∀ z σ, 0 < SCCutsPre.muC G d σ → 0 < SCCutsPre.muC G d (SCProb.flipAt σ z) →
            |nestS G d a T₁ T₂ σ - nestS G d a T₁ T₂ (SCProb.flipAt σ z)| ≤
              Ce * Real.exp (ε * r) * qW d a T₁ T₂ z)

/-- **Rows of nested pairs** (data; LEVELS-VERDICT §1.2 (H1)–(H3)): pivot position, vacant
predecessor, shallower and deeper cut, and the prescribed route `yR` from the pivot to the root of
the pair (a vertex list). -/
structure NPRows (V : Type) (d : ℕ) (ι : Type) where
  pos : ι → ℕ
  a : ι → V
  T₁ : ι → Cut V d
  T₂ : ι → Cut V d
  yR : ι → List V

section NPRows

variable {V : Type} [Fintype V] [DecidableEq V] {d : ℕ} {ι : Type}

/-- **(H2) of LV-N9W for one row** (LEVELS-VERDICT §1.2; `levels.md:69`): the pair is a nested change
(`TreePairOK`); the prescribed route runs from the pivot `v_{pos}` to the pair's root through the
vacant predecessor, has at most `g + C_B` edges, and every real leaf route of either tree extends it
to an **arm** of the pivot ("pivot → `y_i` → `b` is a route of the pivot's original tree"; D6-LV2). -/
def NPRowOK (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) (v : ℕ → V) (N K CB : ℕ)
    (ct C0 C1 : ℝ) (g r : ℕ) (F : NPRows V d ι) (i : ι) : Prop :=
  F.pos i ≤ N ∧ TreePairOK G d K ct C0 C1 r (F.a i) (F.T₁ i) (F.T₂ i) ∧
    (F.yR i).head? = some (v (F.pos i)) ∧ (F.yR i).getLast? = some ((F.T₂ i).lab []) ∧
    (F.yR i).dropLast.getLast? = some (F.a i) ∧ (F.yR i).length ≤ g + CB + 1 ∧
    (∀ b ∈ (F.T₁ i).P, IsLvArm G v (F.pos i) (F.yR i ++ (SCCutsPre.route d (F.T₁ i) b).tail)) ∧
    (∀ b ∈ (F.T₂ i).P, IsLvArm G v (F.pos i) (F.yR i ++ (SCCutsPre.route d (F.T₂ i) b).tail))

/-- The weight scale `u_i = d^{-|y_i|}` of a row (`|y_i|` = number of edges of the prescribed
route). -/
def NPRows.u (F : NPRows V d ι) (i : ι) : ℝ := ((d : ℝ)⁻¹) ^ ((F.yR i).length - 1)

end NPRows

/-- **[NORM] the norm input of (N9w)** (`levels.md:104`: "concatenating the prescribed route with each
terminal route in `Q` costs `d^{g+O(1)}`. Therefore (N6) for `R = βr` gives `‖L‖+‖B‖ ≤ Ce^{Cg−c_3r}` by
(N8)"; LEVELS-VERDICT §1.2 "KL coefficient", including the threshold removal at `βr < R₀`): for rows
with (H2), (H1) `H ≥ βr − c_H` and at most `m₀` rows per pivot, the bilinear form of the
depth-scaled (N8) majorants `u L`, `u B` (with the constants `Ce`, `C₂` of [TREE]) on `J` is at most
`C e^{-c₂(β) r}`, uniformly in `g`. -/
def NormStmt (d : ℕ) : Prop :=
  ∀ (K CB m0 Cm C2 : ℕ) (ct C0 C1 cH Ce : ℝ), 1 / 4 ≤ ct → ct ≤ 1 / 2 → 0 ≤ C0 → 1 ≤ C1 →
    1 ≤ Cm → 0 ≤ cH → 0 ≤ Ce →
    ∀ β : ℝ, 0 < β → β ≤ 1 → ∀ ε : ℝ, 0 < ε → ε ≤ epsN9 d ct Cm β →
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        (∀ v, G.degree v ≤ d + 1) → ∀ (v : ℕ → V) (N : ℕ), IsBackbone G v N →
        ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (F : NPRows V d ι) (J : Finset ι) (g r : ℕ),
          1 ≤ r → (∀ i ∈ J, NPRowOK G d v N K CB ct C0 C1 g r F i) →
          (∀ i ∈ J, ((⌈β * r - cH⌉₊ : ℕ) : ℕ∞) ≤ SC.Phi.Geo3.capHi G v Cm (F.pos i)) →
          (∀ p, (J.filter (fun i => F.pos i = p)).card ≤ m0) →
          ∀ y : ι → ℝ, (∀ i, 0 ≤ y i) →
            ∑ i ∈ J, ∑ i' ∈ J, y i * (∑ z,
                (F.u i * (Ce * Real.exp (ε * r) * lW G d (F.a i) (F.T₁ i) (F.T₂ i) (C2 * r) z)) *
                (F.u i' * (Ce * Real.exp (ε * r) * qW d (F.a i') (F.T₁ i') (F.T₂ i') z))) * y i' ≤
              C * Real.exp (-(c2N9 d ct Cm β ε) * r) * ∑ i ∈ J, y i ^ 2

/-- **[IND] the individual row bound** (`levels.md:82`: "both rows in (N8) have `ℓ¹` norm at most
`C_ε e^{2εr}` and `ℓ²` norm at most `Ce^{−cr}`"; `levels.md:115` "The first sum is `O(e^{−cr}|J|)` by
the individual bounds"; LEVELS-VERDICT §1.2 "Individual rows": Kraft, `‖Q‖₂² ≤ Δd^{−min l}Σ_b d^{−l_b}`,
`Σ_z L_izB_iz + ξ_i² ≤ Cr²e^{2εr}d^{−c_t r}`): for a nested pair with `TreePairOK`,
`Σ_z L_z B_z + ξ̄² ≤ C e^{-c₁ r}`, `c₁ = c_t log d − 3ε`, free of `β`, `C_±`, `g`. -/
def IndStmt (d : ℕ) : Prop :=
  ∀ (K C2 : ℕ) (ct C0 C1 Ce : ℝ), 0 < ct → ct ≤ 1 / 2 → 0 ≤ C0 → 1 ≤ C1 → 0 ≤ Ce →
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧
      ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        (∀ v, G.degree v ≤ d + 1) → ∀ (a : V) (T₁ T₂ : Cut V d) (r : ℕ), 1 ≤ r →
          TreePairOK G d K ct C0 C1 r a T₁ T₂ →
          ∑ z, (Ce * Real.exp (ε * r) * lW G d a T₁ T₂ (C2 * r) z) *
              (Ce * Real.exp (ε * r) * qW d a T₁ T₂ z) +
            (Ce * Real.exp (ε * r) * xiW d T₁) ^ 2 ≤
          C * Real.exp (-(c1N9 d ct ε) * r)

/-- **LV-N9W** (LEVELS-VERDICT §1.2 "Statement I endorse", §5.1 LV-N9W; `levels.md:99–115` (N9),
(N9′) of WN F6, (U5)): the single weighted lemma.  *Fixed data* `d, K, C_B, m₀, C₋ ≥ 1, c_t ∈ [1/4,
1/2]` (`c_t = ½ − 1/A₀`), the window constants and `c_H`; *constants* `∀β ∈ (0,1] ∀ε ∈ (0, ε(β)] ∃C`;
*hypotheses* (H1) `H_{v(i)} ≥ βr − c_H` with at most `m₀` rows per pivot, (H2) `NPRowOK` (the
prescribed vertex in the original tree, the nested change at it, its depth window — the generic form
of "`r ≥ A₀(1+g)`", see [WIN]), (H3) `0 ≤ w_i ≤ W d^{-|y_i|}`, `W ≥ 1`; *conclusion*
`E_ν Σ_J w_i²S_i² ≤ C e^{−c₁r}Σ_J w_i² + C W² e^{−c₂(β)r} KL(ν‖μ)` for every law `ν ≪ μ`.
**No `R₀/β` threshold** (absorbed into `C(β)`); instances (N9) `w ≡ 1, W = d^{g+C_B}`, (N9′) `w = d^{-|y|},
W = 1`, (U5) `w = d^{-g}, W = d^{C_B}` (`Probe3LEVELS.wt_n9`, `wt_n9p`, `wt_u5`). -/
def LVN9WStmt (d : ℕ) : Prop :=
  ∀ (K CB m0 Cm : ℕ) (ct C0 C1 cH : ℝ), 1 / 4 ≤ ct → ct ≤ 1 / 2 → 0 ≤ C0 → 1 ≤ C1 → 1 ≤ Cm →
    0 ≤ cH →
    ∀ β : ℝ, 0 < β → β ≤ 1 → ∀ ε : ℝ, 0 < ε → ε ≤ epsN9 d ct Cm β →
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        (∀ v, G.degree v ≤ d + 1) → ∀ (v : ℕ → V) (N : ℕ), IsBackbone G v N →
        ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (F : NPRows V d ι) (J : Finset ι) (g r : ℕ)
          (w : ι → ℝ) (W : ℝ), 1 ≤ r → 1 ≤ W →
          (∀ i ∈ J, NPRowOK G d v N K CB ct C0 C1 g r F i) →
          (∀ i ∈ J, ((⌈β * r - cH⌉₊ : ℕ) : ℕ∞) ≤ SC.Phi.Geo3.capHi G v Cm (F.pos i)) →
          (∀ p, (J.filter (fun i => F.pos i = p)).card ≤ m0) →
          (∀ i, 0 ≤ w i) → (∀ i ∈ J, w i ≤ W * F.u i) →
          ∀ ν : (V → Bool) → ℝ, (∀ σ, 0 ≤ ν σ) → ∑ σ, ν σ = 1 →
            (∀ σ, SCCutsPre.muC G d σ = 0 → ν σ = 0) →
            ∑ σ, ν σ * ∑ i ∈ J, (w i * nestS G d (F.a i) (F.T₁ i) (F.T₂ i) σ) ^ 2 ≤
              C * Real.exp (-(c1N9 d ct ε) * r) * ∑ i ∈ J, w i ^ 2 +
                C * W ^ 2 * Real.exp (-(c2N9 d ct Cm β ε) * r) * SCProb.kl ν (SCCutsPre.muC G d)

/-! ## 4. Rows of the levels engine, the window, (N15) -/

section RowOKs

variable {V : Type} [Fintype V] [DecidableEq V] {d : ℕ} {ι : Type}

/-- **A levels row** (`levels.md:26–39`, D6-LV2): the pivot position is on the backbone; the slot root
is a forward neighbour of the pivot (not the incoming edge, `levels.md:59` "starting in any forward
slot"); `V₀(x_i) ≤ W_i ≤ 1` and the original cut is (P1)-admissible at `W_i` (forward at the pivot;
`levels.md:39` "The first follows from the balance calculation in (P1)"); the prescription is an
interior word of the original cut with at most `g + C_B` steps (`levels.md:69`). -/
structure RowOK (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) (v : ℕ → V) (N K Cadm CB g : ℕ)
    (F : LvRows V d ι) (i : ι) : Prop where
  pos_le : F.pos i ≤ N
  adj : G.Adj (v (F.pos i)) (F.x i)
  fwd : 1 ≤ F.pos i → F.x i ≠ v (F.pos i - 1)
  wlo : SCCutsPre.V0c G d (F.x i) ≤ F.W i
  whi : F.W i ≤ 1
  adm : SCCutsPre.IsAdmCut G d G K Cadm (F.x i) (some (v (F.pos i))) (F.R i) (F.W i) (F.T i)
  ymem : F.y i ∈ (F.T i).S
  ylen : (F.y i).length ≤ g + CB

/-- The nested-pair rows of a levels row system at level `r` (on `ι × Fin 3`). -/
def LvRows.toNP (F : LvRows V d ι) (v : ℕ → V) (r : ℕ) : NPRows V d (ι × Fin 3) where
  pos x := F.pos x.1
  a x := F.apre v x.1
  T₁ x := (rowPair F r x).1
  T₂ x := (rowPair F r x).2
  yR x := F.yR v x.1

end RowOKs

/-- **[WIN] the depth window of the truncated rows** (`levels.md:69`: "A changed row at `r < R_i` with
`r ≥ A₀(1+g)`, `A₀` large enough, has all terminal depths between `cr` and `Cr` from `y`, by (N3).
Consecutive depths can be compared in at most three nested changes by using the unpromoted trees
between them … All trees have uniformly bounded balance"; LEVELS-VERDICT §1.2 "Individual rows":
"Original leaves have depth `≥ (R_i−1)/2 − O(1)` by (N3) … Promotions shift by `≤ 1`"; `projection.md:24`
"Promotion removes at most a bounded-depth piece by the same balance condition"): for a levels row
and `A₀(1+g) ≤ r < R_i`, `A₀` large enough (`C_B < A₀`), each of the three nested pairs satisfies
(H2) (`NPRowOK`) with `c_t = ½ − 1/A₀`, `C₁ = 2`, balance `2K`, and the prescribed route counted with
its pivot step (`C_B + 1` edges beyond `g`; `RowOK.ylen` bounds the tree word `y`, the route `yR`
adds the edge pivot → slot root).  Repair 2026-12-25 noon: the frozen v1 form (`C_B` in `NPRowOK`, no
`C_B < A₀`) is refuted in `SCLevelsN_win.lean` (v1 defects: route length off by one; `|y| < r` not
implied). -/
def WinStmt (d : ℕ) : Prop :=
  ∀ (K Cadm A0 CB : ℕ), 4 ≤ A0 → CB < A0 → ∃ C0 : ℝ, 0 ≤ C0 ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) → ∀ (v : ℕ → V) (N : ℕ), IsBackbone G v N →
      ∀ {ι : Type} (F : LvRows V d ι) (g r : ℕ) (i : ι),
        RowOK G d v N K Cadm CB g F i → A0 * (1 + g) ≤ r → r < F.R i → ∀ k : Fin 3,
          NPRowOK G d v N (2 * K) (CB + 1) (1 / 2 - 1 / (A0 : ℝ)) C0 2 g r (F.toNP v r) (i, k)

/-- **LV-N15** (`levels.md:227–240` (N15); LEVELS-VERDICT §1.3, §5.1 LV-N15; PROBE3-SYNTHESIS §4.3:
"∃κ before ω; ∀(K_B, C_B) ∃N_*, C; per level, K once; monotone in C₊"), per level `r`, summed over
the rows of one window (or the directional family), **K counted once**, never per row:

`E_ν Σ_i (|A_i(r)|² + |E_i(r)|) ≤ Cn15 · e^{−κ₀ r} (Z + KL(ν‖μ))`,

with the closed forms `κ₀ = kappa0 c₁ c₂(1) c₂(1/M₀) g₁₃ b₅ δ c₁₄ C₋ C₊ M₀` and
`Cn15 m₀ C₅ C₁ (C₂ d^{2(g+C_B+1)}) (C₃ d^{2(g+C_B+1)}) C_sel C₁₃ C₁₄` of the probe (`Probe3LEVELS.kappa0`, `Cn15`), `c₁ = c1N9`,
`c₂(β) = c2N9`, `b₅ = 3 log d`, `Z = zN5`.

*Order of constants.* Fixed data `(K, C_adm, A₀ ≥ 4, C_B, m₀)` with `C_B < A₀` (`levels.md:69`
"`A₀` large enough"; repair 2026-12-25 noon, the input of [WIN]) (`m₀` rows per pivot, prescriptions
included); then `C₋ ≥ 1`, `M₀ ≥ 1`, `ε ≤ ε(1/M₀)`;
then **∃ the prefactors `C₅, C₁, C₂, C₃`**; then **∀ `C₊`** (U-22: the prefactors and rates are
`C₊`-free) and ∀ the record constants of the §4 interface; then every instance (graph, backbone,
rows of any window — U-m —, status tables `pm` — uniform in τ —, `g`, `r ≥ M(1+g)+N_*` with `M ≥ A₀`,
the law `ν ≪ μ`).  The explicit factor `d^{2(g+C_B+1)}` is the source's "up to an `e^{Cg}` factor"
(`levels.md:235, 240`: the unweighted norm of rows whose prescriptions have depth `≤ g + C_B`),
absorbed later by `M` (`Probe3LEVELS.absorb_g`).  `κ₀ > 0` under the order of PARAMS rows 29a–38b
is `lv_kappa0_pos`.

*The §4 record interface* (INTERFACE-PENDING, SC-LEVELS round 1: the retention rule, the record and
the first retained level `ℓ` are D6/levels definitions not yet frozen; the hypotheses below are
exactly the probe's `hsel`, `hsz`, `hN13`, `hA3pt`, `hN14`, each one sentence of `levels.md`):
`hsel` (`levels.md:236` "the set is determined by it and the fixed path", one direction),
`hsz` ("The number of candidates is at most the record size"), `hN13` ((N13) for this `ν`,
`levels.md:203–205`), `hA3pt` (`levels.md:238` "a tested change at `r ≥ N_g` is at most `a` in
magnitude except for an unretained mark", `a = e^{−δr}`), `hN14` (the (N14) consequence on every
deterministic candidate set of size `≤ C_cand e^{b_cand r}Z`, `levels.md:215`, for this `ν`, **over
row-changes**, which `Probe3LEVELS.n14_rows_of_labels` derives from (N14) over distinct labels). -/
def LVN15Stmt (d : ℕ) : Prop :=
  ∀ (K Cadm A0 CB m0 : ℕ), 4 ≤ A0 → CB < A0 → ∀ (Cm M0 : ℕ), 1 ≤ Cm → 1 ≤ M0 →
    ∀ ε : ℝ, 0 < ε → ε ≤ epsN9 d (1 / 2 - 1 / (A0 : ℝ)) Cm (1 / (M0 : ℝ)) →
    ∃ C5 C1 C2 C3 : ℝ, 0 ≤ C5 ∧ 0 ≤ C1 ∧ 0 ≤ C2 ∧ 0 ≤ C3 ∧
    ∀ (Cp : ℕ), 1 ≤ Cp →
    ∀ (Csel C13 g13 C14 c14 Ccand bcand δ : ℝ), 0 ≤ Csel → 0 ≤ C13 → 0 ≤ g13 →
      0 ≤ C14 → 3 * (m0 : ℝ) * C5 ≤ Ccand → b5N5 d / (M0 * Cm) ≤ bcand →
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) → ∀ (v : ℕ → V) (N : ℕ), IsBackbone G v N →
      ∀ {ι ρ : Type} [Fintype ι] [DecidableEq ι] [Fintype ρ] [DecidableEq ρ]
        (F : LvRows V d ι) (g M Nstar r : ℕ), A0 ≤ M → M * (1 + g) + Nstar ≤ r →
        (∀ i, RowOK G d v N K Cadm CB g F i) →
        (∀ p, (univ.filter (fun i => F.pos i = p)).card ≤ m0) →
      ∀ (ν : (V → Bool) → ℝ), (∀ σ, 0 ≤ ν σ) → ∑ σ, ν σ = 1 →
        (∀ σ, SCCutsPre.muC G d σ = 0 → ν σ = 0) →
      ∀ (ell : ι → (V → Bool) → ℕ) (Rec : (V → Bool) → ρ) (sel : ρ → ι → Prop) (sz : ρ → ℝ)
        (U : ι × Fin 3 → (V → Bool) → Prop) (a : ℝ),
        -- the §4 record interface
        (∀ σ i, r < F.R i → ell i σ ≤ r → (r : ℕ∞) < SC.Phi.Geo3.capHi G v Cm (F.pos i) →
          sel (Rec σ) i) →
        (∀ q, ∑ i, Probe3LEVELS.ind
            (Probe3LEVELS.gRec r F.R (fun j => SC.Phi.Geo3.capHi G v Cm (F.pos j)) sel q i) ≤
          Csel * sz q) →
        (∀ q, 0 ≤ sz q) →
        (∑ σ, ν σ * sz (Rec σ) + SCProb.entR ν Rec ≤
          C13 * Real.exp (g13 * r) * (zN5 G d (bbList v N) + SCProb.kl ν (SCCutsPre.muC G d))) →
        0 ≤ a → a ≤ Real.exp (-δ * r) →
        (∀ x : ι × Fin 3, ∀ σ, r < F.R x.1 → M * (1 + g) + Nstar ≤ r → r < ell x.1 σ →
          |rowS G v F r x σ| ≤ a ∨ U x σ) →
        (∀ I : Finset (ι × Fin 3),
          (I.card : ℝ) ≤ Ccand * Real.exp (bcand * r) * zN5 G d (bbList v N) →
          ∑ σ, ν σ * ∑ x ∈ I, Probe3LEVELS.ind (U x σ) ≤
            C14 * Real.exp (-c14 * r) *
              (zN5 G d (bbList v N) + SCProb.kl ν (SCCutsPre.muC G d))) →
        ∑ σ, ν σ * ∑ i, (rowA G v Cm F r ell i σ ^ 2 + |rowE G v N Cm Cp F r i σ|) ≤
          Probe3LEVELS.Cn15 m0 C5 C1 (C2 * (d : ℝ) ^ (2 * (g + CB + 1)))
              (C3 * (d : ℝ) ^ (2 * (g + CB + 1))) Csel C13 C14 *
            Real.exp (-(Probe3LEVELS.kappa0 (c1N9 d (1 / 2 - 1 / (A0 : ℝ)) ε)
              (c2N9 d (1 / 2 - 1 / (A0 : ℝ)) Cm 1 ε) (c2N9 d (1 / 2 - 1 / (A0 : ℝ)) Cm (1 / (M0 : ℝ)) ε)
              g13 (b5N5 d) δ c14 Cm Cp M0) * r) *
            (zN5 G d (bbList v N) + SCProb.kl ν (SCCutsPre.muC G d))

/-- **LV-MONO** (LEVELS-VERDICT §1.3 "C₊-monotonicity", packet C5; PARAMS U-22): the (N15) left side
is pointwise non-increasing in `C₊` (`A_i(r)` does not involve `F`; `|E_i(r)| = 1[F ≤ r < H]|D|` is
non-increasing in `F = C₊(1+a⁺)`). -/
def LVMonoStmt (d : ℕ) : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (v : ℕ → V) (N Cm Cp Cp' : ℕ), Cp ≤ Cp' →
    ∀ {ι : Type} [Fintype ι] (F : LvRows V d ι) (r : ℕ) (ell : ι → (V → Bool) → ℕ) (i : ι)
      (σ : V → Bool),
      rowA G v Cm F r ell i σ ^ 2 + |rowE G v N Cm Cp' F r i σ| ≤
        rowA G v Cm F r ell i σ ^ 2 + |rowE G v N Cm Cp F r i σ|

/-! ## 5. (N16)/(N17) -/

section Score

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ}
  {ι : Type} [Fintype ι]

/-- **The (N17) score** at span exponent `b₀` (`levels.md:249`):
`Σ_i e^{−b₀m_i}[B_i² + J_i² + Σ_{r<R_i} e^{κ′r}(|A_i(r)|² + |E_i(r)|)]`, with `B_i = p − t_i(ℓ_i)` on
long rows and `J_i = p − t_i(ρ_i)` on short window rows (`levels.md:246`: "For a short window row of
§4.3 take `B_i = 0` and use the whole `p − t_i(ρ_i)` explicitly … Use zero corrections on such
rows"), `p = 1/d` (`levels.md:84`: "the forward occupancy itself there is `1/d`"), `m_i` the window
length (`0` on directional slots). -/
def n17Score (v : ℕ → V) (N Cm Cp : ℕ) (F : LvRows V d ι) (m : ι → ℕ) (short : ι → Bool)
    (ell : ι → (V → Bool) → ℕ) (b₀ κ' : ℝ) (σ : V → Bool) : ℝ :=
  ∑ i, Real.exp (-(b₀ * m i)) *
    (if short i then
      ((1 : ℝ) / d - rowT G v F i (SC.Phi.Geo3.rhoN4 G v (F.R i) Cm Cp N (F.pos i)) σ) ^ 2
    else
      ((1 : ℝ) / d - rowT G v F i (ell i σ) σ) ^ 2 +
        ∑ r ∈ range (F.R i), Real.exp (κ' * r) *
          (rowA G v Cm F r ell i σ ^ 2 + |rowE G v N Cm Cp F r i σ|))

/-- **The static bias `𝒴` of the rows** (`levels.md:255` "The change from `s_{v_i x}` to `p` costs
`C𝒴` by the lower vacancy bound"): `Σ_i (s_{v_i x_i} − p)²`, `s` the actual one-point ratio of the
critical law (cuts.md:9). -/
def yBias (v : ℕ → V) (F : LvRows V d ι) : ℝ :=
  ∑ i, (SCCutsPre.sRow (SCCutsPre.muC G d) (v (F.pos i)) (F.x i) - 1 / d) ^ 2

/-- **The (P2) parameter of a row at its actual cap** (`levels.md:253`: "at the actual caps use (P2)
with `V_i = max(W_i, d^{−H_i}, d^{−F_i})`"): `max(W_i, d^{-ρ_i})`, `ρ_i = min(R_i, H_i, F_i)` (N4);
this is the source's `V_i`, since `d^{-ρ_i} = max(d^{-R_i}, d^{-H_i}, d^{-F_i})` and `d^{-R_i} ≤ W_i`.
(Repair 2026-12-25 noon.) -/
def vAct (v : ℕ → V) (N Cm Cp : ℕ) (F : LvRows V d ι) (i : ι) : ℝ :=
  max (F.W i) (((d : ℝ)⁻¹) ^ (SC.Phi.Geo3.rhoN4 G v (F.R i) Cm Cp N (F.pos i)))

end Score

/-- **[N3-SUM] the summed (P2) price of one window** (`levels.md:253`: "The summed price per length
and offset is at most `C_ηe^{ηm}Z` by (N3) and (N5)"): on the rows of one window `(m₁, o₁)` with
bounded pivot multiplicity, the second estimate of (N3) at `η` (`levels.md:37`,
`Σ_i W_i ≤ C_η e^{ηm} Z(P)`, taken on the given row system, `C₃ = C_η`, `Zw = Z(P)`) and (N5)
(through LV-N5, caps `C₋, C₊ ≥ 3`, `levels.md:50` "large integers") give
`Σ_i V_i ≤ (2C₃ + C) e^{ηm₁}(Z(P) + Z_{N5})` for the actual-cap parameters `V_i = vAct`, with `C`
fixed before `η`, `C₃` and the instance.

Repair 2026-12-25 noon.  The v1 node asserted the (N3) window sum itself from `RowOK` alone.  That is
false: `RowOK` bounds `W_i` only by `1`, so v1 asserts `#rows ≤ C·e^{ηm}·zN5`, refuted on a long
backbone of the balanced `(d+1)`-regular tree.  `W` is a free field of `LvRows` (the (N2) marks are a
row-construction object, not defined in Lean), so (N3) enters as a hypothesis on the row system, in
its source form.  The third estimate `W_i ≤ C e^{Cm} V₀(x_i)` (`levels.md:37`) would not do: its
exponent `C` is fixed, while (N17) needs `e^{ηm}` for every `η < b₀`. -/
def N3SumStmt (d : ℕ) : Prop :=
  ∀ (K Cadm CB g Cm Cp : ℕ) (mult : ℝ), 3 ≤ Cm → 3 ≤ Cp → 0 ≤ mult → ∃ C : ℝ, 0 ≤ C ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) → ∀ (v : ℕ → V) (N : ℕ), IsBackbone G v N →
      ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (F : LvRows V d ι) (m o : ι → ℕ) (m₁ o₁ : ℕ)
        (η C₃ Zw : ℝ), 0 < η → 0 ≤ C₃ → 0 ≤ Zw →
        (∀ i, RowOK G d v N K Cadm CB g F i) →
        (∀ p, ∑ i ∈ univ.filter (fun i => m i = m₁ ∧ o i = o₁),
          Probe3LEVELS.ind (F.pos i = p) ≤ mult) →
        ∑ i ∈ univ.filter (fun i => m i = m₁ ∧ o i = o₁), F.W i ≤
          C₃ * Real.exp (η * m₁) * Zw →
        ∑ i ∈ univ.filter (fun i => m i = m₁ ∧ o i = o₁), vAct G v N Cm Cp F i ≤
          (2 * C₃ + C) * Real.exp (η * m₁) * (Zw + zN5 G d (bbList v N))

/-- **LV-N17, R3 form per status datum** (`levels.md:246–255` (N17); LEVELS-VERDICT §5.1 LV-N17: "R3
form, ∀b₀: `log ∫exp(cF_{b₀}(P,σ,τ))dμ(σ) ≤ C(Z+𝒴)`, for all `n, t, G, P, τ`, with σ the operating
(redraw) sample of law μ given τ. Never pathwise"; PROBE3-SYNTHESIS §2.9; M2 v2 route D,
`Probe2A5.N17R3`): for the structural constants there is a (Q1) path cost `Z ≥ zN5` (`levels.md:12`
"Here and below `Z` may be increased by path costs of (Q1)"), fixed before `b₀`, such that for every
`b₀ > 0` and `κ′ ∈ (0, κ)` (`κ` the rate of LV-N15 at the given constants) there are `c > 0`, `C`
fixed **before** the instance and before the status data `pm`, with
`E_μ exp(c·n17Score) ≤ exp(C(Z(P) + 𝒴))`, `σ ∼ μ` integrated inside, for every row system of all
windows `(m, o)` (rows per pivot per window `≤ mult`, at most `m + c_o` offsets at length `m`) and
every first-retained-level interface `ell` with the hypotheses below.

*Instance hypotheses* (each one sentence of the source; the first three are INTERFACE-PENDING
objects of the row construction, the D6/levels definitions of (N2), §2 and §4 not yet frozen):
* the rows are **unshifted** (`y_i = []`: `levels.md:244` "For the unshifted directional row and the
  long static window rows use `B_i = p − t_i(ℓ)`, `g = 1`"; `t_i` is "its forecast at `x` with `v_i`
  vacant", `levels.md:69`), so the score and `𝒴` are taken at the same slot `(v_i, x_i)`;
* the **second estimate of (N3)** on this row system (`levels.md:37`, "`Σ_i W_i ≤ C_ηe^{ηm}Z(P)`"),
  for every `η > 0`, with the constant function `C₃` and the (Q1) path cost `Z₃` fixed before;
* **(P1) at the actual caps, completed** (`levels.md:253` "Indeed truncation and any incidence
  modifications give (P1)", `cuts.md:22` "For a forward-only specification … Complete it with the
  predecessor branch of that tree truncated at `n_i` … This preserves (P1)"): the actual-cap forward
  tree is the forward part of a full cut, (P1)-admissible at `V_i = vAct` with constants
  `(K₂, C₂)` fixed before, on every row whose actual tree is not the explicit pin (a pin row has
  `t_i = σ_{x_i}`, "When a cut promoted to `x`, `t_x = σ_x`", `projection.md:62`; it arises only at
  `ρ_i ≤ 1` or with a real depth-one leaf, so `V_i ≥ c` and its square is paid by `Σ V_i`);
* `hlev`, the record interface packaged as the per-level (N15) bound of every window for every `ν`
  (the input of Lemma BK, which LV-N15 delivers from the record interface).

Repair 2026-12-25 noon: (a) the path cost is a (Q1) family `Z ≥ zN5` existential after the
constants, as CUTS-P2 delivers (P2) (INTERFACES.md mismatch 3; COMPOSITION-PLAN T10 shape);
(b) `C₋, C₊ ≥ 3` (`levels.md:50` "large integers"; the (N5) price of `d^{-H_i}, d^{-F_i}`);
(c) the four instance hypotheses above; in v1 the (N3) estimate came from a false node and the
score's prescribed vertex differed from `𝒴`'s slot. -/
def LVN17Stmt (d : ℕ) : Prop :=
  ∀ (K Cadm A0 CB co : ℕ), 4 ≤ A0 → ∀ (Cm Cp : ℕ), 3 ≤ Cm → 3 ≤ Cp →
  ∀ (K₂ C₂ : ℕ) (Z₃ : SCTransport.PathFam), SCTransport.IsPathCost d Z₃ → ∀ C₃ : ℝ → ℝ,
  ∀ (C15 κ mult : ℝ), 0 < C15 → 0 < κ → 0 ≤ mult →
  ∃ Z : SCTransport.PathFam, SCTransport.IsPathCost d Z ∧
    (∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) → ∀ P : List V, zN5 G d P ≤ Z V G P) ∧
  ∀ b₀ : ℝ, 0 < b₀ → ∀ κ' : ℝ, 0 < κ' → κ' < κ →
  ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) → ∀ (v : ℕ → V) (N : ℕ), IsBackbone G v N →
      ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (F : LvRows V d ι) (m o : ι → ℕ) (short : ι → Bool)
        (ell : ι → (V → Bool) → ℕ),
        (∀ i, RowOK G d v N K Cadm CB 1 F i) →
        (∀ i, F.y i = []) →
        (∀ i, o i < m i + co) →
        (∀ m₁ o₁ p, ∑ i ∈ univ.filter (fun i => m i = m₁ ∧ o i = o₁),
          Probe3LEVELS.ind (F.pos i = p) ≤ mult) →
        (∀ i σ, ell i σ ≤ F.R i) →
        -- the second estimate of (N3) on this row system (`levels.md:37`)
        (∀ η : ℝ, 0 < η → ∀ m₁ o₁ : ℕ,
          ∑ i ∈ univ.filter (fun i => m i = m₁ ∧ o i = o₁), F.W i ≤
            C₃ η * Real.exp (η * m₁) * Z₃ V G (bbList v N)) →
        -- (P1) at the actual caps, completed to a full cut (`levels.md:253`, `cuts.md:22`), on
        -- every row whose actual tree is not the explicit pin
        (∀ i, ([] : Wd d) ∈ (treeP (F.T i) (F.y i) (F.pm i)
            (SC.Phi.Geo3.rhoN4 G v (F.R i) Cm Cp N (F.pos i))).S → ∃ Tc : Cut V d,
          SCCutsPre.IsAdmCut G d G K₂ C₂ (F.x i) none
            (SCTransport.rIdx d (vAct G v N Cm Cp F i)) (vAct G v N Cm Cp F i) Tc ∧
          SCCutsPre.CutEq d (SCCutsPre.fwdPart d Tc (v (F.pos i)))
            (treeP (F.T i) (F.y i) (F.pm i) (SC.Phi.Geo3.rhoN4 G v (F.R i) Cm Cp N (F.pos i)))) →
        -- the per-level (N15) bound of every window, for every law (Lemma BK's input)
        (∀ ν : (V → Bool) → ℝ, (∀ σ, 0 ≤ ν σ) → ∑ σ, ν σ = 1 →
          (∀ σ, SCCutsPre.muC G d σ = 0 → ν σ = 0) → ∀ (m₁ o₁ r : ℕ),
          ∑ σ, ν σ * ∑ i ∈ univ.filter (fun i => m i = m₁ ∧ o i = o₁ ∧ short i = false),
              (rowA G v Cm F r ell i σ ^ 2 + |rowE G v N Cm Cp F r i σ|) ≤
            C15 * Real.exp (-κ * r) *
              (zN5 G d (bbList v N) + SCProb.kl ν (SCCutsPre.muC G d))) →
        ∑ σ, SCCutsPre.muC G d σ *
            Real.exp (c * n17Score G v N Cm Cp F m short ell b₀ κ' σ) ≤
          Real.exp (C * (Z V G (bbList v N) + yBias G v F))

/-- **[N17-GLUE] the (N17) assembly** (`levels.md:253–255`: "at the actual caps use (P2) with
`V_i = max(W_i, d^{−H_i}, d^{−F_i})` … The summed price per length and offset is at most
`C_ηe^{ηm}Z` by (N3) and (N5). The change from `s_{v_ix}` to `p` costs `C𝒴` … Thus (P2) via entropy
duality controls the actual squared observations including `J_i²` under `ν` by `C_η(K+𝒴+e^{ηm}Z)`.
For the remaining squares apply (N15), (N16) and weighted Cauchy–Schwarz in `r`. Sum with `η < b₀`
over all `m` with at most `m+O(1)` offsets and use entropy duality again"): from (P2) in the form
CUTS-P2 delivers (`P2Iface`, full cuts, path cost existential per constant triple), the forward-part
invariance of `F_i` (`FrowFwdIface`, CUTS-P2), the summed price [N3-SUM] and LV-N5, LV-N17 follows.
The (P2) rows are `(v_i, x_i)` with the completed cut of the `LVN17Stmt` hypothesis at `V_i = vAct`,
one window at a time; `F_i` of the completion equals `F_i` of the actual-cap forward tree by
`FrowFwdIface`.  Proved pieces available to the prover: `Probe3LEVELS.n16_telescope`, `n17_row_cs`,
`bk_level_sum`, `n17_from_n15`, `n15_windows`, `window_weight_sum`.  Repair 2026-12-25 noon: v1 took
(P2) at the fixed cost `zN5` with an `IsSimplePath` premise and full cuts only, which no forward row
cut satisfies (`SCLevelsN_n17_glue.lean`, comment at `hcapE`). -/
def N17GlueStmt (d : ℕ) : Prop :=
  P2Iface d → FrowFwdIface d → N3SumStmt d → LVN5Stmt d → LVN17Stmt d

end CritFPTAS.SCLevels
