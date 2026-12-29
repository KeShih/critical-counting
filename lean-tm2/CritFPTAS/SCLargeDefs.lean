import CritFPTAS.SCPositiveBasic
import CritFPTAS.SCPathCountDefs
import CritFPTAS.WalksPorts
import CritFPTAS.WalksSpectral
import CritFPTAS.SCCutsPreDefs

/-!
# SC-LARGE (obligation `sclarge`): definitions and Prop forms (sorry-free)

Design report: `formalization/reports/SCLARGE-design.md`. Source: `proof/large.md` (L1)–(L10)
(sha256 in the report), with the REG-NET merge M-8 (`SPINCORE-SIMPLIFIED.md`; corrected by
`G2-transport-positive-large.check.md` S10: bias through `c_b·s`, `c_b = 1/12` for (L1), `1/4` for
(P20)), PATHCOUNT-N1 (SC35-4, (L4)), TC (M-3, large §5.2), RP (M-4), F:WALKS ((L9)).

This module holds **only fixed definitions and the `Prop` forms** (P16). Proved helpers and the
assemblies are in `SCLargeBasic.lean`; the open nodes in `SCLargeNodes.lean`; the targets in
`SCLarge.lean`; the round-1 split statements in `SCLargeSplit.lean`.

**Version v1 (statement review, round 1, 2026-12-23; design log §13).** (S1) (L2): the
factorization needs depth `s ≥ 2` (at `s = 1` the predecessor lies on the sphere; review
counterexample `not_L2`); (S2) REG-NET rows have depth `≥ 2`; (S3) (L4) holds from a scale `k₁` on
("for all sufficiently large `R`"; review counterexample at `k = 0`); (S4) reuse: the full ball,
the conditional expectation and the law class are the frozen CUTS-PRE definitions
`SCCutsPre.FullBall`, `SCCutsPre.condE`, `SCCutsPre.LamOK` (`SCCutsPreDefs.lean`, frozen v1
sha256 `8cce2a32…8d23`; bodies identical to the round-0 local copies, which are removed).

## Objects (large.md §1)

* **Forward predictions.** `fwdOcc G d σ n u v` is "the root occupancy with predecessor vacant and
  the level-`s` spins fixed" in the forward tree of the dart `u → v`, by the critical recursion
  `p = λ_c ∏(1−p_w)/(1+λ_c∏(1−p_w))` over the `≤ d` forward neighbours, with the level-`n` spins
  taken from `σ` ("All level-`s` spins are from the actual sample") and the critical activity
  everywhere ("`p_i^out` uses the restored critical activity at `z`"). On a full tree ball this is
  the exact conditional occupancy; as a definition it is the fixed recursion on any graph.
  `fwdF = p − p^out` with `p = 1/d` (`F_i`), `fwdLog = log((1−p^out)/q)` (§5.2's `z₀`).
* **Projection.** `Yobs` (`Y_i = p(1−σ_a)−σ_z`, and `φ_α(p)−σ_z` at a missing predecessor with head
  activity `αλ_c`: one formula `φ_{λ_z/λ_c}(p)(1−σ_a)−σ_z`, since `φ_1(p) = p` and `σ_a = 0` a.s.
  at a missing predecessor), `phiA`, `sphere` (the level-`s` sites of the full ball: ends of simple
  paths of `s` edges), `SCCutsPre.condE` (`E_μ[f | σ_B]`, reused), `Mproj`
  (`M_i = E_μ[Y_i | level-s spins]`, "In the full ambient ball").
* **Local hypotheses.** `SCCutsPre.FullBall` ("full tree ball", reused), `SCCutsPre.LamOK`
  (activities in `{0} ∪ [λ₋, λ_c]`, reused), `fwdPaths` (forward simple paths from a dart),
  `CritBranch` ("full critical forward tree down to a common level `s`", with "a missing
  predecessor … and a changed positive activity at `z`"), `dartOcc` (`s_i`: "the unconditional
  occupancy at `z` with predecessor vacant, restoring the head activity"), `BiasOK` ("For the chosen
  darts and all their forward descendants through distance …").
* **REG-NET rows** (`RegRows`: tail, head, depth, weight), `RegLocal`, `RegCount`, `RegMult`,
  `RegScalar` (the scalar-test bound (L7)/(P18)), `fvec` (`f_i = √w_i F_i`), `distSq`.
* **(L1) rows** (`LgRows`: weight origin, tail, head, scale index `k` with `R = 2^k`, weight),
  `LgQ4` ((Q4) weights from retained sources, "allowing fixed shifts"), `LgGeom`, `LgLaw`,
  `LgOverlap`, `LgMult`, the exceedance sum `lgExc`, the path cost `zL` (fixed definition
  `1 + Θ_dy + Σ_A V₀ + pcN1a`), the leaf incidences `leafL` (`L_{iy}`), `colW`, `Dset` (`D_R`),
  `Iset` (`I_R`).
* **Ports** (§5.1): `portQ = C J` on `V × Fin (d+1)` ("`Q` average over the `d` continuations on
  directed ports of the padded graph"), from `Walks.Cop`, `Walks.portU`, `Walks.SlotLabel.Jm`.

## Prop forms

Interface (POSITIVE, frozen, from `SCPositiveStmts.lean` sha256 `e9a9e229…6e321`):
`SCPositive.PosNLStmt` ((F10)(II)), `PosPotStmt` ((F7)), `PosF6C2Stmt` ((F6) case 2).
Targets: `LgL1Stmt` (L1), `RegNetStmt` (REG-NET), `LgL2Stmt` (L2), `LgL3Stmt` (L3).
Open nodes: `LgL4Stmt`, `LgL6Stmt`, `LgL7Stmt`, `LgSmallStmt`, `LgIPartStmt`, `RegL8Stmt`,
`RegL9Stmt`, `RegCombStmt`.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.SCLarge

open Finset Walks SCPositive

/-! ## Forward predictions and projections (large.md §1) -/

section fwd

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ)

/-- **The forward critical prediction** `p^out`: root occupancy of the forward tree of the dart
`u → v` with the predecessor `u` vacant, the level-`n` spins fixed by `σ` and critical activity
`λ_c` at every free vertex (large.md §1). -/
def fwdOcc (σ : V → Bool) : ℕ → V → V → ℝ
  | 0, _, v => spinR σ v
  | n + 1, u, v =>
      (lamc d * ∏ w ∈ (G.neighborFinset v).erase u, (1 - fwdOcc σ n v w)) /
        (1 + lamc d * ∏ w ∈ (G.neighborFinset v).erase u, (1 - fwdOcc σ n v w))

/-- **`F_i = p − p_i^out`** with `p = 1/d` (large.md §1). -/
def fwdF (σ : V → Bool) (s : ℕ) (a z : V) : ℝ := (d : ℝ)⁻¹ - fwdOcc G d σ s a z

/-- The logarithmic vacancy ratio `log((1−p^out)/q)`, `q = 1 − 1/d` (large.md §5.2). -/
def fwdLog (σ : V → Bool) (n : ℕ) (u v : V) : ℝ :=
  Real.log ((1 - fwdOcc G d σ n u v) / (1 - (d : ℝ)⁻¹))

/-- `φ_α(u) = αu/(1−u+αu)` (large.md §1). -/
def phiA (α u : ℝ) : ℝ := α * u / (1 - u + α * u)

/-- **`Y_i`** (large.md §1): `p(1−σ_a)−σ_z`, and `φ_α(p)−σ_z` when the predecessor is absent and the
head activity is changed by `α`; written once as `φ_{λ_z/λ_c}(p)(1−σ_a) − σ_z`. -/
def Yobs (lam : V → ℝ) (a z : V) (σ : V → Bool) : ℝ :=
  phiA (lam z / lamc d) (d : ℝ)⁻¹ * (1 - spinR σ a) - spinR σ z

/-- The level-`s` sites of the ball at `z`: ends of simple paths with `s` edges from `z`. -/
def sphere (z : V) (s : ℕ) : Finset V :=
  ((Walks.pfrom G z).filter (fun γ => γ.length = s + 1)).image (fun γ => γ.getLastD z)

/-- **`M_i`** (large.md §1): "In the full ambient ball let `M_i` be the conditional expectation of
`Y_i` given the level-`s` spins." (`E_μ[· | σ_B]` is the frozen CUTS-PRE `SCCutsPre.condE`.) -/
def Mproj (lam : V → ℝ) (a z : V) (s : ℕ) (σ : V → Bool) : ℝ :=
  SCCutsPre.condE (SCProb.hcMu G lam) (sphere G z s) (Yobs d lam a z) σ

end fwd

/-! ## Local hypotheses (large.md §1) -/

section hyps

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ)

/-! The full tree ball and the law class of (L1) are the frozen CUTS-PRE definitions
`SCCutsPre.FullBall G d x l` ("every vertex at depth `< l` has degree `d+1` and simple paths of
`≤ l` edges from `x` are determined by their ends") and `SCCutsPre.LamOK d λ₋ λ` (activities in
`{0} ∪ [λ₋, λ_c]`: the laws `μ` and `π` of the batches; heat.md's setting "positive activities in a
fixed compact subinterval of `(0,λ_c]` or zero"). Statement review v1, change S4. -/

/-- Forward simple paths from the dart `a → z` with `j` further steps: `[a, z, v₁, …, v_j]`. -/
def fwdPaths (a z : V) (j : ℕ) : Finset (List V) :=
  (Walks.pfrom G a).filter (fun γ => γ.length = j + 2 ∧ γ[1]? = some z)

/-- **Critical forward branch** (large.md §1): "The branch from `z` excluding `a` is a full critical
forward tree down to a common level `s` … We allow a missing predecessor in the spin law and a
changed positive activity at `z` when the predecessor is missing." -/
def CritBranch (lamLo : ℝ) (lam : V → ℝ) (a z : V) (s : ℕ) : Prop :=
  (lam z = lamc d ∨ (lam a = 0 ∧ lamLo ≤ lam z ∧ lam z ≤ lamc d)) ∧
    ∀ j, 1 ≤ j → j < s → ∀ γ ∈ fwdPaths G a z j, lam (γ.getLastD a) = lamc d

/-- **`s_i`** (large.md §1): "the unconditional occupancy at `z` with predecessor vacant, restoring
the head activity if applicable": the occupancy of `v` with activity `0` at `u` and `λ_c` at `v`. -/
def dartOcc (lam : V → ℝ) (u v : V) : ℝ :=
  hcMean G (Function.update (Function.update lam u 0) v (lamc d)) v

/-- **Bias** (large.md §1): "For the chosen darts and all their forward descendants through distance
`J` suppose `|s_i−p| ≤ ε` … The statement for a descendant uses its own predecessor." -/
def BiasOK (lam : V → ℝ) (a z : V) (J : ℕ) (ε : ℝ) : Prop :=
  ∀ j ≤ J, ∀ γ ∈ fwdPaths G a z j,
    |dartOcc G d lam (γ.getD j a) (γ.getLastD a) - (d : ℝ)⁻¹| ≤ ε

end hyps

/-! ## REG-NET rows (large.md §§5.1–5.4, merge M-8) -/

/-- Rows of the regular-branch net lemma: tail `a_i`, head `z_i`, depth `s_i`, weight `w_i`. -/
structure RegRows (ι V : Type) where
  tl : ι → V
  hd : ι → V
  dep : ι → ℕ
  wt : ι → ℝ

section reg

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ)
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- `F_i` of a REG-NET row. -/
def RegRows.F (R : RegRows ι V) (σ : V → Bool) (i : ι) : ℝ := fwdF G d σ (R.dep i) (R.tl i) (R.hd i)

/-- `M_i` of a REG-NET row. -/
def RegRows.M (lam : V → ℝ) (R : RegRows ι V) (σ : V → Bool) (i : ι) : ℝ :=
  Mproj G d lam (R.tl i) (R.hd i) (R.dep i) σ

/-- `f = (√w_i F_i)_i` (large.md §4: "`f_i = √w_i F_i`"). -/
def RegRows.fvec (R : RegRows ι V) (σ : V → Bool) : ι → ℝ :=
  fun i => Real.sqrt (R.wt i) * R.F G d σ i

/-- The REG-NET local hypotheses at every row of positive weight (G2-check S10, corrected): weights
`≤ 1`, depth `≥ 2` (v1, change S2: (L2) needs the predecessor off the sphere; the consumers have
`s = ⌊R/10⌋ ≥ 2` for `R ≥ 20`, resp. `s ≥ R − C_s` at large scales), a dart, the full tree ball of
radius `2s` at the head ("The ambient full ball through `2s−O(1)` suffices"), the critical forward
branch to depth `s`, bias `C e^{−κs}` through `⌊c_b s⌋`. -/
def RegLocal (lamLo κ cb Cbias : ℝ) (lam : V → ℝ) (R : RegRows ι V) : Prop :=
  ∀ i, 0 < R.wt i → R.wt i ≤ 1 ∧ 2 ≤ R.dep i ∧ G.Adj (R.tl i) (R.hd i) ∧
    SCCutsPre.FullBall G d (R.hd i) (2 * R.dep i) ∧
    CritBranch G d lamLo lam (R.tl i) (R.hd i) (R.dep i) ∧
    BiasOK G d lam (R.tl i) (R.hd i) ⌊cb * (R.dep i : ℝ)⌋₊ (Cbias * Real.exp (-(κ * R.dep i)))

/-- Row count per depth (cuts.md:248 "the hypothesis on the number of rows is available with
arbitrarily small exponent in `s`"): `#{i : s_i = s, w_i > 0} ≤ C e^{δs} Z`. -/
def RegCount (δ Ccnt Z : ℝ) (R : RegRows ι V) : Prop :=
  ∀ s : ℕ, ((univ.filter (fun i => R.dep i = s ∧ 0 < R.wt i)).card : ℝ) ≤
    Ccnt * Real.exp (δ * s) * Z

/-- Bounded multiplicity of rows per dart and depth ("bounded multiplicity"). -/
def RegMult (m : ℕ) (R : RegRows ι V) : Prop :=
  ∀ (s : ℕ) (a z : V),
    (univ.filter (fun i => R.dep i = s ∧ R.tl i = a ∧ R.hd i = z ∧ 0 < R.wt i)).card ≤ m

/-- **The scalar-test bound** (large.md (L7), cuts.md (P18) "instead of (L7)"):
`log E_μ e^{v·m'} ≤ C(Z + ‖v‖²)` for every real `v`, `m'_i = √w_i M_i`. -/
def RegScalar (lam : V → ℝ) (Cs Z : ℝ) (R : RegRows ι V) : Prop :=
  ∀ v : ι → ℝ, logMGF (SCProb.hcMu G lam)
    (fun σ => ∑ i, v i * Real.sqrt (R.wt i) * R.M G d lam σ i) ≤ Cs * (Z + ∑ i, v i ^ 2)

end reg

/-- `dist(f, 𝒩)²` for a finite set of vectors (`0` for the empty set; every use requires
`N.Nonempty`). -/
def distSq {ι : Type} [Fintype ι] (f : ι → ℝ) (N : Finset (ι → ℝ)) : ℝ :=
  if h : N.Nonempty then N.inf' h (fun u => ∑ i, (f i - u i) ^ 2) else 0

/-! ## (L1) rows (large.md §1) -/

/-- Rows of (L1): weight origin (`z` or a neighbour: "allowing fixed shifts"), tail `a`, head `z`,
scale index `k` (`R = 2^k`), weight `w`. -/
structure LgRows (ι V : Type) where
  org : ι → V
  tl : ι → V
  hd : ι → V
  sc : ι → ℕ
  wt : ι → ℝ

section lg

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ)
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The REG-NET rows of an (L1) row family with the common depth `sD(k)` per scale. -/
def LgRows.toReg (R : LgRows ι V) (sD : ℕ → ℕ) : RegRows ι V :=
  ⟨R.tl, R.hd, fun i => sD (R.sc i), R.wt⟩

/-- `F_i` of an (L1) row at its scale's common depth. -/
def LgRows.F (R : LgRows ι V) (sD : ℕ → ℕ) (σ : V → Bool) (i : ι) : ℝ :=
  fwdF G d σ (sD (R.sc i)) (R.tl i) (R.hd i)

/-- **(Q4) weights from retained sources** (large.md §1: "Use the scales and weights (Q4) of
transport with the restriction to sources `t_x ≤ 1/R`. Write `w_i` for a bounded number of splits per
site into directed roles `i=(a,z)`, allowing fixed shifts as there"): `w ≥ 0`, the head is the weight
origin or a neighbour, and the weight per origin and scale is at most `C₂` times the (Q4) majorant of
the retained sources `A_R ∖ H_{1/R}`. -/
def LgQ4 (K C₂ c₀ : ℝ) (B : ℕ) (h W : V → ℝ) (A : Finset V) (R : LgRows ι V) : Prop :=
  (∀ i, 0 ≤ R.wt i ∧ (R.hd i = R.org i ∨ G.Adj (R.org i) (R.hd i))) ∧
    ∀ (k : ℕ) (z : V), ∑ i ∈ univ.filter (fun i => R.org i = z ∧ R.sc i = k), R.wt i ≤
      C₂ * SCTransport.q4Maj G d c₀ B h W (SCTransport.retSet G d K c₀ h W A k) k z

/-- **The geometric hypotheses of (L1)** at rows of positive weight: a dart; the common depth
`R − O(1) ≤ s ≤ 3R + O(1)`, `s ≥ 1`; "The ambient graph at each chosen head `z` has a full tree ball
through `6R+O(1)`" (with `O(1) = 2C_s`). -/
def LgGeom (Cs : ℕ) (R : LgRows ι V) (sD : ℕ → ℕ) : Prop :=
  ∀ i, 0 < R.wt i → G.Adj (R.tl i) (R.hd i) ∧ 1 ≤ sD (R.sc i) ∧
    2 ^ R.sc i ≤ sD (R.sc i) + Cs ∧ sD (R.sc i) ≤ 3 * 2 ^ R.sc i + Cs ∧
    SCCutsPre.FullBall G d (R.hd i) (6 * 2 ^ R.sc i + 2 * Cs)

/-- **The law hypotheses of (L1)** at rows of positive weight: the critical forward branch to the
common depth, and bias `C e^{−κR}` through distance `R/4` (large.md §1). -/
def LgLaw (lamLo κ Cbias : ℝ) (lam : V → ℝ) (R : LgRows ι V) (sD : ℕ → ℕ) : Prop :=
  ∀ i, 0 < R.wt i → CritBranch G d lamLo lam (R.tl i) (R.hd i) (sD (R.sc i)) ∧
    BiasOK G d lam (R.tl i) (R.hd i) (2 ^ R.sc i / 4) (Cbias * Real.exp (-(κ * 2 ^ R.sc i)))

open Classical in
/-- **Bounded overlap** (large.md §1): "Active neighborhoods of radius `3R+O(1)` of the heads have
bounded overlap in the scale variable." -/
def LgOverlap (Cov Nov : ℕ) (R : LgRows ι V) : Prop :=
  ∀ y : V, ((univ.filter (fun i => 0 < R.wt i ∧
    SCTransport.nearBy G (3 * 2 ^ R.sc i + Cov) (R.hd i) y)).image R.sc).card ≤ Nov

/-- Bounded multiplicity of roles per dart and scale ("a bounded number of splits per site"). -/
def LgMult (m : ℕ) (R : LgRows ι V) : Prop :=
  ∀ (k : ℕ) (a z : V),
    (univ.filter (fun i => R.sc i = k ∧ R.tl i = a ∧ R.hd i = z ∧ 0 < R.wt i)).card ≤ m

/-- The exceedance indicator `1{|F_i| ≥ e^{−ηR}}`. -/
def excInd (η : ℝ) (R : LgRows ι V) (sD : ℕ → ℕ) (σ : V → Bool) (i : ι) : ℝ :=
  if Real.exp (-(η * 2 ^ R.sc i)) ≤ |R.F G d sD σ i| then 1 else 0

/-- **The (L1) exponent** `Σ_{R,i} w_i F_i² 1{|F_i| ≥ e^{−ηR}}`. -/
def lgExc (η : ℝ) (R : LgRows ι V) (sD : ℕ → ℕ) (σ : V → Bool) : ℝ :=
  ∑ i, R.wt i * R.F G d sD σ i ^ 2 * excInd G d η R sD σ i

/-- **The path cost of (L1)** (fixed definition): `1 + Θ_dy(K, A) + Σ_A V₀ + pcN1a` ("Use the same
`A` and a cost `Z` as there"; (L4) "with (Q1)" and (N1a); (L7) "taking `Z` to include `1+Θ`"). -/
def zL (K : ℝ) (h : V → ℝ) (P : List V) : ℝ :=
  1 + SCTransport.thetaDy G d K (SCTransport.setA G P) +
    ∑ v ∈ SCTransport.setA G P, SCTransport.V0 G d h v + SCPathCount.pcN1a d V G P

/-- The forward leaves at depth `s` of the dart `a → z`. -/
def fwdLeaves (a z : V) (s : ℕ) : Finset V := (fwdPaths G a z s).image (fun γ => γ.getLastD a)

/-- **`L_{iy}`** (large.md §2): "`L_{iy}=d^{−s}` if `y` is a forward leaf and zero otherwise". -/
def leafL (R : LgRows ι V) (sD : ℕ → ℕ) (i : ι) (y : V) : ℝ :=
  if y ∈ fwdLeaves G (R.tl i) (R.hd i) (sD (R.sc i)) then ((d : ℝ)⁻¹) ^ sD (R.sc i) else 0

/-- The weighted column sum at scale `k`: `Σ_{i : k_i = k} w_i L_{iy}`. -/
def colW (R : LgRows ι V) (sD : ℕ → ℕ) (k : ℕ) (y : V) : ℝ :=
  ∑ i ∈ univ.filter (fun i => R.sc i = k), R.wt i * leafL G d R sD i y

/-- **`D_R`** (large.md §2): `{y : Σ_i w_iL_{iy} > e^{−ωR}}`. -/
def Dset (ω : ℝ) (R : LgRows ι V) (sD : ℕ → ℕ) (k : ℕ) : Finset V :=
  univ.filter (fun y => Real.exp (-(ω * 2 ^ k)) < colW G d R sD k y)

/-- **`I_R`** (large.md §2): `{i : Σ_{y∈D_R} L_{iy} > e^{−ωR}}` (each row at its own scale). -/
def Iset (ω : ℝ) (R : LgRows ι V) (sD : ℕ → ℕ) : Finset ι :=
  univ.filter (fun i => Real.exp (-(ω * 2 ^ R.sc i)) <
    ∑ y ∈ Dset G d ω R sD (R.sc i), leafL G d R sD i y)

/-- **The (L1) hypotheses**, bundled (all named source inputs on concrete objects). -/
def LgHyp (lamLo κ Cbias : ℝ) (Cs : ℕ) (K C₂ c₀ : ℝ) (B Cov Nov m : ℕ) (h W : V → ℝ)
    (P : List V) (lam : V → ℝ) (R : LgRows ι V) (sD : ℕ → ℕ) : Prop :=
  LgQ4 G d K C₂ c₀ B h W (SCTransport.setA G P) R ∧ LgGeom G d Cs R sD ∧
    LgLaw G d lamLo κ Cbias lam R sD ∧ LgOverlap G Cov Nov R ∧ LgMult m R

end lg

/-! ## Ports (large.md §5.1) -/

section ports

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ)

/-- **`Q`** (large.md §5.1): "Let `Q` average over the `d` continuations on directed ports of the
padded graph" — `Q = C J` with `C = Cop(portU, 1/d, 1+1/d)` (the average over the other `d` ports,
`Walks.Cop_mulVec_port`) and the port involution `J` (missing ports fixed). -/
def portQ (σs : Walks.SlotLabel G d) : Matrix (V × Fin (d + 1)) (V × Fin (d + 1)) ℝ :=
  Walks.Cop (Walks.portU V d) (1 / d) (1 + 1 / d) * σs.Jm

end ports

/-! ## Prop forms: targets -/

/-- **(L2)** (large.md §1): "We have `M_i=m_iF_i`, `c ≤ m_i ≤ C`, `|E_μY_i| ≤ Ce^{−κR}`. Indeed the
multipliers are the conditional vacancy at `a`, or the secant slope of `φ_α`." The mean bound is
stated in the stronger form `|E_μY_i| ≤ C|s_i − p|` (it needs only the head condition); the
factorization holds on the support of `μ` under the full tree ball of radius `s` and the critical
branch, at depth **`s ≥ 2`** (v1, change S1: at `s = 1` the sphere contains the predecessor `a`, so
`M_i = 0` on `σ_a = 1` while `F_i ≠ 0`; review counterexample `L2Counter.not_L2`; the source has
`s ≥ R − O(1)`). The mean conjunct does not involve `s`. -/
def LgL2Stmt (d : ℕ) : Prop :=
  ∀ lamLo : ℝ, 0 < lamLo → ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) → ∀ lam : V → ℝ, SCCutsPre.LamOK d lamLo lam →
      ∀ (a z : V) (s : ℕ), G.Adj a z → 2 ≤ s →
        (lam z = lamc d ∨ (lam a = 0 ∧ lamLo ≤ lam z ∧ lam z ≤ lamc d)) →
        |SCPositive.expect (SCProb.hcMu G lam) (Yobs d lam a z)| ≤ C * |dartOcc G d lam a z - (d : ℝ)⁻¹| ∧
        (SCCutsPre.FullBall G d z s → CritBranch G d lamLo lam a z s →
          ∀ σ, 0 < SCProb.hcMu G lam σ → ∃ m : ℝ, c ≤ m ∧ m ≤ C ∧
            Mproj G d lam a z s σ = m * fwdF G d σ s a z)

/-- **(L3)** (large.md §1): "The forward critical predictions on the relevant descendant darts at
their remaining depths satisfy the same bounds. By (H13) each single `F` at such a dart has a flip
bound `C_εd^{−(1−ε)h}` at its at most `Cd^h` leaves, where `h` is the remaining depth. Equation (F10)
at both signs and parameter `e^{cR}` with `c` small implies `E|F−EF| ≤ Ce^{−cR}`. Using (L2) and
`E[m_i] ≥ c` gives `E|F| ≤ Ce^{−cR}`." For the dart and every forward descendant within `⌊c_b s⌋`
(remaining depth `s − j`); "Constants in the exponents here do not use `B`": `c₂` precedes `C_bias`.
The ball radius `2s` is more than the (L2) route needs (radius `s`); the consumers supply `2s`. -/
def LgL3Stmt (d : ℕ) : Prop :=
  ∀ (lamLo κ cb : ℝ), 0 < lamLo → 0 < κ → 0 < cb → cb ≤ 1 / 4 →
    ∃ c₂ : ℝ, 0 < c₂ ∧ ∀ Cbias : ℝ, 0 ≤ Cbias → ∃ C : ℝ, 0 ≤ C ∧
      ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        (∀ v, G.degree v ≤ d + 1) → ∀ lam : V → ℝ, SCCutsPre.LamOK d lamLo lam →
        ∀ (a z : V) (s : ℕ), G.Adj a z → 1 ≤ s → SCCutsPre.FullBall G d z (2 * s) →
          CritBranch G d lamLo lam a z s →
          BiasOK G d lam a z ⌊cb * (s : ℝ)⌋₊ (Cbias * Real.exp (-(κ * s))) →
          ∀ j ≤ ⌊cb * (s : ℝ)⌋₊, ∀ γ ∈ fwdPaths G a z j,
            SCPositive.expect (SCProb.hcMu G lam) (fun σ => |fwdF G d σ (s - j) (γ.getD j a) (γ.getLastD a)|) ≤
              C * Real.exp (-(c₂ * s))

/-- **REG-NET** (merge M-8 = large.md §§5.1–5.4, corrected S10): rows on regular branches with
row count `≤ C e^{δs}Z` per depth, bounded multiplicity, weights `≤ 1`, full tree balls of radius `2s`,
critical branches, bias `Ce^{−κs}` through `⌊c_b s⌋`, and the scalar-test bound
`log E e^{v·m'} ≤ C(Z+‖v‖²)` give `log E_μ exp(cΣ_iw_iF_i²) ≤ CZ` (large.md §5.4: "This bounds the
full quadratic exponential moment on all `I_R` by `exp(CZ)`"; cuts.md:248: "The proof of (L8) uses no
scale-overlap or source assumption beyond cardinality, bounded multiplicity, these regularity and bias
bounds, and bounded weights"). The count exponent `δ` depends only on `d, λ₋, κ, c_b` ("The choices
of `ρ,ρ₁,α,δ,ω,η` use only the degree, the local regularity and bias exponents, and the fixed depth
ratios"). -/
def RegNetStmt (d : ℕ) : Prop :=
  ∀ (lamLo κ cb : ℝ), 0 < lamLo → 0 < κ → 0 < cb → cb ≤ 1 / 4 →
    ∃ δ : ℝ, 0 < δ ∧ ∀ (Cbias Ccnt Cs : ℝ) (m : ℕ), 0 ≤ Cbias → 0 ≤ Ccnt → 0 ≤ Cs →
      ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧
        ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
          (∀ v, G.degree v ≤ d + 1) → ∀ lam : V → ℝ, SCCutsPre.LamOK d lamLo lam →
          ∀ Z : ℝ, 1 ≤ Z → ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (R : RegRows ι V),
            (∀ i, 0 ≤ R.wt i) → RegLocal G d lamLo κ cb Cbias lam R → RegCount δ Ccnt Z R →
            RegMult m R → RegScalar G d lam Cs Z R →
              logMGF (SCProb.hcMu G lam) (fun σ => c * ∑ i, R.wt i * R.F G d σ i ^ 2) ≤ C * Z

/-- **(L1)** (large.md §1): "Then some `η>0` **independent of `B`** gives
`log E_μ exp(cΣ_{R,i}w_iF_i²1{|F_i|≥e^{−ηR}}) ≤ C(Z(P)+‖W‖₁)`. The other constants may depend on
`B`." Constants first: the local-tree and bias constants (`λ₋, κ, C_bias, C_s`; "all constants in
the local tree and bias conditions are independent of the length constant `B`"), then `η`, then the
(Q4) constants (`B, K, C₂, c₀, C_h`), the overlap and multiplicity constants, then `c, C`. The path
cost is the fixed `zL` (`pc_zL`). Laws: `SCCutsPre.LamOK` (the laws `μ` and `π` of batches). -/
def LgL1Stmt (d : ℕ) : Prop :=
  ∀ (lamLo κ Cbias : ℝ) (Cs : ℕ), 0 < lamLo → 0 < κ → 0 ≤ Cbias →
    ∃ η : ℝ, 0 < η ∧
      ∀ (B : ℕ) (K C₂ Ch c₀ : ℝ) (Cov Nov m : ℕ), 0 < K → 0 ≤ C₂ → 0 ≤ Ch → 0 < c₀ →
        ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧
          ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
            (∀ v, G.degree v ≤ d + 1) → ∀ h W : V → ℝ, (∀ x, 0 ≤ h x ∧ h x ≤ Ch) →
            (∀ x, ∑ y, greenFn G d x y * h y ≤ Ch) → (∀ x, 0 ≤ W x) →
            ∀ (P : List V) (lam : V → ℝ), SCCutsPre.LamOK d lamLo lam →
            ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (R : LgRows ι V) (sD : ℕ → ℕ),
              LgHyp G d lamLo κ Cbias Cs K C₂ c₀ B Cov Nov m h W P lam R sD →
                logMGF (SCProb.hcMu G lam) (fun σ => c * lgExc G d η R sD σ) ≤
                  C * (zL G d K h P + ∑ x, W x)

/-! ## Prop forms: open nodes -/

/-- **[L4]** (large.md §2): "`|D_R| ≤ C_B(1+R)^Ce^{2ωR}Z`, `|I_R| ≤ C_B(1+R)^Ce^{3ωR}Z` … We use (L4)
only in the form `|I_R| ≤ C_Be^{δR}Z` for an arbitrarily small fixed `δ>0`, by choosing `ω<δ/4`."
Deterministic (no law). From a scale `k₁` on (v1, change S3): the near pairs "take at most half, for
all sufficiently large `R`"; at bounded `R` the count is not bounded by `Z` (review counterexample,
`k = 0` on tree balls), and "For bounded `R` the total weights are charged by `CΣ_AV`" ([SMALL]).
`k₁` is chosen after all the constants; [IPART] and [L7] use (L4) only at `k ≥ k₀ ≥ k₁`. -/
def LgL4Stmt (d : ℕ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ ω₀ : ℝ, 0 < ω₀ ∧ ∀ ω : ℝ, 0 < ω → ω ≤ ω₀ →
    ∀ (Cs B : ℕ) (K C₂ Ch c₀ : ℝ) (m : ℕ), 0 < K → 0 ≤ C₂ → 0 ≤ Ch → 0 < c₀ →
      ∃ (k₁ : ℕ) (C : ℝ), 0 ≤ C ∧
        ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
          (∀ v, G.degree v ≤ d + 1) → ∀ h W : V → ℝ, (∀ x, 0 ≤ h x ∧ h x ≤ Ch) →
          (∀ x, ∑ y, greenFn G d x y * h y ≤ Ch) → (∀ x, 0 ≤ W x) →
          ∀ (P : List V) (ι : Type) [Fintype ι] [DecidableEq ι] (R : LgRows ι V) (sD : ℕ → ℕ),
            LgQ4 G d K C₂ c₀ B h W (SCTransport.setA G P) R → LgGeom G d Cs R sD → LgMult m R →
            ∀ k : ℕ, k₁ ≤ k →
              ((univ.filter (fun i => i ∈ Iset G d ω R sD ∧ R.sc i = k ∧ 0 < R.wt i)).card : ℝ) ≤
                C * Real.exp (δ * 2 ^ k) * zL G d K h P

/-- **[L6]** (large.md §3, (L5)–(L6), summed over the scales: "Hölder with weights proportional to
`(1+R)^{−2}` over the scales now gives (L1) on these rows"). Rows outside `I_R` at scales
`k ≥ k₀`. `ω₁` from the Chernoff step (`ω < (log d)/2`), `η₀` from "`0<η<ω/100` smaller also than half
the exponent of (L3)". -/
def LgL6Stmt (d : ℕ) : Prop :=
  ∀ (lamLo κ Cbias : ℝ) (Cs : ℕ), 0 < lamLo → 0 < κ → 0 ≤ Cbias →
    ∃ ω₁ : ℝ, 0 < ω₁ ∧ ∀ ω : ℝ, 0 < ω → ω ≤ ω₁ → ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η : ℝ, 0 < η → η ≤ η₀ →
      ∀ (B : ℕ) (K C₂ Ch c₀ : ℝ) (Cov Nov m : ℕ), 0 < K → 0 ≤ C₂ → 0 ≤ Ch → 0 < c₀ →
        ∃ (k₁ : ℕ) (c C : ℝ), 0 < c ∧ 0 ≤ C ∧ ∀ k₀ : ℕ, k₁ ≤ k₀ →
          ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
            (∀ v, G.degree v ≤ d + 1) → ∀ h W : V → ℝ, (∀ x, 0 ≤ h x ∧ h x ≤ Ch) →
            (∀ x, ∑ y, greenFn G d x y * h y ≤ Ch) → (∀ x, 0 ≤ W x) →
            ∀ (P : List V) (lam : V → ℝ), SCCutsPre.LamOK d lamLo lam →
            ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (R : LgRows ι V) (sD : ℕ → ℕ),
              LgHyp G d lamLo κ Cbias Cs K C₂ c₀ B Cov Nov m h W P lam R sD →
                logMGF (SCProb.hcMu G lam) (fun σ => c *
                  ∑ i ∈ univ.filter (fun i => i ∉ Iset G d ω R sD ∧ k₀ ≤ R.sc i),
                    R.wt i * excInd G d η R sD σ i) ≤ C * (zL G d K h P + ∑ x, W x)

/-- **[L7]** (large.md §4): "Use all the `I_R` at once … For any real vector `v`,
`log E_μe^{v·m'} ≤ C(Z+‖v‖₂²)`." Rows of `I_R` at scales `k ≥ k₀`; `ω₂` small relative to `κ`
("The term from the original mean is bounded by (L2) and (L4) with `δ<κ`"). -/
def LgL7Stmt (d : ℕ) : Prop :=
  ∀ (lamLo κ Cbias : ℝ) (Cs : ℕ), 0 < lamLo → 0 < κ → 0 ≤ Cbias →
    ∃ ω₂ : ℝ, 0 < ω₂ ∧ ∀ ω : ℝ, 0 < ω → ω ≤ ω₂ →
      ∀ (B : ℕ) (K C₂ Ch c₀ : ℝ) (Cov Nov m : ℕ), 0 < K → 0 ≤ C₂ → 0 ≤ Ch → 0 < c₀ →
        ∃ (k₁ : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ k₀ : ℕ, k₁ ≤ k₀ →
          ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
            (∀ v, G.degree v ≤ d + 1) → ∀ h W : V → ℝ, (∀ x, 0 ≤ h x ∧ h x ≤ Ch) →
            (∀ x, ∑ y, greenFn G d x y * h y ≤ Ch) → (∀ x, 0 ≤ W x) →
            ∀ (P : List V) (lam : V → ℝ), SCCutsPre.LamOK d lamLo lam →
            ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (R : LgRows ι V) (sD : ℕ → ℕ),
              LgHyp G d lamLo κ Cbias Cs K C₂ c₀ B Cov Nov m h W P lam R sD →
                ∀ v : ι → ℝ, logMGF (SCProb.hcMu G lam) (fun σ =>
                  ∑ i ∈ univ.filter (fun i => i ∈ Iset G d ω R sD ∧ k₀ ≤ R.sc i),
                    v i * Real.sqrt (R.wt i) * Mproj G d lam (R.tl i) (R.hd i) (sD (R.sc i)) σ) ≤
                  C * (zL G d K h P + ∑ x, W x + ∑ i, v i ^ 2)

/-- **[SMALL]** (large.md §1): "For bounded `R` the total weights are charged by `CΣ_AV`, so take `R`
large." Deterministic: `Σ_{k_i < k₀} w_i ≤ C(zL + ‖W‖₁)` (`V > d^{−2R/c₀}` on `A_R`, bounded
transported mass). -/
def LgSmallStmt (d : ℕ) : Prop :=
  ∀ (B k₀ : ℕ) (K C₂ Ch c₀ : ℝ), 0 < K → 0 ≤ C₂ → 0 ≤ Ch → 0 < c₀ → ∃ C : ℝ, 0 ≤ C ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) → ∀ h W : V → ℝ, (∀ x, 0 ≤ h x ∧ h x ≤ Ch) →
      (∀ x, ∑ y, greenFn G d x y * h y ≤ Ch) → (∀ x, 0 ≤ W x) →
      ∀ (P : List V) (ι : Type) [Fintype ι] [DecidableEq ι] (R : LgRows ι V),
        LgQ4 G d K C₂ c₀ B h W (SCTransport.setA G P) R →
          ∑ i ∈ univ.filter (fun i => R.sc i < k₀), R.wt i ≤ C * (zL G d K h P + ∑ x, W x)

/-- **[IPART]** (large.md §5.4 on `I_R`: "Together with (L6) this gives (L1)"): REG-NET applied to the
rows of `I_R` at scales `k ≥ k₀`, with the count from [L4], the scalar test from [L7] and the local
hypotheses transferred from (L1) (`c_b = 1/13`, `κ' = κ/3`, `s ≤ 3R + C_s`, balls `6R + 2C_s ≥ 2s`,
weights `≤ C_BK/R ≤ 1` by `SCTransport.q4_bounded`). -/
def LgIPartStmt (d : ℕ) : Prop :=
  ∀ (lamLo κ Cbias : ℝ) (Cs : ℕ), 0 < lamLo → 0 < κ → 0 ≤ Cbias →
    ∃ ω₀ : ℝ, 0 < ω₀ ∧ ∀ ω : ℝ, 0 < ω → ω ≤ ω₀ →
      ∀ (B : ℕ) (K C₂ Ch c₀ : ℝ) (Cov Nov m : ℕ), 0 < K → 0 ≤ C₂ → 0 ≤ Ch → 0 < c₀ →
        ∃ (k₁ : ℕ) (c C : ℝ), 0 < c ∧ 0 ≤ C ∧ ∀ k₀ : ℕ, k₁ ≤ k₀ →
          ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
            (∀ v, G.degree v ≤ d + 1) → ∀ h W : V → ℝ, (∀ x, 0 ≤ h x ∧ h x ≤ Ch) →
            (∀ x, ∑ y, greenFn G d x y * h y ≤ Ch) → (∀ x, 0 ≤ W x) →
            ∀ (P : List V) (lam : V → ℝ), SCCutsPre.LamOK d lamLo lam →
            ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (R : LgRows ι V) (sD : ℕ → ℕ),
              LgHyp G d lamLo κ Cbias Cs K C₂ c₀ B Cov Nov m h W P lam R sD →
                logMGF (SCProb.hcMu G lam) (fun σ => c *
                  ∑ i ∈ univ.filter (fun i => i ∈ Iset G d ω R sD ∧ k₀ ≤ R.sc i),
                    R.wt i * R.F G d sD σ i ^ 2) ≤ C * (zL G d K h P + ∑ x, W x)

/-- **[L8]** (large.md §5, "A small net for the forward predictions"): "for a deterministic finite set
`𝒩` of vectors, `log|𝒩| ≤ CZ`, `log E_μ exp(c dist(f,𝒩)²) ≤ CZ`" — under the REG-NET hypotheses
other than the scalar test. -/
def RegL8Stmt (d : ℕ) : Prop :=
  ∀ (lamLo κ cb : ℝ), 0 < lamLo → 0 < κ → 0 < cb → cb ≤ 1 / 4 →
    ∃ δ : ℝ, 0 < δ ∧ ∀ (Cbias Ccnt : ℝ) (m : ℕ), 0 ≤ Cbias → 0 ≤ Ccnt →
      ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧
        ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
          (∀ v, G.degree v ≤ d + 1) → ∀ lam : V → ℝ, SCCutsPre.LamOK d lamLo lam →
          ∀ Z : ℝ, 1 ≤ Z → ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (R : RegRows ι V),
            (∀ i, 0 ≤ R.wt i) → RegLocal G d lamLo κ cb Cbias lam R → RegCount δ Ccnt Z R →
            RegMult m R →
              ∃ N : Finset (ι → ℝ), N.Nonempty ∧ Real.log N.card ≤ C * Z ∧
                logMGF (SCProb.hcMu G lam) (fun σ => c * distSq (R.fvec G d σ) N) ≤ C * Z

/-- **[L9]** (large.md §5.1): "Fix `ρ,ρ₁` with `d^{−1/2}<ρ<ρ₁<1` … There is an orthogonal projection
`Π` on the space of port functions with `QΠ=ΠQΠ`, `‖((I−Π)Q(I−Π))^j‖_{2→2} ≤ C_ρρ^j`, `Π_{ee} ≤ C_ρe^{−γR}`
in the last bound at ports whose ends have full tree balls of radius `R`." -/
def RegL9Stmt (d : ℕ) : Prop :=
  ∀ ρ : ℝ, Real.sqrt ((d : ℝ)⁻¹) < ρ → ρ < 1 → ∃ C γ : ℝ, 0 ≤ C ∧ 0 < γ ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) → ∀ σs : Walks.SlotLabel G d,
        ∃ Pj : Matrix (V × Fin (d + 1)) (V × Fin (d + 1)) ℝ,
          Pj.transpose = Pj ∧ Pj * Pj = Pj ∧ portQ G d σs * Pj = Pj * portQ G d σs * Pj ∧
          (∀ (j : ℕ) (x : V × Fin (d + 1) → ℝ),
            ∑ p, (Matrix.mulVec (((1 - Pj) * portQ G d σs * (1 - Pj)) ^ j) x) p ^ 2 ≤
              (C * ρ ^ j) ^ 2 * ∑ p, x p ^ 2) ∧
          ∀ (r : ℕ) (p : V × Fin (d + 1)), SCCutsPre.FullBall G d p.1 r →
            (∀ u, G.Adj p.1 u → σs.slot p.1 u = p.2 → SCCutsPre.FullBall G d u r) →
              Pj p p ≤ C * Real.exp (-(γ * r))

/-- **[COMB]** (large.md §5.4, generic): "For a nearest `u∈𝒩`, (L2) implies
`u·m' ≥ c‖f‖²−C‖u−f‖‖f‖`. Subtracting a sufficiently small fixed multiple of `‖u‖²` still leaves a
lower bound `c'‖f‖²−C'dist(f,𝒩)²`. Use (L7) with `v` a sufficiently small fixed multiple of each `u`,
so that the quadratic penalty absorbs the scalar test cost. Sum over the net, and use (L8) with
Cauchy–Schwarz. This bounds the full quadratic exponential moment … by `exp(CZ)`." On any finite
probability space; no graph. -/
def RegCombStmt : Prop :=
  ∀ (c₁ C₁ Cs cN CN : ℝ), 0 < c₁ → 0 ≤ C₁ → 0 ≤ Cs → 0 < cN → 0 ≤ CN →
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧
      ∀ (Ω : Type) [Fintype Ω] (ι : Type) [Fintype ι] (μ : Ω → ℝ), (∀ ω, 0 ≤ μ ω) →
        ∑ ω, μ ω = 1 → ∀ (f mv mult : Ω → ι → ℝ) (N : Finset (ι → ℝ)) (Z : ℝ), 1 ≤ Z →
          N.Nonempty →
          (∀ ω, 0 < μ ω → ∀ i, c₁ ≤ mult ω i ∧ mult ω i ≤ C₁ ∧ mv ω i = mult ω i * f ω i) →
          Real.log N.card ≤ CN * Z →
          Real.log (∑ ω, μ ω * Real.exp (cN * distSq (f ω) N)) ≤ CN * Z →
          (∀ v : ι → ℝ, Real.log (∑ ω, μ ω * Real.exp (∑ i, v i * mv ω i)) ≤
            Cs * (Z + ∑ i, v i ^ 2)) →
            Real.log (∑ ω, μ ω * Real.exp (c * ∑ i, f ω i ^ 2)) ≤ C * Z

end CritFPTAS.SCLarge
