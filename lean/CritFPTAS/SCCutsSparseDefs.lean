import CritFPTAS.SCCutsPreStmts
import CritFPTAS.SCLargeDefs
import CritFPTAS.SCGenDart
import CritFPTAS.SCProbTilt
import CritFPTAS.SCRP
import CritFPTAS.AngularMax

/-!
# CUTS-SPARSE (obligation `sccutssparse`): definitions (sorry-free)

Spin-core cluster **CUTS-SPARSE** (`reports/simplify/phase0/CORRECTED-DAG.md` §2.4 row
`CUTS-SPARSE`: "cuts §4: (P16)–(P20) on regular balls; (P20) via REG-NET; independent of
(P12)–(P13) (cuts.md:268)"). Source `proof/cuts.md` §4 (sha256 `8ab23aeb…`). Design log
`formalization/reports/SCCUTSSPARSE-design.md`. This module holds **only fixed definitions** (P16):
the frozen statements are the `Prop`s of `SCCutsSparseStmts.lean`.

## Source objects and their Lean names

* **The rows of (P2)** (cuts.md:7–17): "directed rows `i=(a,x)`, `x∈A`, with bounded multiplicity …
  Choose any `V_i≥V_0(x)` up to one, `n_i=⌈log_d(1/V_i)⌉`. Use a balanced cut `T_i` at this root
  such that … (P1)". `CutRows` (predecessor `a`, root `x`, `V_i`, cut `T_i`), `CutRows.n` (`n_i`),
  `CutRows.R` (the dyadic group scale `R ≤ n_i < 2R`, cuts.md:89), `rowW` (`W(z)=Σ_{i:x_i=z}V_i`,
  cuts.md:115), `P2RowsOK` (the row conditions of (P2) with full (P1) cuts in `G`).
* **The sparse rows** (cuts.md:240): "Let `J_R` be the retained rows of (P2) with `R≤n_i<2R`
  violating (P11)": `sparseSet` (retained, `t_{x_i} ≤ 1/R`, and `r_{x_i} < δ n_i`); `nonComp` (all
  rows with `r_{x_i} < δ n_i`, the index set of (P19)).
* **The projections**: `Mi` (`M_i = E_μ[Y_i | σ_{B_i}]` on the full cut, `SCCutsPre.Mrow`),
  `ballRad R = ⌊R/10⌋` (cuts.md:244 "Take a full regular ball at each such row of radius
  `s=⌊R/10⌋`"), `M0` ("Its projection of `Y_i` is `M_i^0`": `E_μ[Y_i | σ_{sphere(x_i,s)}]`, the
  sphere of SC-LARGE), `Qi` (cuts.md:250 "`Q_i=M_i−M_i^0`").
* **The cost** `zSp = 1 + Θ_dy + Σ_A V₀` (cuts.md:115 "`B=Z+‖W‖₁` with `Z` allowed to increase by
  fixed path costs"; the right side of (P2) is `C(zSp + Σ_iV_i)`, and `Σ_iV_i = ‖W‖₁`).
* **Pins** (cuts.md §4.2, (P17)): `IsPinLaw H π` (a random collection of sites, law `π` on
  `Finset V`, "the probability to pin a site is at most `H_z`"), `M0pin` (the projection after
  conditioning further on the pinned spins), `pinErr` (`E_pin|M_i−M_i^pin|`), `pinSup` (the optimal
  deterministic bound `b_i^*`: the supremum over all feasible assignments and all pin laws with the
  envelope; P16 rule 4, "optima are definitions"), `hEnv` (`h_z = CΣ_{v∈N[z]}H_v`), the
  neighbourhoods `nbClosed`, `nbSet`, `nb2`.
* **Regular balls** (cuts.md §4.3): `BallRows`, `BallRowsOK` (full ball of radius `s ≥ 2` at the
  root, retained at the scale of `s`, bounded multiplicity), `pinMass`, `pinLaw` (a law conditioned
  on pinned spins), `ballInt` (the interior of the ball, depths `< s`).
* **(P16)** `psiK K u = e^{Ku} − 1` (cuts.md:165 "`Ψ(u)=e^{Ku}−1`").

Reused (exact names): `SCCutsPre.Cut`, `IsAdmCut`, `Mrow`, `Yrow`, `sRow`, `condE`, `muC`,
`V0c`, `Vc`, `rx`, `dyScale`, `Retained`, `Comparable`, `FullBall` (`SCCutsPreDefs`, frozen v1);
`SCLarge.sphere` (`SCLargeDefs`, frozen); `SCTransport.rIdx`, `setA`, `thetaDy`; `Walks.pfrom`.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.SCCutsSparse

open Finset

/-! ## Rows of (P2) -/

/-- **The rows of (P2) with their cuts** (cuts.md:7–17): predecessor `a_i`, root `x_i`, the chosen
`V_i ≥ V₀(x_i)` and the cut `T_i`. -/
structure CutRows (V : Type*) (d : ℕ) (ι : Type*) where
  /-- the predecessor `a_i` (tail of the directed row) -/
  a : ι → V
  /-- the root `x_i` (head) -/
  x : ι → V
  /-- the chosen `V_i` -/
  Vi : ι → ℝ
  /-- the full cut `T_i` -/
  T : ι → SCCutsPre.Cut V d

section rows

variable {V : Type*} {d : ℕ} {ι : Type*}

/-- `n_i = ⌈log_d(1/V_i)⌉` (cuts.md:12). -/
def CutRows.n (F : CutRows V d ι) (i : ι) : ℕ := SCTransport.rIdx d (F.Vi i)

/-- The dyadic group scale `R` of the row, `R ≤ n_i < 2R` (cuts.md:89; `R = 1` for `n_i = 0`). -/
def CutRows.R (F : CutRows V d ι) (i : ι) : ℕ := SCCutsPre.dyScale (F.n i)

/-- The radius of the regular ball (cuts.md:244 "radius `s=⌊R/10⌋`"). -/
def ballRad (R : ℕ) : ℕ := R / 10

/-- `W(z) = Σ_{i : x_i = z} V_i` (cuts.md:115 "In (P2) take `W(z)=Σ_{i:x_i=z}V_i`"). -/
def rowW [Fintype ι] [DecidableEq V] (F : CutRows V d ι) (z : V) : ℝ :=
  ∑ i ∈ univ.filter (fun i => F.x i = z), F.Vi i

end rows

section law

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ)
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- **The row conditions of (P2)** (cuts.md:7–15): directed rows (`a_i ∼ x_i`), roots in `A`,
bounded multiplicity `m` per root, `V₀(x_i) ≤ V_i ≤ 1`, and a full (P1) cut `T_i` at `x_i` in the
original graph (geodesic in `G`, balance constant `K`, (P1) constant `C`, depth parameter `n_i`). -/
structure P2RowsOK (A : Finset V) (K C m : ℕ) (F : CutRows V d ι) : Prop where
  adj : ∀ i, G.Adj (F.a i) (F.x i)
  root_mem : ∀ i, F.x i ∈ A
  mult_le : ∀ z, (univ.filter (fun i => F.x i = z)).card ≤ m
  v0_le : ∀ i, SCCutsPre.V0c G d (F.x i) ≤ F.Vi i
  le_one : ∀ i, F.Vi i ≤ 1
  adm : ∀ i, SCCutsPre.IsAdmCut G d G K C (F.x i) none (F.n i) (F.Vi i) (F.T i)

/-- **`M_i`** on the full cut in the critical law (cuts.md:17 "`M_i=E_μ[Y_i∣σ_{B_i}]` on the full
cut"). -/
def Mi (F : CutRows V d ι) (i : ι) (σ : V → Bool) : ℝ :=
  SCCutsPre.Mrow (SCCutsPre.muC G d) (F.a i) (F.x i) (F.T i) σ

/-- **`M_i^0`** (cuts.md:244): "Take a full regular ball at each such row of radius `s=⌊R/10⌋` …
Its projection of `Y_i` is `M_i^0`": `E_μ[Y_i | σ_{sphere(x,s)}]` with `Y_i = s_{ax}(1−σ_a)−σ_x` and
the level-`s` sites `SCLarge.sphere`. -/
def M0 (a x : V) (s : ℕ) (σ : V → Bool) : ℝ :=
  SCCutsPre.condE (SCCutsPre.muC G d) (SCLarge.sphere G x s)
    (SCCutsPre.Yrow (SCCutsPre.muC G d) a x) σ

/-- **`Q_i = M_i − M_i^0`** (cuts.md:250), with the ball of radius `⌊R_i/10⌋`. -/
def Qi (F : CutRows V d ι) (i : ι) (σ : V → Bool) : ℝ :=
  Mi G d F i σ - M0 G d (F.a i) (F.x i) (ballRad (F.R i)) σ

open Classical in
/-- **The sparse rows** `⋃_R J_R` (cuts.md:240): "the retained rows of (P2) with `R≤n_i<2R`
violating (P11)": `t_{x_i} ≤ 1/R` (`SCCutsPre.Retained` at the threshold `K_t`) and
`r_{x_i} < δ n_i`. -/
def sparseSet (Kt δ : ℝ) (A : Finset V) (F : CutRows V d ι) : Finset ι :=
  univ.filter (fun i => SCCutsPre.Retained G d Kt A (F.R i) (F.x i) ∧
    ¬ SCCutsPre.Comparable G d δ (rowW F) (F.x i) (F.n i))

open Classical in
/-- All rows violating (P11) (`r_{x_i} < δ n_i`), retained or not (the index set of (P19)). -/
def nonComp (δ : ℝ) (F : CutRows V d ι) : Finset ι :=
  univ.filter (fun i => ¬ SCCutsPre.Comparable G d δ (rowW F) (F.x i) (F.n i))

/-- **The cost of the sparse rows**: `zSp = 1 + Θ_dy(K_t, A) + Σ_{v∈A} V₀(v)`, `A = P ∪ N(P)`
(cuts.md:115 "Write `B=Z+‖W‖₁` with `Z` allowed to increase by fixed path costs"; the `Θ` of (Q2)
in (P17)/(P18), and `Σ_A V₀` in (P19)). A fixed definition (P16). -/
def zSp (Kt : ℝ) (P : List V) : ℝ :=
  1 + SCTransport.thetaDy G d Kt (SCTransport.setA G P) +
    ∑ v ∈ SCTransport.setA G P, SCCutsPre.V0c G d v

end law

/-! ## Pins (cuts.md §4.2) -/

section pins

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ)

/-- **A pin law with envelope `H`** (cuts.md:190 "condition further on a random collection of spins
agreeing with the assignment … Suppose the probability to pin a site is at most `H_z`"): a
probability law `π` on sets of sites whose one-site marginals are at most `H`. -/
def IsPinLaw (H : V → ℝ) (π : Finset V → ℝ) : Prop :=
  (∀ S, 0 ≤ π S) ∧ ∑ S, π S = 1 ∧ ∀ z, ∑ S ∈ univ.filter (fun S => z ∈ S), π S ≤ H z

/-- **`M_i^{pin}`** (cuts.md:190 "Denote the changed projection by `M_i^{pin}`"): the projection of
`Y_i` on the ball after conditioning further on the pinned spins `S`, at the assignment `σ`. -/
def M0pin (a x : V) (s : ℕ) (S : Finset V) (σ : V → Bool) : ℝ :=
  SCCutsPre.condE (SCCutsPre.muC G d) (SCLarge.sphere G x s ∪ S)
    (SCCutsPre.Yrow (SCCutsPre.muC G d) a x) σ

/-- `E_pin|M_i − M_i^{pin}|` at the assignment `σ` for the pin law `π`. -/
def pinErr (a x : V) (s : ℕ) (σ : V → Bool) (π : Finset V → ℝ) : ℝ :=
  ∑ S, π S * |M0 G d a x s σ - M0pin G d a x s S σ|

/-- **The optimal deterministic bound `b_i^*`** of (P17) (cuts.md:190 "There are deterministic bounds
`b_i^*` valid simultaneously for all assignments and all pin laws with this envelope such that
`E_pin|M_i−M_i^{pin}|≤b_i^*`"): the supremum of `E_pin|M_i−M_i^{pin}|` over all feasible assignments
and all pin laws with envelope `H` (P16 rule 4: the optimum is a definition, not a parameter). The set
is nonempty and bounded by `2` (`SCCutsSparseBasic.pinErr_le_pinSup`), so this is a genuine
supremum. -/
def pinSup (H : V → ℝ) (a x : V) (s : ℕ) : ℝ :=
  sSup {e : ℝ | ∃ (σ : V → Bool) (π : Finset V → ℝ), 0 < SCCutsPre.muC G d σ ∧ IsPinLaw H π ∧
    e = pinErr G d a x s σ π}

/-- The closed neighbourhood `N[z]`. -/
def nbClosed (z : V) : Finset V := insert z (G.neighborFinset z)

/-- `A ∪ N(A)` ("supported on `A` and its neighbors"). -/
def nbSet (A : Finset V) : Finset V := A.biUnion (nbClosed G)

/-- `N[N[x]]`, the sites within distance two (the "local sum" of a query at the root or its
neighbour, cuts.md:215). -/
def nb2 (x : V) : Finset V := (nbClosed G x).biUnion (nbClosed G)

/-- **The source of the dart inequality** (cuts.md:199 "`h_z=CΣ_{v∈N[z]}H_v`"). -/
def hEnv (C : ℝ) (H : V → ℝ) (z : V) : ℝ := C * ∑ v ∈ nbClosed G z, H v

end pins

/-! ## Regular balls (cuts.md §4.3) -/

/-- Rows on regular balls: predecessor, root and radius. -/
structure BallRows (V : Type*) (ι : Type*) where
  /-- the predecessor `a_i` -/
  a : ι → V
  /-- the root `x_i` -/
  x : ι → V
  /-- the radius `s_i` -/
  s : ι → ℕ

section balls

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ)
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- **The regular-ball rows of (P18)** on the index set `J` (cuts.md:220 "including any fixed regular
balls with depth comparable to the group scale and at most the guaranteed regular radius"; R-8: only
full regular balls): directed rows with roots in `A`, radius `s ≥ 2`, a full tree ball of radius `s`
at the root, retained at the dyadic scale of `s` (`t_x ≤ 1/R`, `R ≤ s < 2R`), bounded multiplicity. -/
def BallRowsOK (Kt : ℝ) (A : Finset V) (m : ℕ) (B : BallRows V ι) (J : Finset ι) : Prop :=
  (∀ i ∈ J, G.Adj (B.a i) (B.x i) ∧ B.x i ∈ A ∧ 2 ≤ B.s i ∧ SCCutsPre.FullBall G d (B.x i) (B.s i) ∧
    SCCutsPre.Retained G d Kt A (SCCutsPre.dyScale (B.s i)) (B.x i)) ∧
  ∀ z, (J.filter (fun i => B.x i = z)).card ≤ m

/-- The mass of the configurations agreeing with `σ₀` on `S`. -/
def pinMass (μ : (V → Bool) → ℝ) (S : Finset V) (σ0 : V → Bool) : ℝ :=
  ∑ τ, if (∀ z ∈ S, τ z = σ0 z) then μ τ else 0

/-- **The law conditioned on the pinned spins** `σ_S = σ₀|_S` (cuts.md:230 "Conditional on the
resulting pins the law is `μ` conditioned on these pins"). -/
def pinLaw (μ : (V → Bool) → ℝ) (S : Finset V) (σ0 : V → Bool) : (V → Bool) → ℝ :=
  fun τ => if (∀ z ∈ S, τ z = σ0 z) then μ τ / pinMass μ S σ0 else 0

/-- **The interior of the ball** of radius `s` at `x`: the ends of simple paths from `x` with fewer
than `s` edges (heat.md (H10) "a tree interior of depth at most `s`"). -/
def ballInt (x : V) (s : ℕ) : Finset V :=
  ((Walks.pfrom G x).filter (fun γ => γ.length ≤ s)).image (fun γ => γ.getLastD x)

end balls

/-! ## (P16) -/

/-- `Ψ(u) = e^{Ku} − 1` (cuts.md:165). -/
def psiK (K u : ℝ) : ℝ := Real.exp (K * u) - 1

end CritFPTAS.SCCutsSparse
