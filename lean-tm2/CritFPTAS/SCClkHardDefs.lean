import CritFPTAS.SCScoresDefs

/-!
# CLOCKS-HARD (obligation `scclkhard`): definitions and statement propositions (sorry-free)

Design report: `formalization/reports/SCCLKHARD-design.md`. Source: `proof/clocks.md` §10
((C36)–(C39)), with the cleaned-up `paper/parts/hard.tex` (Proposition `hard`, Lemma `recordlaw`,
(insert), (patternjump), (hardreplace), (hardtensor)). Simplification R-4
(`reports/simplify/SPINCORE-SIMPLIFIED.md` §3.1): labels only in `{0,1}` ("We use `u∈{0,1}^X`,
allowing arbitrarily many hard pins"; labels in `[0,1−a]` and the extension to `X∖X_g` are dropped),
derivatives only on the separated sites `X_g`.

This module contains **only definitions** (and two proved membership lemmas for `sepRoots`).

## Objects (clocks.md §10)

* `sepRoots P l = X_g`: "the centers at `H`-distance greater than three from every other center";
  `B_i = nbH P l i = N_H[i]` (CLOCKS-ROWS); `hardB P l = B = ⋃_{i∈X_g} B_i`.
* `hardExp P l u ε`: the **discrete clock experiment** (CLOCK-DISCRETE, `SCClock.ClockData`) on
  `H` with clocked set `B`, initial activities `a(u)` (`labAct`: `a_i(u)` on `X`, `λ_c` elsewhere) and
  thinning probability `ε`. Its record law is `ν = recordProb`; the product of block marginals is
  `π = blockLaw (sepRoots P l) (nbH P l)` (CLOCK-DISCRETE (C37) block experiment). With
  `ε = SCClkRows.epsJ α K = 1 − e^{−α/K}` and `K` steps the grid time is exactly `α`
  (`SCClock.gridT_hit`).
* `fHard P l u i σ = f_i = (c−1)/b_i + a_i'(u_i) 1_{σ_{B_i}=0}` ((C36)), and
  `fHat P l u p_K i A = f̂_i`: the vacancy indicator replaced by `∏_{v∈B_i}(1 − 1_{v∈A}/p_K)`,
  `p_K = 1 − (1−ε)^K` (clocks.md §10.2: "replace the vacancy factor in each `f_i` by
  `∏_{v∈B_i}(1 − 1_{v announced}/(1−e^{−α}))`").
* `hardSum P l r u = Σ_{D⊆X_g} r^{|D|} T_D(u)²`, the left side of (C39).

## The discrete (C37) objects (clocks.md §10.1), generic in a clock experiment with blocks

For a clock experiment `M`, blocks `Bs : ι → Finset V` indexed by `J`, and a posterior state
`(A, k)` (announced set, step):
* `patM = m_{i,ρ}`: posterior probability of the pattern `σ_{B_i} = ρ` given the full record;
  `patMb = m̄_{i,ρ}`: given only the block's record (the experiment `M.restrictB (Bs i)`);
  `devP = d_{i,ρ}`, `sDev = S = Σ_i ‖d_i‖²`;
* `rateJ = p_y`, `rateB = p̄_y` (announcement rates divided by `ε`: unannounced occupancies);
* `jumpJ = J_{(i,ρ),y}`, `jumpB = J̄_{(i,ρ),y}` (the pattern jumps at an announcement at `y`, as pins
  at the same step);
* `driftS` (the drift `2⟨d, ḋ⟩` of `S` between announcements, with `ṁ = −Σ_y p_y J_y` and
  `m̄̇_i = −Σ_{y∈B_i} p̄_y J̄_y`, the first-order terms of CLOCK-DISCRETE DISC1),
* `gam ε L k = γ_k = ((1−ε)^k)^L = e^{−L t_k}`, `genC37` (the generator of `exp(γS + c₀ℓ)` divided by
  itself, clocks.md §10.1 last paragraph), `stepPhi` (its exact one-step discrete counterpart) and
  `renyiSum = E_ν (dν/dπ)^{c₀}`.

## Statement propositions

The target `HardStmt` ((C39) = (I5)) and one proposition per node.
-/

set_option linter.unusedSectionVars false

noncomputable section

namespace CritFPTAS
namespace SCClkHard

open Finset SCScores

/-! ## Geometry, the experiment, the replaced scores -/

section geom

variable {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}

open Classical in
/-- `X_g`: the roots at `H`-distance greater than three from every other root (clocks.md §10: "Let
`X_g ⊂ X` be the centers at `H`-distance greater than three from every other center"). -/
def sepRoots (P : DirectedProblem V d) (l : List V) : Finset V :=
  (SCForest.exX P l).filter (fun i => ∀ j ∈ SCForest.exX P l, j ≠ i →
    ∀ p : (SCForest.exH P l).Walk i j, 3 < p.length)

open Classical in
/-- Membership in `X_g` (proved; unfolds the classical filter). -/
theorem mem_sepRoots {P : DirectedProblem V d} {l : List V} {i : V} :
    i ∈ sepRoots P l ↔ i ∈ SCForest.exX P l ∧ ∀ j ∈ SCForest.exX P l, j ≠ i →
      ∀ p : (SCForest.exH P l).Walk i j, 3 < p.length :=
  Finset.mem_filter

/-- `X_g ⊆ X` (proved). -/
theorem sepRoots_subset (P : DirectedProblem V d) (l : List V) :
    sepRoots P l ⊆ SCForest.exX P l :=
  fun _ hi => (mem_sepRoots.1 hi).1

/-- `B = ⋃_{i ∈ X_g} B_i`, `B_i = N_H[i]` (clocks.md §10 "Put `B_i=N_H[i]` for `i∈X_g` and
`B=⋃_{i∈X_g}B_i`"). -/
def hardB (P : DirectedProblem V d) (l : List V) : Finset V :=
  (sepRoots P l).biUnion (SCClkRows.nbH P l)

/-- **The observation experiment of clocks.md §10.1** in the discrete form of CLOCK-DISCRETE: the
Gibbs law on `H` at the label activities `a(u)` ("In the Gibbs law at activities `a_i(u)` … on `X`
and critical activities elsewhere"), clocks at the sites of `B` ("use independent rate-one clocks at
occupied sites of `B`, observing only their first announcements"), thinning probability `ε`. -/
def hardExp (P : DirectedProblem V d) (l : List V) (u : V → ℝ) (ε : ℝ) : SCClock.ClockData V where
  G := P.GS
  decAdj := inferInstance
  S := SCClkRows.extV P l
  B := hardB P l
  a := labAct P l u
  ε := ε

/-- `f_i = (c−1)/b_i + a_i'(u_i) 1_{σ_{B_i}=0}` ((C36); `c − 1 = 1/(d−1)`). -/
def fHard (P : DirectedProblem V d) (l : List V) (u : V → ℝ) (i : V) (I : Finset V) : ℝ :=
  1 / ((d : ℝ) - 1) / labB d (u i) +
    labActD d (u i) * (if I ∩ SCClkRows.nbH P l i = ∅ then 1 else 0)

/-- `f̂_i`: the vacancy indicator of `f_i` replaced by `∏_{v∈B_i}(1 − 1_{v∈A}/p_K)`, `A` the announced
set, `p_K` the announcement probability of an occupied site by the end (clocks.md §10.2). -/
def fHat (P : DirectedProblem V d) (l : List V) (u : V → ℝ) (pK : ℝ) (i : V) (A : Finset V) : ℝ :=
  1 / ((d : ℝ) - 1) / labB d (u i) +
    labActD d (u i) * ∏ v ∈ SCClkRows.nbH P l i, (1 - (if v ∈ A then 1 else 0) / pK)

/-- The left side of (C39): `Σ_{D ⊆ X_g} r^{|D|} |T_D(u)|²`. -/
def hardSum (P : DirectedProblem V d) (l : List V) (r : ℝ) (u : V → ℝ) : ℝ :=
  ∑ D ∈ (sepRoots P l).powerset, r ^ D.card * hcT P l D u ^ 2

/-- Zero-one labels on the roots (clocks.md §10 "We use `u∈{0,1}^X`, allowing arbitrarily many hard
pins"; R-4). -/
def IsHardLabel (P : DirectedProblem V d) (l : List V) (u : V → ℝ) : Prop :=
  ∀ i ∈ SCForest.exX P l, u i = 0 ∨ u i = 1

/-- A possible announced set: independent in `H` and inside `B`. -/
def IsReach (P : DirectedProblem V d) (l : List V) (A : Finset V) : Prop :=
  A ∈ indepSets P.GS (SCClkRows.extV P l) ∧ A ⊆ hardB P l

end geom

/-! ## The discrete (C37) objects (generic in a clock experiment with blocks) -/

section c37

variable {V : Type*} [DecidableEq V] {ι : Type*}

/-- The indicator of the pattern `σ_{B'} = ρ`. -/
def patInd (B' ρ : Finset V) (I : Finset V) : ℝ := if I ∩ B' = ρ then 1 else 0

/-- `m_{i,ρ}`: the posterior probability of the pattern `ρ` on `B_i` given the full record. -/
def patM (M : SCClock.ClockData V) (Bs : ι → Finset V) (A : Finset V) (k : ℕ) (i : ι)
    (ρ : Finset V) : ℝ :=
  M.postE A k (patInd (Bs i) ρ)

/-- `m̄_{i,ρ}`: the posterior given just the observations on that block ("In the second law only that
one block is observed"). -/
def patMb (M : SCClock.ClockData V) (Bs : ι → Finset V) (A : Finset V) (k : ℕ) (i : ι)
    (ρ : Finset V) : ℝ :=
  (M.restrictB (Bs i)).postE (A ∩ Bs i) k (patInd (Bs i) ρ)

/-- `d_{i,ρ} = m_{i,ρ} − m̄_{i,ρ}`. -/
def devP (M : SCClock.ClockData V) (Bs : ι → Finset V) (A : Finset V) (k : ℕ) (i : ι)
    (ρ : Finset V) : ℝ :=
  patM M Bs A k i ρ - patMb M Bs A k i ρ

/-- `S = Σ_i ‖d_i‖²` ("Put `d_i=m_i−m̄_i, S=Σ_i‖d_i‖²`"; "Use every binary pattern"). -/
def sDev (M : SCClock.ClockData V) (J : Finset ι) (Bs : ι → Finset V) (A : Finset V) (k : ℕ) : ℝ :=
  ∑ i ∈ J, ∑ ρ ∈ (Bs i).powerset, devP M Bs A k i ρ ^ 2

/-- `p_y`: the current announcement rate (divided by `ε`) "equal to the respective unannounced
occupancy probabilities". -/
def rateJ (M : SCClock.ClockData V) (A : Finset V) (k : ℕ) (y : V) : ℝ :=
  if y ∈ A then 0 else M.postMean A k y

/-- `p̄_y`: the rate under the block's own posterior. -/
def rateB (M : SCClock.ClockData V) (J : Finset ι) (Bs : ι → Finset V) (A : Finset V) (k : ℕ)
    (y : V) : ℝ :=
  ∑ i ∈ J, if y ∈ Bs i ∧ y ∉ A then (M.restrictB (Bs i)).postMean (A ∩ Bs i) k y else 0

/-- `J_{(i,ρ),y}`: the jump of `m_{i,ρ}` at an announcement at `y` ("jump matrices of `m` … with
columns indexed by `y`, zero for unavailable sites"). -/
def jumpJ (M : SCClock.ClockData V) (Bs : ι → Finset V) (A : Finset V) (k : ℕ) (i : ι)
    (ρ : Finset V) (y : V) : ℝ :=
  if 0 < rateJ M A k y then patM M Bs (insert y A) k i ρ - patM M Bs A k i ρ else 0

/-- `J̄_{(i,ρ),y}`: the jump of `m̄_{i,ρ}` (block diagonal: zero unless `y ∈ B_i`). -/
def jumpB (M : SCClock.ClockData V) (J : Finset ι) (Bs : ι → Finset V) (A : Finset V) (k : ℕ)
    (i : ι) (ρ : Finset V) (y : V) : ℝ :=
  if y ∈ Bs i ∧ 0 < rateB M J Bs A k y then patMb M Bs (insert y A) k i ρ - patMb M Bs A k i ρ
  else 0

/-- The drift of `S` between announcements, `2⟨d, ḋ⟩` with `ṁ_{i,ρ} = −Σ_y p_y J_{(i,ρ),y}` and
`m̄̇_{i,ρ} = −Σ_y p̄_y J̄_{(i,ρ),y}` (clocks.md §10.1 "Under `ν`, the predictable drift of `m` is zero
and that of `m̄` equals `J̄(p−p̄)`", written as drift between jumps plus compensated jumps). -/
def driftS (M : SCClock.ClockData V) (J : Finset ι) (Bs : ι → Finset V) (A : Finset V) (k : ℕ) :
    ℝ :=
  2 * ∑ i ∈ J, ∑ ρ ∈ (Bs i).powerset, devP M Bs A k i ρ *
    ∑ y ∈ M.B, (rateB M J Bs A k y * jumpB M J Bs A k i ρ y - rateJ M A k y * jumpJ M Bs A k i ρ y)

/-- `γ_k = ((1−ε)^k)^L = e^{−L t_k}` ("Let `γ(s)=e^{−Ks}`"). -/
def gam (ε L : ℝ) (k : ℕ) : ℝ := ((1 - ε) ^ k) ^ L

/-- **The generator of `exp(γS + c₀ℓ)` divided by itself** (clocks.md §10.1: "the drift of
`exp(γS+c₀ℓ_s)` divided by this exponential"): announcements at `y` (rate `p_y`, `ℓ` jumps by
`log(p_y/p̄_y)`, `S` by `ΔS_y`), the compensator `−Σ_y(p_y − p̄_y)` of `ℓ` and the no-announcement
factor, the drift of `S`, and the decay `−Lγ S` of `γ`. -/
def genC37 (M : SCClock.ClockData V) (J : Finset ι) (Bs : ι → Finset V) (c₀ L γ : ℝ)
    (A : Finset V) (k : ℕ) : ℝ :=
  ∑ y ∈ M.B, ((if 0 < rateJ M A k y then
        rateJ M A k y * (rateJ M A k y / rateB M J Bs A k y) ^ c₀ *
          Real.exp (γ * (sDev M J Bs (insert y A) k - sDev M J Bs A k))
      else 0) - rateJ M A k y - c₀ * (rateJ M A k y - rateB M J Bs A k y)) +
    γ * driftS M J Bs A k - L * γ * sDev M J Bs A k

/-- **The exact one-step factor** of `E_ν[(dν/dπ)^{c₀} e^{γS}]`: `Σ_N ν(N|A,k)^{1+c₀} π(N|A,k)^{−c₀}
e^{γ_{k+1}S(A∪N,k+1) − γ_kS(A,k)}` (terms with `ν(N|A,k) = 0` omitted). -/
def stepPhi (M : SCClock.ClockData V) (J : Finset ι) (Bs : ι → Finset V) (c₀ L : ℝ) (A : Finset V)
    (k : ℕ) : ℝ :=
  ∑ N ∈ M.B.powerset, if M.transProb A k N = 0 then 0 else
    M.transProb A k N ^ (1 + c₀) * M.blockKernel J Bs A k N ^ (-c₀) *
      Real.exp (gam M.ε L (k + 1) * sDev M J Bs (A ∪ N) (k + 1) - gam M.ε L k * sDev M J Bs A k)

/-- **`E_ν (dν/dπ)^{c₀}`** over the records of length `K` (the left side of (C37)). -/
def renyiSum (M : SCClock.ClockData V) (J : Finset ι) (Bs : ι → Finset V) (c₀ : ℝ) (K : ℕ) : ℝ :=
  ∑ r ∈ M.recs K, if M.recordProb r = 0 then 0 else
    M.recordProb r ^ (1 + c₀) * M.blockLaw J Bs r ^ (-c₀)

end c37

/-! ## Statement propositions -/

/-- **TARGET HARD = (C39) at zero-one labels on the separated sites** (clocks.md §10.2: "For every
fixed `ε>0` there is a fixed `r>0` such that `Σ_{D⊆X_g} r^{|D|}|T_D(u)|² ≤ 2exp{ε(Z+‖z(u)‖²)}`";
R-4: `u ∈ {0,1}^X`; consumer `interpolation.md` §3 (I5)). Constants first: the charge constants
`cZ, C₁` and the radius function `rr` (`r = rr η` for the exponent `η`); in every problem one charge
`Z` (independent of `η`, as in the source where `Z` is fixed at the start of §10) works at every
bare-live prefix, for every zero-one label vector and every `η > 0`. -/
def HardStmt (d : ℕ) : Prop :=
  ∃ (cZ C₁ : ℝ) (rr : ℝ → ℝ), 0 < cZ ∧ (∀ η : ℝ, 0 < η → 0 < rr η) ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (n : ℕ), P.S.card ≤ n →
      ∀ N : ℕ, ∃ Z : Word d N → ℝ, SCForest.IsCharge d N n cZ C₁ Z ∧
        ∀ (w : Word d N) (t : ℕ) (ht : t ≤ N), P.bareLiveP t (SCGreen.wpre w t ht) →
          ∀ u : V → ℝ, IsHardLabel P (SCClkRows.preP P w t ht) u → ∀ η : ℝ, 0 < η →
            hardSum P (SCClkRows.preP P w t ht) (rr η) u ≤
              2 * Real.exp (η * (Z w + hcZsq P (SCClkRows.preP P w t ht) u))

/-! ### (C39) from the record law: the fixed-`ε` chain -/

/-- Node `c36` ((C36), the insertion identity): "`T_D(u)=E∏_{i∈D}f_i` … `D⊂X_g`. Indeed a
simultaneous differentiation of the partition function at distinct nonadjacent sites inserts all of
them, requiring exactly these joint vacancy events." (Real labels in the cube.) -/
def C36Stmt (d : ℕ) : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (l : List V) (u : V → ℝ),
    u ∈ cube (SCForest.exX P l) → ∀ D ⊆ sepRoots P l,
      hcT P l D u = SCClock.hcE P.GS (labAct P l u) (SCClkRows.extV P l)
        (fun I => ∏ i ∈ D, fHard P l u i I)

/-- Node `unbiased` ((hardreplace), first half): "Conditional on the underlying spins the
replacements are independent and unbiased. Hence all the expectations of products in (C36) agree
with the expectations of the corresponding products of `f̂_i` under `ν`." Discrete clocks: after `K`
steps an occupied site of `B` is announced with probability `p_K = 1 − (1−ε)^K`, independently
(CLOCK-DISCRETE `sum_recs_recW_mul`). -/
def UnbiasedStmt (d : ℕ) : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (l : List V) (u : V → ℝ),
    u ∈ cube (SCForest.exX P l) → ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ K : ℕ, 0 < K →
      ∀ D ⊆ sepRoots P l,
        ∑ r ∈ (hardExp P l u ε).recs K, (hardExp P l u ε).recordProb r *
            ∏ i ∈ D, fHat P l u (1 - (1 - ε) ^ K) i (SCClock.annSet r) =
          SCClock.hcE P.GS (labAct P l u) (SCClkRows.extV P l) (fun I => ∏ i ∈ D, fHard P l u i I)

/-- Node `mean_pi` ((hardreplace), second half): "Each `f̂_i` has mean `z_i(u)` also under `π`" ("The
second equality follows by equality of the block marginals"). -/
def MeanPiStmt (d : ℕ) : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (l : List V) (u : V → ℝ),
    u ∈ cube (SCForest.exX P l) → ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ K : ℕ, 0 < K →
      ∀ i ∈ sepRoots P l,
        ∑ r ∈ (hardExp P l u ε).recs K,
            (hardExp P l u ε).blockLaw (sepRoots P l) (SCClkRows.nbH P l) r *
              fHat P l u (1 - (1 - ε) ^ K) i (SCClock.annSet r) =
          maZ (SCForest.exX P l) (labCoef P l) u i

/-- Node `fhat_bound`: "This is bounded by a constant depending on `α,d`" (`|B_i| ≤ d+2`). -/
def FHatBoundStmt (d : ℕ) : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (l : List V) (u : V → ℝ),
    u ∈ cube (SCForest.exX P l) → ∀ pK : ℝ, 0 < pK → pK ≤ 1 → ∀ i ∈ SCForest.exX P l,
      ∀ A : Finset V,
        |fHat P l u pK i A| ≤
          1 / ((d : ℝ) - 1) + lamc d * ((d : ℝ) / ((d : ℝ) - 1)) * (1 + 1 / pK) ^ (d + 2)

/-- Node `tensor` ((hardtensor), generic): "Take an even integer `p`. Under `π`, the variables
`g_i=f̂_i−z_i(u)` are independent, centered and bounded. For scalar coefficients `a_D` and `s>0`,
`‖Σ_D a_D s^{|D|/2}∏_{i∈D}f̂_i‖²_{L^p(π)} ≤ exp(2s‖z(u)‖²)Σ_D|a_D|²` for all sufficiently small
`s=s(p,α,d)`". Independence is the factorization hypothesis (CLOCK-DISCRETE
`sum_blockLaw_mul_prod`); the bound `K` on the block variables plays the role of `(α, d)`. -/
def TensorStmt : Prop :=
  ∀ (b : ℕ) (K : ℝ), Even b → 2 ≤ b → 0 ≤ K → ∃ θ₀ : ℝ, 0 < θ₀ ∧
    ∀ θ : ℝ, 0 < θ → θ ≤ θ₀ →
      ∀ {α β ι : Type} [DecidableEq ι] (R : Finset α) (π : α → ℝ) (J : Finset ι)
        (Rs : ι → Finset β) (πs : ι → β → ℝ) (proj : ι → α → β) (φ : ι → β → ℝ),
        (∀ r ∈ R, 0 ≤ π r) → (∀ i ∈ J, ∀ s ∈ Rs i, 0 ≤ πs i s) →
        (∀ i ∈ J, ∑ s ∈ Rs i, πs i s = 1) →
        (∀ g : ι → β → ℝ,
          ∑ r ∈ R, π r * ∏ i ∈ J, g i (proj i r) = ∏ i ∈ J, ∑ s ∈ Rs i, πs i s * g i s) →
        (∀ i ∈ J, ∀ s ∈ Rs i, |φ i s| ≤ K) →
        ∀ a : Finset ι → ℝ,
          ∑ r ∈ R, π r * (∑ D ∈ J.powerset, a D * Real.sqrt θ ^ D.card *
              ∏ i ∈ D, φ i (proj i r)) ^ b ≤
            (Real.exp (2 * θ * ∑ i ∈ J, (∑ s ∈ Rs i, πs i s * φ i s) ^ 2) *
              ∑ D ∈ J.powerset, a D ^ 2) ^ (b / 2)

/-- Node `holder_renyi` (generic): "Hölder with (C37), followed by duality in the coefficients"
(hard.tex: "By (recordlaw) the density `dν/dπ` has `L^{1+c₀}(π)` norm at most `exp(CαZ)`. Apply
Hölder to take expectation of the polynomial in (hardtensor) under `ν`"). -/
def HolderRenyiStmt : Prop :=
  ∀ {α : Type} (R : Finset α) (ν π Q : α → ℝ) (c₀ : ℝ) (b : ℕ),
    0 < c₀ → (1 + c₀) / c₀ ≤ (b : ℝ) → Even b →
    (∀ r ∈ R, 0 ≤ ν r) → (∀ r ∈ R, 0 ≤ π r) → ∑ r ∈ R, π r = 1 →
    (∀ r ∈ R, π r = 0 → ν r = 0) →
      (∑ r ∈ R, ν r * Q r) ^ 2 ≤
        (∑ r ∈ R, if ν r = 0 then 0 else ν r ^ (1 + c₀) * π r ^ (-c₀)) ^ (2 / (1 + c₀)) *
          (∑ r ∈ R, π r * Q r ^ b) ^ (2 / (b : ℝ))

/-- Glue node `c39_fixed` (clocks.md §10.2 at a fixed clock grid): for every `c₀ > 0` and
`α ∈ (0,1]` there is `θ₀ > 0` with `Σ_{D⊆X_g} θ^{|D|}T_D(u)² ≤ (E_ν(dν/dπ)^{c₀})^{2/(1+c₀)}
e^{2θ‖z(u)‖²}` for `θ ≤ θ₀`, in every exterior, at every real label vector in the cube, for the
experiment with `K` steps of size `ε = 1 − e^{−α/K}` ("Hölder with (C37), followed by duality in the
coefficients, gives the left side of (C39) at `r=s` bounded by `exp(C′αZ+2s‖z(u)‖²)`"). -/
def C39FixedStmt (d : ℕ) : Prop :=
  ∀ c₀ : ℝ, 0 < c₀ → ∀ α : ℝ, 0 < α → α ≤ 1 → ∃ θ₀ : ℝ, 0 < θ₀ ∧
    ∀ θ : ℝ, 0 < θ → θ ≤ θ₀ →
      ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (l : List V)
        (u : V → ℝ), u ∈ cube (SCForest.exX P l) → ∀ K : ℕ, 0 < K →
          hardSum P l θ u ≤
            renyiSum (hardExp P l u (SCClkRows.epsJ α K)) (sepRoots P l) (SCClkRows.nbH P l) c₀ K ^
                (2 / (1 + c₀)) *
              Real.exp (2 * θ * hcZsq P l u)

/-! ### (C37) and (C38): the discrete record-law estimate -/

/-- Node `rate_lb` (clocks.md §10.1: "A site unavailable in one is unavailable in both since no
announced site in another block can be adjacent to it. On available sites these rates are bounded
below uniformly by activity comparability"), up to grid time one. -/
def RateLBStmt (d : ℕ) : Prop :=
  ∃ c₁ : ℝ, 0 < c₁ ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (l : List V) (u : V → ℝ),
      IsHardLabel P l u → ∀ ε : ℝ, 0 ≤ ε → ε < 1 → ∀ k : ℕ, Real.exp (-1) ≤ (1 - ε) ^ k →
        ∀ A : Finset V, IsReach P l A → ∀ y ∈ hardB P l,
          (0 < rateJ (hardExp P l u ε) A k y ↔
              0 < rateB (hardExp P l u ε) (sepRoots P l) (SCClkRows.nbH P l) A k y) ∧
            (0 < rateJ (hardExp P l u ε) A k y →
              c₁ ≤ rateJ (hardExp P l u ε) A k y ∧
                c₁ ≤ rateB (hardExp P l u ε) (sepRoots P l) (SCClkRows.nbH P l) A k y)

/-- Node `rate_cmp` (clocks.md §10.1: "Then `‖p−p̄‖² ≤ CS`"). -/
def RateCmpStmt (d : ℕ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (l : List V) (u : V → ℝ)
      (ε : ℝ) (k : ℕ) (A : Finset V),
        ∑ y ∈ hardB P l, (rateJ (hardExp P l u ε) A k y -
            rateB (hardExp P l u ε) (sepRoots P l) (SCClkRows.nbH P l) A k y) ^ 2 ≤
          C * sDev (hardExp P l u ε) (sepRoots P l) (SCClkRows.nbH P l) A k

/-- Node `c38_bar` ((C38) third part, clocks.md: "The second is block diagonal"; hard.tex: "The
matrix `J̄` is block diagonal, with bounded entries and block sizes"): absolute row and column sums
of `J̄` are bounded (hence `‖J̄‖_op ≤ C` by the Schur test). -/
def C38BarStmt (d : ℕ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (l : List V) (u : V → ℝ),
      u ∈ cube (SCForest.exX P l) → ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1 → ∀ (k : ℕ) (A : Finset V),
        IsReach P l A →
          (∀ i ∈ sepRoots P l, ∀ ρ ∈ (SCClkRows.nbH P l i).powerset,
            ∑ y ∈ hardB P l,
              |jumpB (hardExp P l u ε) (sepRoots P l) (SCClkRows.nbH P l) A k i ρ y| ≤ C) ∧
          (∀ y ∈ hardB P l, ∑ i ∈ sepRoots P l, ∑ ρ ∈ (SCClkRows.nbH P l i).powerset,
              |jumpB (hardExp P l u ε) (sepRoots P l) (SCClkRows.nbH P l) A k i ρ y| ≤ C)

/-- Node `c38_row` ((C38) first part, rows: "`‖|J|‖_{∞→∞} … ≤ C` … the first follows from the jump
bounds in §2 with boundedly many pattern indicators at each center"; hard.tex: "Thus by (covsum)
the row sum is bounded"), at every bare-live prefix, up to grid time one. -/
def C38RowStmt (d : ℕ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (t : ℕ) (w : Word d t),
      P.bareLiveP t w → ∀ u : V → ℝ, IsHardLabel P (SCGreen.barePath P w) u →
        ∀ ε : ℝ, 0 ≤ ε → ε < 1 → ∀ k : ℕ, Real.exp (-1) ≤ (1 - ε) ^ k →
          ∀ A : Finset V, IsReach P (SCGreen.barePath P w) A →
            ∀ i ∈ sepRoots P (SCGreen.barePath P w),
              ∀ ρ ∈ (SCClkRows.nbH P (SCGreen.barePath P w) i).powerset,
                ∑ y ∈ hardB P (SCGreen.barePath P w),
                  |jumpJ (hardExp P (SCGreen.barePath P w) u ε)
                    (SCClkRows.nbH P (SCGreen.barePath P w)) A k i ρ y| ≤ C

/-- Node `c38_col` ((C38) first part, columns: "`… + ‖|J|‖_{1→1} ≤ C`"; hard.tex: "For the column
sum we need to keep a common descent when the block being tested changes … The proof of Lemma
covsum bounds the sum of these positive weights by a constant"). -/
def C38ColStmt (d : ℕ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (t : ℕ) (w : Word d t),
      P.bareLiveP t w → ∀ u : V → ℝ, IsHardLabel P (SCGreen.barePath P w) u →
        ∀ ε : ℝ, 0 ≤ ε → ε < 1 → ∀ k : ℕ, Real.exp (-1) ≤ (1 - ε) ^ k →
          ∀ A : Finset V, IsReach P (SCGreen.barePath P w) A →
            ∀ y ∈ hardB P (SCGreen.barePath P w),
              ∑ i ∈ sepRoots P (SCGreen.barePath P w),
                ∑ ρ ∈ (SCClkRows.nbH P (SCGreen.barePath P w) i).powerset,
                  |jumpJ (hardExp P (SCGreen.barePath P w) u ε)
                    (SCClkRows.nbH P (SCGreen.barePath P w)) A k i ρ y| ≤ C

/-- Node `c38_hs` ((C38) second part: "`‖J−J̄‖²_HS ≤ C(Z+S)`"; "The diagonal blocks of `J−J̄` have
norm at most `C‖d_i‖`" and the off-diagonal part "is controlled by the source row bound in §5, with
these additional pins in `B_i`. Such bounds allow a different choice of model for every source and
sum to `CZ`"), with `ZZ` any covrows bound at the prefix (`RowsLe`). -/
def C38HSStmt (d : ℕ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (l : List V) (u : V → ℝ),
      IsHardLabel P l u → ∀ ZZ : ℝ, RowsLe P l ZZ →
        ∀ ε : ℝ, 0 ≤ ε → ε < 1 → ∀ k : ℕ, Real.exp (-1) ≤ (1 - ε) ^ k →
          ∀ A : Finset V, IsReach P l A →
            ∑ i ∈ sepRoots P l, ∑ ρ ∈ (SCClkRows.nbH P l i).powerset, ∑ y ∈ hardB P l,
                (jumpJ (hardExp P l u ε) (SCClkRows.nbH P l) A k i ρ y -
                  jumpB (hardExp P l u ε) (sepRoots P l) (SCClkRows.nbH P l) A k i ρ y) ^ 2 ≤
              C * (ZZ + sDev (hardExp P l u ε) (sepRoots P l) (SCClkRows.nbH P l) A k)

/-- Node `c37_gen` (clocks.md §10.1 last paragraph: "For `0≤s≤1`, the drift of `exp(γS+c₀ℓ_s)`
divided by this exponential is at most `−KγS+Cγ(Z+S)+Cγ²(Z+S)` … Choose `K` large, so this is at
most `C′Z`"), with `γ ∈ [c₀, 1]`, `c₀ = e^{−L}`. -/
def C37GenStmt (d : ℕ) : Prop :=
  ∃ c₀ L C : ℝ, 0 < c₀ ∧ 0 ≤ L ∧ c₀ = Real.exp (-L) ∧ 0 ≤ C ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (t : ℕ) (w : Word d t),
      P.bareLiveP t w → ∀ u : V → ℝ, IsHardLabel P (SCGreen.barePath P w) u →
        ∀ ZZ : ℝ, RowsLe P (SCGreen.barePath P w) ZZ →
          ∀ ε : ℝ, 0 ≤ ε → ε < 1 → ∀ k : ℕ, Real.exp (-1) ≤ (1 - ε) ^ k →
            ∀ A : Finset V, IsReach P (SCGreen.barePath P w) A → ∀ γ : ℝ, c₀ ≤ γ → γ ≤ 1 →
              genC37 (hardExp P (SCGreen.barePath P w) u ε) (sepRoots P (SCGreen.barePath P w))
                  (SCClkRows.nbH P (SCGreen.barePath P w)) c₀ L γ A k ≤ C * ZZ

/-- Node `c37_expand` (the discrete transfer, CLOCK-DISCRETE note on (C37): "exponential
supermartingale becomes a one-step expansion of `exp(γ_kS_k + c₀ℓ_k)`"): the exact one-step factor
is `1 + ε·(generator) + O_n(ε²)`, uniformly in the state up to grid time one. -/
def C37ExpandStmt (d : ℕ) : Prop :=
  ∀ c₀ L : ℝ, 0 < c₀ → 0 ≤ L →
    ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (l : List V) (u : V → ℝ),
      IsHardLabel P l u → ∃ Cn : ℝ, 0 ≤ Cn ∧
        ∀ ε : ℝ, 0 < ε → 2 * ((SCClkRows.extV P l).card : ℝ) * ε ≤ 1 →
          ∀ k : ℕ, Real.exp (-1) ≤ (1 - ε) ^ k → ∀ A : Finset V, IsReach P l A →
            stepPhi (hardExp P l u ε) (sepRoots P l) (SCClkRows.nbH P l) c₀ L A k ≤
              1 + ε * genC37 (hardExp P l u ε) (sepRoots P l) (SCClkRows.nbH P l) c₀ L
                  (gam ε L k) A k + Cn * ε ^ 2

/-- Node `c37_iter` (generic, exact): iterating the one-step factor along the record ("Both `S` and
`ℓ` start at zero. Integrating up to `α` gives (C37)"; discrete: `ν(N::r) = ν(r)ν(N|r)`,
`π(N::r) = π(r)π(N|r)`, CLOCK-DISCRETE `recordProb_cons`, `blockLaw_cons`). -/
def C37IterStmt : Prop :=
  ∀ {V : Type} [DecidableEq V] (M : SCClock.ClockData V) {ι : Type} (J : Finset ι)
    (Bs : ι → Finset V) (c₀ L ρ : ℝ) (K : ℕ),
    M.Valid → (∀ i ∈ J, Bs i ⊆ M.B) →
      (∀ k < K, ∀ A ∈ indepSets M.G M.S, A ⊆ M.B → stepPhi M J Bs c₀ L A k ≤ ρ) →
        renyiSum M J Bs c₀ K ≤ ρ ^ K

/-- Glue `c37_disc` (**(C37), discrete form**; clocks.md §10.1: "For constants `c₀,C>0` independent of
`α`, `E_ν(dν/dπ)^{c₀} ≤ e^{CαZ}`"): at grid time `α` (`K` steps of size `1 − e^{−α/K}`), up to an
`O_n(ε)` error, eventually in `K`; `ZZ` is any covrows bound at the prefix. -/
def C37DiscStmt (d : ℕ) : Prop :=
  ∃ c₀ C : ℝ, 0 < c₀ ∧ 0 ≤ C ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (t : ℕ) (w : Word d t),
      P.bareLiveP t w → ∀ u : V → ℝ, IsHardLabel P (SCGreen.barePath P w) u →
        ∀ ZZ : ℝ, RowsLe P (SCGreen.barePath P w) ZZ → ∀ α : ℝ, 0 < α → α ≤ 1 →
          ∃ Cn : ℝ, ∀ᶠ K : ℕ in Filter.atTop,
            renyiSum (hardExp P (SCGreen.barePath P w) u (SCClkRows.epsJ α K))
                (sepRoots P (SCGreen.barePath P w)) (SCClkRows.nbH P (SCGreen.barePath P w)) c₀ K ≤
              Real.exp (C * α * ZZ + Cn * SCClkRows.epsJ α K)

end SCClkHard
end CritFPTAS
