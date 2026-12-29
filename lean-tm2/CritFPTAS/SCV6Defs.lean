import CritFPTAS.SCInterpBasic
import CritFPTAS.RQ1Defs
import CritFPTAS.RQ1Bridgev2q
import CritFPTAS.AHBern
import CritFPTAS.AHHolder
import CritFPTAS.SCForestCharge
import Mathlib.Algebra.MvPolynomial.Degrees

/-!
# SC-V6 (obligation `scv6`): definitions, interface hypotheses, and node statements (sorry-free)

Design report: `formalization/reports/SCV6-design.md`. Source: `proof/pivots.md` §2 (labels
`(V6)`, `(V7)`, lines 48–101), with `(V4)`–`(V5)` (`pivots.md:34–46`), `proof/chain.md` `(R4)`–`(R5)`
(lines 70–103, 167), and `proof/sparse.md` `(S17)` (lines 243–268). DAG row: `CORRECTED-DAG.md`
§2.4 `SC-V6`.

This module is sorry-free and imports only sorry-free root modules (`RQ1Defs`, `RQ1Bridgev2q`,
`AHBern`, `AHHolder`, `SCForestCharge`) and frozen sorry-free upstream definition modules
(`SCInterpBasic` → `SCInterpDefs`, `SCSparseDefs`). Every object is a fixed Lean definition (P16).
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace CritFPTAS
namespace SCV6

open Finset AH MvPolynomial

/-! ## §1. Product-chain, Bernoulli-window, and emission primitives -/

/-- Symmetric distance `|a − b|` on `ℕ` (matches `SCSparse.lagD`). -/
def natDist (a b : ℕ) : ℕ := (a - b) + (b - a)

/-- Independent product probability weights on `Fin n → β`. -/
def indepLaw {n : ℕ} {β : Type*} (ν : Fin n → β → ℝ) (ξ : Fin n → β) : ℝ :=
  ∏ q : Fin n, ν q (ξ q)

/-- A family of finite probability distributions indexed by `Fin n`. -/
def IsProbFamily {n : ℕ} {β : Type*} [Fintype β] (ν : Fin n → β → ℝ) : Prop :=
  (∀ q x, 0 ≤ ν q x) ∧ (∀ q, ∑ x, ν q x = 1)

/-- Expectation under the product of the stationary pivot chain `I` and independent `ξ` (`pivots.md:85`). -/
def prodChainExp (d t R : ℕ) {β : Type*} [Fintype β] (ν : Fin (t + R) → β → ℝ)
    (f : (Fin t → Bool) × (Fin (t + R) → β) → ℝ) : ℝ :=
  ∑ I : Fin t → Bool, AH.statLaw d t I *
    ∑ ξ : Fin (t + R) → β, indepLaw ν ξ * f (I, ξ)

/-- The `R`-window `(ξ_l, …, ξ_{l+R-1})` attached to departure `l : Fin t` (`pivots.md:85`). -/
def winSlice {t R : ℕ} {β : Type*} (ξ : Fin (t + R) → β) (l : Fin t) : Fin R → β :=
  fun r => ξ ⟨l.1 + r.1, by omega⟩

/-- Evaluate an emission `e` at root `i` with departure owner `own i < t` (`0` outside `[0, t)`). -/
def evalEmit {V : Type*} {t R : ℕ} {β : Type*} (own : V → ℕ)
    (e : V → Bool → (Fin R → β) → ℝ)
    (p : (Fin t → Bool) × (Fin (t + R) → β)) (i : V) : ℝ :=
  if h : own i < t then
    e i (p.1 ⟨own i, h⟩) (winSlice p.2 ⟨own i, h⟩)
  else 0

/-- Expectation `E_*[e_i]` of an emission at root `i` (`sparse.md:235`). -/
def emitMean (d t R : ℕ) {V β : Type*} [Fintype β] (ν : Fin (t + R) → β → ℝ) (own : V → ℕ)
    (e : V → Bool → (Fin R → β) → ℝ) (i : V) : ℝ :=
  prodChainExp d t R ν (fun p => evalEmit own e p i)

/-- Perturbed complex label vector `Y(v) = Y^0 + Σ_a v_a R^a` (`sparse.md:243`). -/
def evalPert {V : Type*} {t R b : ℕ} {β : Type*} (own : V → ℕ)
    (Y0 : V → Bool → (Fin R → β) → ℝ) (Rvec : Fin b → V → Bool → (Fin R → β) → ℝ)
    (v : Fin b → ℂ) (p : (Fin t → Bool) × (Fin (t + R) → β)) (i : V) : ℂ :=
  (evalEmit own Y0 p i : ℂ) + ∑ a : Fin b, v a * (evalEmit own (Rvec a) p i : ℂ)

/-- `(S15)` at one observation (`sparse.md:237–238`): linear and quadratic bounds on mean directions. -/
def S15At {V : Type*} {b : ℕ} (Y' : Finset V) (μ : V → ℂ) (N : V → V → ℝ)
    (rMean : Fin b → V → ℝ) (C15 Aω : ℝ) : Prop :=
  (∀ a : Fin b, ‖∑ i ∈ Y', μ i * (rMean a i : ℂ)‖ ≤ C15 * Aω) ∧
  (∀ a b' : Fin b, |∑ i ∈ Y', ∑ j ∈ Y', rMean a i * N i j * rMean b' j| ≤ C15 * Aω)

/-- `F` is real and strictly positive on `[0,1]^{Y'}` (`sparse.md:17,266`). -/
def RealPosOn {V : Type*} (Y' : Finset V) (F : (V → ℂ) → ℂ) : Prop :=
  ∀ x : V → ℝ, (∀ i ∈ Y', 0 ≤ x i ∧ x i ≤ 1) →
    (F (SCSparse.cl x)).im = 0 ∧ 0 < (F (SCSparse.cl x)).re

/-- Independent `Bernoulli(s)` product measure on `Fin M → Bool` (`chain.md:72`). -/
def bernProd {M : ℕ} (s : ℝ) (β : Fin M → Bool) : ℝ :=
  ∏ q : Fin M, if β q then s else 1 - s

/-- Joint expectation over stationary `I` and i.i.d. `Bernoulli(s)` raw bits `β` (`chain.md:72`). -/
def binWinExp (d t R : ℕ) (s : ℝ) (f : (Fin t → Bool) → (Fin (t + R) → Bool) → ℝ) : ℝ :=
  ∑ I : Fin t → Bool, AH.statLaw d t I *
    ∑ β : Fin (t + R) → Bool, bernProd s β * f I β

/-! ## §2. Path geometry, omitted-root labels, exterior Gibbs sums, and `(R4)/(R5)` objects -/

open Classical in
/-- Chronological departure owner `k < t` of an ordinary root `i ∈ ordRoots P w` (`0` otherwise; `pivots.md:5`). -/
def ordOwnerNat {V : Type*} [Fintype V] [DecidableEq V] {d t : ℕ}
    (P : DirectedProblem V d) (w : Word d t) (i : V) : ℕ :=
  if h : ∃ k : Fin t, (SCInterp.slotsTo P w k i).card = 1 then h.choose.1 else 0

/-- Chronological departure owner as `Fin t` for `1 ≤ t` (`0` fallback outside `ordRoots`). -/
def ordOwnerFin {V : Type*} [Fintype V] [DecidableEq V] {d t : ℕ}
    (P : DirectedProblem V d) (w : Word d t) (ht : 1 ≤ t) (i : V) : Fin t :=
  if h : ordOwnerNat P w i < t then ⟨ordOwnerNat P w i, h⟩ else ⟨0, ht⟩

/-- Number of path neighbors of pivot `k` in `{0, …, t−1}` (`0` if `t=1`, `1` at ends, `2` interior; `chain.md:100`). -/
def nPathNb (t : ℕ) (k : Fin t) : ℕ :=
  (if 0 < k.1 then 1 else 0) + (if k.1 + 1 < t then 1 else 0)

/-- Number of retained ordinary roots `i ∈ Y'` owned by pivot `k` (`chain.md:95`). -/
def ordDeg {V : Type*} [Fintype V] [DecidableEq V] {d t : ℕ}
    (P : DirectedProblem V d) (w : Word d t) (Y' : Finset V) (k : Fin t) : ℕ :=
  (Y'.filter (fun i => ordOwnerNat P w i = k.1)).card

/-- Activity correction exponent `m_k = (d + 1 − nPathNb t k) − ordDeg k` at pivot `k` (`pivots.md:75`, `chain.md:95`). -/
def pivDeficit {V : Type*} [Fintype V] [DecidableEq V] {d t : ℕ}
    (P : DirectedProblem V d) (w : Word d t) (Y' : Finset V) (k : Fin t) : ℕ :=
  (d + 1 - nPathNb t k) - ordDeg P w Y' k

/-- Reference label vector: `p₀` on `Y'`, `ε₀` on `S`, and `0` elsewhere (`chain.md:83`, `pivots.md:79`). -/
def omitLab {V : Type*} [DecidableEq V] (d : ℕ) (ε0 : ℝ) (Y' S : Finset V) (v : V) : ℝ :=
  if v ∈ Y' then AH.p0 d else if v ∈ S then ε0 else 0

/-- Omitted/exceptional count `b_* = 1 + nExc + |X ∖ Y'|` (`chain.md:5,96`, `pivots.md:75,101`). -/
def bStar {V : Type*} [Fintype V] [DecidableEq V] {d t : ℕ}
    (P : DirectedProblem V d) (w : Word d t) (Y' : Finset V) : ℝ :=
  1 + (SCInterp.nExc P w : ℝ) + ((SCForest.exX P (SCGreen.barePath P w) \ Y').card : ℝ)

/-- Complex-valued hard-core expectation on `G[T]` at real activities `b`. -/
def hcEC {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (b : V → ℝ) (T : Finset V) (f : Finset V → ℂ) : ℂ :=
  (∑ J ∈ indepSets G T, ((∏ v ∈ J, b v : ℝ) : ℂ) * f J) / (SCClock.Zw G b T : ℂ)

/-- Exterior partition function `Z_e(u)` on `S ∖ V(barePath)` with root factors `ℓ_{u_v}` (`chain.md:102`, `pivots.md:81`). -/
def Ze {V : Type*} [Fintype V] [DecidableEq V] {d t : ℕ}
    (P : DirectedProblem V d) (w : Word d t) (u : V → ℝ) : ℝ :=
  let l := SCGreen.barePath P w
  ∑ J ∈ indepSets (SCForest.exH P l) (P.S \ l.toFinset),
    lamc d ^ J.card *
      ∏ v ∈ SCForest.exX P l, (1 + u v * SCSparse.xSpin d (decide (v ∈ J)))

/-- Binary-window reference label `Y_i^0 = p₀ + (1 − B_{k(i)})(I_{k(i)} − p₀)` (`pivots.md:83`, `chain.md:72`). -/
def y0Bin {V : Type*} [Fintype V] [DecidableEq V] (d : ℕ) {t R : ℕ}
    (P : DirectedProblem V d) (w : Word d t) (I : Fin t → Bool) (β : Fin (t + R) → Bool)
    (i : V) : ℝ :=
  if h : ordOwnerNat P w i < t then
    AH.p0 d + (1 - AH.winB R (AH.boolSeq β) (ordOwnerNat P w i)) *
      (AH.b2r (I ⟨ordOwnerNat P w i, h⟩) - AH.p0 d)
  else 0

/-- Unforced chain average `J(ω) = E_I[F_ω(I_{k(·)})]` (`chain.md:72,89`). -/
def chainJ {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (X : Finset V) (d : ℕ) {t : ℕ} (P : DirectedProblem V d) (w : Word d t)
    (u : V → ℝ) (Y' D ω : Finset V) : ℝ :=
  ∑ I : Fin t → Bool, AH.statLaw d t I *
    (SCSparse.Fw H X d u Y' D ω (SCSparse.cl (fun i =>
      if h : ordOwnerNat P w i < t then AH.b2r (I ⟨ordOwnerNat P w i, h⟩) else 0))).re

/-- Active normalization `N = E_ν[J(ω)]` (`chain.md:89,102`). -/
def chainN {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (X : Finset V) (d : ℕ) {t : ℕ} (P : DirectedProblem V d) (w : Word d t)
    (u : V → ℝ) (Y' D : Finset V) : ℝ :=
  SCClock.hcE H (SCArms.extAct d X u) univ (fun J => chainJ H X d P w u Y' D (J ∩ D))

/-! ## §3. Multivariate `(V4)+(V5)` polynomial, exceptional factors, and `{1, ℓ_{ε₀}}` basis -/

/-- Complex window product `B̃_k = ∏_{r < R} z_{k+r}` (`pivots.md:78`). -/
def winC {t : ℕ} (R : ℕ) (z : Fin (t + R) → ℂ) (k : Fin t) : ℂ :=
  ∏ r : Fin R, z ⟨k.1 + r.1, by omega⟩

/-- Multivariate monomial `∏_{r < R} X_{k+r}` representing window `B_k` (`pivots.md:76`). -/
def winMonom (t R : ℕ) (k : Fin t) : MvPolynomial (Fin (t + R)) ℂ :=
  ∏ r : Fin R, MvPolynomial.X ⟨k.1 + r.1, by omega⟩

/-- Masked pivot spin `(1 − B_k) I_k` as a polynomial in raw bits (`pivots.md:34,75`). -/
def maskSpinP (t R : ℕ) (k : Fin t) (Ik : Bool) : MvPolynomial (Fin (t + R)) ℂ :=
  (1 - winMonom t R k) * MvPolynomial.C (AH.b2c Ik)

/-- Side factor of `(V2)` as a complex expression (`pivots.md:24`). -/
def sideFacC (d : ℕ) (Bk ak D E σ x y : ℂ) : ℂ :=
  let v' := x * D + y * E
  1 + (Bk * ((AH.p0 d : ℂ) + v') + (1 - Bk) * ((((1 - AH.p0 d)⁻¹ : ℝ) : ℂ) * v')) *
    (((AH.pd d : ℂ) * (1 - ak) - σ) / (qd d : ℂ))

/-- Side factor of `(V2)` as a polynomial in the raw bits (`pivots.md:24,75`). -/
def sideFacP (d : ℕ) {M : ℕ} (BkP akP σP : MvPolynomial (Fin M) ℂ) (D E x y : ℂ) :
    MvPolynomial (Fin M) ℂ :=
  let v' := x * D + y * E
  1 + (BkP * MvPolynomial.C ((AH.p0 d : ℂ) + v') +
       (1 - BkP) * MvPolynomial.C ((((1 - AH.p0 d)⁻¹ : ℝ) : ℂ) * v')) *
    ((MvPolynomial.C (AH.pd d : ℂ) * (1 - akP) - σP) * MvPolynomial.C ((qd d : ℂ)⁻¹))

/-- Perturbed ordinary side label `ỹ_s = p₀ + v'_s + (1 − w_s)(1 − B̃)(I − p₀)` (`pivots.md:45,84`). -/
def yTildeAt (d : ℕ) (Bk : ℂ) (Ik : Bool) (Di Ei : ℝ) (x y : ℂ) : ℂ :=
  let v' := x * (Di : ℂ) + y * (Ei : ℂ)
  (AH.p0 d : ℂ) + v' + (1 - v' / (1 - (AH.p0 d : ℂ))) * (1 - Bk) * (AH.b2c Ik - (AH.p0 d : ℂ))

/-- Perturbed ordinary label vector evaluated at `(I, ξ)` via `(V7)` values `bt` (`pivots.md:84`). -/
def yTildeFromPair {V : Type*} [Fintype V] [DecidableEq V] {d m t R N : ℕ}
    (P : DirectedProblem V d) (Qd : AH.Quadrature d m) (w : Word d t) (ρ : Fin t → Fin m)
    (bt : Fin N → ℂ) (x y : ℂ) (p : (Fin t → Bool) × (Fin (t + R) → Fin N)) (i : V) : ℂ :=
  if h : ordOwnerNat P w i < t then
    yTildeAt d (winC R (fun q => bt (p.2 q)) ⟨ordOwnerNat P w i, h⟩)
      (p.1 ⟨ordOwnerNat P w i, h⟩) (SCInterp.dirD P Qd w ρ i) (SCInterp.dirE P Qd w ρ i) x y
  else 0

/-- Ordinary side factor `ℓ_{ỹ_i}(σ_i)` as a polynomial in the raw bits (`pivots.md:45,75`). -/
def ordFacP (d : ℕ) {M : ℕ} (BkP : MvPolynomial (Fin M) ℂ) (Ik σi : Bool) (Di Ei : ℝ)
    (x y : ℂ) : MvPolynomial (Fin M) ℂ :=
  let v' := x * (Di : ℂ) + y * (Ei : ℂ)
  1 + (MvPolynomial.C ((AH.p0 d : ℂ) + v') +
       MvPolynomial.C ((1 - v' / (1 - (AH.p0 d : ℂ))) * (AH.b2c Ik - (AH.p0 d : ℂ))) * (1 - BkP)) *
    MvPolynomial.C (SCSparse.xSpin d σi : ℂ)

/-- Non-consecutive pivot chords `{pivAt k, pivAt k'}` with `k + 1 < k'` (`pivots.md:75`). -/
def pivChords {V : Type*} [DecidableEq V] {d t : ℕ} (P : DirectedProblem V d) (w : Word d t) :
    Finset (Fin t × Fin t) :=
  univ.filter (fun kk => kk.1.1 + 1 < kk.2.1 ∧ P.GS.Adj (AH.pivAt P w kk.1) (AH.pivAt P w kk.2))

/-- Departed pivots adjacent in `G[S]` to the terminal `termV` (`pivots.md:75`). -/
def termPivEdges {V : Type*} [Fintype V] [DecidableEq V] {d t : ℕ} (P : DirectedProblem V d)
    (w : Word d t) : Finset (Fin t) :=
  univ.filter (fun k => P.GS.Adj (SCInterp.termV P w) (AH.pivAt P w k))

/-- Exceptional side slots: unselected forward slots not targeting `Y'` (`pivots.md:75`). -/
def excSideSlots {V : Type*} [DecidableEq V] {d t : ℕ} (P : DirectedProblem V d) (w : Word d t)
    (Y' : Finset V) : Finset (Fin t × Fin d) :=
  univ.filter (fun ks => ks.2 ∈ AH.sideSlots (AH.letterAt w ks.1) ∧
    ∀ i ∈ Y', AH.slotAt P w ks.1 ks.2 ≠ some i)

/-- Exceptional side slots not targeting `X ∖ Y'` (dummies, missing slots, pivots, terminal; `pivots.md:75`). -/
def excSideSlotsPure {V : Type*} [Fintype V] [DecidableEq V] {d t : ℕ} (P : DirectedProblem V d)
    (w : Word d t) (Y' : Finset V) : Finset (Fin t × Fin d) :=
  (excSideSlots P w Y').filter (fun ks =>
    ∀ v ∈ SCForest.exX P (SCGreen.barePath P w) \ Y', AH.slotAt P w ks.1 ks.2 ≠ some v)

/-- Exceptional side slots targeting a given omitted exterior root `v ∈ X ∖ Y'` (`pivots.md:75`). -/
def excSideSlotsAt {V : Type*} [DecidableEq V] {d t : ℕ} (P : DirectedProblem V d) (w : Word d t)
    (Y' : Finset V) (v : V) : Finset (Fin t × Fin d) :=
  (excSideSlots P w Y').filter (fun ks => AH.slotAt P w ks.1 ks.2 = some v)

open Classical in
/-- Spin polynomial at a pure exceptional side slot (`pivots.md:75`). -/
def pureSlotSpinP {V : Type*} [Fintype V] [DecidableEq V] {d t : ℕ} (P : DirectedProblem V d)
    (w : Word d t) (R : ℕ) (I_piv : Fin t → Bool) (σ_term : Bool) (k : Fin t) (s : Fin d) :
    MvPolynomial (Fin (t + R)) ℂ :=
  match AH.slotAt P w k s with
  | none => 0
  | some v =>
    if h : ∃ k' : Fin t, AH.pivAt P w k' = v then
      maskSpinP t R h.choose (I_piv h.choose)
    else if v = SCInterp.termV P w then
      MvPolynomial.C (AH.b2c σ_term)
    else 0

/-- Pure exceptional factor (independent of exterior spins `J`) as a polynomial in raw bits (`pivots.md:75`). -/
def excPureP {V : Type*} [Fintype V] [DecidableEq V] {d m t : ℕ} (P : DirectedProblem V d)
    (Qd : AH.Quadrature d m) (R : ℕ) (w : Word d t) (ρ : Fin t → Fin m) (Y' : Finset V)
    (x y : ℂ) (I_piv : Fin t → Bool) (σ_term : Bool) : MvPolynomial (Fin (t + R)) ℂ :=
  MvPolynomial.C (if σ_term then (lamc d : ℂ) else 1) *
    (∏ k : Fin t,
      (1 + MvPolynomial.C ((((qd d)⁻¹ ^ pivDeficit P w Y' k - 1 : ℝ) : ℂ)) *
        maskSpinP t R k (I_piv k))) *
    (∏ kk ∈ pivChords P w,
      (1 - maskSpinP t R kk.1 (I_piv kk.1) * maskSpinP t R kk.2 (I_piv kk.2))) *
    (∏ k ∈ termPivEdges P w,
      (1 - MvPolynomial.C (AH.b2c σ_term) * maskSpinP t R k (I_piv k))) *
    (∏ ks ∈ excSideSlotsPure P w Y',
      sideFacP d (winMonom t R ks.1) (maskSpinP t R ks.1 (I_piv ks.1))
        (pureSlotSpinP P w R I_piv σ_term ks.1 ks.2)
        (SCInterp.dirDs Qd ρ ks.1 : ℂ) (SCInterp.dirEs Qd w ρ ks.1 ks.2 : ℂ) x y)

/-- Single-site exceptional factor at `v ∈ X ∖ Y'` with spin `σ_v`, as a polynomial in raw bits (`pivots.md:75,79`). -/
def excSiteP {V : Type*} [Fintype V] [DecidableEq V] {d m t : ℕ} (P : DirectedProblem V d)
    (Qd : AH.Quadrature d m) (R : ℕ) (w : Word d t) (ρ : Fin t → Fin m) (Y' : Finset V)
    (x y : ℂ) (I_piv : Fin t → Bool) (σ_term : Bool) (v : V) (σ_v : Bool) :
    MvPolynomial (Fin (t + R)) ℂ :=
  (1 - if P.GS.Adj (SCInterp.termV P w) v then
      MvPolynomial.C (AH.b2c σ_term * AH.b2c σ_v) else 0) *
    (∏ k ∈ univ.filter (fun k : Fin t => P.GS.Adj (AH.pivAt P w k) v),
      (1 - maskSpinP t R k (I_piv k) * MvPolynomial.C (AH.b2c σ_v))) *
    (∏ ks ∈ excSideSlotsAt P w Y' v,
      sideFacP d (winMonom t R ks.1) (maskSpinP t R ks.1 (I_piv ks.1))
        (MvPolynomial.C (AH.b2c σ_v))
        (SCInterp.dirDs Qd ρ ks.1 : ℂ) (SCInterp.dirEs Qd w ρ ks.1 ks.2 : ℂ) x y)

/-- Full `(V4)+(V5)` integrand polynomial in the `t + R` raw bits (`pivots.md:74–78`). -/
def pivPoly {V : Type*} [Fintype V] [DecidableEq V] {d m t : ℕ} (P : DirectedProblem V d)
    (Qd : AH.Quadrature d m) (R : ℕ) (w : Word d t) (ht : 1 ≤ t) (ρ : Fin t → Fin m)
    (Y' : Finset V) (x y : ℂ) (I_piv : Fin t → Bool) (σ_term : Bool) (J : Finset V) :
    MvPolynomial (Fin (t + R)) ℂ :=
  (∏ i ∈ Y',
      ordFacP d (winMonom t R (ordOwnerFin P w ht i)) (I_piv (ordOwnerFin P w ht i))
        (decide (i ∈ J)) (SCInterp.dirD P Qd w ρ i) (SCInterp.dirE P Qd w ρ i) x y) *
    excPureP P Qd R w ρ Y' x y I_piv σ_term *
    (∏ v ∈ SCForest.exX P (SCGreen.barePath P w) \ Y',
      excSiteP P Qd R w ρ Y' x y I_piv σ_term v (decide (v ∈ J)))

/-- Evaluation of `excPureP` at `z : Fin (t + R) → ℂ`. -/
def excPureEval {V : Type*} [Fintype V] [DecidableEq V] {d m t : ℕ} (P : DirectedProblem V d)
    (Qd : AH.Quadrature d m) (R : ℕ) (w : Word d t) (ρ : Fin t → Fin m) (Y' : Finset V)
    (x y : ℂ) (z : Fin (t + R) → ℂ) (I_piv : Fin t → Bool) (σ_term : Bool) : ℂ :=
  MvPolynomial.eval z (excPureP P Qd R w ρ Y' x y I_piv σ_term)

/-- Evaluation of `excSiteP` at `z : Fin (t + R) → ℂ`. -/
def excSiteEval {V : Type*} [Fintype V] [DecidableEq V] {d m t : ℕ} (P : DirectedProblem V d)
    (Qd : AH.Quadrature d m) (R : ℕ) (w : Word d t) (ρ : Fin t → Fin m) (Y' : Finset V)
    (x y : ℂ) (z : Fin (t + R) → ℂ) (I_piv : Fin t → Bool) (σ_term : Bool)
    (v : V) (σ_v : Bool) : ℂ :=
  MvPolynomial.eval z (excSiteP P Qd R w ρ Y' x y I_piv σ_term v σ_v)

/-- Coefficient of `ℓ_{ε₀}` in the 1-site `{1, ℓ_{ε₀}}` expansion (`pivots.md:79`). -/
def basisC1 (d : ℕ) (ε0 : ℝ) (g : Bool → ℂ) : ℂ :=
  ((qd d / ε0 : ℝ) : ℂ) * (g false - g true)

/-- Coefficient of `1 = ℓ_0` in the 1-site `{1, ℓ_{ε₀}}` expansion (`pivots.md:79`). -/
def basisC0 (d : ℕ) (ε0 : ℝ) (g : Bool → ℂ) : ℂ :=
  g true - ((1 - ε0 : ℝ) : ℂ) * basisC1 d ε0 g

/-- Tensor-product expansion coefficient on `S ⊆ E` in `{1, ℓ_{ε₀}}^E` (`pivots.md:79`). -/
def tensorCoeff {V : Type*} [DecidableEq V] (d : ℕ) (ε0 : ℝ) (E : Finset V)
    (g : V → Bool → ℂ) (S : Finset V) : ℂ :=
  ∏ v ∈ E, if v ∈ S then basisC1 d ε0 (g v) else basisC0 d ε0 (g v)

/-! ## §4. Explicit 6-component emission decomposition of `ỹ − Y^0` (`pivots.md:83–88`) -/

/-- Reference real emission `Y_i^0 = p₀ + (1 − B)(I − p₀)` (`pivots.md:83`). -/
def emitY0 {V : Type*} (d : ℕ) {R N : ℕ} (b : Fin N → Bool)
    (_i : V) (xI : Bool) (ws : Fin R → Fin N) : ℝ :=
  AH.p0 d + (1 - ∏ r : Fin R, AH.b2r (b (ws r))) * (AH.b2r xI - AH.p0 d)

/-- The six real bounded emissions decomposing `ỹ − Y^0` (`pivots.md:84–88`). -/
def emitRvec {V : Type*} [Fintype V] [DecidableEq V] {d m t R N : ℕ}
    (P : DirectedProblem V d) (Qd : AH.Quadrature d m) (w : Word d t) (ρ : Fin t → Fin m)
    (b : Fin N → Bool) (bt : Fin N → ℂ) (ε : ℝ) :
    Fin 6 → V → Bool → (Fin R → Fin N) → ℝ :=
  fun a i xI ws =>
    let Bt : ℂ := ∏ r : Fin R, bt (ws r)
    let Br : ℝ := ∏ r : Fin R, AH.b2r (b (ws r))
    let dI : ℝ := AH.b2r xI - AH.p0 d
    let cI : ℝ := dI / (1 - AH.p0 d)
    match a with
    | ⟨0, _⟩ => SCInterp.dirD P Qd w ρ i * (1 - (1 - Bt.re) * cI)
    | ⟨1, _⟩ => SCInterp.dirD P Qd w ρ i * (Bt.im * cI)
    | ⟨2, _⟩ => SCInterp.dirE P Qd w ρ i * (1 - (1 - Bt.re) * cI)
    | ⟨3, _⟩ => SCInterp.dirE P Qd w ρ i * (Bt.im * cI)
    | ⟨4, _⟩ => ((Br - Bt.re) / ε) * dI
    | ⟨5, _⟩ => ((-Bt.im) / ε) * dI

/-- Complex perturbation coefficients `![x, i x, y, i y, ε, i ε]` for `emitRvec` (`pivots.md:84–88`). -/
def emitCoeff (x y : ℂ) (ε : ℝ) : Fin 6 → ℂ :=
  ![x, Complex.I * x, y, Complex.I * y, (ε : ℂ), Complex.I * (ε : ℂ)]

/-- Uniform `R`-dependent emission amplitude bound `4 (R + 1) (3 / 2)^R` (`pivots.md:85`). -/
def emitBound (R : ℕ) : ℝ := 4 * ((R : ℝ) + 1) * (3 / 2 : ℝ) ^ R

/-- Individual raw-bit degree bound `(8 d + 2) R` of `pivPoly` (`pivots.md:76`). -/
def bitDegBound (d R : ℕ) : ℕ := (8 * d + 2) * R

/-! ## §5. Small proved basic helpers (sorry-free) -/

theorem natDist_symm (a b : ℕ) : natDist a b = natDist b a := by
  unfold natDist; omega

theorem indepLaw_nonneg {n : ℕ} {β : Type*} [Fintype β] {ν : Fin n → β → ℝ}
    (hν : IsProbFamily ν) (ξ : Fin n → β) : 0 ≤ indepLaw ν ξ :=
  Finset.prod_nonneg fun q _ => hν.1 q (ξ q)

theorem sum_indepLaw {n : ℕ} {β : Type*} [Fintype β] {ν : Fin n → β → ℝ}
    (hν : IsProbFamily ν) : ∑ ξ : Fin n → β, indepLaw ν ξ = 1 := by
  unfold indepLaw
  rw [← Fintype.prod_sum ν]
  exact Finset.prod_eq_one fun q _ => hν.2 q

theorem prodChainExp_nonneg {d : ℕ} (hd : 2 ≤ d) (t R : ℕ) {β : Type*} [Fintype β]
    {ν : Fin (t + R) → β → ℝ} (hν : IsProbFamily ν)
    {f : (Fin t → Bool) × (Fin (t + R) → β) → ℝ} (hf : ∀ p, 0 ≤ f p) :
    0 ≤ prodChainExp d t R ν f :=
  Finset.sum_nonneg fun I _ => mul_nonneg (AH.statLaw_nonneg hd t I)
    (Finset.sum_nonneg fun ξ _ => mul_nonneg (indepLaw_nonneg hν ξ) (hf (I, ξ)))

theorem prodChainExp_mono {d : ℕ} (hd : 2 ≤ d) (t R : ℕ) {β : Type*} [Fintype β]
    {ν : Fin (t + R) → β → ℝ} (hν : IsProbFamily ν)
    {f g : (Fin t → Bool) × (Fin (t + R) → β) → ℝ} (h : ∀ p, f p ≤ g p) :
    prodChainExp d t R ν f ≤ prodChainExp d t R ν g :=
  Finset.sum_le_sum fun I _ => mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun ξ _ => mul_le_mul_of_nonneg_left (h (I, ξ)) (indepLaw_nonneg hν ξ))
    (AH.statLaw_nonneg hd t I)

theorem emitBound_nonneg (R : ℕ) : 0 ≤ emitBound R := by
  unfold emitBound; positivity

theorem bStar_pos {V : Type*} [Fintype V] [DecidableEq V] {d t : ℕ}
    (P : DirectedProblem V d) (w : Word d t) (Y' : Finset V) : 1 ≤ bStar P w Y' := by
  unfold bStar
  have h1 : (0 : ℝ) ≤ (SCInterp.nExc P w : ℝ) := Nat.cast_nonneg _
  have h2 : (0 : ℝ) ≤ ((SCForest.exX P (SCGreen.barePath P w) \ Y').card : ℝ) := Nat.cast_nonneg _
  linarith

theorem cstar_inv_norm_le_one {d : ℕ} (hd : 2 ≤ d) : ‖((AH.cstar d)⁻¹ : ℂ)‖ ≤ 1 := by
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hsq : (4 : ℝ) ≤ (d : ℝ) ^ 2 := by nlinarith
  have hinv0 : 0 ≤ ((d : ℝ) ^ 2)⁻¹ := by positivity
  have hinv1 : ((d : ℝ) ^ 2)⁻¹ ≤ 1 := by
    rw [inv_le_one₀ (by positivity)]; linarith
  have hcs : (AH.cstar d)⁻¹ = 1 - ((d : ℝ) ^ 2)⁻¹ := by
    unfold AH.cstar; rw [inv_inv]
  rw [show (((AH.cstar d)⁻¹ : ℂ)) = (((AH.cstar d)⁻¹ : ℝ) : ℂ) by push_cast; rfl,
    Complex.norm_real, Real.norm_eq_abs, hcs, abs_of_nonneg (by linarith)]
  linarith

theorem abs_dirDs_le_one {d m t : ℕ} (hd : 2 ≤ d) (Qd : AH.Quadrature d m)
    (ρ : Fin t → Fin m) (k : Fin t) : |SCInterp.dirDs Qd ρ k| ≤ 1 := by
  unfold SCInterp.dirDs
  have h1 := Qd.node_mem (ρ (Fin.rev k))
  have h2 := AH.p0_pos d
  have h3 := AH.p0_lt_one (d := d) (by omega)
  rw [abs_le]; constructor <;> linarith

theorem abs_dirEs_le_one {d m t : ℕ} (Qd : AH.Quadrature d m) (w : Word d t)
    (ρ : Fin t → Fin m) (k : Fin t) (s : Fin d) : |SCInterp.dirEs Qd w ρ k s| ≤ 1 := by
  unfold SCInterp.dirEs AH.markOf
  have h1 := Qd.node_mem (ρ (Fin.rev k))
  split_ifs <;> rw [abs_le] <;> constructor <;> linarith

theorem deg_GS_le {V : Type*} [DecidableEq V] {d : ℕ} (P : DirectedProblem V d)
    (v : V) : (P.S.filter (fun u => P.GS.Adj v u)).card ≤ d + 1 := by
  classical
  set N := P.S.filter (fun u => P.GS.Adj v u)
  by_cases hne : N.Nonempty
  · obtain ⟨x, hx⟩ := hne
    have hx_adj : P.G.Adj v x := (Finset.mem_filter.1 hx).2.1
    have hsub : N.erase x ⊆ (univ : Finset (Fin d)).biUnion
        (fun j => (P.slots v (some x) j).toFinset) := by
      intro u hu
      have hux : u ≠ x := (Finset.mem_erase.1 hu).1
      have huN := Finset.mem_filter.1 (Finset.mem_erase.1 hu).2
      have hcov := P.slot_cover v (some x) u huN.1 huN.2.1
        (fun h => hux (Option.some.inj h).symm) (by simp)
        (fun x' hx' => by cases hx'; exact hx_adj)
      obtain ⟨j, hj⟩ := hcov
      exact Finset.mem_biUnion.2 ⟨j, Finset.mem_univ j, by simp [hj]⟩
    have hcard : (N.erase x).card ≤ d := by
      calc (N.erase x).card
          ≤ ((univ : Finset (Fin d)).biUnion
              (fun j => (P.slots v (some x) j).toFinset)).card := Finset.card_le_card hsub
        _ ≤ ∑ j : Fin d, (P.slots v (some x) j).toFinset.card := Finset.card_biUnion_le
        _ ≤ ∑ _j : Fin d, 1 := Finset.sum_le_sum fun j _ => by
              cases P.slots v (some x) j <;> simp
        _ = d := by simp
    have h1 := Finset.card_erase_add_one hx
    omega
  · rw [Finset.not_nonempty_iff_eq_empty.1 hne, Finset.card_empty]
    exact Nat.zero_le _

/-! ## §6. Target statements and INTERFACE-PENDING upstream hypotheses -/

section TargetsAndInterfaces

variable (d : ℕ)

/-- **SC-V6 primary target (window-universal form)** (`pivots.md:50–57`; `RQ1Defs.V6Atq`):
`(cZ, CZ)` fixed before `δ`, and for every `δ > 0` some `R₀ ≥ 1` such that `V6Atq` holds for every
window `R ≥ R₀` (pairs immediately with `ReadoutHyp2On` at any large `R`). -/
def V6HypqStrong {m : ℕ} (Qd : AH.Quadrature d m) : Prop :=
  ∃ (cZ CZ : ℝ), 0 < cZ ∧ ∀ δ : ℝ, 0 < δ → ∃ R₀ : ℕ, 1 ≤ R₀ ∧ ∀ R : ℕ, R₀ ≤ R →
    AH.V6Atq d Qd cZ CZ δ R

/-- **SC-V6 primed `(V6)` target** (`pivots.md:50–57`; primed counterpart of `AH.V6Hyp`). -/
def V6Hypq {m : ℕ} (Qd : AH.Quadrature d m) : Prop :=
  ∃ (cZ CZ : ℝ), 0 < cZ ∧ ∀ δ : ℝ, 0 < δ → ∃ R : ℕ, AH.V6Atq d Qd cZ CZ δ R

/-- Body of `(S17)` at fixed constants (`sparse.md:243–268`, `pivots.md:88`). -/
def S17Body (b R m_cap : ℕ) (τ C5 C6 C15 M c_v C_17 : ℝ) : Prop :=
  ∀ (t : ℕ) (V β : Type) [Fintype V] [DecidableEq V] [Fintype β]
    (ν : Fin (t + R) → β → ℝ), IsProbFamily ν →
    ∀ (Y' : Finset V) (F : (V → ℂ) → ℂ) (u : V → ℝ) (own : V → ℕ)
      (N K : V → V → ℝ) (kS : V → ℝ) (Aω : ℝ),
    1 ≤ Aω →
    SCSparse.IsMultiAffine Y' F → RealPosOn Y' F →
    (∀ y, SCSparse.InDom τ Y' y → F y ≠ 0) →
    SCSparse.S5Shape Y' F (SCSparse.cl u) N τ C5 Aω →
    (∀ i ∈ Y', own i < t) →
    (∀ l : Fin t, (Y'.filter (fun i => own i = l.1)).card ≤ m_cap) →
    (∀ i j, N i j = N j i) → (∀ i j, |N i j| ≤ K i j) → (∀ i j, 0 ≤ K i j) →
    (∀ i ∈ Y', ∑ j ∈ Y', K i j ≤ kS i) →
    ∑ i ∈ Y', ‖SCSparse.gradLog F i (SCSparse.cl u)‖ ^ 2 ≤ Aω →
    ∑ i ∈ Y', kS i ^ 2 ≤ C6 * Aω →
    (∀ q : ℝ, 0 ≤ q → q < 1 →
      ∑ i ∈ Y', ∑ j ∈ Y', q ^ natDist (own i) (own j) * K i j ≤ C6 / (1 - q) * Aω) →
    (∀ i ∈ Y', 0 ≤ u i ∧ u i ≤ 1) →
    ∀ (Y0 : V → Bool → (Fin R → β) → ℝ),
    (∀ i ∈ Y', ∀ x ws, 0 ≤ Y0 i x ws ∧ Y0 i x ws ≤ 1) →
    (∀ i ∈ Y', emitMean d t R ν own Y0 i = u i) →
    ∀ (Rvec : Fin b → V → Bool → (Fin R → β) → ℝ),
    (∀ a, ∀ i ∈ Y', ∀ x ws, |Rvec a i x ws| ≤ M) →
    S15At Y' (fun i => SCSparse.gradLog F i (SCSparse.cl u)) N
      (fun a i => emitMean d t R ν own (Rvec a) i) C15 Aω →
    ∀ (η : ℝ) (v : Fin b → ℂ), 0 ≤ η → η ≤ c_v → (∀ a, ‖v a‖ ≤ η) →
      prodChainExp d t R ν (fun p => ‖F (evalPert own Y0 Rvec v p)‖) ≤
        Real.exp (C_17 * η * Aω) *
          prodChainExp d t R ν (fun p => (F (SCSparse.cl (evalEmit own Y0 p))).re)

/-- **INTERFACE-PENDING (`SPARSE-EMIT` (S17))** (`proof/sparse.md:243–268`, `pivots.md:88`):
pointwise `(S17)` at one observation for product-chain emissions `(I, ξ)`, constants quantified
before all graph, observation, and chain-law inputs (matches `SCSparseEmit.S16S17LocalStmt`). -/
def S17LocalHyp : Prop :=
  ∀ (b R m_cap : ℕ) (τ C5 C6 C15 M : ℝ),
    0 < τ → 0 ≤ C5 → 0 ≤ C6 → 0 ≤ C15 → 0 ≤ M →
    ∃ (c_v C_17 : ℝ), 0 < c_v ∧ 0 ≤ C_17 ∧ S17Body d b R m_cap τ C5 C6 C15 M c_v C_17

/-- **INTERFACE-PENDING (`SC-CHAIN` (R4)+(R5))** (`proof/chain.md:5,70–92,167`, `pivots.md:88–101`):
constants `(ε₀, L, cZ, CZ, CΦ, cA, CA, CN, CR4, τs, C5, C6, C15, rf0)` independent of `R, η, δ`;
for every window `R ≥ 1` and tolerance `η > 0`, omission parameters `(Cm, rm)` such that in every
problem with `|S|, |V| ≤ n` and `DampSandwich`, there are `(Φ, Z)` with `Φ ≥ 1`, `Z ≥ 0`,
`E_live Φ^16 ≤ (2n+2)^{CΦ}`, `E_live e^{cZ Z} ≤ (2n+2)^{CZ}`, and on every live path of length
`t ≥ 1` an admissible forest `par` and retained set `Y' ⊆ ordRoots` (`|X ∖ Y'| ≤ Cm (1 + R_t^{(rm)})`,
`FarFromD H D Y'`) such that for every omitted-root basis choice `S ⊆ X ∖ Y'` (`u = omitLab d ε0 Y' S`),
the enlarged `A_ω ≥ 1` satisfies `(S5)/(S6)/(S15)`, `(R4)` with rate `CR4/R + η`, and `(R5)` with
`Z₀ = Z + b_* + 𝒴`. -/
def ChainR4R5Hyp {m : ℕ} (Qd : AH.Quadrature d m) : Prop :=
  ∃ (ε0 : ℝ) (L : ℕ) (cZ CZ CΦ cA CA CN CR4 τs C5 C6 C15 : ℝ) (rf0 : ℕ),
    0 < ε0 ∧ ε0 ≤ 1 / 2 ∧ 0 < cZ ∧ 0 ≤ CΦ ∧ 0 < cA ∧ 0 ≤ CA ∧ 0 ≤ CN ∧ 0 ≤ CR4 ∧
    0 < τs ∧ 0 ≤ C5 ∧ 0 ≤ C6 ∧ 0 ≤ C15 ∧
    ∀ (R : ℕ), 1 ≤ R → ∀ (η : ℝ), 0 < η →
      ∃ (Cm : ℝ) (rm : ℕ), 0 ≤ Cm ∧
        ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (Dp : V → ℝ) (n : ℕ),
          P.S.card ≤ n → Fintype.card V ≤ n → P.DampSandwich Dp n →
          ∃ Φ Z : AH.AugFn d m,
            (∀ t w ρ, 1 ≤ Φ t w ρ ∧ 0 ≤ Z t w ρ) ∧
            (∀ t : ℕ, AH.augLiveSum P Qd (fun t w ρ => Φ t w ρ ^ 16) t ≤
              (2 * (n : ℝ) + 2) ^ CΦ) ∧
            (∀ t : ℕ, AH.augLiveSum P Qd (fun t w ρ => Real.exp (cZ * Z t w ρ)) t ≤
              (2 * (n : ℝ) + 2) ^ CZ) ∧
            ∀ (t : ℕ), 1 ≤ t → ∀ (w : Word d t) (ρ : Fin t → Fin m), P.live w →
              let l := SCGreen.barePath P w
              let H := SCForest.exH P l
              let X := SCForest.exX P l
              ∃ (par : V → Option V) (Y' : Finset V),
                SCForest.IsBFSForest H X par ∧
                Y' ⊆ SCInterp.ordRoots P w ∧
                SCSparse.FarFromD H (SCArms.crowdSet H X par L) Y' ∧
                ((X \ Y').card : ℝ) ≤ Cm * (1 + P.dampCharge Dp rm t w) ∧
                ∀ (S : Finset V), S ⊆ X \ Y' →
                  let u := omitLab d ε0 Y' S
                  let D := SCArms.crowdSet H X par L
                  let Z0 : ℝ := Z t w ρ + bStar P w Y' + AH.biasCharge P t w
                  ∃ A : Finset V → ℝ,
                    (∀ ω : Finset V, 1 ≤ A ω) ∧
                    (∀ ω : Finset V,
                      let F := SCSparse.Fw H X d u Y' D ω
                      (∀ y, SCSparse.InDom τs Y' y → F y ≠ 0) ∧
                      SCSparse.S5Shape Y' F (SCSparse.cl u) (SCForest.NMat H X d par) τs C5 (A ω) ∧
                      ∑ i ∈ Y', ‖SCSparse.gradLog F i (SCSparse.cl u)‖ ^ 2 ≤ A ω ∧
                      ∑ i ∈ Y', SCSparse.kStar H X d par 0 i ^ 2 ≤ C6 * A ω ∧
                      (∀ q : ℝ, 0 ≤ q → q < 1 →
                        ∑ i ∈ Y', ∑ j ∈ Y',
                            q ^ natDist (ordOwnerNat P w i) (ordOwnerNat P w j) *
                              SCSparse.KMat H X d par 0 i j ≤
                          C6 / (1 - q) * A ω) ∧
                      ‖∑ i ∈ Y', SCSparse.gradLog F i (SCSparse.cl u) *
                          (SCInterp.dirD P Qd w ρ i : ℂ)‖ ≤ C15 * A ω ∧
                      ‖∑ i ∈ Y', SCSparse.gradLog F i (SCSparse.cl u) *
                          (SCInterp.dirE P Qd w ρ i : ℂ)‖ ≤ C15 * A ω ∧
                      |∑ i ∈ Y', ∑ j ∈ Y', SCInterp.dirD P Qd w ρ i *
                          SCForest.NMat H X d par i j * SCInterp.dirD P Qd w ρ j| ≤ C15 * A ω ∧
                      |∑ i ∈ Y', ∑ j ∈ Y', SCInterp.dirD P Qd w ρ i *
                          SCForest.NMat H X d par i j * SCInterp.dirE P Qd w ρ j| ≤ C15 * A ω ∧
                      |∑ i ∈ Y', ∑ j ∈ Y', SCInterp.dirE P Qd w ρ i *
                          SCForest.NMat H X d par i j * SCInterp.dirD P Qd w ρ j| ≤ C15 * A ω ∧
                      |∑ i ∈ Y', ∑ j ∈ Y', SCInterp.dirE P Qd w ρ i *
                          SCForest.NMat H X d par i j * SCInterp.dirE P Qd w ρ j| ≤ C15 * A ω) ∧
                    (∀ ω : Finset V, ∀ s : ℝ, 0 ≤ s → s ≤ 1 →
                      binWinExp d t R s (fun I β =>
                          (SCSparse.Fw H X d u Y' D ω (SCSparse.cl (y0Bin d P w I β))).re) ≤
                        chainJ H X d P w u Y' D ω ^ (1 - s ^ R) *
                          Real.exp ((CR4 / (R : ℝ) + η) * A ω)) ∧
                    (SCClock.hcE H (SCArms.extAct d X u) univ
                        (fun J => Real.exp (cA * A (J ∩ D))) ≤ Real.exp (CA * Z0) ∧
                      SCClock.hcE H (SCArms.extAct d X u) univ
                          (fun J => chainJ H X d P w u Y' D (J ∩ D) *
                            Real.exp (cA * A (J ∩ D))) /
                        chainN H X d P w u Y' D ≤ Real.exp (CA * Z0) ∧
                      (chainN H X d P w u Y' D)⁻¹ ≤
                        Φ t w ρ * Real.exp (CN * bStar P w Y' +
                          CN * (1 + P.dampCharge Dp rf0 t w)))

end TargetsAndInterfaces

/-! ## §7. Node statement propositions (all 13 nodes of the SC-V6 DAG) -/

section NodeStmts

variable (d : ℕ)

/-- **[N1: WIN-PERTURB]** (`pivots.md:78`): `|∏ x_r| ≤ (1+ε)^R` and
`|∏ x_r − ∏ b_r| ≤ R(1+ε)^{R−1}ε` for `|x_r − b_r| ≤ ε`, `b_r ∈ {0,1}`. -/
def WinPerturbBoundStmt : Prop :=
  ∀ (R : ℕ), 1 ≤ R → ∀ (ε : ℝ), 0 ≤ ε →
    ∀ (x : Fin R → ℂ) (b : Fin R → Bool), (∀ r, ‖x r - AH.b2c (b r)‖ ≤ ε) →
      ‖∏ r : Fin R, x r‖ ≤ (1 + ε) ^ R ∧
      ‖∏ r : Fin R, x r - ∏ r : Fin R, AH.b2c (b r)‖ ≤
        (R : ℝ) * (1 + ε) ^ (R - 1) * ε

/-- **[N2: BASIS-EXPAND]** (`pivots.md:78–80`): 1-site and tensor-product expansion in
`{1, ℓ_{ε₀}}` with explicit coefficient bounds uniform in the factor realizations. -/
def BasisExpand1dStmt : Prop :=
  (∀ (ε0 : ℝ), 0 < ε0 → ε0 ≤ 1 / 2 → ∀ (g : Bool → ℂ) (M : ℝ),
    0 ≤ M → ‖g false‖ ≤ M → ‖g true‖ ≤ M →
    (∀ σ : Bool, g σ = basisC0 d ε0 g * SCSparse.ellC d 0 σ +
      basisC1 d ε0 g * SCSparse.ellC d (ε0 : ℂ) σ) ∧
    ‖basisC0 d ε0 g‖ ≤ (1 + 2 / ε0) * M ∧ ‖basisC1 d ε0 g‖ ≤ (1 + 2 / ε0) * M) ∧
  (∀ (V : Type) [DecidableEq V] (E : Finset V) (ε0 : ℝ), 0 < ε0 → ε0 ≤ 1 / 2 →
    ∀ (g : V → Bool → ℂ) (M : ℝ), 0 ≤ M → (∀ v ∈ E, ∀ σ : Bool, ‖g v σ‖ ≤ M) →
    (∀ J : Finset V,
      ∏ v ∈ E, g v (decide (v ∈ J)) =
        ∑ S ∈ E.powerset, tensorCoeff d ε0 E g S *
          ∏ v ∈ E, SCSparse.ellC d (if v ∈ S then (ε0 : ℂ) else 0) (decide (v ∈ J))) ∧
    (∀ S ∈ E.powerset, ‖tensorCoeff d ε0 E g S‖ ≤ ((1 + 2 / ε0) * M) ^ E.card))

/-- **[N3: PUSHFORWARD-BERN]** (`pivots.md:78,88`, `chain.md:72`): pushforward of the i.i.d. `(V7)`
coupling law along `ξ ↦ b ∘ ξ` equals the i.i.d. `Bernoulli(s)` product law `bernProd s`. -/
def PushforwardV7BernStmt : Prop :=
  ∀ (M N : ℕ) (wt : Fin N → ℝ) (b : Fin N → Bool) (s : ℝ),
    (∀ j, 0 ≤ wt j) → ∑ j, wt j = 1 → ∑ j, (if b j then wt j else 0) = s →
    ∀ f : (Fin M → Bool) → ℝ,
      ∑ ξ : Fin M → Fin N, indepLaw (fun _ => wt) ξ * f (fun q => b (ξ q)) =
        ∑ β : Fin M → Bool, bernProd s β * f β

/-- **[N4: HOLDER-R5]** (`pivots.md:94–101`): finite-space Hölder + Jensen bound
`E_ν[J^γ e^{ξ A}] ≤ N^γ e^{(CA/cA) ξ Z₀}` and reciprocal power bound `N^γ / N ≤ M`. -/
def HolderR5StepStmt : Prop :=
  (∀ (Ω : Type) [Fintype Ω] (w J A : Ω → ℝ) (γ ξ cA CA Z0 : ℝ),
    (∀ ω, 0 ≤ w ω) → ∑ ω, w ω = 1 → (∀ ω, 0 < J ω) → (∀ ω, 0 ≤ A ω) →
    0 ≤ γ → γ ≤ 1 → 0 < ξ → ξ ≤ cA → 0 ≤ CA → 0 ≤ Z0 →
    let N := ∑ ω, w ω * J ω
    ∑ ω, w ω * Real.exp (cA * A ω) ≤ Real.exp (CA * Z0) →
    (∑ ω, w ω * (J ω * Real.exp (cA * A ω))) / N ≤ Real.exp (CA * Z0) →
    ∑ ω, w ω * (J ω ^ γ * Real.exp (ξ * A ω)) ≤
      N ^ γ * Real.exp ((CA / cA) * ξ * Z0)) ∧
  (∀ (N M γ : ℝ), 0 < N → 1 ≤ M → N⁻¹ ≤ M → 0 ≤ γ → γ ≤ 1 → N ^ γ / N ≤ M)

/-- **[N5: STAT-MEAN]** (`chain.md:50`, `pivots.md:83–85`): every coordinate of the stationary
two-state pivot chain `AH.statLaw d t` has marginal mean `p₀ = 1/(d+1)`. -/
def StatMarginalMeanStmt : Prop :=
  ∀ (t : ℕ) (k : Fin t), ∑ I : Fin t → Bool, AH.statLaw d t I * AH.b2r (I k) = AH.p0 d

/-- **[N6: STAT-PATH-ACT]** (`chain.md:99–101`, `pivots.md:74`): exact Gibbs activity identity
relating the path independent-set weight `∏ (λ_c q^{d+1−nPathNb})^{a_k}` to `(q^{−t}/c_*) statLaw`. -/
def StatLawPathActStmt : Prop :=
  ∀ (t : ℕ), 1 ≤ t → ∀ (a : Fin t → Bool),
    (∏ k : Fin (t - 1),
        if a ⟨k.1, by omega⟩ && a ⟨k.1 + 1, by omega⟩ then (0 : ℝ) else 1) *
      (∏ k : Fin t, if a k then lamc d * qd d ^ (d + 1 - nPathNb t k) else 1) =
    (qd d)⁻¹ ^ t / AH.cstar d * AH.statLaw d t a

/-- **[N7: MV-V7]** (`pivots.md:61–72,77–78`): multivariate extension of `AH.v7_coupling` to
independent positions on `Fin M` for any `P : MvPolynomial (Fin M) ℂ` of individual degree `≤ D`. -/
def MvV7CouplingStmt : Prop :=
  ∀ (M D N : ℕ) (wt : Fin N → ℝ) (bt : Fin N → ℂ) (ζ : ℂ),
    (∀ Q : Polynomial ℂ, Q.natDegree ≤ D →
      ∑ j : Fin N, (wt j : ℂ) * Q.eval (bt j) = (1 - ζ) * Q.eval 0 + ζ * Q.eval 1) →
    ∀ P : MvPolynomial (Fin M) ℂ, (∀ q : Fin M, P.degreeOf q ≤ D) →
      ∑ ξ : Fin M → Fin N, ((indepLaw (fun _ => wt) ξ : ℝ) : ℂ) *
          MvPolynomial.eval (fun q => bt (ξ q)) P =
        ∑ β : Fin M → Bool, (∏ q : Fin M, if β q then ζ else 1 - ζ) *
          MvPolynomial.eval (fun q => AH.b2c (β q)) P

/-- **[N8: BARE-PATH-DECOMP]** (`pivots.md:3–8,74–76`, `interpolation.md:91`): structural
properties of a live bare path of length `t ≥ 1` and any retained ordinary set `Y' ⊆ ordRoots`:
pivot injectivity, unique ordinary slot/owner, absence of extra path edges to `Y'`, deficit and
exceptional slot/chord/bad-pivot counts in terms of `bStar`, and `|dirD|, |dirE| ≤ 1`. -/
def BarePathDecompStmt : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) {t : ℕ} (ht : 1 ≤ t)
    (w : Word d t), P.live w →
    let l := SCGreen.barePath P w
    let vs := l.toFinset
    let X := SCForest.exX P l
    Function.Injective (AH.pivAt P w) ∧
    SCInterp.termV P w ∉ univ.image (AH.pivAt P w) ∧
    vs = insert (SCInterp.termV P w) (univ.image (AH.pivAt P w)) ∧
    vs ⊆ P.S ∧
    (∀ k : Fin (t - 1), P.GS.Adj (AH.pivAt P w ⟨k.1, by omega⟩) (AH.pivAt P w ⟨k.1 + 1, by omega⟩)) ∧
    (∀ (Y' : Finset V), Y' ⊆ SCInterp.ordRoots P w →
      (∀ i ∈ Y', ordOwnerNat P w i < t) ∧
      (∀ k : Fin t, ordDeg P w Y' k ≤ d - 1) ∧
      (∀ i ∈ Y', ∃! s : Fin d,
        s ∈ AH.sideSlots (AH.letterAt w (ordOwnerFin P w ht i)) ∧
        AH.slotAt P w (ordOwnerFin P w ht i) s = some i) ∧
      (∀ i ∈ Y', ∀ v ∈ vs, P.GS.Adj v i ↔ v = AH.pivAt P w (ordOwnerFin P w ht i)) ∧
      (∑ k : Fin t, pivDeficit P w Y' k ≤ 2 + SCInterp.nExc P w + (X \ Y').card) ∧
      (pivChords P w).card ≤ SCInterp.nExc P w ∧
      (termPivEdges P w).card ≤ 1 + SCInterp.nExc P w ∧
      (excSideSlots P w Y').card ≤ SCInterp.nExc P w + (X \ Y').card ∧
      (univ.filter (fun k : Fin t =>
        (∃ k' : Fin t, (k.1 + 1 < k'.1 ∨ k'.1 + 1 < k.1) ∧
          P.GS.Adj (AH.pivAt P w k) (AH.pivAt P w k')) ∨
        (∃ v ∈ X \ Y', P.GS.Adj (AH.pivAt P w k) v))).card ≤
          2 * SCInterp.nExc P w + (d + 1) * (X \ Y').card) ∧
    (∀ {m : ℕ} (Qd : AH.Quadrature d m) (ρ : Fin t → Fin m) (i : V),
      i ∈ SCInterp.ordRoots P w →
        |SCInterp.dirD P Qd w ρ i| ≤ 1 ∧ |SCInterp.dirE P Qd w ρ i| ≤ 1)

/-- **[N9: EXT-GIBBS-FW]** (`pivots.md:80–81`, `sparse.md:13–17`): exterior Gibbs sum on
`S ∖ V(barePath)` with labels `y` on `Y'` and `u = omitLab d ε0 Y' S` on `X ∖ Y'` equals
`Ze · E_ν[Fw(y)]`, together with `IsMultiAffine`, `RealPosOn`, and `0 < Ze`. -/
def ExtGibbsFwStmt : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) {t : ℕ} (w : Word d t),
    P.live w →
    let l := SCGreen.barePath P w
    let H := SCForest.exH P l
    let X := SCForest.exX P l
    ∀ (Y' D S : Finset V) (ε0 : ℝ),
      Y' ⊆ X → SCSparse.FarFromD H D Y' → S ⊆ X \ Y' → 0 < ε0 → ε0 ≤ 1 / 2 →
      let u := omitLab d ε0 Y' S
      0 < Ze P w u ∧
      (∀ ω : Finset V, SCSparse.IsMultiAffine Y' (SCSparse.Fw H X d u Y' D ω) ∧
        RealPosOn Y' (SCSparse.Fw H X d u Y' D ω)) ∧
      (∀ y : V → ℂ,
        ∑ J ∈ indepSets H (P.S \ l.toFinset),
            ((lamc d ^ J.card : ℝ) : ℂ) *
              (∏ i ∈ Y', SCSparse.ellC d (y i) (decide (i ∈ J))) *
              (∏ v ∈ X \ Y', SCSparse.ellC d (u v : ℂ) (decide (v ∈ J))) =
          (Ze P w u : ℂ) * hcEC H (SCArms.extAct d X u) univ
            (fun J => SCSparse.Fw H X d u Y' D (J ∩ D) y))

/-- **[N10: ZE-NORM-BOUND]** (`pivots.md:81`, `chain.md:94–103`): auxiliary partition ratio
`q^{−t} Z_e(u) / (c_* Z(G[S])) ≤ exp(C_aux · b_*) / N` and `0 < N`, with `C_aux` depending only on `d`. -/
def ZeNormBoundStmt : Prop :=
  ∃ C_aux : ℝ, 0 ≤ C_aux ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) {t : ℕ}, 1 ≤ t →
      ∀ (w : Word d t), P.live w →
      let l := SCGreen.barePath P w
      let H := SCForest.exH P l
      let X := SCForest.exX P l
      ∀ (Y' D S : Finset V) (ε0 : ℝ),
        Y' ⊆ SCInterp.ordRoots P w → SCSparse.FarFromD H D Y' → S ⊆ X \ Y' →
        0 < ε0 → ε0 ≤ 1 / 2 →
        let u := omitLab d ε0 Y' S
        0 < chainN H X d P w u Y' D ∧
        (qd d)⁻¹ ^ t * Ze P w u / (AH.cstar d * Z P.G (lamc d) P.S) ≤
          Real.exp (C_aux * bStar P w Y') / chainN H X d P w u Y' D

/-- **[N11: CPOLY-V4V5-POLY]** (`pivots.md:74–78`): applying `(V4)` and `(V5)` before `(V7)` writes
`evalC3 ζ x y (Cpoly P Qd R t w ρ)` as the Bernoulli(`ζ`) average of `pivPoly`, whose individual
degree in every raw bit is at most `(8d + 2) R`, and whose evaluation at `z` factors into ordinary,
pure-exceptional, and single-site exceptional parts. -/
def CpolyV4V5PolyStmt : Prop :=
  ∀ {m : ℕ} (Qd : AH.Quadrature d m) (R : ℕ), 1 ≤ R →
    ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) {t : ℕ} (ht : 1 ≤ t)
      (w : Word d t), P.live w → ∀ (ρ : Fin t → Fin m) (Y' : Finset V),
      Y' ⊆ SCInterp.ordRoots P w →
      let l := SCGreen.barePath P w
      let H := SCForest.exH P l
      let X := SCForest.exX P l
      ∀ (ζ x y : ℂ),
        AH.evalC3 ζ x y (AH.Cpoly P Qd R t w ρ) =
          (((qd d)⁻¹ ^ t / (AH.cstar d * Z P.G (lamc d) P.S) : ℝ) : ℂ) *
            ∑ I_piv : Fin t → Bool, (AH.statLaw d t I_piv : ℂ) *
              ∑ J ∈ indepSets H (P.S \ l.toFinset), ((lamc d ^ J.card : ℝ) : ℂ) *
                ∑ σ_term : Bool, ∑ β : Fin (t + R) → Bool,
                  (∏ q : Fin (t + R), if β q then ζ else 1 - ζ) *
                    MvPolynomial.eval (fun q => AH.b2c (β q))
                      (pivPoly P Qd R w ht ρ Y' x y I_piv σ_term J) ∧
        (∀ (I_piv : Fin t → Bool) (σ_term : Bool) (J : Finset V) (q : Fin (t + R)),
          (pivPoly P Qd R w ht ρ Y' x y I_piv σ_term J).degreeOf q ≤ bitDegBound d R) ∧
        (∀ (I_piv : Fin t → Bool) (σ_term : Bool) (J : Finset V) (z : Fin (t + R) → ℂ),
          MvPolynomial.eval z (pivPoly P Qd R w ht ρ Y' x y I_piv σ_term J) =
            (∏ i ∈ Y', SCSparse.ellC d
                (yTildeAt d (winC R z (ordOwnerFin P w ht i)) (I_piv (ordOwnerFin P w ht i))
                  (SCInterp.dirD P Qd w ρ i) (SCInterp.dirE P Qd w ρ i) x y)
                (decide (i ∈ J))) *
              excPureEval P Qd R w ρ Y' x y z I_piv σ_term *
              (∏ v ∈ X \ Y', excSiteEval P Qd R w ρ Y' x y z I_piv σ_term v (decide (v ∈ J))))

/-- **[N12: EXC-EXPAND]** (`pivots.md:78–81`): substituting the `(V7)` coupling into `pivPoly`,
bounding `excPureEval` and `excSiteEval`, expanding in `{1, ℓ_{ε₀}}^{X ∖ Y'}`, and pulling
`E_ν E_{I,ξ} |F_ω(ỹ)|` out via `ext_gibbs_fw` and triangle inequality. -/
def ExcExpandBoundStmt : Prop :=
  ∀ (R : ℕ), 1 ≤ R → ∀ (ε0 : ℝ), 0 < ε0 → ε0 ≤ 1 / 2 →
    ∃ C_exp : ℝ, 0 ≤ C_exp ∧
      ∀ {m : ℕ} (Qd : AH.Quadrature d m) (V : Type) [Fintype V] [DecidableEq V]
        (P : DirectedProblem V d) {t : ℕ}, 1 ≤ t → ∀ (w : Word d t), P.live w →
        ∀ (ρ : Fin t → Fin m) (Y' D : Finset V),
        Y' ⊆ SCInterp.ordRoots P w →
        let l := SCGreen.barePath P w
        let H := SCForest.exH P l
        let X := SCForest.exX P l
        SCSparse.FarFromD H D Y' →
        ∀ (ε : ℝ) (ζ x y : ℂ), 0 < ε → ε < 1 / 2 → ‖x‖ ≤ 1 → ‖y‖ ≤ 1 →
        ∀ (N : ℕ) (wt : Fin N → ℝ) (b : Fin N → Bool) (bt : Fin N → ℂ),
          (∀ j, 0 ≤ wt j) → ∑ j, wt j = 1 →
          (∀ j, ‖bt j - AH.b2c (b j)‖ ≤ ε) →
          (∀ Q : Polynomial ℂ, Q.natDegree ≤ bitDegBound d R →
            ∑ j : Fin N, (wt j : ℂ) * Q.eval (bt j) = (1 - ζ) * Q.eval 0 + ζ * Q.eval 1) →
          ‖AH.evalC3 ζ x y (AH.Cpoly P Qd R t w ρ)‖ ≤
            Real.exp (C_exp * bStar P w Y') / (2 : ℝ) ^ (X \ Y').card *
              ∑ S ∈ (X \ Y').powerset,
                ((qd d)⁻¹ ^ t * Ze P w (omitLab d ε0 Y' S) / (AH.cstar d * Z P.G (lamc d) P.S)) *
                  SCClock.hcE H (SCArms.extAct d X (omitLab d ε0 Y' S)) univ
                    (fun J => prodChainExp d t R (fun _ => wt)
                      (fun p => ‖SCSparse.Fw H X d (omitLab d ε0 Y' S) Y' D (J ∩ D)
                        (yTildeFromPair P Qd w ρ bt x y p)‖))

/-- **[N13: EMIT-DECOMP-S17]** (`pivots.md:83–91`): encoding `ỹ − Y^0` via the 6 real bounded
emissions `emitRvec`, verifying mean directions in `{D, E, 0}` and amplitude `≤ emitBound R`, and
combining `S17LocalHyp` with `pushforward_v7_bern` and `(R4)` at a single observation `ω`. -/
def EmitDecompS17Stmt : Prop :=
  ∀ {m : ℕ} (Qd : AH.Quadrature d m) (R : ℕ), 1 ≤ R →
    ∀ (τs C5 C6 C15 c_v C_17 : ℝ),
      0 < τs → 0 ≤ C5 → 0 ≤ C6 → 0 ≤ C15 → 0 < c_v → 0 ≤ C_17 →
      ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) {t : ℕ}, 1 ≤ t →
        ∀ (w : Word d t), P.live w →
        let l := SCGreen.barePath P w
        let H := SCForest.exH P l
        let X := SCForest.exX P l
        ∀ (ρ : Fin t → Fin m) (par : V → Option V) (Y' D S : Finset V) (ε0 : ℝ) (ω : Finset V),
          Y' ⊆ SCInterp.ordRoots P w → SCSparse.FarFromD H D Y' → S ⊆ X \ Y' →
          0 < ε0 → ε0 ≤ 1 / 2 →
          let u := omitLab d ε0 Y' S
          let F := SCSparse.Fw H X d u Y' D ω
          ∀ (Aω CR4 ηR4 : ℝ), 1 ≤ Aω → 0 ≤ CR4 → 0 < ηR4 →
          (∀ y, SCSparse.InDom τs Y' y → F y ≠ 0) →
          SCSparse.S5Shape Y' F (SCSparse.cl u) (SCForest.NMat H X d par) τs C5 Aω →
          ∑ i ∈ Y', ‖SCSparse.gradLog F i (SCSparse.cl u)‖ ^ 2 ≤ Aω →
          ∑ i ∈ Y', SCSparse.kStar H X d par 0 i ^ 2 ≤ C6 * Aω →
          (∀ q : ℝ, 0 ≤ q → q < 1 →
            ∑ i ∈ Y', ∑ j ∈ Y',
                q ^ natDist (ordOwnerNat P w i) (ordOwnerNat P w j) *
                  SCSparse.KMat H X d par 0 i j ≤
              C6 / (1 - q) * Aω) →
          ‖∑ i ∈ Y', SCSparse.gradLog F i (SCSparse.cl u) *
              (SCInterp.dirD P Qd w ρ i : ℂ)‖ ≤ C15 * Aω →
          ‖∑ i ∈ Y', SCSparse.gradLog F i (SCSparse.cl u) *
              (SCInterp.dirE P Qd w ρ i : ℂ)‖ ≤ C15 * Aω →
          |∑ i ∈ Y', ∑ j ∈ Y', SCInterp.dirD P Qd w ρ i *
              SCForest.NMat H X d par i j * SCInterp.dirD P Qd w ρ j| ≤ C15 * Aω →
          |∑ i ∈ Y', ∑ j ∈ Y', SCInterp.dirD P Qd w ρ i *
              SCForest.NMat H X d par i j * SCInterp.dirE P Qd w ρ j| ≤ C15 * Aω →
          |∑ i ∈ Y', ∑ j ∈ Y', SCInterp.dirE P Qd w ρ i *
              SCForest.NMat H X d par i j * SCInterp.dirD P Qd w ρ j| ≤ C15 * Aω →
          |∑ i ∈ Y', ∑ j ∈ Y', SCInterp.dirE P Qd w ρ i *
              SCForest.NMat H X d par i j * SCInterp.dirE P Qd w ρ j| ≤ C15 * Aω →
          ∀ (s ε : ℝ) (x y : ℂ), 0 ≤ s → s ≤ 1 → 0 < ε → ε < 1 / 2 →
            max (max ‖x‖ ‖y‖) ε ≤ c_v →
          (binWinExp d t R s (fun I β => (F (SCSparse.cl (y0Bin d P w I β))).re) ≤
            chainJ H X d P w u Y' D ω ^ (1 - s ^ R) * Real.exp ((CR4 / (R : ℝ) + ηR4) * Aω)) →
          ∀ (N : ℕ) (wt : Fin N → ℝ) (b : Fin N → Bool) (bt : Fin N → ℂ),
            (∀ j, 0 ≤ wt j) → ∑ j, wt j = 1 → ∑ j, (if b j then wt j else 0) = s →
            (∀ j, ‖bt j - AH.b2c (b j)‖ ≤ ε) →
            S17Body d 6 R d τs C5 C6 C15 (emitBound R) c_v C_17 →
            prodChainExp d t R (fun _ => wt)
                (fun p => ‖F (yTildeFromPair P Qd w ρ bt x y p)‖) ≤
              chainJ H X d P w u Y' D ω ^ (1 - s ^ R) *
                Real.exp ((CR4 / (R : ℝ) + ηR4 + C_17 * max (max ‖x‖ ‖y‖) ε) * Aω)

end NodeStmts

end SCV6
end CritFPTAS
