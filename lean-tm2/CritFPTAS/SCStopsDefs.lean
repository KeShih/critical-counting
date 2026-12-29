import CritFPTAS.Probe3LEVELSCore
import CritFPTAS.SCProbDV

/-!
# SC-STOPS, definitions and statement shapes (sorry-free): `proof/stops.md` (U1)–(U7), (M3)

Obligation `scstops`; design log `formalization/reports/SCSTOPS-design.md`. Only fixed definitions
and `Prop`-valued statement shapes; nothing here asserts anything.

**Carrier.** `Sys Ω ι Λ Y Ex P K` is the stops data of ONE bare simple path and ONE status datum
(`stops.md:3`, hidden data fixed; spins `σ ∈ Ω`, law `μ` integrated inside: R3 form). Its fields are
upstream objects supplied at integration (caps of (N2)/(N4), first retained levels of (N15),
forecasts, label coefficients of (K6), the (K4) successor scalar, the (N16) row forecasts, the (Z2)
`b*`, the (M3) keys); see the design log §3 for the instantiation table. Every SC-STOPS object
(`Aref`, `Clo`, `Chi`, `dsc`, `Bsucc`, `Esucc`, `Tsq`, `Wpr`, `Wfam`, `dprime`, `EU`) is a fixed
definition below.

**Interfaces** (`*Iface`, `*Bd`): upstream statements in source form, INTERFACE-PENDING (SC-LEVELS,
SC-PROJECTION, SC-SHORTENING have no frozen statements on 2026-12-25: `frozen/sclevels/` is empty,
`frozen/scproj/` is absent). **Owned, OPEN** (`LipU1`, `LipU6`): the two analytic sub-claims of
(U1), (U6) that need the concrete SC-PROJECTION coefficient functions. They are OPEN SC-STOPS
obligations, not interfaces; (U1) and (U6) are FORMAL-COND on them.

**Statement repair 2026-12-25** (review `reports/SCSTOPS-review-20261225.md`; old copies in
`frozen/scstops-v0/pre-repair-20261225/`): `U7M3Stmt` drops `U1In` and exports `0 < CU` (P1, P4);
`U3In` drops `EllOK` (P8); `U3Stmt` takes the (U1) conclusion and is split into `U3PathStmt`,
`U3MomStmt` (P1, P5); `U5StaticStmt` is a separate export (P5); `N9pIface` carries `(1+r)²` on its
KL term (P2); `N15Iface` is stated for `g ≥ 1` only and `U5In` gains `GapsPos` (P3); `SpanLe` has
the padding `c₀` (P7).

Reused: `Probe3LEVELS.{ind, rhoCap}` (root), `SCProb.kl` (root).
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open Finset Real
open CritFPTAS.Probe3LEVELS (ind rhoCap)

namespace CritFPTAS.SCStops

/-! ## 0. The carrier -/

/-- The stops data of one bare path and status datum (`stops.md:3`); see the module docstring. -/
structure Sys (Ω ι Λ Y Ex P K : Type) where
  /-- static row cap `R_i` of (N2); `R*` on directions (`stops.md:19`) -/
  R : ι → ℕ
  /-- cap `H_i` of (N4) -/
  H : ι → ℕ∞
  /-- cap `F_i` of (N4) -/
  F : ι → ℕ∞
  /-- `ℓ_{ig}`: first retained level using the designated descendants through `g` (`stops.md:19`) -/
  ell : ι → ℕ → Ω → ℕ
  /-- the designated descendants `y`, `|y| ≤ g`, of slot `i` (`stops.md:12`) -/
  obs : ι → ℕ → Finset Y
  /-- `t_y(r)`: prediction with vacant predecessor at `y`, cap `r` (`stops.md:15`) -/
  t : Y → ℕ → Ω → ℝ
  /-- slot of a coefficient label (single-arm, matrix, or stop difference, `stops.md:7`) -/
  slot : Λ → ι
  /-- `m = |Γ|` or `|Γ ∪ P_h|` (`stops.md:9`) -/
  m : Λ → ℕ
  /-- `A(r)`: the whole coefficient at numerical depth `r` (`stops.md:9`) -/
  A : Λ → ℕ → Ω → ℝ
  /-- the coefficient as a cap-free function of its forecast inputs (`stops.md:17`) -/
  Φ : Λ → Ω → (Y → ℝ) → ℝ
  /-- the stop distances `g` of a directional slot (empty off directions) (`stops.md:46`) -/
  gaps : ι → Finset ℕ
  /-- `U_{ig}(r)` of (K4) at cap `r`, explicit spins `e` (`stops.md:46`) -/
  U : ι → ℕ → ℕ → Ω → Ex → ℝ
  /-- `U` as a cap-free function of its forecast inputs (`stops.md:69–73`) -/
  Ψ : ι → ℕ → Ω → Ex → (Y → ℝ) → ℝ
  /-- `J_{ig}` of (U6) (`stops.md:67`) -/
  J : ι → ℕ → Finset Y
  /-- the (N16) row forecast `t_i(r)` (`levels.md:242`) -/
  tr : ι → ℕ → Ω → ℝ
  /-- the (N16) first retained level `ℓ_i` -/
  ellR : ι → Ω → ℕ
  /-- window length `m_i` (0 on directions) -/
  mW : ι → ℕ
  /-- short window row (`levels.md:246`) -/
  short : ι → Bool
  /-- the terminal scalar weight with the (Z10) changes (`stops.md:96`) -/
  scal : ι → Ω → ℝ
  /-- `b_i^*` of (Z2)/(Z10) (`stops.md:91`) -/
  bstar : ι → ℝ
  /-- empty-pin correction and dummy terms (`stops.md:87`) -/
  extra : ι → ℝ
  /-- issuing pivot (`ties.md:50`) -/
  piv : ι → P
  /-- window family `(h, j)` or the directional family (`stops.md:96`) -/
  win : ι → K
  /-- span `h` of a family (0 on directions) -/
  spanK : K → ℕ

/-- `μ` is a probability law. -/
def IsProb {Ω : Type} [Fintype Ω] (μ : Ω → ℝ) : Prop := (∀ σ, 0 ≤ μ σ) ∧ ∑ σ, μ σ = 1

/-- `ν ≪ μ` is a probability law (the laws of entropy duality, root `bk_level_sum`). -/
def IsLaw {Ω : Type} [Fintype Ω] (ν μ : Ω → ℝ) : Prop :=
  (∀ σ, 0 ≤ ν σ) ∧ ∑ σ, ν σ = 1 ∧ ∀ σ, μ σ = 0 → ν σ = 0

/-- `N_g = M(1+g) + N_*` (PARAMS-SC #48). -/
def Ng (M Nst g : ℕ) : ℕ := M * (1 + g) + Nst

/-- `g = 1 + m + C_B` (`stops.md:13`). -/
def gOf (CB m : ℕ) : ℕ := 1 + m + CB

/-- `B_m = C_ε d^{-m} e^{εm}` (`stops.md:9`); also the (U5) static size at `m = g`. -/
def Bm (d : ℕ) (Ce eps : ℝ) (m : ℕ) : ℝ := Ce * ((d : ℝ)⁻¹) ^ m * Real.exp (eps * m)

/-- `p = 1/d` (`levels.md:84`). -/
def pD (d : ℕ) : ℝ := 1 / (d : ℝ)

/-- The query length `O(N_g) = O_B(1+m)` is exact: `N_{1+m+C_B} = (M(2+C_B)+N_*) + Mm`
(`stops.md:42`; PARAMS-SC 48a). -/
theorem Ng_gOf (M Nst CB m : ℕ) : Ng M Nst (gOf CB m) = (M * (2 + CB) + Nst) + M * m := by
  unfold Ng gOf; ring

/-- The weighted Cauchy–Schwarz constant `(1 − e^{-(κ₁−2κ)})^{-1/2}` (`stops.md:42`). -/
def cKap (κ κ₁ : ℝ) : ℝ := Real.sqrt (1 / (1 - Real.exp (-(κ₁ - 2 * κ))))

namespace Sys

variable {Ω ι Λ Y Ex P K : Type} (X : Sys Ω ι Λ Y Ex P K)

/-! ## 1. Caps (`stops.md:19`) -/

/-- `S_i = min(R_i, H_i)`. -/
def S (i : ι) : ℕ := (min (X.R i : ℕ∞) (X.H i)).toNat

/-- `ρ_i = min(S_i, F_i)` (root `rhoCap`). -/
def rho (i : ι) : ℕ := rhoCap (X.R i) (X.H i) (X.F i)

/-- The forecast change `t_y(r) − t_y(r+1)`. -/
def dt (y : Y) (r : ℕ) (σ : Ω) : ℝ := X.t y r σ - X.t y (r + 1) σ

/-- The level gate `1[ρ_i ≤ r] − 1[ℓ_{ig} ≤ r]` (`stops.md:28, 49`). -/
def gate (i : ι) (g r : ℕ) (σ : Ω) : ℝ := ind (X.rho i ≤ r) - ind (X.ell i g σ ≤ r)

/-! ## 2. §1: a terminal coefficient, (U2), (U3) -/

section Coef

variable (CB M Nst : ℕ)

/-- The threshold `N_g` of a label, `g = 1 + m + C_B`. -/
def NL (Γ : Λ) : ℕ := Ng M Nst (gOf CB (X.m Γ))

/-- `A°` (`stops.md:22–25`). -/
def Aref (Γ : Λ) (σ : Ω) : ℝ :=
  if X.S (X.slot Γ) < X.NL CB M Nst Γ then X.A Γ (X.S (X.slot Γ)) σ
  else X.A Γ (X.ell (X.slot Γ) (gOf CB (X.m Γ)) σ) σ

/-- `C^lo` (`stops.md:26`). -/
def Clo (Γ : Λ) (σ : Ω) : ℝ :=
  ind (X.rho (X.slot Γ) < X.NL CB M Nst Γ) * (X.A Γ (X.rho (X.slot Γ)) σ - X.Aref CB M Nst Γ σ)

/-- `C^hi_r` (`stops.md:27–29`). -/
def Chi (Γ : Λ) (r : ℕ) (σ : Ω) : ℝ :=
  ind (X.NL CB M Nst Γ ≤ X.rho (X.slot Γ)) * X.gate (X.slot Γ) (gOf CB (X.m Γ)) r σ *
    (X.A Γ r σ - X.A Γ (r + 1) σ)

/-- `L_{ig,r}` (`stops.md:42`): the (U1) sum times `|gate|`. -/
def Lsc (i : ι) (g r : ℕ) (σ : Ω) : ℝ := (∑ y ∈ X.obs i g, |X.dt y r σ|) * |X.gate i g r σ|

variable [Fintype Λ]

/-- The label sizes present. -/
def sizes : Finset ℕ := univ.image X.m

/-- Low score: `2(Σ_m e^{-2βm} 1[F_i < N_{1+m+C_B}])^{1/2}` (`stops.md:42`). -/
def dlo (β : ℝ) (i : ι) : ℝ :=
  2 * Real.sqrt (∑ m ∈ X.sizes, Real.exp (-(2 * β * m)) *
    ind (X.F i < ((Ng M Nst (gOf CB m) : ℕ) : ℕ∞)))

/-- `Σ_g Σ_{N_g ≤ r < R_i} e^{κ₁ r} L²_{ig,r}` over the label gaps (`stops.md:42`). -/
def hiSq (κ₁ : ℝ) (i : ι) (σ : Ω) : ℝ :=
  ∑ m ∈ X.sizes, ∑ r ∈ Ico (Ng M Nst (gOf CB m)) (X.R i),
    Real.exp (κ₁ * r) * X.Lsc i (gOf CB m) r σ ^ 2

end Coef

section Coef2

variable (CB M Nst : ℕ) [Fintype Λ]

/-- High score `cKap · hiSq^{1/2}`. -/
def dhi (κ κ₁ : ℝ) (i : ι) (σ : Ω) : ℝ := cKap κ κ₁ * Real.sqrt (X.hiSq CB M Nst κ₁ i σ)

/-- **`d_i` of (U3)**, common to all labels (`stops.md:36–40`). -/
def dsc (β κ κ₁ : ℝ) (i : ι) (σ : Ω) : ℝ := X.dlo CB M Nst β i + X.dhi CB M Nst κ κ₁ i σ

end Coef2

/-- `A_{iy}(r)` of (N15) at prescription `y` of row `(i, g)` (`levels.md:223`; probe `Aval`). -/
def Ay (i : ι) (g : ℕ) (y : Y) (r : ℕ) (σ : Ω) : ℝ :=
  ind (r < X.R i) * (ind (X.ell i g σ ≤ r) - ind (X.H i ≤ (r : ℕ∞))) * X.dt y r σ

/-- `E_{iy}(r)` of (N15) (`levels.md:224`; probe `Eval`). -/
def Ey (i : ι) (y : Y) (r : ℕ) (σ : Ω) : ℝ :=
  -(ind (r < X.R i) * ind (X.F i ≤ (r : ℕ∞) ∧ (r : ℕ∞) < X.H i)) * X.dt y r σ

/-! ## 3. §2: the successor scalar, (U4), (U5) -/

/-- `B_{ig} = U_{ig}(ℓ_{ig})` (`stops.md:49`). -/
def Bsucc (i : ι) (g : ℕ) (σ : Ω) (e : Ex) : ℝ := X.U i g (X.ell i g σ) σ e

/-- `E_{ig,r}` (`stops.md:50`). -/
def Esucc (i : ι) (g r : ℕ) (σ : Ω) (e : Ex) : ℝ :=
  X.gate i g r σ * (X.U i g r σ e - X.U i g (r + 1) σ e)

/-- `sup_e |E_{ig,r}|²` over the explicit spins (`stops.md:57`). -/
def supE (i : ι) (g r : ℕ) (σ : Ω) : ℝ := ⨆ e : Ex, X.Esucc i g r σ e ^ 2

/-- `T²_{ig} = Σ_{r<R_i} e^{κ(g+r)} sup|E_{ig,r}|²` (`stops.md:56`). -/
def Tsq (κ : ℝ) (i : ι) (g : ℕ) (σ : Ω) : ℝ :=
  ∑ r ∈ range (X.R i), Real.exp (κ * ((g : ℝ) + r)) * X.supE i g r σ

/-! ## 4. §3: rows of (N16)–(N17), prices, the score -/

/-- The row forecast change. -/
def dtr (i : ι) (r : ℕ) (σ : Ω) : ℝ := X.tr i r σ - X.tr i (r + 1) σ

/-- `B_i = p − t_i(ℓ_i)` on long rows (`levels.md:246`). -/
def Bn (d : ℕ) (i : ι) (σ : Ω) : ℝ := if X.short i then 0 else pD d - X.tr i (X.ellR i σ) σ

/-- `J_i = p − t_i(ρ_i)` on short rows (`levels.md:246`). -/
def Jn (d : ℕ) (i : ι) (σ : Ω) : ℝ := if X.short i then pD d - X.tr i (X.rho i) σ else 0

/-- `A_i(r)` of (N16) (`levels.md:242`; root `n16_telescope`); zero on short rows. -/
def An (i : ι) (r : ℕ) (σ : Ω) : ℝ :=
  if X.short i then 0 else (ind (X.ellR i σ ≤ r) - ind (X.H i ≤ (r : ℕ∞))) * X.dtr i r σ

/-- `E_i(r)` of (N16); zero on short rows. -/
def En (i : ι) (r : ℕ) (σ : Ω) : ℝ :=
  if X.short i then 0 else -(ind (X.F i ≤ (r : ℕ∞) ∧ (r : ℕ∞) < X.H i) * X.dtr i r σ)

variable [Fintype ι]

/-- **The (N17) score** `Σ_i e^{-b₀m_i}[B² + J² + Σ_{r<R_i} e^{κ′r}(A² + |E|)]` (`levels.md:249`;
equals the SC-LEVELS draft `n17Score` at the instantiation). -/
def n17score (d : ℕ) (b₀ κ' : ℝ) (σ : Ω) : ℝ :=
  ∑ i, Real.exp (-(b₀ * X.mW i)) * (X.Bn d i σ ^ 2 + X.Jn d i σ ^ 2 +
    ∑ r ∈ range (X.R i), Real.exp (κ' * r) * (X.An i r σ ^ 2 + |X.En i r σ|))

/-- **The scalar price `W_i`** (`stops.md:87–91`): a fixed multiple `K_W` of
`|B_i| + |J_i| + Σ_r e^{δ_W r}(|A_i(r)| + |E_i(r)|)`, plus `C_b b_i^*` for a changed forecast
(`stops.md:96`) and the empty-pin/dummy additions (`stops.md:87`). -/
def Wpr (d : ℕ) (Kw Cb δW : ℝ) (i : ι) (σ : Ω) : ℝ :=
  Kw * (|X.Bn d i σ| + |X.Jn d i σ| +
    ∑ r ∈ range (X.R i), Real.exp (δW * r) * (|X.An i r σ| + |X.En i r σ|)) +
  Cb * |X.bstar i| + |X.extra i|

/-- **`W_{i,h,j}` of (M3)**: the sum of the slot prices at one key (issuing pivot, family)
(`stops.md:91` "a sum over slots for each direction"; `ties.md:50`). -/
def Wfam [DecidableEq P] [DecidableEq K] (d : ℕ) (Kw Cb δW : ℝ) (p : P) (k : K) (σ : Ω) : ℝ :=
  ∑ i ∈ univ.filter (fun i => X.piv i = p ∧ X.win i = k), X.Wpr d Kw Cb δW i σ

variable [Fintype Λ]

/-- **`d′_i`** = `d_i + (Σ_g T²_{ig})^{1/2} + b_i^*` (`stops.md:91`). -/
def dprime (CB M Nst : ℕ) (β κ κ₁ κU : ℝ) (i : ι) (σ : Ω) : ℝ :=
  X.dsc CB M Nst β κ κ₁ i σ + Real.sqrt (∑ g ∈ X.gaps i, X.Tsq κU i g σ) + |X.bstar i|

/-- **The common score `ℰ_U`** (`stops.md:91–96`; the explicit list of A5-VERDICT §2 with the span
discount `e^{-δ′h}` of `stops.md:96` and the first-power E-term weighted by `e^{-ε′m}`, repair R1):
`Z + 𝒴 + Σ_i e^{-δ′h_i}(d_i² + Σ_g T²_{ig} + (b_i^*)² + extra_i²) + n17score(ε′, κ″)`. -/
def EU (d CB M Nst : ℕ) (β κ κ₁ κU δ' ε' κ'' Z Yb : ℝ) (σ : Ω) : ℝ :=
  Z + Yb + (∑ i, Real.exp (-(δ' * X.spanK (X.win i))) *
    (X.dsc CB M Nst β κ κ₁ i σ ^ 2 + ∑ g ∈ X.gaps i, X.Tsq κU i g σ + X.bstar i ^ 2 +
      X.extra i ^ 2)) + X.n17score d ε' κ'' σ

end Sys

/-! ## 5. Interfaces and owned sub-claims (statement shapes on the carrier) -/

namespace Sys

variable {Ω ι Λ Y Ex P K : Type} [Fintype Ω] (X : Sys Ω ι Λ Y Ex P K)

/-- **(K6), first bound, at the labels** — INTERFACE-PENDING (SC-PROJECTION; `projection.md:83`,
`stops.md:17` "the first bound is (K6)"), at every depth. -/
def K6Bd (d : ℕ) (Ce eps : ℝ) : Prop := ∀ Γ r σ, |X.A Γ r σ| ≤ Bm d Ce eps (X.m Γ)

/-- **REP-U1** — INTERFACE-PENDING (SC-PROJECTION; `stops.md:9` "the same route and the same
explicit inputs at every depth", `stops.md:17` "take all forward probabilities at depth `m+O(B)` as
inputs … at most `g`"): on `[N_g, R_i]` the coefficient is `Φ` of the forecasts. -/
def RepU1 (CB M Nst : ℕ) : Prop :=
  ∀ Γ r σ, X.NL CB M Nst Γ ≤ r → r ≤ X.R (X.slot Γ) → X.A Γ r σ = X.Φ Γ σ (fun y => X.t y r σ)

/-- **LOC-U1** — INTERFACE-PENDING (SC-PROJECTION; `stops.md:12`): `Φ` reads the descendants
through `g` only. -/
def LocU1 (CB : ℕ) : Prop :=
  ∀ Γ σ (x x' : Y → ℝ), (∀ y ∈ X.obs (X.slot Γ) (gOf CB (X.m Γ)), x y = x' y) →
    X.Φ Γ σ x = X.Φ Γ σ x'

/-- **BOX-U1** — INTERFACE-PENDING (SC-LEVELS (N3); `stops.md:17` "all relevant blocks … in a full
regular part of the tree at both caps, by (N3)", "both sets are in the same complete-level
interval"): the inputs on `[N_g, R_i]` lie in the regular interval `[lo, hi]`. -/
def BoxU1 (CB M Nst : ℕ) (lo hi : ℝ) : Prop :=
  ∀ Γ r σ, X.NL CB M Nst Γ ≤ r → r ≤ X.R (X.slot Γ) →
    ∀ y ∈ X.obs (X.slot Γ) (gOf CB (X.m Γ)), lo ≤ X.t y r σ ∧ X.t y r σ ≤ hi

/-- **LIP-U1** — OWNED, OPEN SC-STOPS obligation (`stops.md:17` "A derivative in any one such input
… at most `d^{-1}e^{ε/4}` … Omitted blocks and a polynomial in `m` cost only the slack in `B_m`"):
on the regular box `Φ` is `B_m`-Lipschitz in each input. Concrete statement pending SC-PROJECTION. -/
def LipU1 (d CB : ℕ) (Ce eps lo hi : ℝ) [DecidableEq Y] : Prop :=
  ∀ Γ σ (x : Y → ℝ) (y : Y) (s s' : ℝ),
    (∀ z ∈ X.obs (X.slot Γ) (gOf CB (X.m Γ)), lo ≤ x z ∧ x z ≤ hi) →
    lo ≤ s → s ≤ hi → lo ≤ s' → s' ≤ hi →
    |X.Φ Γ σ (Function.update x y s) - X.Φ Γ σ (Function.update x y s')| ≤
      Bm d Ce eps (X.m Γ) * |s - s'|

/-- **(U1), second bound** (the conclusion form; `stops.md:12`). -/
def U1Diff (d CB M Nst : ℕ) (Ce eps : ℝ) : Prop :=
  ∀ Γ r σ, X.NL CB M Nst Γ ≤ r → r < X.R (X.slot Γ) →
    |X.A Γ r σ - X.A Γ (r + 1) σ| ≤
      Bm d Ce eps (X.m Γ) * ∑ y ∈ X.obs (X.slot Γ) (gOf CB (X.m Γ)), |X.dt y r σ|

/-- **ℓ in range** — INTERFACE-PENDING (SC-LEVELS (N15) definition of `ℓ`; WB-stops F3
"`ℓ_{ig} ≥ min(N_g, R_i)`"): `min(N_g, R_i) ≤ ℓ_{ig} ≤ R_i`. -/
def EllOK (M Nst : ℕ) : Prop :=
  ∀ i g σ, min (Ng M Nst g) (X.R i) ≤ X.ell i g σ ∧ X.ell i g σ ≤ X.R i

/-- Forecasts are probabilities (`stops.md:15`). -/
def TUnit : Prop := ∀ y r σ, 0 ≤ X.t y r σ ∧ X.t y r σ ≤ 1

/-- `|{y : |y| ≤ g}| ≤ C e^{Cg}` (`stops.md:42` "the `e^{Cg}` factors"). -/
def ObsCard (Cobs Cg : ℝ) : Prop := ∀ i g, ((X.obs i g).card : ℝ) ≤ Cobs * Real.exp (Cg * g)

/-- **(N5) count of `F`** on a family `I` — INTERFACE-PENDING (SC-LEVELS LV-N5 through `cap_count`,
bounded multiplicity understood; `stops.md:42` "by (N5) with `b₊M < β`"). -/
def FCount (I : Finset ι) (bp C5 Z : ℝ) : Prop :=
  ∀ h : ℕ, (((I.filter (fun i => X.F i < (h : ℕ∞))).card : ℕ) : ℝ) ≤ C5 * Real.exp (bp * h) * Z

/-- **LV-N15 per level** on a family `I` with prescriptions `pres` — INTERFACE-PENDING (SC-LEVELS
LV-N15 conclusion form, `levels.md:227–240`; the `e^{Cg}` prefactor of `levels.md:240`): for
`g ≥ 1` (`levels.md:227` "meaning `g ≥ 1, r ≥ N_g`"; repair P3), `r ≥ N_g` and every law `ν ≪ μ`,
`E_ν Σ_{i,y}(A² + |E|) ≤ C e^{Cg g} e^{-κ_N r}(Z + KL(ν‖μ))`. -/
def N15Iface (M Nst : ℕ) (I : Finset ι) (pres : ι → ℕ → Finset Y) (μ : Ω → ℝ)
    (C15 Cg κN Z : ℝ) : Prop :=
  ∀ g r, 1 ≤ g → Ng M Nst g ≤ r → ∀ ν, IsLaw ν μ →
    ∑ σ, ν σ * ∑ i ∈ I, ∑ y ∈ pres i g, (X.Ay i g y r σ ^ 2 + |X.Ey i y r σ|) ≤
      C15 * Real.exp (Cg * g) * Real.exp (-(κN * r)) * (Z + SCProb.kl ν μ)

/-- **(K5) at the successor scalar** — INTERFACE-PENDING (SC-PROJECTION `k5`, `projection.md:76`):
`|U_{ig}(r)| ≤ C_K d^{-α(1−ω)g}` at every cap and explicit spin. -/
def K5Bd (d : ℕ) (CK α ω : ℝ) : Prop :=
  ∀ i, ∀ g ∈ X.gaps i, ∀ r σ e,
    |X.U i g r σ e| ≤ CK * (d : ℝ) ^ (-(α * (1 - ω) * g))

/-- **REP-U6** — INTERFACE-PENDING (SC-PROJECTION; `stops.md:61, 73`): for `r ≥ A₀(1+g)` the
successor scalar is `Ψ` of the forecasts. -/
def RepU6 (A0 : ℕ) : Prop :=
  ∀ i, ∀ g ∈ X.gaps i, ∀ r σ e, A0 * (1 + g) ≤ r → r ≤ X.R i →
    X.U i g r σ e = X.Ψ i g σ e (fun y => X.t y r σ)

/-- **LOC-U6** — INTERFACE-PENDING (`stops.md:67`): `Ψ` reads `J_{ig}` only. -/
def LocU6 : Prop :=
  ∀ i, ∀ g ∈ X.gaps i, ∀ σ e (x x' : Y → ℝ), (∀ y ∈ X.J i g, x y = x' y) →
    X.Ψ i g σ e x = X.Ψ i g σ e x'

/-- **BOX-U6** — INTERFACE-PENDING (SC-LEVELS (N3); `stops.md:61` "all relevant blocks on the actual
stretch are regular"). -/
def BoxU6 (A0 : ℕ) (lo hi : ℝ) : Prop :=
  ∀ i, ∀ g ∈ X.gaps i, ∀ r σ, A0 * (1 + g) ≤ r → r ≤ X.R i →
    ∀ y ∈ X.J i g, lo ≤ X.t y r σ ∧ X.t y r σ ≤ hi

/-- **LIP-U6** — OWNED, OPEN SC-STOPS obligation (`stops.md:69–73`: the divided differences `−c/[(1+c(1−v))(1+c(1−v̂))]`
"arbitrarily close to `−1/d`", the chain derivative `< 1`, the transfer product `Q_a`): on the
regular box `Ψ` is `C_ε d^{-g}e^{εg}`-Lipschitz in each input. Concrete statement pending
SC-PROJECTION. -/
def LipU6 (d : ℕ) (Ce eps lo hi : ℝ) [DecidableEq Y] : Prop :=
  ∀ i, ∀ g ∈ X.gaps i, ∀ σ e (x : Y → ℝ) (y : Y) (s s' : ℝ),
    (∀ z ∈ X.J i g, lo ≤ x z ∧ x z ≤ hi) → lo ≤ s → s ≤ hi → lo ≤ s' → s' ≤ hi →
    |X.Ψ i g σ e (Function.update x y s) - X.Ψ i g σ e (Function.update x y s')| ≤
      Bm d Ce eps g * |s - s'|

/-- **(U6)** (the conclusion form; `stops.md:63–65`). -/
def U6Diff (d A0 : ℕ) (Ce eps : ℝ) : Prop :=
  ∀ i, ∀ g ∈ X.gaps i, ∀ r σ e, A0 * (1 + g) ≤ r → r < X.R i →
    |X.U i g r σ e - X.U i g (r + 1) σ e| ≤ Bm d Ce eps g * ∑ y ∈ X.J i g, |X.dt y r σ|

/-- `|J_{ig}| ≤ C_J(1+g)` (`stops.md:67` "Its size is `O_B(1+g)`"). -/
def JCard (CJ : ℝ) : Prop := ∀ i, ∀ g ∈ X.gaps i, ((X.J i g).card : ℝ) ≤ CJ * (1 + g)

/-- Stop distances are positive (structural; `projection.md:66`: `g` is the distance from the
issuing pivot to the **next** prescribed stop). Needed with the `g ≥ 1` form of (N15) (repair P3). -/
def GapsPos : Prop := ∀ i, ∀ g ∈ X.gaps i, 1 ≤ g

/-- **(N5) count at `ρ`** on a family — INTERFACE-PENDING (SC-LEVELS LV-N5; `stops.md:75` "Its count
is at most `Ce^{br}Z` by (N5)"): `#{i ∈ I : ρ_i ≤ s < R_i} ≤ C e^{bs} Z`. -/
def RhoCount (I : Finset ι) (b Crho Z : ℝ) : Prop :=
  ∀ s : ℕ, (((I.filter (fun i => X.rho i ≤ s ∧ s < X.R i)).card : ℕ) : ℝ) ≤
    Crho * Real.exp (b * s) * Z

/-- The moderated-gap candidates of (U5) (`stops.md:77`): `A₀(1+g) ≤ r < min(N_g, R_i)`,
`r/M₁ ≤ ρ_i ≤ r`. -/
def midC (A0 M Nst M1 : ℕ) (i : ι) (g r : ℕ) : Prop :=
  A0 * (1 + g) ≤ r ∧ r < Ng M Nst g ∧ r < X.R i ∧ r ≤ M1 * X.rho i ∧ X.rho i ≤ r

/-- **LV-N9W at the (U5) instance, summed** — INTERFACE-PENDING (SC-LEVELS LV-N9W with
`w = d^{-g}`, `W = d^{C_B}`, root `wt_u5`; draft `SCLevelsStmts.LVN9WStmt`; `stops.md:77` "At any
one prescribed member `y ∈ J_{ig}`, apply (N9) to scaled changes `d^{-g}S_i`"): on the
moderated-gap set, for every law `ν ≪ μ`,
`E_ν Σ (d^{-g}Δt_y)² ≤ C e^{-c₁r} Σ d^{-2g} + C (1+r)² e^{-c₂r} KL(ν‖μ)`.
LV-N9W gives one KL term per application, i.e. per gap `g` and member position; on `midC` there are
`g ≤ r/A₀` and at most `C_J(1+g)` positions, so the summed KL term carries `(1+r)²` (repair P2). -/
def N9pIface (d A0 M Nst M1 : ℕ) (I : Finset ι) (μ : Ω → ℝ) (C9 c1 c2 : ℝ) : Prop :=
  ∀ r ν, IsLaw ν μ →
    ∑ σ, ν σ * ∑ i ∈ I, ∑ g ∈ X.gaps i, ind (X.midC A0 M Nst M1 i g r) *
        ∑ y ∈ X.J i g, (((d : ℝ)⁻¹) ^ g * X.dt y r σ) ^ 2 ≤
      C9 * Real.exp (-(c1 * r)) * (∑ i ∈ I, ∑ g ∈ X.gaps i, ind (X.midC A0 M Nst M1 i g r) *
        ∑ y ∈ X.J i g, (((d : ℝ)⁻¹) ^ g) ^ 2) +
      C9 * (1 + (r : ℝ)) ^ 2 * Real.exp (-(c2 * r)) * SCProb.kl ν μ

/-- The (U5) prescriptions for (N15): `J_{ig}` on the gaps of `i`. -/
def presU5 [DecidableEq Y] (i : ι) (g : ℕ) : Finset Y := if g ∈ X.gaps i then X.J i g else ∅

/-- Row forecasts are probabilities. -/
def TrUnit : Prop := ∀ i r σ, 0 ≤ X.tr i r σ ∧ X.tr i r σ ≤ 1

/-- `ℓ_i ≤ R_i` for the (N16) rows — INTERFACE-PENDING (SC-LEVELS). -/
def EllROK : Prop := ∀ i σ, X.ellR i σ ≤ X.R i

/-- **(Z10) change of the scalar** — INTERFACE-PENDING (SC-SHORTENING; `stops.md:96` "a changed
forecast adds `C b_i^*` to `W_i`", plus the empty-pin/dummy terms of `stops.md:87`). -/
def Z10Scal (d : ℕ) (Cb : ℝ) : Prop :=
  ∀ i σ, |X.scal i σ - (pD d - X.tr i (X.rho i) σ)| ≤ Cb * |X.bstar i| + |X.extra i|

variable [Fintype ι]

/-- **(N17)** — INTERFACE-PENDING (SC-LEVELS LV-N17 conclusion at `b₀ = ε′`; `levels.md:249–251`):
`E_μ exp(c₁₇ n17score) ≤ exp(C₁₇(Z + 𝒴))`. -/
def N17Iface (d : ℕ) (μ : Ω → ℝ) (ε' κ' c17 C17 Z Yb : ℝ) : Prop :=
  ∑ σ, μ σ * Real.exp (c17 * X.n17score d ε' κ' σ) ≤ Real.exp (C17 * (Z + Yb))

/-- **(Z2)** per family — INTERFACE-PENDING (SC-SHORTENING; `shortening.md` (Z2) `Σ(b*)² ≤ CZ`,
bounded multiplicity understood). -/
def Z2Iface [DecidableEq K] (CZ2 Z : ℝ) : Prop :=
  ∀ k, ∑ i ∈ univ.filter (fun i => X.win i = k), X.bstar i ^ 2 ≤ CZ2 * Z

/-- **Empty-pin and dummy prices** per family — INTERFACE-PENDING (SC-LEVELS (N3) / transport `V₀`;
`stops.md:87` "For the true cap of a window this is paid by (N3), and for a direction by `V₀`"; (N3)
`levels.md:37` "`Σ_i W_i ≤ C_η e^{ηm}Z`", hence the growth `e^{η_x h}` in the span). -/
def ExtraIface [DecidableEq K] (Cx ηx Z : ℝ) : Prop :=
  ∀ k, ∑ i ∈ univ.filter (fun i => X.win i = k), X.extra i ^ 2 ≤
    Cx * Real.exp (ηx * X.spanK k) * Z

/-- Window length at most the span plus a fixed padding `Cpad` (structural; D6 window definitions;
`levels.md:27` "Allow fixed padding"; repair P7). -/
def SpanLe (Cpad : ℕ) : Prop := ∀ i, X.mW i ≤ X.spanK (X.win i) + Cpad

/-- Bounded multiplicity per (M3) key (`stops.md:96` "Bounded multiplicities are understood"). -/
def MultBd [DecidableEq P] [DecidableEq K] (Kmult : ℕ) : Prop :=
  ∀ p k, (univ.filter (fun i => X.piv i = p ∧ X.win i = k)).card ≤ Kmult

/-- At most `h + c₀` families of span `h` (`stops.md:96`; `levels.md:255` "at most `m+O(1)`
offsets"). -/
def OffCount [Fintype K] (c0 : ℕ) : Prop :=
  ∀ h : ℕ, (univ.filter (fun k : K => X.spanK k = h)).card ≤ h + c0

end Sys

/-! ## 6. The conclusion shapes exported to SC-B26, SC-TIES, SC-PLACEMENT -/

namespace Sys

variable {Ω ι Λ Y Ex P K : Type} [Fintype Ω] [Fintype ι] [Fintype Λ] [Fintype Ex]
  (X : Sys Ω ι Λ Y Ex P K)

/-- **(U3) conclusion** on a family `I` (`stops.md:38–40`). -/
def U3Concl (d CB M Nst : ℕ) (Ce eps β κ κ₁ : ℝ) (I : Finset ι) (μ : Ω → ℝ) (c C Z : ℝ) :
    Prop :=
  (∀ Γ σ, |X.Clo CB M Nst Γ σ| + ∑ r ∈ Ico (X.NL CB M Nst Γ) (X.R (X.slot Γ)),
      Real.exp (κ * r) * |X.Chi CB M Nst Γ r σ| ≤
      Bm d Ce eps (X.m Γ) * Real.exp (β * X.m Γ) * X.dsc CB M Nst β κ κ₁ (X.slot Γ) σ) ∧
  ∑ σ, μ σ * Real.exp (c * ∑ i ∈ I, X.dsc CB M Nst β κ κ₁ i σ ^ 2) ≤ Real.exp (C * Z)

/-- **(U5) conclusion** on a family `I` (`stops.md:55–57`). -/
def U5Concl (d : ℕ) (Ce eps κU : ℝ) (I : Finset ι) (μ : Ω → ℝ) (c C Z : ℝ) : Prop :=
  (∀ i, ∀ g ∈ X.gaps i, ∀ σ e, |X.Bsucc i g σ e| ≤ Bm d Ce eps g) ∧
  ∑ σ, μ σ * Real.exp (c * ∑ i ∈ I, ∑ g ∈ X.gaps i, X.Tsq κU i g σ) ≤ Real.exp (C * Z)

/-- **(U7) + (M3) conclusion** (`stops.md:91–94`, `ties.md:50–52`):
(M3a) every terminal scalar has weight at most its price; (M3b) `Z + Σ_{p,k} e^{-ε′h}W²_{p,k} ≤ C ℰ_U`;
(U7a) `Z + 𝒴 + Σ_i e^{-δ′h_i}(d′_i)² ≤ C ℰ_U`; (U7b) `E_μ e^{c ℰ_U} ≤ e^{C(Z+𝒴)}`. -/
def U7M3Concl [Fintype P] [Fintype K] [DecidableEq P] [DecidableEq K]
    (d CB M Nst : ℕ) (β κ κ₁ κU δ' ε' κ'' Kw Cb δW : ℝ) (μ : Ω → ℝ) (Z Yb cU CU CM3 CU7 : ℝ) :
    Prop :=
  (∀ i σ, |X.scal i σ| ≤ X.Wpr d Kw Cb δW i σ) ∧
  (∀ σ, Z + ∑ p, ∑ k, Real.exp (-(ε' * X.spanK k)) * X.Wfam d Kw Cb δW p k σ ^ 2 ≤
      CM3 * X.EU d CB M Nst β κ κ₁ κU δ' ε' κ'' Z Yb σ) ∧
  (∀ σ, Z + Yb + ∑ i, Real.exp (-(δ' * X.spanK (X.win i))) *
      X.dprime CB M Nst β κ κ₁ κU i σ ^ 2 ≤ CU7 * X.EU d CB M Nst β κ κ₁ κU δ' ε' κ'' Z Yb σ) ∧
  ∑ σ, μ σ * Real.exp (cU * X.EU d CB M Nst β κ κ₁ κU δ' ε' κ'' Z Yb σ) ≤
    Real.exp (CU * (Z + Yb))

end Sys

/-! ## 7. Input bundles (conjunctions of the named interfaces above) and target shapes -/

namespace Sys

variable {Ω ι Λ Y Ex P K : Type} [Fintype Ω] (X : Sys Ω ι Λ Y Ex P K)

/-- The (U1) inputs: (K6), REP, LOC, BOX (interfaces) and LIP (owned). -/
def U1In [DecidableEq Y] (d CB M Nst : ℕ) (Ce eps lo hi : ℝ) : Prop :=
  X.K6Bd d Ce eps ∧ X.RepU1 CB M Nst ∧ X.LocU1 CB ∧ X.BoxU1 CB M Nst lo hi ∧
    X.LipU1 d CB Ce eps lo hi

/-- The (U3) moment inputs on a family `I` (`stops.md:42`: forecasts, the `e^{Cg}` observation
count, (N5) for `F`, (N15)). `EllOK` is not among them (repair P8: no (U3) proof uses it). -/
def U3In (CB M Nst : ℕ) (Cobs Cg bp C5 C15 κN : ℝ) (I : Finset ι) (μ : Ω → ℝ) (Z : ℝ) : Prop :=
  X.TUnit ∧ X.ObsCard Cobs Cg ∧ X.FCount I bp C5 Z ∧ X.N15Iface M Nst I X.obs μ C15 Cg κN Z

/-- The (U6) inputs: REP, LOC, BOX (interfaces) and LIP (owned). -/
def U6In [DecidableEq Y] (d A0 : ℕ) (Ce eps lo hi : ℝ) : Prop :=
  X.RepU6 A0 ∧ X.LocU6 ∧ X.BoxU6 A0 lo hi ∧ X.LipU6 d Ce eps lo hi

/-- The (U5) inputs on a family `I` besides (U6); `GapsPos` goes with the `g ≥ 1` form of (N15)
(repair P3). -/
def U5In [DecidableEq Y] (d A0 M Nst M1 : ℕ) (CK α ω CJ b Crho C9 c1 c2 C15 Cg κN : ℝ)
    (I : Finset ι) (μ : Ω → ℝ) (Z : ℝ) : Prop :=
  X.K5Bd d CK α ω ∧ X.EllOK M Nst ∧ X.TUnit ∧ X.JCard CJ ∧ X.RhoCount I b Crho Z ∧
    X.N9pIface d A0 M Nst M1 I μ C9 c1 c2 ∧ X.N15Iface M Nst I X.presU5 μ C15 Cg κN Z ∧
    X.GapsPos

/-- The (M3) structural inputs. The fixed constant `c₀` is both the offset slack of `OffCount`
(`levels.md:255` "`m+O(1)` offsets") and the window padding of `SpanLe` (`levels.md:27`; repair P7). -/
def M3In [Fintype ι] [Fintype K] [DecidableEq P] [DecidableEq K] (d : ℕ) (Cb : ℝ)
    (Kmult c0 : ℕ) : Prop :=
  X.Z10Scal d Cb ∧ X.EllROK ∧ X.TrUnit ∧ X.SpanLe c0 ∧ X.MultBd Kmult ∧ X.OffCount c0

/-- The (U7) inputs from other lines: (N17), (Z2), the empty-pin/dummy prices. -/
def U7In [Fintype ι] [DecidableEq K] (d : ℕ) (μ : Ω → ℝ) (ε' κ' c17 C17 CZ2 Cx ηx Z Yb : ℝ) :
    Prop :=
  X.N17Iface d μ ε' κ' c17 C17 Z Yb ∧ X.Z2Iface CZ2 Z ∧ X.ExtraIface Cx ηx Z

end Sys

/-- **Target (U3), pathwise half** (`stops.md:38`; the form SC-PLACEMENT consumes; repair P1/P5):
from the (U1) conclusion (`K6Bd`, `U1Diff`) alone. No constants are produced. -/
def U3PathStmt (d : ℕ) : Prop :=
  ∀ (CB M Nst : ℕ) (Ce eps β κ κ₁ : ℝ), 0 ≤ β → 2 * κ < κ₁ →
    ∀ {Ω ι Λ Y Ex P K : Type} [Fintype Ω] [Fintype Λ] (X : Sys Ω ι Λ Y Ex P K),
      X.K6Bd d Ce eps → X.U1Diff d CB M Nst Ce eps →
      ∀ Γ σ, |X.Clo CB M Nst Γ σ| + ∑ r ∈ Ico (X.NL CB M Nst Γ) (X.R (X.slot Γ)),
          Real.exp (κ * r) * |X.Chi CB M Nst Γ r σ| ≤
        Bm d Ce eps (X.m Γ) * Real.exp (β * X.m Γ) * X.dsc CB M Nst β κ κ₁ (X.slot Γ) σ

/-- **Target (U3), moment half** (`stops.md:40–42`; the form (U7) consumes; repair P1): constants
first (PARAMS-SC #43–44), then `∃ c C`, then every instance; inputs `U3In` only (no (U1), no
`EllOK`). -/
def U3MomStmt : Prop :=
  ∀ (CB M Nst : ℕ) (β κ κ₁ Cobs Cg bp C5 C15 κN : ℝ),
    1 ≤ M → 0 ≤ β → 0 < κ → 2 * κ < κ₁ → κ₁ < κN / 4 → 0 ≤ Cg → 4 * Cg ≤ M * κN →
    0 ≤ Cobs → bp * M < β → 0 ≤ C5 → 0 ≤ C15 →
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧
      ∀ {Ω ι Λ Y Ex P K : Type} [Fintype Ω] [Fintype Λ] (μ : Ω → ℝ) (X : Sys Ω ι Λ Y Ex P K)
        (I : Finset ι) (Z : ℝ),
        IsProb μ → 0 ≤ Z → X.U3In CB M Nst Cobs Cg bp C5 C15 κN I μ Z →
        ∑ σ, μ σ * Real.exp (c * ∑ i ∈ I, X.dsc CB M Nst β κ κ₁ i σ ^ 2) ≤ Real.exp (C * Z)

/-- **Target (U3)** (`stops.md:36–42`), both halves: constants first (PARAMS-SC #43–44: `β` a 42a
member with `b₊M < β`; `2κ < κ₁`; the (N15) rate `κ_N` with `κ₁ < κ_N/4` and `4C_g ≤ Mκ_N`), then
every instance. The (U1) input is its conclusion `K6Bd ∧ U1Diff` (repair P1). -/
def U3Stmt (d : ℕ) : Prop :=
  ∀ (CB M Nst : ℕ) (Ce eps β κ κ₁ Cobs Cg bp C5 C15 κN : ℝ),
    1 ≤ M → 0 ≤ β → 0 < κ → 2 * κ < κ₁ → κ₁ < κN / 4 → 0 ≤ Cg → 4 * Cg ≤ M * κN →
    0 ≤ Cobs → bp * M < β → 0 ≤ C5 → 0 ≤ C15 →
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧
      ∀ {Ω ι Λ Y Ex P K : Type} [Fintype Ω] [Fintype ι] [Fintype Λ] [Fintype Ex]
        (μ : Ω → ℝ) (X : Sys Ω ι Λ Y Ex P K) (I : Finset ι) (Z : ℝ),
        IsProb μ → 0 ≤ Z → X.K6Bd d Ce eps → X.U1Diff d CB M Nst Ce eps →
        X.U3In CB M Nst Cobs Cg bp C5 C15 κN I μ Z →
        X.U3Concl d CB M Nst Ce eps β κ κ₁ I μ c C Z

/-- **Target (U5), static bound** (`stops.md:55, 73` "For all depths the static bound in (U5) follows
from (K5)"; the form RD12 consumes; repair P5): at every cap, hence `|B_ig| ≤ C_ε d^{-g}e^{εg}`. -/
def U5StaticStmt (d : ℕ) : Prop :=
  ∀ (Ce eps CK α ω : ℝ), 1 ≤ d → 0 ≤ CK → CK ≤ Ce → (1 - α * (1 - ω)) * Real.log d ≤ eps →
    ∀ {Ω ι Λ Y Ex P K : Type} [Fintype Ω] (X : Sys Ω ι Λ Y Ex P K), X.K5Bd d CK α ω →
      (∀ i, ∀ g ∈ X.gaps i, ∀ r σ e, |X.U i g r σ e| ≤ Bm d Ce eps g) ∧
      (∀ i, ∀ g ∈ X.gaps i, ∀ σ e, |X.Bsucc i g σ e| ≤ Bm d Ce eps g)

/-- **Target (U5)** (`stops.md:53–83`): constants first (`ε` and `ω` with
`(1−α(1−ω)) log d ≤ ε`, PARAMS #39–40; `b A₀ < log d/2`-type conditions of `stops.md:75`, here in
the weaker form `bA₀ + 2ε < 2 log d`, `bM/M₁ + 2ε < 2 log d`; `b < c₁`, `2ε/A₀ < min(c₁−b, c₂)`
after `M₁`, `stops.md:83`; `2C_g ≤ Mκ_N`), then `∃ κ₀ > 0` and every `κ ∈ (0, κ₀]`. -/
def U5Stmt (d : ℕ) : Prop :=
  ∀ (A0 M Nst M1 : ℕ) (Ce eps CK α ω lo hi CJ b Crho C9 c1 c2 C15 Cg κN : ℝ),
    2 ≤ d → 1 ≤ A0 → A0 ≤ M → 1 ≤ M1 → 0 ≤ eps → 0 ≤ CK → CK ≤ Ce →
    (1 - α * (1 - ω)) * Real.log d ≤ eps → 0 ≤ b →
    b * A0 + 2 * eps < 2 * Real.log d → b * M / M1 + 2 * eps < 2 * Real.log d →
    b < c1 → 0 < c2 → 2 * eps / A0 < min (c1 - b) c2 →
    0 < κN → 0 ≤ Cg → 2 * Cg ≤ M * κN → 0 ≤ Crho → 0 ≤ CJ → 0 ≤ C9 → 0 ≤ C15 →
    ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κU : ℝ, 0 < κU → κU ≤ κ₀ → ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧
      ∀ {Ω ι Λ Y Ex P K : Type} [Fintype Ω] [Fintype ι] [Fintype Λ] [Fintype Ex] [Nonempty Ex]
        [DecidableEq Y] (μ : Ω → ℝ) (X : Sys Ω ι Λ Y Ex P K) (I : Finset ι) (Z : ℝ),
        IsProb μ → 0 ≤ Z → X.U6In d A0 Ce eps lo hi →
        X.U5In d A0 M Nst M1 CK α ω CJ b Crho C9 c1 c2 C15 Cg κN I μ Z →
        X.U5Concl d Ce eps κU I μ c C Z

/-- **The export (U7) + (M3)** (`stops.md:91–96`, consumed by SC-B26 (B26) and SC-TIES (M3)):
all constants first (those of (U3), (U5), and the (M3)/(U7) constants `K_W ≥ 1`, `C_b`,
`2δ_W < κ″ ≤ κ′`, `0 < δ′ ≤ ε′`, the (N17) rates `c₁₇, C₁₇` at `b₀ = ε′`, the (Z2) and empty-pin
constants with the empty-pin growth `0 ≤ η_x < δ′`, multiplicity `K_mult`, offsets and window
padding `c₀`), then `∃ κ₀ > 0` and every (U5) rate `κ ∈ (0, κ₀]`, then `∃` the output constants,
with `0 < C_U` (the form `Probe2A5.b26_of_u7` needs; repair P4), then every instance with its
families `I_k = {i : win i = k}`. No (U1) input: the conclusion uses only the (U3) moment (repair
P1). The body is character-identical to `SCStopsV1.U7M3StmtV1` (`U7M3StmtV1_eq`). -/
def U7M3Stmt (d : ℕ) : Prop :=
  ∀ (CB M Nst A0 M1 : ℕ) (Ce eps β κ κ₁ lo hi Cobs Cg bp C5 C15 κN : ℝ)
    (CK α ω CJ b Crho C9 c1 c2 : ℝ) (Kw Cb δW δ' ε' κ'' κ' c17 C17 CZ2 Cx ηx : ℝ)
    (Kmult c0 : ℕ),
    1 ≤ M → 0 ≤ β → 0 < κ → 2 * κ < κ₁ → κ₁ < κN / 4 → 0 ≤ Cg → 4 * Cg ≤ M * κN →
    0 ≤ Cobs → bp * M < β → 0 ≤ C5 → 0 ≤ C15 →
    2 ≤ d → 1 ≤ A0 → A0 ≤ M → 1 ≤ M1 → 0 ≤ eps → 0 ≤ CK → CK ≤ Ce →
    (1 - α * (1 - ω)) * Real.log d ≤ eps → 0 ≤ b →
    b * A0 + 2 * eps < 2 * Real.log d → b * M / M1 + 2 * eps < 2 * Real.log d →
    b < c1 → 0 < c2 → 2 * eps / A0 < min (c1 - b) c2 → 0 ≤ Crho → 0 ≤ CJ → 0 ≤ C9 →
    1 ≤ Kw → 0 ≤ Cb → 0 ≤ δW → 2 * δW < κ'' → κ'' ≤ κ' → 0 < δ' → δ' ≤ ε' →
    0 < c17 → 0 ≤ C17 → 0 ≤ CZ2 → 0 ≤ Cx → 0 ≤ ηx → ηx < δ' →
    ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κU : ℝ, 0 < κU → κU ≤ κ₀ →
      ∃ cU CU CM3 CU7 : ℝ, 0 < cU ∧ 0 < CU ∧ 0 ≤ CM3 ∧ 0 ≤ CU7 ∧
        ∀ {Ω ι Λ Y Ex P K : Type} [Fintype Ω] [Fintype ι] [Fintype Λ] [Fintype Ex] [Nonempty Ex]
          [Fintype P] [Fintype K] [DecidableEq Y] [DecidableEq P] [DecidableEq K]
          (μ : Ω → ℝ) (X : Sys Ω ι Λ Y Ex P K) (Z Yb : ℝ),
          IsProb μ → 0 ≤ Z → 0 ≤ Yb →
          X.U6In d A0 Ce eps lo hi →
          (∀ k, X.U3In CB M Nst Cobs Cg bp C5 C15 κN (univ.filter (fun i => X.win i = k)) μ Z) →
          (∀ k, X.U5In d A0 M Nst M1 CK α ω CJ b Crho C9 c1 c2 C15 Cg κN
            (univ.filter (fun i => X.win i = k)) μ Z) →
          X.M3In d Cb Kmult c0 → X.U7In d μ ε' κ' c17 C17 CZ2 Cx ηx Z Yb →
          X.U7M3Concl d CB M Nst β κ κ₁ κU δ' ε' κ'' Kw Cb δW μ Z Yb cU CU CM3 CU7

end CritFPTAS.SCStops
