import CritFPTAS.SCTransportBasic
import CritFPTAS.sngenFinal
import CritFPTAS.snprobFinal
import CritFPTAS.snangFinal
import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-!
# SC-POSITIVE (obligation `scpositive`): definitions (sorry-free)

Design report: `formalization/reports/SCPOSITIVE-design.md`. Source: `proof/positive.md`
(positive comparison, (F1)–(F10); labels `positive.F*`, CORRECTED-DAG §9), Route B of
`G2-transport-positive-large.md` S1 (SPINCORE-SIMPLIFIED R-5: only (F10)(II) for nonlinear `B`).
This module contains **definitions only** (plus nothing that needs a proof beyond `simp`-level
instances); every statement that uses them is in `SCPositiveStmts.lean` (Prop forms),
`SCPositiveNodes.lean` (frozen open nodes) and `SCPositive.lean` (targets).

## Objects (all fixed definitions; P16)

Ambient graph `G` of maximum degree `≤ d+1`, `d ≥ 2` (positive.md preamble: "Take `G, D` from
[clocks] … `m(x) = 1 − deg(x)/(d+1)`"). Reused: `SCPos0.posE` (= `e`), `SCPos0.posE'` (= `e'`),
`SCPos0.posA` (= `a`), `SCPos0.posR` (= `r`), `SCGen.holdP0` (= `P₀`), `SCGen.energyP0` (= `𝓔`),
`SCGen.degDefect` (= `m`), `SCGen.nbw` / `SCGen.wtW` (NB-WORD walks and weights, M-22),
`Walks.greenFn`, `Walks.greenLen`.

* **§1 kernel.** `posS G d τ x y = s_{xy} = r_{xy} e^{−(τ_x+τ_y)/2}`; `posUl G d τ l x y` = the
  length-`l` term of `U^τ` (nonbacktracking walks of `l` steps from `x` to `y`, weight
  `∏ s`); `posU G d τ = U^τ = Σ_l U^τ_l` ("`U^τ` sum all nonbacktracking walks … including
  zero-length walks"); `posM G d τ` = the symmetric matrix of positive.md §1 ("off-diagonals
  `−s_{xy}/(1−s_{xy}²)` on edges and diagonal `1+Σ_{y∼x} s_{xy}²/(1−s_{xy}²)`"), claimed to be
  `(U^τ)⁻¹`; `posQ G d τ f = 𝓔(f) + Σ_x (m + e' + τ)(x) f(x)²` (the right side of (F1));
  `greenTau G d τ` = `G^τ` ("the simple-path kernel with weight `d^{−l} ∏_{x∈π} e^{−τ_x}`").
* **Laws.** `𝓜` = hard-core laws `SCProb.hcMu G lam` with `0 ≤ lam ≤ λ_c` (`IsSubcrit`): "The law
  `μ` may be on any induced subgraph, with activities between zero and critical. Extend spins by
  zero to the ambient graph." (activity `0` = vacant pin = site outside the induced subgraph);
  `spinR`, `expect`, `hcMean`, `centSpin`, `linStat` (`h^⊤(σ − E_μσ)`), `logMGF`, `tiltAct`
  (`λ e^{h}`, the law of the tilt by `e^{h^⊤σ}`).
* **§2 recursion.** `angY p = artanh √p` (= `am_ang (1 − p)`), `pbarPos d = eλ_c/(1+eλ_c)` (the
  compact child range: child activities are at most `eλ_c` after a tilt with `|h| ≤ 1`),
  `IsF4 d p̄ q c C₄` (the per-update inequality (F4) with these constants), `cubInv c y` (the inverse
  of `z ↦ z + c z³` on `[0,∞)`), `extU` (the simple-extension tree values: "form the finite tree of
  all simple extensions. Use equality in (F4) recursively, with zero at missing and repeated
  heads"), `extDart … x v = u_a` for the dart `a = (x → v)` ("keep both endpoints in the history"),
  `fPos = b + max_{a : head(a) = v} u_a`, `mPos = M = Σ_v b(v) f(v)`.
* **§3 rows.** `PosRows` (origins, shifted origins, lengths, weights, coefficients, scales), the
  row matrix `K' = √w K`, `absMat` (`T = |K'|`), `rowAp`, `IsF6` (the two inequalities of (F6)),
  `rowX` (`X = K'(σ − E_μσ)`), `jMat` (`J = T U^τ T^⊤`), `rowExpect`.
* **§4 Gaussian.** `gaussMom J I = E Π_a g_{i_a}²` for `g ∼ N(0, J)` (Mathlib
  `ProbabilityTheory.multivariateGaussian`).
* **§5 nonlinear.** `IsFlipBound` ("let `h_x` bound its absolute change on every feasible flip at
  `x`"), `centLogMGF` (`log E_μ e^{B − E_μB}`), `subG` (the subgraph induced by `J` on the same
  vertex type), `revealP` (law of the unrevealed set `J_t` under independent exponential reveal
  times with rates `ρ`), `condOcc`, `bernKL`, `klCondInt` (the integrand of the entropy chain rule),
  `aBound`, `aInt` (the upper bounds `a_t(x)` of positive §5 and their integrand).
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace CritFPTAS.SCPositive

open Finset Walks

/-! ## §1 The discounted path kernel -/

section kernel

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ)

/-- `s_{xy} = r_{xy} e^{−(τ_x+τ_y)/2}` (positive.md §1, "edge weights
`s_{xy}=r_{xy}e^{-(τ_x+τ_y)/2}`"). -/
def posS (τ : V → ℝ) (x y : V) : ℝ := SCPos0.posR G d x y * Real.exp (-(τ x + τ y) / 2)

/-- The length-`l` term `U^τ_l(x,y)`: nonbacktracking walks of `l` steps from `x` to `y`
(`SCGen.nbw`), weighted by the product of the edge weights `s` (`SCGen.wtW`). -/
def posUl (τ : V → ℝ) (l : ℕ) (x y : V) : ℝ :=
  ∑ w ∈ (SCGen.nbw G l).filter (fun w => w.head? = some x ∧ w.getLast? = some y),
    SCGen.wtW (posS G d τ) w

/-- **`U^τ`** (positive.md §1): "For `0 ≤ τ ≤ 1` let `U^τ` sum all nonbacktracking walks with edge
weights `s_{xy}`, including zero-length walks." (The summability is part of (F1).) -/
def posU (τ : V → ℝ) : Matrix V V ℝ := fun x y => ∑' l : ℕ, posUl G d τ l x y

/-- The symmetric matrix of positive.md §1 claimed to be `(U^τ)⁻¹`: "the inverse of the symmetric
matrix with off-diagonals `−s_{xy}/(1−s_{xy}²)` on edges and diagonal `1+Σ_{y∼x}s_{xy}²/(1−s_{xy}²)`".
-/
def posM (τ : V → ℝ) : Matrix V V ℝ := fun x y =>
  if x = y then 1 + ∑ z ∈ G.neighborFinset x, posS G d τ x z ^ 2 / (1 - posS G d τ x z ^ 2)
  else if G.Adj x y then -(posS G d τ x y / (1 - posS G d τ x y ^ 2)) else 0

/-- The right side of (F1): `𝓔(f) + Σ_x (m + e' + τ)(x) f(x)²`. -/
def posQ (τ f : V → ℝ) : ℝ :=
  SCGen.energyP0 G d f + ∑ x, (SCGen.degDefect G d x + SCPos0.posE' G d x + τ x) * f x ^ 2

/-- `G^τ` (positive.md §1, before (F2)): "the simple-path kernel with weight
`d^{-l}∏_{x∈π}e^{-τ_x}`". -/
def greenTau (τ : V → ℝ) (x y : V) : ℝ :=
  ∑ p : G.Path x y, ((d : ℝ)⁻¹) ^ p.1.length * Real.exp (-(p.1.support.map τ).sum)

end kernel

/-! ## Laws -/

section law

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The spin `σ_x ∈ {0,1}` as a real number. -/
def spinR (σ : V → Bool) (x : V) : ℝ := if σ x then 1 else 0

/-- `E_μ F = Σ_σ μ(σ) F(σ)`. -/
def expect (μ : (V → Bool) → ℝ) (F : (V → Bool) → ℝ) : ℝ := ∑ σ, μ σ * F σ

/-- `log E_μ e^F`. -/
def logMGF (μ : (V → Bool) → ℝ) (F : (V → Bool) → ℝ) : ℝ :=
  Real.log (∑ σ, μ σ * Real.exp (F σ))

/-- `E_μ σ_x` for the hard-core law `μ = hcMu G lam`. -/
def hcMean (lam : V → ℝ) (x : V) : ℝ := expect (SCProb.hcMu G lam) (fun σ => spinR σ x)

/-- `σ_x − E_μ σ_x`. -/
def centSpin (lam : V → ℝ) (σ : V → Bool) (x : V) : ℝ := spinR σ x - hcMean G lam x

/-- The centred linear statistic `h^⊤(σ − E_μ σ)` (positive.md (F3)). -/
def linStat (lam h : V → ℝ) (σ : V → Bool) : ℝ := ∑ x, h x * centSpin G lam σ x

/-- The law class `𝓜`: activities between zero and critical (positive.md preamble). -/
def IsSubcrit (d : ℕ) (lam : V → ℝ) : Prop := ∀ x, 0 ≤ lam x ∧ lam x ≤ lamc d

/-- Activities `λ_x e^{h_x}`: `hcMu G (tiltAct lam h)` is the tilt of `hcMu G lam` by `e^{h^⊤σ}`. -/
def tiltAct (lam h : V → ℝ) : V → ℝ := fun x => lam x * Real.exp (h x)

end law

/-! ## §2 The directed recursion and the simple-extension trees -/

section recursion

/-- The angle `artanh √p` (positive.md §2 "the two angle recursions `artanh √p`"), written with the
main-line `am_ang` of the vacancy: `am_ang (1 − p) = arsinh √(p/(1−p)) = artanh √p`. -/
def angY (p : ℝ) : ℝ := am_ang (1 - p)

/-- The compact child range `[0, eλ_c/(1+eλ_c)]`: after a tilt with `|h| ≤ 1` every activity is at
most `eλ_c`, so every occupancy on an induced subgraph is at most `eλ_c/(1+eλ_c)`. -/
def pbarPos (d : ℕ) : ℝ := Real.exp 1 * lamc d / (1 + Real.exp 1 * lamc d)

/-- **The update inequality (F4) with constants `(q, c, C₄)` on the child range `[0, p̄]`**
(positive.md (F4)): "At any directed update at `v` with `d` slots the absolute output change `z` and
the child changes `z_i` satisfy `z + c z³ ≤ C b(v) + (d^{-1}Σ_i z_i^q)^{1/q}`." The update is the
hard-core parent occupancy `parentOcc` (main line); the parent keeps the untilted activity
`lam ≤ λ_c` and the other law multiplies it by `e^{hp}`, `|hp| ≤ b ≤ 1` (CORRECTIONS R-G16: "the
parent carries the untilted activity"); missing slots are child occupancies `0`. -/
def IsF4 (d : ℕ) (pbar q c C₄ : ℝ) : Prop :=
  ∀ lam hp b : ℝ, 0 ≤ lam → lam ≤ lamc d → |hp| ≤ b → b ≤ 1 →
    ∀ p p' : Fin d → ℝ, (∀ i, 0 ≤ p i ∧ p i ≤ pbar) → (∀ i, 0 ≤ p' i ∧ p' i ≤ pbar) →
      |angY (parentOcc (lam * Real.exp hp) p') - angY (parentOcc lam p)| +
          c * |angY (parentOcc (lam * Real.exp hp) p') - angY (parentOcc lam p)| ^ 3 ≤
        C₄ * b + ((d : ℝ)⁻¹ * ∑ i, |angY (p' i) - angY (p i)| ^ q) ^ (1 / q)

/-- The inverse of `z ↦ z + c z³` on `[0, ∞)` ("use equality in (F4)"):
`cubInv c y = sup {z ≥ 0 : z + c z³ ≤ y}`. -/
def cubInv (c y : ℝ) : ℝ := sSup {z : ℝ | 0 ≤ z ∧ z + c * z ^ 3 ≤ y}

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ)

/-- The simple-extension tree values with fuel `n`. A history is a list `v :: hist` (head `v`
first, then its predecessors). The children of `v :: hist` are the neighbours `w` of `v` not in
`v :: hist` ("zero at missing and repeated heads": they contribute `0`, the normalization stays
`d⁻¹`), and the value solves `u + c u³ = C₄ b(v) + (d^{-1} Σ_w u_w^q)^{1/q}` (equality in (F4)). -/
def extUN (q c C₄ : ℝ) (b : V → ℝ) : ℕ → List V → ℝ
  | 0, _ => 0
  | _ + 1, [] => 0
  | n + 1, v :: hist =>
      cubInv c (C₄ * b v + ((d : ℝ)⁻¹ *
        ∑ w ∈ (G.neighborFinset v).filter (fun w => w ∉ v :: hist),
          extUN q c C₄ b n (w :: v :: hist) ^ q) ^ (1 / q))

/-- The simple-extension tree value of a history (fuel `|V| + 1 − |hist|`, which never runs out on
histories without repetition). -/
def extU (q c C₄ : ℝ) (b : V → ℝ) (hist : List V) : ℝ :=
  extUN G d q c C₄ b (Fintype.card V + 1 - hist.length) hist

/-- `u_a` for the dart `a = (x → v)` (head `v`): "For each ambient dart `a` ending at `v`, keep both
endpoints in the history and form the finite tree of all simple extensions … Call the initial value
`u_a`." -/
def extDart (q c C₄ : ℝ) (b : V → ℝ) (x v : V) : ℝ := extU G d q c C₄ b [v, x]

/-- `f(v) = b(v) + max_{a : head(a)=v} u_a` (empty maximum `0`; `SCGen.inMax`). -/
def fPos (q c C₄ : ℝ) (b : V → ℝ) (v : V) : ℝ := b v + SCGen.inMax G (extDart G d q c C₄ b) v

/-- `M = Σ_v b(v) f(v)`. -/
def mPos (q c C₄ : ℝ) (b : V → ℝ) : ℝ := ∑ v, b v * fPos G d q c C₄ b v

end recursion

/-! ## §3 Rows, one potential for all linear tests -/

section rows

/-- A finite family of rows (transport.md §4, positive.md §3): row `i` has a weight origin
`org i ∈ V` (where its weight is counted), a kernel origin `sorg i` (equal to `org i` or a
neighbour: "bounded shifts … a bounded number of neighbor roles", "The zeroth length at a shifted
origin is allowed"), a length `len i`, a weight `wt i ≥ 0`, real coefficients `coef i y` and a
dyadic scale index `sc i` (used only by the (Q4) case). -/
structure PosRows (ι V : Type*) where
  org : ι → V
  sorg : ι → V
  len : ι → ℕ
  wt : ι → ℝ
  coef : ι → V → ℝ
  sc : ι → ℕ

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ)
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The row matrix `K'` with rows `√w_i K(i,·)` (positive.md §3). -/
def PosRows.mat (R : PosRows ι V) : ι → V → ℝ := fun i y => Real.sqrt (R.wt i) * R.coef i y

/-- The row kernel condition: `w_i ≥ 0`, the kernel origin is the origin or a neighbour, and
`|K(i,y)| ≤ C_K G_{l_i}(z'_i, y)` ("Here the only requirements on length are the pointwise upper
bounds on `K_i` by the corresponding simple-path kernels"; transport.md (Q6):
"`|K(i,y)| ≤ C G_{l_i}(z_i,y)`"). -/
def RowsKernel (CK : ℝ) (R : PosRows ι V) : Prop :=
  ∀ i, 0 ≤ R.wt i ∧ (R.sorg i = R.org i ∨ G.Adj (R.org i) (R.sorg i)) ∧
    ∀ y, |R.coef i y| ≤ CK * greenLen G d (R.len i) (R.sorg i) y

/-- Total weight at an origin. -/
def orgWt (R : PosRows ι V) (z : V) : ℝ := ∑ i ∈ univ.filter (fun i => R.org i = z), R.wt i

/-- Total weight at an origin and a scale. -/
def orgScWt (R : PosRows ι V) (k : ℕ) (z : V) : ℝ :=
  ∑ i ∈ univ.filter (fun i => R.org i = z ∧ R.sc i = k), R.wt i

/-- `T = |K'|` entrywise. -/
def absMat (K : ι → V → ℝ) : ι → V → ℝ := fun i y => |K i y|

/-- `(T u)_i = Σ_y T(i,y) u(y)`. -/
def rowAp (T : ι → V → ℝ) (u : V → ℝ) (i : ι) : ℝ := ∑ y, T i y * u y

/-- **The two inequalities of (F6)** for a nonnegative row matrix `T` with constant `C_T` and
parameter `Θ`: `‖Tu‖² ≤ C_T(𝓔(u) + √Θ ‖u²‖₂)` and `‖Tu‖² ≤ C_T ‖u‖²` (positive.md (F6)). -/
def IsF6 (CT Θ : ℝ) (T : ι → V → ℝ) : Prop :=
  (∀ i y, 0 ≤ T i y) ∧
  (∀ u : V → ℝ, ∑ i, rowAp T u i ^ 2 ≤
    CT * (SCGen.energyP0 G d u + Real.sqrt Θ * Real.sqrt (∑ x, u x ^ 4))) ∧
  (∀ u : V → ℝ, ∑ i, rowAp T u i ^ 2 ≤ CT * ∑ x, u x ^ 2)

/-- `X = K'(σ − E_μ σ)` (positive.md §3). -/
def rowX (lam : V → ℝ) (K : ι → V → ℝ) (σ : V → Bool) (i : ι) : ℝ :=
  ∑ y, K i y * centSpin G lam σ y

/-- `J = T U^τ T^⊤` (positive.md §3). -/
def jMat (τ : V → ℝ) (T : ι → V → ℝ) : Matrix ι ι ℝ :=
  fun i j => ∑ x, ∑ y, T i x * SCPositive.posU G d τ x y * T j y

/-- `E_ν X_i` for a law `ν` on configurations. -/
def rowExpect (ν : (V → Bool) → ℝ) (lam : V → ℝ) (K : ι → V → ℝ) (i : ι) : ℝ :=
  expect ν (fun σ => rowX G lam K σ i)

end rows

/-! ## §4 The Gaussian comparison -/

section gauss

open MeasureTheory ProbabilityTheory

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `E Π_{a=1}^k g_{i_a}²` for a centred Gaussian `g` with covariance `J` (positive.md (F8): "Let
`g` be a centered Gaussian with covariance `J`"), via Mathlib's `multivariateGaussian`. -/
def gaussMom (J : Matrix ι ι ℝ) {k : ℕ} (I : Fin k → ι) : ℝ :=
  ∫ x, ∏ a, (x (I a)) ^ 2 ∂(multivariateGaussian 0 J)

end gauss

/-! ## §5 The nonlinear version -/

section nonlinear

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ)

/-- **Flip bounds** (positive.md §5): "For a real function `B` on feasible configurations let `h_x`
bound its absolute change on every feasible flip at `x`." Feasible = positive hard-core weight
(the support of `μ = hcMu G lam`). -/
def IsFlipBound (lam : V → ℝ) (B : (V → Bool) → ℝ) (h : V → ℝ) : Prop :=
  ∀ (σ : V → Bool) (x : V), 0 < SCProb.hcWeight G lam σ →
    0 < SCProb.hcWeight G lam (SCProb.flipAt σ x) → |B σ - B (SCProb.flipAt σ x)| ≤ h x

/-- `log E_μ e^{B − E_μ B}`. -/
def centLogMGF (μ : (V → Bool) → ℝ) (B : (V → Bool) → ℝ) : ℝ :=
  Real.log (∑ σ, μ σ * Real.exp (B σ - expect μ B))

/-- The subgraph induced by `J`, on the same vertex type (`x ∼ y` in `G` with `x, y ∈ J`). -/
def subG (J : Finset V) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ x ∈ J ∧ y ∈ J
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun x h => G.loopless.irrefl x h.1⟩

instance (J : Finset V) : DecidableRel (subG G J).Adj := fun x y =>
  inferInstanceAs (Decidable (G.Adj x y ∧ x ∈ J ∧ y ∈ J))

/-- The law of the unrevealed set `J_t` at time `t` for independent exponential reveal times with
rates `ρ` ("use independent exponential reveal times with rates `ρ_x`"):
`P(J_t = J) = Π_{x∈J} e^{−ρ_x t} Π_{x∉J} (1 − e^{−ρ_x t})`. -/
def revealP (ρ : V → ℝ) (t : ℝ) (J : Finset V) : ℝ :=
  (∏ x ∈ J, Real.exp (-(ρ x * t))) * ∏ x ∈ Jᶜ, (1 - Real.exp (-(ρ x * t)))

/-- The conditional occupancy `ν(σ_x = 1 | σ_{Jᶜ})` at the revealed spins of `σ`. -/
def condOcc (ν : (V → Bool) → ℝ) (J : Finset V) (x : V) (σ : V → Bool) : ℝ :=
  (∑ σ' ∈ univ.filter (fun σ' => (∀ y, y ∉ J → σ' y = σ y) ∧ σ' x = true), ν σ') /
    ∑ σ' ∈ univ.filter (fun σ' => ∀ y, y ∉ J → σ' y = σ y), ν σ'

/-- The Bernoulli relative entropy `KL(Bern p ‖ Bern q)`. -/
def bernKL (p q : ℝ) : ℝ := p * Real.log (p / q) + (1 - p) * Real.log ((1 - p) / (1 - q))

/-- The integrand of the entropy chain rule for the random reveal order at time `t`:
`Σ_x ρ_x E[1{x ∈ J_t} KL(μ(σ_x | σ_{J_tᶜ}) ‖ ν(σ_x | σ_{J_tᶜ}))]`. -/
def klCondInt (μ ν : (V → Bool) → ℝ) (ρ : V → ℝ) (t : ℝ) : ℝ :=
  ∑ x, ρ x * ∑ J ∈ univ.filter (fun J : Finset V => x ∈ J),
    revealP ρ t J * ∑ σ, μ σ * bernKL (condOcc μ J x σ) (condOcc ν J x σ)

/-- `a_t(x)/C` on the unrevealed set `J` (positive.md §5): "`a_t(x)=C(h_x+Σ_{y∼x, y∈J_t}
u^{J_t}_{x→y})` with `u` of §2 at `b=h` on that graph". -/
def aBound (q c C₄ : ℝ) (h : V → ℝ) (J : Finset V) (x : V) : ℝ :=
  h x + ∑ y ∈ (G.neighborFinset x).filter (fun y => y ∈ J), extDart (subG G J) d q c C₄ h x y

/-- `Σ_x ρ_x E a_t(x)²` (up to the constant): the integrand of the two time ranges of
positive §5. -/
def aInt (q c C₄ : ℝ) (h ρ : V → ℝ) (t : ℝ) : ℝ :=
  ∑ x, ρ x * ∑ J ∈ univ.filter (fun J : Finset V => x ∈ J),
    revealP ρ t J * aBound G d q c C₄ h J x ^ 2

end nonlinear

end CritFPTAS.SCPositive
