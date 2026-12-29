import CritFPTAS.SCAnA20

/-!
# SC-Z12 definitions: the (Z12) phase query as a finite product law (sorry-free)

Obligation `scz12` (spin-core shared node **Z12**, `reports/simplify/phase0/CORRECTED-DAG.md` §2.5,
variant S only; required since R-02 closed negatively, `phase0/R02-DECISION.md` §0 item 4: "freeze D6
**with** v, θ_v, D_O(v), κ9 and the (Z12) emissions inside Φ"). Design log: `reports/SCZ12-design.md`.

## Source (`proof/shortening.md` §4, lines 145–159)

> Let `a` index one possible read including its needed local data, its charge `l_a ≥ 1` being
> comparable to its description length […]. A receptive set `J_a` consists of at most `e^{C l_a}`
> possible emitting labels […]. There are at most `e^{Cl}` read identifiers of charge `l` through one
> emitting label […]. For each selected label `j ∈ J_a` prescribe `|u_{aj}| ≤ 1`. A read requests
> `∏_{j∈D∩J_a} u_{aj}`, where `D` is the set of actual emitting labels. A family of distinct reads can
> all be answered in expectation with cost `exp(ε|D| + C_ε Σ_{a read} l_a)`.   (Z12)
> Use an independent trial at each possible `a` with success probability `p_a = e^{−B′l_a}`,
> `q = 1 − 2p_a`. On success draw `ζ` uniform on the circle. On failure draw `η` with density
> relative to uniform measure `(P_q − p_a)/(1 − p_a)`, `P_q(u) = (1 − q²)/|1 − qu|²`. […] At each
> selected `j ∈ J_a` multiply by `ζu_{aj}/q` on success, `η/q` otherwise. The read multiplies by
> `(1_success/p_a) Σ_{h=0}^{|J_a|} q^h ζ̄^h`.

## Finite form (judgment call J1 of the design log; precedent A20-fin, `SCAnA20.lean`)

The continuous laws are replaced by an exact **finite** law on the `N = 2K+1` roots of unity
`AH.circPt N k` (no Bochner integrals in Φ, G8 S9 / APPROXHYP F1): the success phase is uniform on
the grid; the failure phase has the grid law of the Poisson kernel **truncated at degree `K`**,
`π_k = (1 + 2Σ_{n=1}^K q^n cos(2πkn/N))/N`. Joint law of `(success, X)`:
`P(succ, X = ω^k) = p/N`, `P(fail, X = ω^k) = π_k − p/N` (so `X` has law `π`, and on failure the
density relative to uniform is `(Nπ_k − p)/(1 − p)`, the grid analogue of `(P_q − p)/(1 − p)`).
For `|h| ≤ K` the grid moments are exactly those of the source law (`E X^h = q^h`; the uniform
component has `E ζ^h = 0` for `0 < h < N`), which is all the proof of (Z12) uses. The degree is
`K_a = |J_a| + ⌈p_a^{−4}⌉`: `|J_a|` for the moments, `⌈p_a^{−4}⌉` for positivity
(`SCAn.A20.poisson_trunc_ge`: the truncation error is below `p_a² /(1−p_a)`).

## Constants (fixed before the instance; P16)

* `z12B ε C = C + log 4 + log(1 + 32/ε)` (the source's `B′`: "Taking `B′` large makes
  `Σ_{a:j∈J_a} log(1/q_a) ≤ ε`");
* `z12Ceps ε C = z12B ε C + C + 1` (the source's `C_ε`).

Both depend only on `ε` and the counting constant `C`; everything below is a fixed definition.
No `Prop` field, no hypothesis is hidden in a definition.

Reused: `CritFPTAS.AH.circPt` (`AHFourierCoef.lean`).
-/

noncomputable section

namespace CritFPTAS.SC.Z12

open Finset

/-! ## 1. Constants -/

/-- **`B′(ε, C)`** (`shortening.md:159`: "Taking `B′` large makes `Σ_{a:j∈J_a} log(1/q_a) ≤ ε`"):
`B′ = C + log 4 + log(1 + 32/ε)`. Then `p_a ≤ 1/4` and `e^{C−B′} = ε/(4(ε + 32))`. -/
def z12B (ε C : ℝ) : ℝ := C + Real.log 4 + Real.log (1 + 32 / ε)

/-- **`C_ε`** of (Z12): `C_ε = B′ + C + 1` (the read factor has modulus `≤ (|J_a|+1)/p_a ≤
e^{(C + B′ + 1) l_a}`). -/
def z12Ceps (ε C : ℝ) : ℝ := z12B ε C + C + 1

/-! ## 2. One trial -/

/-- Success probability `p = e^{−B′l}`. -/
def z12p (B : ℝ) (l : ℕ) : ℝ := Real.exp (-(B * l))

/-- `q = 1 − 2p`. -/
def z12q (B : ℝ) (l : ℕ) : ℝ := 1 - 2 * z12p B l

/-- Truncation degree `K = m + ⌈p^{−4}⌉` (`m = |J_a|`); the grid has `2K + 1` points. -/
def z12K (B : ℝ) (l m : ℕ) : ℕ := m + ⌈(z12p B l)⁻¹ ^ 4⌉₊

/-- The Poisson kernel truncated at degree `K`: `1 + 2Σ_{n=1}^K q^n cos(nv)` (density relative to
the uniform law; the untruncated series is `P_q(e^{iv}) = (1−q²)/|1−qe^{iv}|²`). -/
def z12Dens (q : ℝ) (K : ℕ) (v : ℝ) : ℝ :=
  1 + 2 * ∑ n ∈ Icc 1 K, q ^ n * Real.cos (n * v)

/-- The truncated Poisson law `π_k` on the grid of `(2K+1)`-th roots of unity:
`π_k = z12Dens q K (2πk/(2K+1)) / (2K+1)`. -/
def z12Pi (q : ℝ) (K : ℕ) (k : Fin (2 * K + 1)) : ℝ :=
  z12Dens q K (2 * Real.pi * (k : ℕ) / (2 * K + 1)) / ((2 * K + 1 : ℕ) : ℝ)

/-- Outcomes of one trial: the success flag and the grid index of the phase `X`. -/
abbrev Out (K : ℕ) := Bool × Fin (2 * K + 1)

/-- **The trial law**: `P(succ, X = ω^k) = p/N`, `P(fail, X = ω^k) = π_k − p/N`, `N = 2K+1`. -/
def z12Wt (p q : ℝ) (K : ℕ) (o : Out K) : ℝ :=
  if o.1 then p / ((2 * K + 1 : ℕ) : ℝ) else z12Pi q K o.2 - p / ((2 * K + 1 : ℕ) : ℝ)

/-- The phase `X = ω^k` (`ζ` on success, `η` on failure). -/
def z12X {K : ℕ} (o : Out K) : ℂ := AH.circPt (2 * K + 1) o.2

/-- **Emission factor** at a selected label (`shortening.md:154`: "multiply by `ζu_{aj}/q` on
success, `η/q` otherwise"): `X · (succ ? u : 1) / q`. -/
def z12Emit {K : ℕ} (q : ℝ) (u : ℂ) (o : Out K) : ℂ :=
  z12X o * (if o.1 then u else 1) / (q : ℂ)

/-- **Read factor** (`shortening.md:155–157`: "The read multiplies by
`(1_success/p_a) Σ_{h=0}^{|J_a|} q^h ζ̄^h`"); `m = |J_a|`. -/
def z12Read {K : ℕ} (p q : ℝ) (m : ℕ) (o : Out K) : ℂ :=
  (if o.1 then (1 : ℂ) else 0) / (p : ℂ) *
    ∑ h ∈ range (m + 1), (q : ℂ) ^ h * (starRingEnd ℂ) (z12X o) ^ h

/-! ## 3. All trials: the product law and the phase product -/

section Config

variable {A L : Type*} [Fintype A] [DecidableEq A] [DecidableEq L]

/-- Truncation degree of the trial at the possible read `a` (`J` receptive sets, `ℓ` charges). -/
def Ka (B : ℝ) (J : A → Finset L) (ℓ : A → ℕ) (a : A) : ℕ := z12K B (ℓ a) (J a).card

/-- The outcome space of all trials: one independent trial at each possible read. -/
abbrev Omega (B : ℝ) (J : A → Finset L) (ℓ : A → ℕ) := ∀ a : A, Out (Ka B J ℓ a)

/-- **The product law** of the independent trials ("an independent trial at each possible `a`"). It
depends only on `B′`, the receptive sets and the charges — not on `u`, `D` or the read family `R`. -/
def law (B : ℝ) (J : A → Finset L) (ℓ : A → ℕ) (ω : Omega B J ℓ) : ℝ :=
  ∏ a, z12Wt (z12p B (ℓ a)) (z12q B (ℓ a)) (Ka B J ℓ a) (ω a)

/-- Expectation under the product law (complex values, real weights). -/
def expect (B : ℝ) (J : A → Finset L) (ℓ : A → ℕ) (F : Omega B J ℓ → ℂ) : ℂ :=
  ∑ ω, (law B J ℓ ω : ℂ) * F ω

/-- The emissions: at each possible read `a` and each actual emitting label `j ∈ D ∩ J_a`. -/
def emitProd (B : ℝ) (J : A → Finset L) (ℓ : A → ℕ) (u : A → L → ℂ) (D : Finset L)
    (ω : Omega B J ℓ) : ℂ :=
  ∏ a, ∏ j ∈ D ∩ J a, z12Emit (z12q B (ℓ a)) (u a j) (ω a)

/-- The read factors of a family `R` of distinct reads. -/
def readProd (B : ℝ) (J : A → Finset L) (ℓ : A → ℕ) (R : Finset A) (ω : Omega B J ℓ) : ℂ :=
  ∏ a ∈ R, z12Read (z12p B (ℓ a)) (z12q B (ℓ a)) (J a).card (ω a)

/-- **The phase product** of (Z12): all emissions times all read factors. -/
def phaseProd (B : ℝ) (J : A → Finset L) (ℓ : A → ℕ) (u : A → L → ℂ) (D : Finset L)
    (R : Finset A) (ω : Omega B J ℓ) : ℂ :=
  emitProd B J ℓ u D ω * readProd B J ℓ R ω

end Config

end CritFPTAS.SC.Z12
