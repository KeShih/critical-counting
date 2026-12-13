import CriticalCounting.HardCore.Geometry.Defs

/-!
# The probabilistic statements of Appendix C.2 (Props)

Paper, Appendix C.2. This file states, as Props over the objects of `Geometry/Defs.lean`, the
claims of Appendix C.2 that concern the law of the bare run. Every Prop is **uniform over
graphs**: its constants are chosen first and may depend only on `d` (and on the fixed error
exponent `A` where the paper says so), then the claim is required for every finite simple graph of
maximum degree `≤ d + 1`. Probabilities are those of the bare run (`runProb`, `runExp`, a genuine
probability by `stopW_total`), from every live initial state `q₀ ∈ SP G` ("from every start").

* `AdditiveScoreClaim d`: "`E Σ_{t<b∗} c_j(X_t) ≤ C` from every start".
* `SpineScoreClaim d`: "For the visited simple spine `R`, `E Σ_{z : dist(z,R) ≤ r} c(z) ≤
  C d^r log(2n)`".
* `BSumClaim d`: "the expected `B`-sum along any run is `O(log⁴(2n))`. The same holds for sums over
  closed neighborhoods" (stated for the closed-neighbourhood sums, the form used in (G2)).
* `G2TailClaim d`: the probability half of (G2),
  `Pr[Σ_{t<b∗} Σ_{z∈N[X_t]} B(z) > C A L log⁴(2n)] ≤ e^{−AL}` for `L ≥ 2 + log(n + 2)`, `A ≥ 1`.
* `G4Claim d`: (G4) together with the Green profile bound that accompanies it: for every `A ≥ 1`
  there is `κ` with, for `P = L^κ` and `b0 = ⌈C_d L⌉`, off probability `e^{−AL}`:
  `sup_y Σ_i G(y, N_i) ≤ P` and, for all dyadic `r ≤ 4n`,
  `Σ_{|i−j|>b0} Σ_{u∈N_i, v∈N_j} G_{≤4r}(u, v) ≤ P r`.

`G2Det.lean` and `G5.lean` prove the deterministic parts of (G2) and (G5); no deterministic part
of (G4) is formalized in this directory (see `Walk/PreSlot.lean` for the probabilistic half, which
assumes the stripping comparison). `Score.lean` proves consequences of the additive score claim.

## Deviations

* "Dist" is the graph distance, expressed as: a simple path of length `≤ r` joins the two sites.
* The word of (G4) is the bare run's final simple word (the paper's "live simple word"); its
  positions `x_0, …, x_m` are `word q₀ l`.
* `j0` is "dyadic above `C_d log(2n)`": the Props allow every dyadic `j0 = 2^{k0} ≥ C_j log(2n)`
  (the claims only improve when `j0` grows, `B` decreasing in `j0`).

Integration notes (review, 2026-12-13). (1) Pointers: no `Geometry/Run.lean` or `Geometry/G4Det.lean` exists. The run-form ⇒ Green-form step (`AdditiveScoreRun G d C → AdditiveScore G d ((d+1)/d·C)`, from the loose start [x]) is not formalized, so `green_cs_le` depends on the Green-form Prop `AdditiveScore` and not yet on `AdditiveScoreClaim`. No deterministic part of (G4) is formalized. (2) The probabilistic Props (`AdditiveScoreClaim`, `SpineScoreClaim`, `BSumClaim`, `G2TailClaim`, `G4Claim`) are intended only for d ≥ 2 (Δ ≥ 3). For d = 1, `AdditiveScoreClaim` is false: on the n-cycle, E Σ c_j = n. (3) `G2TailClaim` uses the threshold C·A·L·log⁴(2n), with one constant C chosen before A. The paper's (G2) has C_A·L·log⁴(2n) with C_A depending on A, so the Lean Prop is a strengthening. The paper's restart argument is expected to give linear dependence on A, but this is a deviation. (4) The constant Cj is an upper bound (2^{k0} ≤ Cj log 2n) in `G2_det` and a lower bound in `BSumClaim`/`G2TailClaim`. To compose them, take k0 to be the least dyadic above the tail constant, which needs the upper constant max(2Cj, 4/log 2) and k0 ≥ 2. (5) The paper already writes the binomial moment E binom(V,k), so `G2Det` does not deviate from it there; the "E V^k" reading came from pdftotext. (6) `G4Claim` includes the Green-profile conjunct. In the paper this conjunct follows from (G2) both halves plus profile ≤ (d+2)·G(y, ∪N_i) for simple words. (7) The closing clause of (G5), used in D.2 (if G(y,N_J) ≥ a > 4ε0 then G_{≤R}(y,N_J) ≥ a/2 with R = ⌈4(2b0+1)(d+2)C_pt/a⌉), is not yet formalized. On integration, `G2TailClaimPaper` (threshold `C_A·L·log⁴(2n)` with `C_A` depending on `A`, the paper's form) was added, with `G2TailClaim.toPaper : G2TailClaim d → G2TailClaimPaper d`.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset Real

namespace CriticalCounting.HardCore.Geometry

open CriticalCounting.HardCore.Walk

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
  (d : ℕ)

/-! ### Word functionals -/

/-- `N_i = N[x_i]` for the `i`-th position of a word (empty past its end). -/
def nbAt (w : List V) (i : ℕ) : Finset V := (w[i]?).elim ∅ (nbhd G)

/-- The Green profile `Σ_i G(y, N_i)` of a word. -/
def profile (w : List V) (y : V) : ℝ := ∑ i ∈ range w.length, greenN G d y (nbAt G w i)

/-- The distant-pair sum `Σ_{|i−j|>b0} Σ_{u∈N_i, v∈N_j} G_{≤R}(u, v)` of a word. -/
def pairSum (b0 R : ℕ) (w : List V) : ℝ :=
  ∑ i ∈ range w.length, ∑ j ∈ range w.length,
    if b0 < i - j ∨ b0 < j - i then
      ∑ u ∈ nbAt G w i, ∑ v ∈ nbAt G w j, greenLe G d R u v else 0

/-- The `B`-sum `Σ_t Σ_{z∈N[X_t]} B(z)` along a word. -/
def bsum (k0 : ℕ) (w : List V) : ℝ := (w.map fun v => ∑ z ∈ nbhd G v, Bsc G d k0 z).sum

/-- The sites within distance `r` of a word (joined to it by a simple path of length `≤ r`). -/
def ballW (r : ℕ) (w : List V) : Finset V :=
  univ.filter fun z => ∃ v ∈ w, ∃ l ∈ SP G, l.getLast? = some v ∧ l.head? = some z ∧
    l.length ≤ r + 1

/-- `E[F(final word)]` for the bare run from `q₀`. -/
def runExp (q₀ : List V) (F : List V → ℝ) : ℝ :=
  ∑ t ∈ range (Fintype.card V), ∑ l ∈ ext G t q₀, stopW G d q₀ l * F l

/-! ### The claims -/

/-- **The additive score claim** (run form, per graph): `E Σ_{t<b∗} c_j(X_t) ≤ C` from every
live state and for every `j`. -/
def AdditiveScoreRun (C : ℝ) : Prop :=
  ∀ q₀ ∈ SP G, ∀ j : ℕ, runSum G d q₀ (cj G d j) ≤ C

/-- **The additive score claim**, uniform over graphs of maximum degree `≤ d + 1`. -/
def AdditiveScoreClaim (d : ℕ) : Prop :=
  ∃ C : ℝ, ∀ (W : Type) [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj],
    (∀ v, H.degree v ≤ d + 1) → AdditiveScoreRun H d C

/-- **The visited-spine score**: `E Σ_{z : dist(z, R) ≤ r} c(z) ≤ C d^r log(2n)`. -/
def SpineScoreClaim (d : ℕ) : Prop :=
  ∃ C : ℝ, ∀ (W : Type) [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj],
    (∀ v, H.degree v ≤ d + 1) → ∀ q₀ ∈ SP H, ∀ r : ℕ,
      runExp H d q₀ (fun l => ∑ z ∈ ballW H r (word q₀ l), cs H d z) ≤
        C * (d : ℝ) ^ r * log (2 * Fintype.card W)

/-- **Expected `B`-sums**: for `j0 = 2^{k0} ≥ C_j log(2n)`,
`E Σ_{t<b∗} Σ_{z∈N[X_t]} B(z) ≤ C log⁴(2n)` from every live state. -/
def BSumClaim (d : ℕ) : Prop :=
  ∃ Cj C : ℝ, 0 < Cj ∧ ∀ (W : Type) [Fintype W] [DecidableEq W] (H : SimpleGraph W)
    [DecidableRel H.Adj], (∀ v, H.degree v ≤ d + 1) →
    ∀ k0 : ℕ, Cj * log (2 * Fintype.card W) ≤ 2 ^ k0 →
    ∀ q₀ ∈ SP H, runExp H d q₀ (fun l => bsum H d k0 (word q₀ l)) ≤
      C * log (2 * Fintype.card W) ^ 4

/-- **(G2), probability half**: for `j0 = 2^{k0} ≥ C_j log(2n)`, `A ≥ 1`, `L ≥ 2 + log(n+2)`,
`Pr[Σ_{t<b∗} Σ_{z∈N[X_t]} B(z) > C A L log⁴(2n)] ≤ e^{−AL}` from every live state. -/
def G2TailClaim (d : ℕ) : Prop :=
  ∃ Cj C : ℝ, 0 < Cj ∧ ∀ (W : Type) [Fintype W] [DecidableEq W] (H : SimpleGraph W)
    [DecidableRel H.Adj], (∀ v, H.degree v ≤ d + 1) →
    ∀ k0 : ℕ, Cj * log (2 * Fintype.card W) ≤ 2 ^ k0 →
    ∀ A L : ℝ, 1 ≤ A → 2 + log (Fintype.card W + 2) ≤ L →
    ∀ q₀ ∈ SP H, runProb H d q₀
      (fun l => C * A * L * log (2 * Fintype.card W) ^ 4 < bsum H d k0 (word q₀ l)) ≤
      exp (-(A * L))

/-- **(G2), probability half, in the paper's form**: the threshold constant `C_A` may depend on
`A` (paper, Appendix C.2: `C_A L log⁴(2n)`). `G2TailClaim`, with one constant `C` and threshold
`C·A·L·log⁴(2n)`, is a strengthening; `G2TailClaim.toPaper` derives this form from it. -/
def G2TailClaimPaper (d : ℕ) : Prop :=
  ∃ Cj : ℝ, 0 < Cj ∧ ∀ A : ℝ, 1 ≤ A → ∃ CA : ℝ, ∀ (W : Type) [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj], (∀ v, H.degree v ≤ d + 1) →
    ∀ k0 : ℕ, Cj * log (2 * Fintype.card W) ≤ 2 ^ k0 →
    ∀ L : ℝ, 2 + log (Fintype.card W + 2) ≤ L →
    ∀ q₀ ∈ SP H, runProb H d q₀
      (fun l => CA * L * log (2 * Fintype.card W) ^ 4 < bsum H d k0 (word q₀ l)) ≤
      exp (-(A * L))

/-- The strengthened (G2) tail implies the paper's form (take `C_A = C·A`). -/
theorem G2TailClaim.toPaper {d : ℕ} (h : G2TailClaim d) : G2TailClaimPaper d := by
  obtain ⟨Cj, C, hCj, hC⟩ := h
  exact ⟨Cj, hCj, fun A hA => ⟨C * A, fun W _ _ H _ hdeg k0 hk0 L hL q₀ hq₀ =>
    hC W H hdeg k0 hk0 A L hA hL q₀ hq₀⟩⟩

/-- **(G4)** with its Green profile: there is `C_b` such that for every `A ≥ 1` some exponent
`κ` works: with `b0 = ⌈C_b L⌉`, `P = L^κ`, off probability `e^{−AL}` the final word has
`sup_y Σ_i G(y, N_i) ≤ P` and `Σ_{|i−j|>b0} Σ_{u∈N_i, v∈N_j} G_{≤4r}(u, v) ≤ P r` for every dyadic
`r ≤ 4n` (`r = 2^k`; `k < n + 3` is automatic). -/
def G4Claim (d : ℕ) : Prop :=
  open Classical in
  ∃ Cb : ℝ, 0 < Cb ∧ ∀ A : ℝ, 1 ≤ A → ∃ κ : ℕ, ∀ (W : Type) [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj], (∀ v, H.degree v ≤ d + 1) →
    ∀ L : ℝ, 2 + log (Fintype.card W + 2) ≤ L →
    ∀ q₀ ∈ SP H, runProb H d q₀
      (fun l => (∃ y, L ^ κ < profile H d (word q₀ l) y) ∨
        ∃ k ∈ range (Fintype.card W + 3), 2 ^ k ≤ 4 * Fintype.card W ∧
          L ^ κ * 2 ^ k < pairSum H d ⌈Cb * L⌉₊ (4 * 2 ^ k) (word q₀ l)) ≤
      exp (-(A * L))

end CriticalCounting.HardCore.Geometry
