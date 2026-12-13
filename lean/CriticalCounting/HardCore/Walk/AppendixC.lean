import CriticalCounting.HardCore.Walk.BareScoreClaims
import CriticalCounting.HardCore.Walk.G2Profile
import CriticalCounting.HardCore.Geometry.StoppedG5

/-!
# Appendix C: the run-geometry claims (G1)–(G5), with no hypothesis beyond `d ≥ 2`

This module only composes results proved elsewhere. Constants depend only on `d` (and, where the
paper says so, on the error exponent `A`). Every claim is uniform over all finite simple graphs
of maximum degree `≤ d + 1`.

* (G1): `Visits.G1_unconditional` (`Walk/Visits/G1.lean`).
* (G3): `Geometry.G3_conv_cap`, `Geometry.G3_nbhd` (deterministic; `Geometry/G3.lean`).
* The score claims of C.2 (additive score, spine score, `B`-sum, (G2) tail):
  `bare_score_claims` (`Walk/BareScoreClaims.lean`, Dot handoff). The deterministic half of (G2)
  is `Geometry.G2_det`.
* (G4) with its Green profile: `PreSlot.G4_of_green` (`Walk/G2Profile.lean`, Dot handoff),
  applied to the two uniform Green bounds of `G1_unconditional`.
* (G5) on stopped words: `Geometry.stopped_windows_of_G4` (`Geometry/StoppedG5.lean`, Dot handoff)
  turns `G4Claim` into one exceptional event, of probability `≤ e^{−AL}`, outside which every
  prefix of the final word passes the profile and dyadic lag tests and admits, for every `ε > 0`,
  a short-window partition of explicit polynomial size.

* (G3) and the deterministic half of (G2), with the row bubble discharged by (G1):
  `appendixC_G3`, `appendixC_G2_det`.

The closing "consequently" clause of (G5) (if `G(y, N_J) ≥ a > 4ε₀` then
`G_{≤C(2b₀+1)/a}(y, N_J) ≥ a/2`), which D.2 uses, is proved in a stronger form in
`Geometry/G5Capture.lean` (`SmallCell.capture`, `capture_indexed`), together with the one-step D.2
next-crossing bound (`SmallCell.restart`). Not covered here: the D.2 stage iteration, the
pre-crossing hit bound, charts/(H1)/(H1b), and the transfer from these bare-run statements to runs
with prior erasures and truncation used in D.2, D.3 and E (a coupling on the consumer side).
`G2TailClaim` is the strengthened `C·A·L` form; the paper's `C_A` form is `G2TailClaim.toPaper`.
The Lean statements allow `L ≥ 2 + log(n + 2)` and every live start in `SP G`. Nothing here is a
running-time statement.
-/

namespace CriticalCounting.HardCore.Walk

open Finset

/-- **Appendix C.2, all probabilistic claims, unconditional for `d ≥ 2`**: the additive score
claim, the spine score claim, the `B`-sum claim, the (G2) tail (in the strengthened form
`C·A·L·log⁴(2n)`), and (G4) with its Green profile. -/
theorem appendixC_claims {d : ℕ} (hd : 2 ≤ d) :
    Geometry.AdditiveScoreClaim d ∧ Geometry.SpineScoreClaim d ∧ Geometry.BSumClaim d ∧
      Geometry.G2TailClaim d ∧ Geometry.G4Claim d := by
  obtain ⟨h1, h2, h3, h4⟩ := bare_score_claims hd
  refine ⟨h1, h2, h3, h4, ?_⟩
  let C := 3 * Real.exp 12 * (1 + 2 / (1 / (16 * (4 * (d : ℝ) + 5))))
  have hH : 0 ≤ g1Const d C 242 := by unfold g1Const; positivity
  exact PreSlot.G4_of_green hd hH (K := 2 * C ^ 2 * ((d : ℝ) + 2))
    (fun W _ _ G _ hdeg => (Visits.G1_unconditional hd hdeg).2)

/-- **(G5) on stopped words, unconditional for `d ≥ 2`**: `stopped_windows_of_G4` applied to
`appendixC_claims`. -/
theorem appendixC_windows {d : ℕ} (hd : 2 ≤ d) :
    ∃ Cb H B : ℝ, 0 < Cb ∧ 0 < H ∧ 0 < B ∧
    ∀ A : ℝ, 1 ≤ A → ∃ κ : ℕ, ∀ (W : Type) [Fintype W] [DecidableEq W]
      (G : SimpleGraph W) [DecidableRel G.Adj], (∀ v, G.degree v ≤ d + 1) →
      ∀ L : ℝ, 2 + Real.log (Fintype.card W + 2) ≤ L →
      ∀ q ∈ Geometry.SP G, ∃ (E : List W → Prop) (dec : DecidablePred E),
        @Geometry.runProb W _ _ G _ d q E dec ≤ Real.exp (-(A * L)) ∧
        ∀ l, ¬E l → ∀ m, Geometry.WindowReady G d ⌈Cb * L⌉₊ H
          (B * Real.log (2 * Fintype.card W)) (L ^ κ) ((Geometry.word q l).take m) :=
  Geometry.stopped_windows_of_G4 hd (appendixC_claims hd).2.2.2.2

section Deterministic

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}

/-- The (G1) bubble constant `K_d = 2·(3e¹²(1 + 32(4d+5)))²·(d+2)` of `G1_unconditional`. -/
noncomputable def bubbleConst (d : ℕ) : ℝ :=
  2 * (3 * Real.exp 12 * (1 + 2 / (1 / (16 * (4 * (d : ℝ) + 5))))) ^ 2 * ((d : ℝ) + 2)

/-- **(G3), both convolution bounds, with the row bubble discharged** by (G1):
`Σ_w G(x,w) G_{≤r}(w,z) ≤ (r+1)·K_d log(2n)·G(x,z)` and
`Σ_w G_{≤r}(x,w) G_{≤r}(w,z) ≤ (r+1)·K_d log(2n)·G_{≤2r}(x,z)`, for every graph of maximum degree
`≤ d + 1`, `d ≥ 2`. The neighbour shift `Geometry.G3_nbhd` needs no bubble. -/
theorem appendixC_G3 (hd : 2 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) (r : ℕ) (x z : V) :
    ∑ w, green G d x w * Geometry.greenLe G d r w z ≤
        (r + 1) * (bubbleConst d * Real.log (2 * Fintype.card V)) * green G d x z ∧
      ∑ w, Geometry.greenLe G d r x w * Geometry.greenLe G d r w z ≤
        (r + 1) * (bubbleConst d * Real.log (2 * Fintype.card V)) *
          Geometry.greenLe G d (2 * r) x z :=
  ⟨Geometry.G3_conv (fun u => (Visits.G1_unconditional hd hdeg).2.2 u) r x z,
    Geometry.G3_conv_cap (fun u => (Visits.G1_unconditional hd hdeg).2.2 u) r x z⟩

/-- **(G2), deterministic half, with the row bubble discharged** by (G1): for every dyadic
`j0 = 2^{k0}` with `k0 ≥ 2` and `j0 ≤ Cj log(2n)`, every set `D` and vertex `y`,
`G(y, D) ≤ C·(log(2n) + B_{j0}(D))·log(2n)`, with `C` depending only on `d` and `Cj`. The tail half
(`G2TailClaim`, in `appendixC_claims`, proved with `Cj = 8`) holds for every `k0` with
`8 log(2n) ≤ 2^{k0}`. `PreSlot.profile_of_G2` composes the two halves at one common `k0 ≥ 2` with
`8 log(2n) ≤ 2^{k0} ≤ 32 log(2n)` (its private lemma `choose_scale`); that combined statement is not
exported separately. -/
theorem appendixC_G2_det (hd : 2 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) {k0 : ℕ} (hk0 : 2 ≤ k0)
    {Cj : ℝ} (hCj : 0 ≤ Cj) (hj0 : ((2 ^ k0 : ℕ) : ℝ) ≤ Cj * Real.log (2 * Fintype.card V))
    (D : Finset V) (y : V) :
    Geometry.greenN G d y D ≤ (((d : ℝ) + 1) / d * (4 * (Cj * (((d : ℝ) + 1) / d) + 2) *
        (2 * Real.log (2 * √(bubbleConst d + 1)) + 1) + 4) + 4) *
      ((Real.log (2 * Fintype.card V) + Geometry.bD G d k0 D) * Real.log (2 * Fintype.card V)) :=
  Geometry.G2_det (by omega) hdeg hk0 hCj (by positivity) hj0
    (fun u => (Visits.G1_unconditional hd hdeg).2.2 u) D y

end Deterministic

end CriticalCounting.HardCore.Walk
