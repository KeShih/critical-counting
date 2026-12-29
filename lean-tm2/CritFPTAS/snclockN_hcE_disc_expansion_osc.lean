import CritFPTAS.SCClockAPI

/-!
# snclock node `hcE_disc_expansion_osc` (DISCOUNT1, oscillation form)

Spin-core shared node CLOCK-DISCRETE, v1 statement-review addition [5a] (design log
`reports/SCCLOCK-design.md` §§9–10). Node-file convention of §10.2: namespace
`CritFPTAS.SCClock.N`, main theorem `N.hcE_disc_expansion_osc` with the frozen binders and
conclusion of `SCClockNodes.lean` l. 102 copied verbatim (no `may_assume` entries, so no `H_`
hypotheses); `N.hcE_disc_expansion_osc_proof` is the same statement under the name requested by the
round-1 task. Helpers are prefixed `hcE_disc_expansion_osc_`.

Proof: the affine reduction to the `[0,1]` case `hcE_disc_expansion` (`SCClockHC`). With
`d = hi − lo ≥ 0` (from `hf` at the empty set) and `g J = (f J − lo)/d` on `indepSets G T`, `0`
elsewhere (`g = 0` when `d = 0`, Lean's `x / 0 = 0`), `g` takes values in `[0,1]` everywhere and
`f = lo + d·g` on `indepSets G T`. The expectation depends only on these values, so
`E f = lo + d·E g` at the activities `b` and `disc b C ε` (both nonnegative), and
`Cov(f, σ_z) = d·Cov(g, σ_z)` (the constant part cancels because `E 1 = 1`, `hcE_const`). The
left-hand side of the claim is therefore `d` times the one of `hcE_disc_expansion` for `g`.

Reuse: `hcE_disc_expansion`, `hcE_const`, `Zw_pos` (via `hcE_const`), `empty_mem_indepSets`,
`hcE`, `hcCov`, `disc`, `occ` (all `SCClockHC`).
-/

set_option linter.unusedSectionVars false

namespace CritFPTAS.SCClock.N

open Finset CritFPTAS.SCClock

section HC

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Helper: the hard-core expectation on `G[T]` only sees the values of `f` on `indepSets G T`. -/
theorem hcE_disc_expansion_osc_congr_fun (b : V → ℝ) (T : Finset V) {f f' : Finset V → ℝ}
    (h : ∀ J ∈ indepSets G T, f J = f' J) : hcE G b T f = hcE G b T f' := by
  unfold hcE
  congr 1
  exact sum_congr rfl fun J hJ => by rw [h J hJ]

/-- Helper: linearity of the hard-core expectation (any activities). -/
theorem hcE_disc_expansion_osc_lin (b : V → ℝ) (T : Finset V) (c d : ℝ) (u₁ u₂ : Finset V → ℝ) :
    hcE G b T (fun J => c * u₁ J + d * u₂ J) = c * hcE G b T u₁ + d * hcE G b T u₂ := by
  unfold hcE
  rw [show ∑ J ∈ indepSets G T, (∏ v ∈ J, b v) * (c * u₁ J + d * u₂ J) =
      c * ∑ J ∈ indepSets G T, (∏ v ∈ J, b v) * u₁ J +
        d * ∑ J ∈ indepSets G T, (∏ v ∈ J, b v) * u₂ J by
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun J _ => by ring]
  rw [add_div, mul_div_assoc, mul_div_assoc]

/-- Helper: the affine identity `E(c + d·g) = c + d·E g` for nonnegative activities. -/
theorem hcE_disc_expansion_osc_affine {b : V → ℝ} (hb : ∀ v, 0 ≤ b v) (T : Finset V) (c d : ℝ)
    (g : Finset V → ℝ) : hcE G b T (fun J => c + d * g J) = c + d * hcE G b T g := by
  have h := hcE_disc_expansion_osc_lin (G := G) b T c d (fun _ => 1) g
  simp only [mul_one] at h
  rw [h, hcE_const hb T 1, mul_one]

/-- **DISCOUNT1, oscillation form** (node-file form; frozen statement of `SCClockNodes.lean`
l. 102, verbatim). For `f` with values in `[lo, hi]` on the independent sets of `G[T]`:
`|ΔE f + ε ∑_{z ∈ C} Cov(f, σ_z)| ≤ 4 |T| (∑_{z ∈ C} P(σ_z = 1)) ε² (hi − lo)`.

Source: `clocks.md` §6.1, "Between announcements the relative derivative is `-∑_z p_z^v U_v(z)`";
`observations.md` §3 (test function `exp(⟨h, X⟩)`); review item 5a. -/
theorem hcE_disc_expansion_osc {b : V → ℝ} (hb : ∀ v, 0 ≤ b v) (T C : Finset V)
    (f : Finset V → ℝ) {lo hi : ℝ} (hf : ∀ J ∈ indepSets G T, lo ≤ f J ∧ f J ≤ hi) {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hεn : 2 * (T.card : ℝ) * ε ≤ 1) :
    |hcE G (disc b C ε) T f - hcE G b T f + ε * ∑ z ∈ C, hcCov G b T f (occ z)| ≤
      4 * (T.card : ℝ) * (∑ z ∈ C, hcOcc G b T z) * ε ^ 2 * (hi - lo) := by
  have hlohi : lo ≤ hi := by
    have := hf ∅ (empty_mem_indepSets T)
    linarith [this.1, this.2]
  set d := hi - lo with hd
  have hd0 : 0 ≤ d := by linarith
  set g : Finset V → ℝ := fun J => if J ∈ indepSets G T then (f J - lo) / d else 0 with hg
  have hg01 : ∀ J, 0 ≤ g J ∧ g J ≤ 1 := by
    intro J
    simp only [hg]
    split_ifs with hJ
    · rcases hd0.eq_or_lt with h0 | hpos
      · rw [← h0, div_zero]
        exact ⟨le_refl 0, zero_le_one⟩
      · have := hf J hJ
        refine ⟨div_nonneg (by linarith) hpos.le, ?_⟩
        rw [div_le_one hpos]
        linarith
    · exact ⟨le_refl 0, zero_le_one⟩
  have hfg : ∀ J ∈ indepSets G T, f J = lo + d * g J := by
    intro J hJ
    simp only [hg, if_pos hJ]
    have := hf J hJ
    rcases hd0.eq_or_lt with h0 | hpos
    · rw [← h0, zero_mul, add_zero]
      linarith
    · field_simp
      ring
  have hbd : ∀ v, 0 ≤ disc b C ε v := by
    intro v
    unfold disc
    split_ifs
    · exact mul_nonneg (hb v) (by linarith)
    · exact hb v
  have hE1 : hcE G (disc b C ε) T f = lo + d * hcE G (disc b C ε) T g := by
    rw [hcE_disc_expansion_osc_congr_fun (disc b C ε) T hfg]
    exact hcE_disc_expansion_osc_affine hbd T lo d g
  have hE0 : hcE G b T f = lo + d * hcE G b T g := by
    rw [hcE_disc_expansion_osc_congr_fun b T hfg]
    exact hcE_disc_expansion_osc_affine hb T lo d g
  have hCov : ∀ z, hcCov G b T f (occ z) = d * hcCov G b T g (occ z) := by
    intro z
    unfold hcCov
    rw [hE0, hcE_disc_expansion_osc_congr_fun (G := G) (f := fun J => f J * occ z J)
      (f' := fun J => lo * occ z J + d * (g J * occ z J)) b T
      (fun J hJ => by rw [hfg J hJ]; ring), hcE_disc_expansion_osc_lin]
    ring
  have key := hcE_disc_expansion (G := G) hb T C g hg01 hε0 hεn
  have hX : hcE G (disc b C ε) T f - hcE G b T f + ε * ∑ z ∈ C, hcCov G b T f (occ z) =
      d * (hcE G (disc b C ε) T g - hcE G b T g + ε * ∑ z ∈ C, hcCov G b T g (occ z)) := by
    rw [hE1, hE0]
    simp only [hCov]
    rw [← mul_sum]
    ring
  rw [hX, abs_mul, abs_of_nonneg hd0]
  calc d * |hcE G (disc b C ε) T g - hcE G b T g + ε * ∑ z ∈ C, hcCov G b T g (occ z)|
      ≤ d * (4 * (T.card : ℝ) * (∑ z ∈ C, hcOcc G b T z) * ε ^ 2) :=
        mul_le_mul_of_nonneg_left key hd0
    _ = 4 * (T.card : ℝ) * (∑ z ∈ C, hcOcc G b T z) * ε ^ 2 * d := by ring

/-- **DISCOUNT1, oscillation form** under the name requested by the round-1 task; the type is the
frozen statement of `SCClockNodes.lean` l. 102, verbatim.

Source: `clocks.md` §6.1, "Between announcements the relative derivative is `-∑_z p_z^v U_v(z)`";
`observations.md` §3 (test function `exp(⟨h, X⟩)`); review item 5a. -/
theorem hcE_disc_expansion_osc_proof {b : V → ℝ} (hb : ∀ v, 0 ≤ b v) (T C : Finset V)
    (f : Finset V → ℝ) {lo hi : ℝ} (hf : ∀ J ∈ indepSets G T, lo ≤ f J ∧ f J ≤ hi) {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hεn : 2 * (T.card : ℝ) * ε ≤ 1) :
    |hcE G (disc b C ε) T f - hcE G b T f + ε * ∑ z ∈ C, hcCov G b T f (occ z)| ≤
      4 * (T.card : ℝ) * (∑ z ∈ C, hcOcc G b T z) * ε ^ 2 * (hi - lo) :=
  hcE_disc_expansion_osc hb T C f hf hε0 hε1 hεn

end HC

end CritFPTAS.SCClock.N
