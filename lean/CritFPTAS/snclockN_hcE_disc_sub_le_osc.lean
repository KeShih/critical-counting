import CritFPTAS.SCClockAPI

/-!
# CLOCK-DISCRETE node `hcE_disc_sub_le_osc` (obligation `snclock`)

Proof of the frozen statement `CritFPTAS.SCClock.hcE_disc_sub_le_osc` (`SCClockNodes`, line 91):
**DISCOUNT0, oscillation form.** For `f` with values in `[lo, hi]` on the independent sets of `G[T]`,
discounting the activities on `C` by `1 − ε` moves `E f` by at most
`2ε (hi − lo) ∑_{z ∈ C} P(σ_z = 1)`.

Source (docstring of the frozen statement): `observations.md` §3 ("For a fixed `h` the conditional
exponential moment in `L_t(h)` is a martingale"; the test function is `exp(⟨h, X⟩)`, not
`[0,1]`-valued) with `G1-clocks.md` §6 item 5, "Each continuous drift identity … holds per step with
an `O_n(ε²)` remainder"; review item 5a.

Proof: an affine rescaling reduces to the `[0,1]` form `hcE_disc_sub_le` (`SCClockHC`). Put
`d = hi − lo ≥ 0` (from `hf` at `∅`) and `g J = (f J − lo)/d` on `indepSets G T`, `0` elsewhere;
then `g ∈ [0,1]` everywhere (for `d = 0` Lean's `x / 0 = 0` makes `g = 0`), and
`f = lo + d · g` on the independent sets, so for any nonnegative activities
`hcE b T f = lo + d · hcE b T g` (`hcE_affine`, below). The discounted activities `disc b C ε` are
nonnegative because `0 ≤ ε ≤ 1`.

Reused (exact names, all in `CritFPTAS.SCClock`, module `SCClockHC`): `hcE`, `Zw`, `Zw_pos`,
`disc`, `hcOcc`, `empty_mem_indepSets`, `hcE_disc_sub_le`. Mathlib: `Finset.sum_congr`,
`Finset.mul_sum`, `Finset.sum_add_distrib`, `div_nonneg`, `div_le_one_of_le₀`, `abs_mul`,
`abs_of_nonneg`.

No new definitions; no hypotheses beyond the frozen ones (`may_assume` is empty). Namespace
`CritFPTAS.SCClock.N`; the main theorem is `hcE_disc_sub_le_osc_proof`, and `hcE_disc_sub_le_osc`
(same statement) is the name used by the assembly plan (`SCCLOCK-design.md` §10.2, §10.4).
-/

namespace CritFPTAS.SCClock.N

open Finset CritFPTAS.SCClock

section HC

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

omit [DecidableEq V] in
/-- Affine rescaling of the hard-core expectation: if `f = c + d · g` on the independent sets of
`G[T]` and the activities are nonnegative, then `E f = c + d · E g`. -/
private theorem hcE_affine {b : V → ℝ} (hb : ∀ v, 0 ≤ b v) (T : Finset V)
    (f g : Finset V → ℝ) (c d : ℝ) (hfg : ∀ J ∈ indepSets G T, f J = c + d * g J) :
    hcE G b T f = c + d * hcE G b T g := by
  have hZ := (Zw_pos (G := G) hb T).ne'
  unfold hcE
  have h1 : ∑ J ∈ indepSets G T, (∏ v ∈ J, b v) * f J =
      ∑ J ∈ indepSets G T, (∏ v ∈ J, b v) * (c + d * g J) :=
    sum_congr rfl fun J hJ => by rw [hfg J hJ]
  have h2 : ∑ J ∈ indepSets G T, (∏ v ∈ J, b v) * (c + d * g J) =
      c * Zw G b T + d * ∑ J ∈ indepSets G T, (∏ v ∈ J, b v) * g J := by
    unfold Zw
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun J _ => by ring
  rw [h1, h2]
  field_simp

/-- **DISCOUNT0, oscillation form.** For `f` with values in `[lo, hi]` on the independent sets of
`G[T]`: discounting the activities on `C` by `1 − ε` moves `E f` by at most
`2ε (hi − lo) ∑_{z ∈ C} P(σ_z = 1)`.

Source: `observations.md` §3 ("For a fixed `h` the conditional exponential moment in `L_t(h)` is a
martingale"; the test function is `exp(⟨h, X⟩)`, not `[0,1]`-valued) with `G1-clocks.md` §6 item 5,
"Each continuous drift identity … holds per step with an `O_n(ε²)` remainder"; review item 5a.
The statement is verbatim the frozen `CritFPTAS.SCClock.hcE_disc_sub_le_osc`. -/
theorem hcE_disc_sub_le_osc_proof {b : V → ℝ} (hb : ∀ v, 0 ≤ b v) (T C : Finset V)
    (f : Finset V → ℝ) {lo hi : ℝ} (hf : ∀ J ∈ indepSets G T, lo ≤ f J ∧ f J ≤ hi) {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hεn : 2 * (T.card : ℝ) * ε ≤ 1) :
    |hcE G (disc b C ε) T f - hcE G b T f| ≤ 2 * ε * (hi - lo) * ∑ z ∈ C, hcOcc G b T z := by
  have hlohi : lo ≤ hi := by
    obtain ⟨h1, h2⟩ := hf ∅ (empty_mem_indepSets T)
    linarith
  have hbd : ∀ v, 0 ≤ disc b C ε v := by
    intro v
    unfold disc
    split_ifs
    · exact mul_nonneg (hb v) (by linarith)
    · exact hb v
  set d := hi - lo with hd
  have hd0 : 0 ≤ d := by rw [hd]; linarith
  set g : Finset V → ℝ := fun J => if J ∈ indepSets G T then (f J - lo) / d else 0 with hg
  have hg01 : ∀ J, 0 ≤ g J ∧ g J ≤ 1 := by
    intro J
    simp only [hg]
    split_ifs with hJ
    · obtain ⟨h1, h2⟩ := hf J hJ
      exact ⟨div_nonneg (by linarith) hd0, div_le_one_of_le₀ (by rw [hd]; linarith) hd0⟩
    · exact ⟨le_refl 0, zero_le_one⟩
  have hfg : ∀ J ∈ indepSets G T, f J = lo + d * g J := by
    intro J hJ
    simp only [hg, if_pos hJ]
    rcases eq_or_lt_of_le hd0 with h0 | hpos
    · obtain ⟨h1, h2⟩ := hf J hJ
      rw [← h0, zero_mul, add_zero]
      have : hi = lo := by linarith [hd]
      linarith
    · field_simp
      ring
  rw [hcE_affine hbd T f g lo d hfg, hcE_affine hb T f g lo d hfg,
    show lo + d * hcE G (disc b C ε) T g - (lo + d * hcE G b T g) =
      d * (hcE G (disc b C ε) T g - hcE G b T g) by ring,
    abs_mul, abs_of_nonneg hd0]
  have key := hcE_disc_sub_le (G := G) hb T C g hg01 hε0 hεn
  calc d * |hcE G (disc b C ε) T g - hcE G b T g|
      ≤ d * (2 * ε * ∑ z ∈ C, hcOcc G b T z) := mul_le_mul_of_nonneg_left key hd0
    _ = 2 * ε * d * ∑ z ∈ C, hcOcc G b T z := by ring

/-- The node under the name used by the assembly plan (`SCCLOCK-design.md` §10.2, §10.4); the
statement is verbatim the frozen `CritFPTAS.SCClock.hcE_disc_sub_le_osc`. -/
theorem hcE_disc_sub_le_osc {b : V → ℝ} (hb : ∀ v, 0 ≤ b v) (T C : Finset V)
    (f : Finset V → ℝ) {lo hi : ℝ} (hf : ∀ J ∈ indepSets G T, lo ≤ f J ∧ f J ≤ hi) {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hεn : 2 * (T.card : ℝ) * ε ≤ 1) :
    |hcE G (disc b C ε) T f - hcE G b T f| ≤ 2 * ε * (hi - lo) * ∑ z ∈ C, hcOcc G b T z :=
  hcE_disc_sub_le_osc_proof hb T C f hf hε0 hε1 hεn

end HC

end CritFPTAS.SCClock.N
