import CritFPTAS.AHBern
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Algebra.Order.Field.GeomSum

/-!
# SCAn / A20-fin: a finite law for the hidden pair `(X,Y)` of (A20)

Obligation `snan` (spin-core shared analysis nodes), node **A20-fin**.
Design log: `formalization/reports/SCAN-design.md` §A20.

## Source

`proof/cover.md` §3 (the arrow sum), (A20):

> At each tag use a fresh independent pair `X,Y` with moments
> `E X^m Y^n = 1 (m=0); 0 (m=1, n=0); (m+n-1)^{-m} (m≥1, m+n≥2)`.   (A20)

and the paragraph after it:

> One may take `|Y| ≤ e^ε, |X| ≤ C_ε` for any `ε>0`. For moduli `e^ε, C_ε` respectively, use
> angles `v,u`. Start with the Poisson density of parameter `e^{-ε}` in `v`, independent of `u`.
> Add to this density `2 Re Σ_{m≥1,n≥0} c_{mn} C_ε^{-m} e^{-εn} e^{-i(mu+nv)}` for `c_{mn}` from
> (A20). The positive lower bound of the starting density ensures positivity for large `C_ε`.

The consumer (`cover.md` §3, readout (R18), D6/RD2) uses the moments `E X^m Y^n` only for
`m` = the number of demands at a tag and `n` = the number of other declared sets containing it,
both bounded by the instance; it needs a law with **finitely many atoms** so that Φ, K-ID and K-BD
need no Bochner integrals (G8 S9; `APPROXHYP-design.md` F1).

## The target (frozen): `a20_fin`

`∀ ε > 0, ∃ C ≥ 1, ∀ M, ∃` a finitely supported probability law on the torus
`|X| = C, |Y| = e^ε` with `E X^m Y^n = c_{mn}` exactly for all `m, n ≤ M`.
Constants first: `C = C_ε` depends on `ε` only; the truncation degree `M` (the instance
multiplicity) comes after it (`SPINCORE-SIMPLIFIED.md` §4 X-4: "M depends on the instance; the
bounds do not").

## Route (convex-hull interface, `AHMoment.unifMom_mem_convexHull` pattern)

The interface node `a20_mem_convexHull` is witnessed by the exact grid law of the **truncated**
density. No Carathéodory or Tchakaloff argument is used, and no atom bound is claimed: the witness
has `(2·max(M, M₀(ε)) + 1)²` atoms, and no consumer needs an atom bound (design log §5 J1).

* `a20_mem_convexHull` (node A20-HULL): the moment vector `(c_{mn})_{m,n≤M}` lies in the convex hull
  of the torus moment curve `(x,y) ↦ (x^m y^n)_{m,n≤M}`, `|x| = C_ε`, `|y| = e^ε`.
* `a20_fin` follows by `mem_convexHull_iff_exists_fintype` (exactly as `AH.Moment.exists_pos_rule`).
* A20-HULL is proved here from two nodes, with explicit convex weights: the source density
  **truncated at degree `M`** (a trigonometric polynomial; `a20Dens`) is nonnegative for
  `C = a20C ε` and `M ≥ M₀(ε)` (node A20-POS, `a20Dens_nonneg`), and its values on the
  `(2M+1)×(2M+1)` grid of roots of unity are exact weights for all moments `m, n ≤ M`
  (node A20-GRID, `a20_grid_moments`; no aliasing, since the truncated density has degree `≤ M` in
  each angle). This never samples the continuous (A20) density (the refuted G8 S9 quadrature).
  The alternative proof of A20-HULL through the continuous law and `Convex.integral_mem` is
  recorded in the design log (route C); it changes no statement here.

## Status

* Definitions: sorry-free.
* **All proved** (no `sorry`; axioms `propext, Classical.choice, Quot.sound`): `a20Dens_nonneg`
  (A20-POS, via `poisson_trunc_ge`, `cpart_le`), `a20_grid_moments` (A20-GRID, via `expGrid*`,
  `prodSum`, main-line orthogonality), `a20_mem_convexHull` (A20-HULL), `a20_fin` (target).
* Statements identical to the frozen copy (`frozen-snapshots/snan/SCAnA20.lean`); only proved
  helpers were added.

Reused: `CritFPTAS.AH.circPt`, `AH.norm_circPt`, `AH.sum_circPt_inv_pow_mul_pow` and
`AH.sum_circPt_pow` (both `AHBern.lean`); Mathlib
`mem_convexHull_iff_exists_fintype`.
-/

namespace CritFPTAS.SCAn.A20

open Finset

/-! ### Definitions (sorry-free) -/

/-- **The (A20) moments** `c_{mn}` (`proof/cover.md` §3, (A20)): `1` if `m = 0`; `0` if `m = 1, n = 0`;
`(m+n-1)^{-m}` otherwise. -/
noncomputable def a20Mom (m n : ℕ) : ℝ :=
  if m = 0 then 1 else if m = 1 ∧ n = 0 then 0 else (((m + n - 1 : ℕ) : ℝ)⁻¹) ^ m

/-- The modulus `C_ε = 1 + 4(1+r)/(1-r)²`, `r = e^{-ε}` ("positivity for large `C_ε`",
`cover.md` §3; the explicit threshold is `SPINCORE-SIMPLIFIED.md` §4 X-4 with a factor 2 of slack). -/
noncomputable def a20C (ε : ℝ) : ℝ :=
  1 + 4 * (1 + Real.exp (-ε)) / (1 - Real.exp (-ε)) ^ 2

/-- **The source density truncated at degree `M`** (`cover.md` §3: "the Poisson density of parameter
`e^{-ε}` in `v` … Add to this density `2 Re Σ_{m≥1,n≥0} c_{mn} C^{-m} e^{-εn} e^{-i(mu+nv)}`"),
both series cut at `M`, written with cosines (all `c_{mn}` are real):
`1 + 2 Σ_{n=1}^M r^n cos(nv) + 2 Σ_{m=1}^M Σ_{n=0}^M c_{mn} C^{-m} r^n cos(mu+nv)`, `r = e^{-ε}`.
It is a density with respect to the normalized Haar measure of the torus of angles `(u,v)`. -/
noncomputable def a20Dens (ε C : ℝ) (M : ℕ) (u v : ℝ) : ℝ :=
  1 + 2 * ∑ n ∈ Icc 1 M, Real.exp (-ε) ^ n * Real.cos (n * v)
    + 2 * ∑ m ∈ Icc 1 M, ∑ n ∈ range (M + 1),
        a20Mom m n * C⁻¹ ^ m * Real.exp (-ε) ^ n * Real.cos (m * u + n * v)

/-- Grid weights: the truncated density at the `(2M+1)×(2M+1)` grid of angles `2πj/(2M+1)`,
normalized by `(2M+1)²`. -/
noncomputable def a20Wt (ε C : ℝ) (M : ℕ) (jk : Fin (2 * M + 1) × Fin (2 * M + 1)) : ℝ :=
  a20Dens ε C M (2 * Real.pi * (jk.1 : ℕ) / (2 * M + 1)) (2 * Real.pi * (jk.2 : ℕ) / (2 * M + 1))
    / ((2 * M + 1 : ℕ) : ℝ) ^ 2

/-- Grid atom for `X`: `C e^{2πij/(2M+1)}`. -/
noncomputable def a20X (C : ℝ) (M : ℕ) (jk : Fin (2 * M + 1) × Fin (2 * M + 1)) : ℂ :=
  (C : ℂ) * AH.circPt (2 * M + 1) jk.1

/-- Grid atom for `Y`: `e^ε e^{2πik/(2M+1)}`. -/
noncomputable def a20Y (ε : ℝ) (M : ℕ) (jk : Fin (2 * M + 1) × Fin (2 * M + 1)) : ℂ :=
  (Real.exp ε : ℂ) * AH.circPt (2 * M + 1) jk.2

/-- The torus `|x| = C, |y| = e^ε` of the source ("for moduli `e^ε, C_ε` respectively"). -/
def torusSet (C ε : ℝ) : Set (ℂ × ℂ) := {p | ‖p.1‖ = C ∧ ‖p.2‖ = Real.exp ε}

/-- The moment curve `(x,y) ↦ (x^m y^n)_{m,n ≤ M}`. -/
def momMap (M : ℕ) (p : ℂ × ℂ) : Fin (M + 1) → Fin (M + 1) → ℂ :=
  fun m n => p.1 ^ (m : ℕ) * p.2 ^ (n : ℕ)

/-- The (A20) moment vector `(c_{mn})_{m,n ≤ M}`. -/
noncomputable def a20MomVec (M : ℕ) : Fin (M + 1) → Fin (M + 1) → ℂ :=
  fun m n => (a20Mom m n : ℂ)

/-! ### Nodes -/

/-! ### Positivity helpers (proved) -/

theorem a20Mom_nonneg (m n : ℕ) : 0 ≤ a20Mom m n := by
  unfold a20Mom; split_ifs <;> positivity

theorem a20Mom_le_one (m n : ℕ) : a20Mom m n ≤ 1 := by
  unfold a20Mom
  split_ifs with h0 h1
  · exact le_rfl
  · exact zero_le_one
  · refine pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ ?_)
    have : 1 ≤ m + n - 1 := by omega
    exact_mod_cast this

/-- `(1 − z)(1 + 2Σ_{n=1}^M z^n) = 1 + z − 2z^{M+1}`. -/
theorem geom_poisson (z : ℂ) (M : ℕ) :
    (1 - z) * (1 + 2 * ∑ n ∈ Icc 1 M, z ^ n) = 1 + z - 2 * z ^ (M + 1) := by
  induction M with
  | zero => simp; ring
  | succ M ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    linear_combination ih

/-- **The truncated Poisson kernel** (`SPINCORE-SIMPLIFIED.md` §4 X-4): for `0 ≤ r < 1`,
`1 + 2Σ_{n=1}^M r^n cos(nv) ≥ (1−r)/(1+r) − 2r^{M+1}/(1−r)`. -/
theorem poisson_trunc_ge {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (M : ℕ) (v : ℝ) :
    (1 - r) / (1 + r) - 2 * r ^ (M + 1) / (1 - r) ≤
      1 + 2 * ∑ n ∈ Icc 1 M, r ^ n * Real.cos (n * v) := by
  set z : ℂ := (r : ℂ) * Complex.exp ((v : ℂ) * Complex.I) with hzdef
  have hz : ‖z‖ = r := by
    rw [hzdef, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg hr0]
  have hzn : ∀ n : ℕ, (z ^ n).re = r ^ n * Real.cos (n * v) := by
    intro n
    rw [hzdef, mul_pow, ← Complex.exp_nat_mul,
      show (n : ℂ) * ((v : ℂ) * Complex.I) = ((n * v : ℝ) : ℂ) * Complex.I by push_cast; ring,
      show (r : ℂ) ^ n = ((r ^ n : ℝ) : ℂ) by push_cast; rfl, Complex.re_ofReal_mul,
      Complex.exp_ofReal_mul_I_re]
  have hr1' : 0 < 1 - r := by linarith
  have hz1 : (1 : ℂ) - z ≠ 0 := by
    intro h
    have h' : z = 1 := (sub_eq_zero.mp h).symm
    rw [h', norm_one] at hz
    linarith
  have hsum : 1 + 2 * ∑ n ∈ Icc 1 M, r ^ n * Real.cos (n * v) =
      ((1 + z) / (1 - z) - 2 * z ^ (M + 1) / (1 - z)).re := by
    have e : (1 + z) / (1 - z) - 2 * z ^ (M + 1) / (1 - z) = 1 + 2 * ∑ n ∈ Icc 1 M, z ^ n := by
      rw [← sub_div, div_eq_iff hz1, ← geom_poisson z M]
      ring
    rw [e]
    simp [Complex.re_sum, hzn]
  rw [hsum, Complex.sub_re]
  -- the main term
  have hD : 0 < Complex.normSq (1 - z) := Complex.normSq_pos.2 hz1
  have hDle : Complex.normSq (1 - z) ≤ (1 + r) ^ 2 := by
    rw [Complex.normSq_eq_norm_sq]
    have := norm_sub_le (1 : ℂ) z
    rw [norm_one, hz] at this
    exact pow_le_pow_left₀ (norm_nonneg _) this 2
  have hnz : z.re * z.re + z.im * z.im = r ^ 2 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hz]
  have hmain : (1 - r) / (1 + r) ≤ ((1 + z) / (1 - z)).re := by
    rw [Complex.div_re]
    simp only [Complex.add_re, Complex.one_re, Complex.sub_re, Complex.add_im, Complex.one_im,
      Complex.sub_im, zero_add, zero_sub]
    rw [← add_div]
    have hnum : (1 + z.re) * (1 - z.re) + z.im * -z.im = (1 - r) * (1 + r) := by nlinarith [hnz]
    rw [hnum]
    have h1r : 0 < 1 + r := by linarith
    rw [div_le_div_iff₀ h1r hD]
    have : 0 ≤ 1 - r := hr1'.le
    nlinarith [mul_le_mul_of_nonneg_left hDle this]
  -- the tail
  have htail : ((2 * z ^ (M + 1)) / (1 - z)).re ≤ 2 * r ^ (M + 1) / (1 - r) := by
    refine (Complex.re_le_norm _).trans ?_
    rw [norm_div, norm_mul, norm_pow, hz, Complex.norm_ofNat]
    have hlow : 1 - r ≤ ‖1 - z‖ := by
      have := norm_sub_norm_le (1 : ℂ) z
      rw [norm_one, hz] at this
      exact this
    exact div_le_div_of_nonneg_left (by positivity) hr1' hlow
  linarith

/-- The `c`-part of the density: `|Σ_m Σ_n c_{mn} C^{−m} r^n cos(·)| ≤ (C−1)^{−1}(1−r)^{−1}`. -/
theorem cpart_le {ε C : ℝ} (hε : 0 < ε) (hC : 1 < C) (M : ℕ) (u v : ℝ) :
    |∑ m ∈ Icc 1 M, ∑ n ∈ range (M + 1),
        a20Mom m n * C⁻¹ ^ m * Real.exp (-ε) ^ n * Real.cos (m * u + n * v)| ≤
      1 / (C - 1) * (1 / (1 - Real.exp (-ε))) := by
  set r := Real.exp (-ε) with hr
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  set q := C⁻¹ with hq
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q < 1 := inv_lt_one_of_one_lt₀ hC
  calc |∑ m ∈ Icc 1 M, ∑ n ∈ range (M + 1),
        a20Mom m n * q ^ m * r ^ n * Real.cos (m * u + n * v)|
      ≤ ∑ m ∈ Icc 1 M, ∑ n ∈ range (M + 1), q ^ m * r ^ n := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m _ => ?_)
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun n _ => ?_)
        rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (a20Mom_nonneg m n),
          abs_of_nonneg (pow_nonneg hq0 m), abs_of_nonneg (pow_nonneg hr0 n)]
        have h1 := a20Mom_le_one m n
        have h2 := Real.abs_cos_le_one (m * u + n * v)
        have h3 : 0 ≤ q ^ m * r ^ n := by positivity
        calc a20Mom m n * q ^ m * r ^ n * |Real.cos (m * u + n * v)|
            = (a20Mom m n * |Real.cos (m * u + n * v)|) * (q ^ m * r ^ n) := by ring
          _ ≤ 1 * (q ^ m * r ^ n) := by
            refine mul_le_mul_of_nonneg_right ?_ h3
            calc a20Mom m n * |Real.cos (m * u + n * v)| ≤ 1 * 1 :=
                  mul_le_mul h1 h2 (abs_nonneg _) zero_le_one
              _ = 1 := one_mul 1
          _ = q ^ m * r ^ n := one_mul _
    _ = (∑ m ∈ Icc 1 M, q ^ m) * ∑ n ∈ range (M + 1), r ^ n := by
        rw [Finset.sum_mul_sum]
    _ ≤ 1 / (C - 1) * (1 / (1 - r)) := by
        have hA : ∑ m ∈ Icc 1 M, q ^ m ≤ 1 / (C - 1) := by
          have h := geom_sum_Ico_le_of_lt_one (m := 1) (n := M + 1) hq0 hq1
          rw [Finset.Ico_add_one_right_eq_Icc] at h
          refine h.trans (le_of_eq ?_)
          have hC0 : C ≠ 0 := by linarith
          have hC1 : C - 1 ≠ 0 := by linarith
          rw [hq, pow_one]
          field_simp
        have hB : ∑ n ∈ range (M + 1), r ^ n ≤ 1 / (1 - r) := by
          have h := geom_sum_Ico_le_of_lt_one (m := 0) (n := M + 1) hr0 hr1
          rw [← Finset.range_eq_Ico, pow_zero] at h
          exact h
        exact mul_le_mul hA hB (Finset.sum_nonneg fun _ _ => pow_nonneg hr0 _)
          (by have : 0 < C - 1 := by linarith
              positivity)

/-- **Node A20-POS** (proved). Source, `cover.md` §3: "The positive lower bound of the starting density
ensures positivity for large `C_ε`." With the truncation of `SPINCORE-SIMPLIFIED.md` §4 X-4: "the
truncated Poisson part is `≥ (1−r)/(1+r) − 2r^{M+1}/(1−r) > 0` for `M` large; the `c`-part is at most
`2Σ_m C^{−m}Σ_n r^n ≤ 2/((C−1)(1−r))`, since `|c_{mn}| ≤ 1`; positivity holds once
`C > 1+2(1+r)/(1−r)²` … and `M` is large."  Here `C = a20C ε` has a factor 2 of slack, so the
`c`-part is at most half of `(1−r)/(1+r)`. -/
theorem a20Dens_nonneg {ε : ℝ} (hε : 0 < ε) :
    ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M → ∀ u v : ℝ, 0 ≤ a20Dens ε (a20C ε) M u v := by
  set r := Real.exp (-ε) with hr
  have hr0 : 0 < r := Real.exp_pos _
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have h1r : 0 < 1 - r := by linarith
  have h1r' : 0 < 1 + r := by linarith
  set δ := (1 - r) ^ 2 / (4 * (1 + r)) with hδ
  have hδ0 : 0 < δ := by positivity
  obtain ⟨M₀, hM₀⟩ := exists_pow_lt_of_lt_one hδ0 hr1
  refine ⟨M₀, fun M hM u v => ?_⟩
  have hC1 : 1 < a20C ε := by
    unfold a20C
    have : 0 < 4 * (1 + Real.exp (-ε)) / (1 - Real.exp (-ε)) ^ 2 := by
      rw [← hr]; positivity
    linarith
  have hP := poisson_trunc_ge hr0.le hr1 M v
  have hc := cpart_le hε hC1 M u v
  have hpow : r ^ (M + 1) ≤ δ :=
    ((pow_le_pow_of_le_one hr0.le hr1.le (by omega : M₀ ≤ M + 1))).trans hM₀.le
  have hCm1 : a20C ε - 1 = 4 * (1 + r) / (1 - r) ^ 2 := by unfold a20C; rw [← hr]; ring
  have hcv : 1 / (a20C ε - 1) * (1 / (1 - r)) = (1 - r) / (4 * (1 + r)) := by
    rw [hCm1]; field_simp
  rw [hcv] at hc
  have hc' := neg_abs_le (∑ m ∈ Icc 1 M, ∑ n ∈ range (M + 1),
      a20Mom m n * (a20C ε)⁻¹ ^ m * Real.exp (-ε) ^ n * Real.cos (m * u + n * v))
  unfold a20Dens
  rw [← hr] at hc' ⊢
  have htail : 2 * r ^ (M + 1) / (1 - r) ≤ (1 - r) / (2 * (1 + r)) := by
    rw [div_le_div_iff₀ h1r (by positivity)]
    have : r ^ (M + 1) * (4 * (1 + r)) ≤ (1 - r) ^ 2 := by
      have := mul_le_mul_of_nonneg_right hpow (by positivity : (0 : ℝ) ≤ 4 * (1 + r))
      rw [hδ, div_mul_cancel₀ _ (by positivity)] at this
      exact this
    nlinarith
  have hsplit : (1 - r) / (1 + r) = (1 - r) / (2 * (1 + r)) + (1 - r) / (2 * (1 + r)) := by
    field_simp; ring
  have hhalf : 2 * ((1 - r) / (4 * (1 + r))) = (1 - r) / (2 * (1 + r)) := by
    field_simp; ring
  linarith

/-! ### Grid helpers (proved) -/

section GridHelpers

variable (M : ℕ)

theorem expGrid1 (b k : ℕ) :
    Complex.exp (↑b * (2 * ↑Real.pi * ↑k / (2 * ↑M + 1)) * Complex.I) =
      AH.circPt (2 * M + 1) k ^ b := by
  rw [AH.circPt, ← Complex.exp_nat_mul]; congr 1; push_cast; ring

theorem expGrid1' (b k : ℕ) :
    Complex.exp (-(↑b * (2 * ↑Real.pi * ↑k / (2 * ↑M + 1))) * Complex.I) =
      (AH.circPt (2 * M + 1) k)⁻¹ ^ b := by
  rw [neg_mul, Complex.exp_neg, expGrid1, inv_pow]

theorem expGrid2 (a b j k : ℕ) :
    Complex.exp ((↑a * (2 * ↑Real.pi * ↑j / (2 * ↑M + 1)) +
        ↑b * (2 * ↑Real.pi * ↑k / (2 * ↑M + 1))) * Complex.I) =
      AH.circPt (2 * M + 1) j ^ a * AH.circPt (2 * M + 1) k ^ b := by
  rw [add_mul, Complex.exp_add, expGrid1, expGrid1]

theorem expGrid2' (a b j k : ℕ) :
    Complex.exp (-(↑a * (2 * ↑Real.pi * ↑j / (2 * ↑M + 1)) +
        ↑b * (2 * ↑Real.pi * ↑k / (2 * ↑M + 1))) * Complex.I) =
      (AH.circPt (2 * M + 1) j)⁻¹ ^ a * (AH.circPt (2 * M + 1) k)⁻¹ ^ b := by
  rw [neg_mul, Complex.exp_neg, expGrid2, mul_inv, inv_pow, inv_pow]

theorem prodSum (f g : Fin (2 * M + 1) → ℂ) :
    ∑ jk : Fin (2 * M + 1) × Fin (2 * M + 1), f jk.1 * g jk.2 = (∑ j, f j) * ∑ k, g k := by
  rw [Fintype.sum_prod_type, Finset.sum_mul_sum]

end GridHelpers

/-- **Node A20-GRID** (proved). Source, G7 §2.4 A20-fin: "Sample it on an `N×N` grid with `N > 2M`. This
gives an exact finite law with `|X| = C` and `|Y| = e^ε`, and the required moments for all
`|m|, |n| ≤ M`, because there is no aliasing."  Exactness needs no positivity and holds for every
`C > 0` and every `ε`: the truncated density has angular degree `≤ M` and `N = 2M+1`. -/
theorem a20_grid_moments (ε C : ℝ) (hC : 0 < C) (M : ℕ) {m n : ℕ} (hm : m ≤ M) (hn : n ≤ M) :
    ∑ jk, (a20Wt ε C M jk : ℂ) * (a20X C M jk ^ m * a20Y ε M jk ^ n) = (a20Mom m n : ℂ) := by
  classical
  set N := 2 * M + 1 with hN
  set ρ : ℂ := Complex.exp (-(ε : ℂ)) with hρ
  set z : ℕ → ℂ := fun j => AH.circPt N j with hz
  have hNc : ((N : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  have hNc' : (2 * (M : ℂ) + 1) = ((N : ℕ) : ℂ) := by rw [hN]; push_cast; ring
  set c2 : ℕ → ℕ → ℂ := fun x x1 => (a20Mom x x1 : ℂ) * (C : ℂ)⁻¹ ^ x * ρ ^ x1 with hc2
  set K : ℂ := (C : ℂ) ^ m * (Real.exp ε : ℂ) ^ n / ((N : ℕ) : ℂ) ^ 2 with hK
  -- the weight in exponential form
  have hwt : ∀ jk : Fin N × Fin N, (a20Wt ε C M jk : ℂ) =
      (1 + 2 * ∑ x ∈ Icc 1 M, ρ ^ x * ((z jk.2 ^ x + (z jk.2)⁻¹ ^ x) / 2) +
        2 * ∑ x ∈ Icc 1 M, ∑ x1 ∈ range (M + 1), c2 x x1 *
          ((z jk.1 ^ x * z jk.2 ^ x1 + (z jk.1)⁻¹ ^ x * (z jk.2)⁻¹ ^ x1) / 2)) /
        (2 * (M : ℂ) + 1) ^ 2 := by
    intro jk
    unfold a20Wt a20Dens
    push_cast
    simp only [Complex.cos, expGrid1, expGrid1', expGrid2, expGrid2', hz, hc2, hρ]
    rfl
  -- the integrand, written as products `f jk.1 * g jk.2`
  have hpt : ∀ jk : Fin N × Fin N,
      (a20Wt ε C M jk : ℂ) * (a20X C M jk ^ m * a20Y ε M jk ^ n) =
        K * (z jk.1 ^ m * z jk.2 ^ n +
          ∑ x ∈ Icc 1 M, ρ ^ x * (z jk.1 ^ m * z jk.2 ^ (x + n) +
            z jk.1 ^ m * ((z jk.2)⁻¹ ^ x * z jk.2 ^ n)) +
          ∑ x ∈ Icc 1 M, ∑ x1 ∈ range (M + 1), c2 x x1 *
            (z jk.1 ^ (x + m) * z jk.2 ^ (x1 + n) +
              ((z jk.1)⁻¹ ^ x * z jk.1 ^ m) * ((z jk.2)⁻¹ ^ x1 * z jk.2 ^ n))) := by
    intro jk
    rw [hwt jk, hNc']
    set P := z jk.1 ^ m * z jk.2 ^ n with hP
    have hX : a20X C M jk ^ m * a20Y ε M jk ^ n = (C : ℂ) ^ m * (Real.exp ε : ℂ) ^ n * P := by
      simp only [a20X, a20Y, hP, hz, mul_pow]; ring
    have s1 : (2 * ∑ x ∈ Icc 1 M, ρ ^ x * ((z jk.2 ^ x + (z jk.2)⁻¹ ^ x) / 2)) * P =
        ∑ x ∈ Icc 1 M, ρ ^ x * (z jk.1 ^ m * z jk.2 ^ (x + n) +
          z jk.1 ^ m * ((z jk.2)⁻¹ ^ x * z jk.2 ^ n)) := by
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [hP]; ring
    have s2 : (2 * ∑ x ∈ Icc 1 M, ∑ x1 ∈ range (M + 1), c2 x x1 *
          ((z jk.1 ^ x * z jk.2 ^ x1 + (z jk.1)⁻¹ ^ x * (z jk.2)⁻¹ ^ x1) / 2)) * P =
        ∑ x ∈ Icc 1 M, ∑ x1 ∈ range (M + 1), c2 x x1 *
          (z jk.1 ^ (x + m) * z jk.2 ^ (x1 + n) +
            ((z jk.1)⁻¹ ^ x * z jk.1 ^ m) * ((z jk.2)⁻¹ ^ x1 * z jk.2 ^ n)) := by
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x1 _ => ?_
      rw [hP]; ring
    rw [hX, ← s1, ← s2, hK]
    field_simp
  -- orthogonality on one circle
  have o0 : ∀ a : ℕ, a < N → ∑ j : Fin N, z j ^ a = if a = 0 then ((N : ℕ) : ℂ) else 0 :=
    fun a ha => AH.sum_circPt_pow ha
  have o1 : ∀ a c : ℕ, a < N → c < N →
      ∑ j : Fin N, (z j)⁻¹ ^ a * z j ^ c = if c = a then ((N : ℕ) : ℂ) else 0 :=
    fun a c ha hc => AH.sum_circPt_inv_pow_mul_pow ha hc
  have hmN : m < N := by omega
  have hnN : n < N := by omega
  have t0 : ∑ jk : Fin N × Fin N, z jk.1 ^ m * z jk.2 ^ n =
      if m = 0 ∧ n = 0 then ((N : ℕ) : ℂ) ^ 2 else 0 := by
    rw [prodSum M (fun j => z j ^ m) (fun k => z k ^ n), o0 m hmN, o0 n hnN]
    by_cases hm0 : m = 0 <;> by_cases hn0 : n = 0 <;> simp [hm0, hn0, sq]
  have t1 : ∀ x ∈ Icc 1 M, ∑ jk : Fin N × Fin N, ρ ^ x * (z jk.1 ^ m * z jk.2 ^ (x + n) +
      z jk.1 ^ m * ((z jk.2)⁻¹ ^ x * z jk.2 ^ n)) =
        ρ ^ x * (if m = 0 ∧ n = x then ((N : ℕ) : ℂ) ^ 2 else 0) := by
    intro x hx
    have hx1 : 1 ≤ x := (Finset.mem_Icc.1 hx).1
    have hxM : x ≤ M := (Finset.mem_Icc.1 hx).2
    rw [← Finset.mul_sum, Finset.sum_add_distrib,
      prodSum M (fun j => z j ^ m) (fun k => z k ^ (x + n)),
      prodSum M (fun j => z j ^ m) (fun k => (z k)⁻¹ ^ x * z k ^ n),
      o0 (x + n) (by omega), if_neg (by omega), mul_zero, zero_add, o0 m hmN,
      o1 x n (by omega) hnN]
    by_cases hm0 : m = 0 <;> by_cases hn0 : n = x <;> simp [hm0, hn0, sq]
  have t2 : ∀ x ∈ Icc 1 M, ∀ x1 ∈ range (M + 1),
      ∑ jk : Fin N × Fin N, c2 x x1 * (z jk.1 ^ (x + m) * z jk.2 ^ (x1 + n) +
        ((z jk.1)⁻¹ ^ x * z jk.1 ^ m) * ((z jk.2)⁻¹ ^ x1 * z jk.2 ^ n)) =
        c2 x x1 * (if m = x ∧ n = x1 then ((N : ℕ) : ℂ) ^ 2 else 0) := by
    intro x hx x1 hx1
    have hx1' : 1 ≤ x := (Finset.mem_Icc.1 hx).1
    have hxM : x ≤ M := (Finset.mem_Icc.1 hx).2
    have hx1M : x1 ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.1 hx1)
    rw [← Finset.mul_sum, Finset.sum_add_distrib,
      prodSum M (fun j => z j ^ (x + m)) (fun k => z k ^ (x1 + n)),
      prodSum M (fun j => (z j)⁻¹ ^ x * z j ^ m) (fun k => (z k)⁻¹ ^ x1 * z k ^ n),
      o0 (x + m) (by omega), if_neg (by omega), zero_mul, zero_add,
      o1 x m (by omega) hmN, o1 x1 n (by omega) hnN]
    by_cases hm0 : m = x <;> by_cases hn0 : n = x1 <;> simp [hm0, hn0, sq]
  have T1 : ∑ jk : Fin N × Fin N, ∑ x ∈ Icc 1 M, ρ ^ x * (z jk.1 ^ m * z jk.2 ^ (x + n) +
      z jk.1 ^ m * ((z jk.2)⁻¹ ^ x * z jk.2 ^ n)) =
        ∑ x ∈ Icc 1 M, ρ ^ x * (if m = 0 ∧ n = x then ((N : ℕ) : ℂ) ^ 2 else 0) := by
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl t1
  have T2 : ∑ jk : Fin N × Fin N, ∑ x ∈ Icc 1 M, ∑ x1 ∈ range (M + 1), c2 x x1 *
      (z jk.1 ^ (x + m) * z jk.2 ^ (x1 + n) +
        ((z jk.1)⁻¹ ^ x * z jk.1 ^ m) * ((z jk.2)⁻¹ ^ x1 * z jk.2 ^ n)) =
        ∑ x ∈ Icc 1 M, ∑ x1 ∈ range (M + 1),
          c2 x x1 * (if m = x ∧ n = x1 then ((N : ℕ) : ℂ) ^ 2 else 0) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (t2 x hx)
  rw [Finset.sum_congr rfl fun jk _ => hpt jk, ← Finset.mul_sum, Finset.sum_add_distrib,
    Finset.sum_add_distrib, t0, T1, T2]
  -- evaluate the indicator sums
  have hKN : K * ((N : ℕ) : ℂ) ^ 2 = (C : ℂ) ^ m * (Real.exp ε : ℂ) ^ n := by
    rw [hK]; field_simp
  have hρe : (Real.exp ε : ℂ) ^ n * ρ ^ n = 1 := by
    rw [hρ, ← mul_pow, Complex.ofReal_exp, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero,
      one_pow]
  have hC0 : (C : ℂ) ≠ 0 := by exact_mod_cast hC.ne'
  rcases Nat.eq_zero_or_pos m with rfl | hm0
  · -- `m = 0`
    have h2 : ∑ x ∈ Icc 1 M, ∑ x1 ∈ range (M + 1),
        c2 x x1 * (if 0 = x ∧ n = x1 then ((N : ℕ) : ℂ) ^ 2 else 0) = 0 :=
      Finset.sum_eq_zero fun x hx => Finset.sum_eq_zero fun x1 _ => by
        rw [if_neg (by have := (Finset.mem_Icc.1 hx).1; omega), mul_zero]
    rw [h2, add_zero]
    have hA : a20Mom 0 n = 1 := by simp [a20Mom]
    rw [hA]
    rcases Nat.eq_zero_or_pos n with rfl | hn0
    · have h1 : ∑ x ∈ Icc 1 M, ρ ^ x * (if 0 = 0 ∧ 0 = x then ((N : ℕ) : ℂ) ^ 2 else 0) = 0 :=
        Finset.sum_eq_zero fun x hx => by
          rw [if_neg (by have := (Finset.mem_Icc.1 hx).1; omega), mul_zero]
      rw [h1, if_pos ⟨rfl, rfl⟩, add_zero, hKN]; simp
    · have h1 : ∑ x ∈ Icc 1 M, ρ ^ x * (if 0 = 0 ∧ n = x then ((N : ℕ) : ℂ) ^ 2 else 0) =
          ρ ^ n * ((N : ℕ) : ℂ) ^ 2 := by
        rw [Finset.sum_eq_single n]
        · rw [if_pos ⟨rfl, rfl⟩]
        · intro x _ hxn; rw [if_neg (by omega), mul_zero]
        · intro hn'; exact absurd (Finset.mem_Icc.2 ⟨hn0, hn⟩) hn'
      rw [h1, if_neg (by omega), zero_add, ← mul_assoc, mul_comm K, mul_assoc, hKN]
      push_cast
      rw [pow_zero, one_mul, mul_comm, ← Complex.ofReal_exp, hρe]
  · -- `m ≥ 1`
    have h1 : ∑ x ∈ Icc 1 M, ρ ^ x * (if m = 0 ∧ n = x then ((N : ℕ) : ℂ) ^ 2 else 0) = 0 :=
      Finset.sum_eq_zero fun x _ => by rw [if_neg (by omega), mul_zero]
    have h2 : ∑ x ∈ Icc 1 M, ∑ x1 ∈ range (M + 1),
        c2 x x1 * (if m = x ∧ n = x1 then ((N : ℕ) : ℂ) ^ 2 else 0) =
          c2 m n * ((N : ℕ) : ℂ) ^ 2 := by
      rw [Finset.sum_eq_single m]
      · rw [Finset.sum_eq_single n]
        · rw [if_pos ⟨rfl, rfl⟩]
        · intro x1 _ hx1; rw [if_neg (by omega), mul_zero]
        · intro hn'; exact absurd (Finset.mem_range.2 (by omega)) hn'
      · intro x _ hxm
        exact Finset.sum_eq_zero fun x1 _ => by rw [if_neg (by omega), mul_zero]
      · intro hm'; exact absurd (Finset.mem_Icc.2 ⟨hm0, hm⟩) hm'
    rw [if_neg (by omega), h1, h2, zero_add, zero_add, ← mul_assoc, mul_comm K, mul_assoc, hKN,
      hc2]
    simp only
    rw [show (a20Mom m n : ℂ) * (C : ℂ)⁻¹ ^ m * ρ ^ n * ((C : ℂ) ^ m * (Real.exp ε : ℂ) ^ n) =
        (a20Mom m n : ℂ) * ((C : ℂ)⁻¹ ^ m * (C : ℂ) ^ m) * ((Real.exp ε : ℂ) ^ n * ρ ^ n) by ring,
      hρe, ← mul_pow, inv_mul_cancel₀ hC0, one_pow, mul_one, mul_one]

/-! ### Helpers (proved) -/

theorem a20C_pos {ε : ℝ} (hε : 0 < ε) : 0 < a20C ε := by
  have h1 : Real.exp (-ε) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have h2 : 0 < 1 - Real.exp (-ε) := by linarith
  unfold a20C
  have : 0 ≤ 4 * (1 + Real.exp (-ε)) / (1 - Real.exp (-ε)) ^ 2 := by positivity
  linarith

theorem one_le_a20C {ε : ℝ} (hε : 0 < ε) : 1 ≤ a20C ε := by
  have h1 : Real.exp (-ε) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have h2 : 0 < 1 - Real.exp (-ε) := by linarith
  unfold a20C
  have : 0 ≤ 4 * (1 + Real.exp (-ε)) / (1 - Real.exp (-ε)) ^ 2 := by positivity
  linarith

theorem a20X_mem {C : ℝ} (hC : 0 ≤ C) (M : ℕ) (jk) : ‖a20X C M jk‖ = C := by
  rw [a20X, norm_mul, AH.norm_circPt, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg hC]

theorem a20Y_mem (ε : ℝ) (M : ℕ) (jk) : ‖a20Y ε M jk‖ = Real.exp ε := by
  rw [a20Y, norm_mul, AH.norm_circPt, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos ε)]

/-! ### A20-HULL (proved from A20-POS and A20-GRID) -/

/-- **Node A20-HULL** (convex-hull interface on the torus, witnessed by the exact grid law of the
truncated density; no Carathéodory/Tchakaloff argument and no atom bound; the
`AH.Moment.unifMom_mem_convexHull` pattern). For every `ε > 0` and every degree `M`, the (A20)
moment vector `(c_{mn})_{m,n≤M}` lies in the convex hull of the torus moment curve at moduli
`C_ε = a20C ε` and `e^ε`.

Proof: explicit convex weights `a20Wt` at degree `M' = max M M₀` (A20-POS, A20-GRID). -/
theorem a20_mem_convexHull {ε : ℝ} (hε : 0 < ε) (M : ℕ) :
    a20MomVec M ∈ convexHull ℝ (momMap M '' torusSet (a20C ε) ε) := by
  classical
  obtain ⟨M₀, hM₀⟩ := a20Dens_nonneg hε
  set M' := max M M₀ with hM'
  have hC := a20C_pos hε
  rw [mem_convexHull_iff_exists_fintype]
  refine ⟨Fin (2 * M' + 1) × Fin (2 * M' + 1), inferInstance, a20Wt ε (a20C ε) M',
    fun jk => momMap M (a20X (a20C ε) M' jk, a20Y ε M' jk), ?_, ?_, ?_, ?_⟩
  · intro jk
    unfold a20Wt
    exact div_nonneg (hM₀ M' (le_max_right _ _) _ _) (by positivity)
  · have h := a20_grid_moments ε (a20C ε) hC M' (Nat.zero_le M') (Nat.zero_le M')
    simp only [pow_zero, mul_one] at h
    have h0 : a20Mom 0 0 = 1 := by simp [a20Mom]
    rw [h0] at h
    exact_mod_cast h
  · intro jk
    exact ⟨_, ⟨a20X_mem hC.le M' jk, a20Y_mem ε M' jk⟩, rfl⟩
  · funext m n
    have hm : (m : ℕ) ≤ M' := le_trans (Nat.lt_succ_iff.mp m.2) (le_max_left _ _)
    have hn : (n : ℕ) ≤ M' := le_trans (Nat.lt_succ_iff.mp n.2) (le_max_left _ _)
    have h := a20_grid_moments ε (a20C ε) hC M' hm hn
    rw [Finset.sum_apply, Finset.sum_apply]
    simp only [Pi.smul_apply, Complex.real_smul, momMap, a20MomVec]
    exact h

/-! ### The target (frozen), proved from A20-HULL -/

/-- **A20-fin** (frozen target). Source: `cover.md` §3 (A20) and "One may take `|Y| ≤ e^ε,
`|X| ≤ C_ε` for any `ε>0`"; finitized as in `SPINCORE-SIMPLIFIED.md` §3.1 R-20 ("exact moments up to
`M`") and §4 X-4 ("**A20-fin stands**"; "Fallback if needed: Carathéodory on the torus").

For every `ε > 0` there is a modulus `C ≥ 1` (depending on `ε` only) such that for every degree `M`
there is a finitely supported probability law of a pair `(X,Y)` with `|X| = C`, `|Y| = e^ε` and
`E X^m Y^n = c_{mn}` for all `m, n ≤ M`. -/
theorem a20_fin :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 1 ≤ C ∧ ∀ M : ℕ,
      ∃ (K : ℕ) (wt : Fin K → ℝ) (X Y : Fin K → ℂ),
        (∀ i, 0 ≤ wt i) ∧ (∑ i, wt i = 1) ∧ (∀ i, ‖X i‖ = C) ∧ (∀ i, ‖Y i‖ = Real.exp ε) ∧
        ∀ m n : ℕ, m ≤ M → n ≤ M → ∑ i, (wt i : ℂ) * (X i ^ m * Y i ^ n) = (a20Mom m n : ℂ) := by
  intro ε hε
  refine ⟨a20C ε, one_le_a20C hε, fun M => ?_⟩
  classical
  obtain ⟨ι, hι, w, z, hw0, hw1, hz, hsum⟩ :=
    mem_convexHull_iff_exists_fintype.1 (a20_mem_convexHull hε M)
  choose p hp hpz using fun i => (Set.mem_image _ _ _).1 (hz i)
  set e := Fintype.equivFin ι
  refine ⟨Fintype.card ι, fun i => w (e.symm i), fun i => (p (e.symm i)).1,
    fun i => (p (e.symm i)).2, fun i => hw0 _, ?_, fun i => (hp _).1, fun i => (hp _).2, ?_⟩
  · rw [← hw1]
    exact Equiv.sum_comp e.symm w
  · intro m n hm hn
    have hmn := congrFun (congrFun hsum ⟨m, Nat.lt_succ_of_le hm⟩) ⟨n, Nat.lt_succ_of_le hn⟩
    rw [Finset.sum_apply, Finset.sum_apply] at hmn
    simp only [Pi.smul_apply, Complex.real_smul, a20MomVec] at hmn
    rw [← hmn]
    refine (Equiv.sum_comp e.symm (fun i => (w i : ℂ) * ((p i).1 ^ m * (p i).2 ^ n))).trans ?_
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← hpz i]
    rfl

end CritFPTAS.SCAn.A20
