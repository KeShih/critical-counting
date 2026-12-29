import CriticalCounting.Walks.HardCore.Arith
import CriticalCounting.Walks.HardCore.CheckAux

/-!
# Walks/HardCore/ArithEval: rational evaluation of `F` and of the top ratio

Paper: *Critical Ising and hard-core counting by compressing walks* (December 2026), §3.3
"Arithmetic" and "Why acceptance is sufficient":

> To evaluate `F(q)` within `τ`, construct `C, S, b₀` at tolerance `τ/(8Δ)`, using a dyadic
> lower approximation for the square root. Solve `S(u) = b₀ ∏_i C(q_i)^{-1}` on `[0,2]` by
> bisection to within `τ/2`. Since `S' ≥ 1`, the polynomial errors contribute at most
> `(2d+2)τ/(8Δ)`. For the top ratio approximate each `sech` by `1/C` within `θ/(16Δ)` before
> squaring and round the ratio within `θ/2`, since `λ ≤ 4`.
>
> Project the resulting angle estimates onto `[0,2]`. Compute the top ratio within `θ`, project
> it onto `[1, 1+λ]` and multiply the ratios exactly.

## Algorithms (computable over `ℚ`) and iteration counts

`evalFQ lam τ q` for `q : Fin k → ℚ` (`k` children, `Δ = k + 1`):
* inner tolerance `fTol k τ = τ/(8(k+1))`;
* series order `fOrder k τ = truncOrder (fTol k τ) = 4 + 2 clog₂⌈8(k+1)/τ⌉₊`
  (so `J = 2 fOrder + 1` terms of `S`, `fOrder + 1` terms of `C`);
* target `fTarget = lowerSqrt lam (fTol k τ) · ∏_i C(q_i)^{-1}` (`k` exact divisions);
* grid `2^{fGrid τ}`, `fGrid τ = gridExp (τ/2) = clog₂⌈2/τ⌉₊`; bisection on the integers
  `[0, 2·2^{fGrid τ}]` with **`fSteps τ = fGrid τ + 1` steps**, each one evaluation of `S` and one
  rational comparison; the output is `fIndex / 2^{fGrid τ}`, dyadic, in `[0, 2]`.

`topRatioQ lam D θ y` for `y : Fin k → ℚ`, `k ≤ D` (the paper's `Δ`):
* series order `topOrder D θ = truncOrder (θ/(16D))`;
* `odds = lam ∏_i C(y_i)^{-2}`, rounded down to the grid of `gridExp (θ/2)`, capped at `lam`;
  the result `1 + min(lam, ⌊odds⌋)` lies in `[1, 1 + lam]` (the projection is built in).

## Main results

* `abs_evalFQ_sub_angF_le` : `0 ≤ lam ≤ 4`, `0 < τ` ⟹ `|evalFQ lam τ q − F_lam(q)| ≤ τ`
  (the proof gives the sharper `τ/4 + 2^{-fGrid τ} ≤ 3τ/4`); `evalFQ_mem` : `0 ≤ evalFQ ≤ 2`;
  `fIndex_lt` : the output numerator is `< 2·2^{fGrid τ}`.
* `abs_evalF_sub_angF_le` : the same at `λ = λ_c(d)` (`evalF d τ q = evalFQ (lamQ d) τ q`).
* `abs_topRatioQ_sub_le` : `0 ≤ lam ≤ 4`, `0 < θ`, `k ≤ D`, `0 < D` ⟹
  `|topRatioQ − (1 + lam ∏ sech² y_i)| ≤ θ`; `topRatioQ_mem` : `1 ≤ topRatioQ ≤ 1 + lam`.
* `abs_topRatio_sub_le` : the same at `λ = λ_c(d)`, `D = Δ = d + 1`.
* `abs_projAngle_sub_le`, `abs_projRatio_sub_le` : the projections onto `[0, 2]` and
  `[1, 1 + λ]` do not increase the error against true values in these intervals.

## Deviations

* Stated for a general rational activity `0 ≤ lam ≤ 4` and any number `k` of children (the
  paper has `k = d`, `λ = λ_c(d)`; the corollaries specialise).
* The series orders `fOrder k τ = truncOrder (τ/(8(k+1)))` and `topOrder D θ =
  truncOrder (θ/(16D))` use the closed form `truncOrder` (see `Arith.lean`), not the paper's
  least admissible order `leastOrder` (`leastOrder_isLeast`).  `truncOrder tol ≤ 2 log₂(1/tol) + 6`
  for `tol ≤ 2` (`truncOrder_le_logb`, `two_pow_truncOrder_le`) and `leastOrder tol ≤
  truncOrder tol`.  The proofs below use only `OrderOK`, so replacing `truncOrder` by
  `leastOrder` in `fOrder`/`topOrder` would only change `orderOK_truncOrder` to
  `orderOK_leastOrder`.
* Bit lengths of intermediate values (the exact power sums `CpolyQ`, `SpolyQ` at the inputs,
  the products in `fTarget`, `topOdds`) are not bounded here; only the output numerators
  (`fIndex_lt`, `roundDown_eq`) and the iteration counts are.
* Children are not skipped when `q_i = 0` (Python skips them; `C(0) = 1` so the value agrees).
-/

open Finset Real
open scoped Nat

namespace CriticalCounting.Walks.HardCore.Arith

open CriticalCounting

/-! ### Evaluation of `F` -/

/-- Inner tolerance `τ/(8Δ)`, `Δ = k + 1`. -/
def fTol (k : ℕ) (τ : ℚ) : ℚ := τ / (8 * ((k : ℚ) + 1))

/-- Series order used for `F`. -/
def fOrder (k : ℕ) (τ : ℚ) : ℕ := truncOrder (fTol k τ)

/-- Right-hand side `b₀ ∏ C(q_i)^{-1}` of the equation `S(u) = b₀ ∏ C(q_i)^{-1}`. -/
def fTarget (lam τ : ℚ) {k : ℕ} (q : Fin k → ℚ) : ℚ :=
  lowerSqrt lam (fTol k τ) * ∏ i, (CpolyQ (fOrder k τ) (q i))⁻¹

/-- Grid exponent of the bisection: mesh `2^{-fGrid τ} ≤ τ/2`. -/
def fGrid (τ : ℚ) : ℕ := gridExp (τ / 2)

/-- Number of bisection steps. -/
def fSteps (τ : ℚ) : ℕ := fGrid τ + 1

/-- The bisection test at grid point `j`: `S(j/2^e) ≤ target`. -/
def fTest (lam τ : ℚ) {k : ℕ} (q : Fin k → ℚ) (j : ℕ) : Bool :=
  decide (SpolyQ (fOrder k τ) ((j : ℚ) / 2 ^ fGrid τ) ≤ fTarget lam τ q)

/-- The bisection index. -/
def fIndex (lam τ : ℚ) {k : ℕ} (q : Fin k → ℚ) : ℕ :=
  bisect (fTest lam τ q) (fSteps τ) 0 (2 * 2 ^ fGrid τ)

/-- **Rational evaluation of `F(q) = arsinh(√lam ∏ sech q_i)` within `τ`.** -/
def evalFQ (lam τ : ℚ) {k : ℕ} (q : Fin k → ℚ) : ℚ := (fIndex lam τ q : ℚ) / 2 ^ fGrid τ

/-- The critical update at `λ = λ_c(d)` with `d` children. -/
def evalF (d : ℕ) (τ : ℚ) (q : Fin d → ℚ) : ℚ := evalFQ (lamQ d) τ q

lemma fTol_pos {k : ℕ} {τ : ℚ} (hτ : 0 < τ) : 0 < fTol k τ := by
  unfold fTol; positivity

/-- The bisection invariant, specialised. -/
lemma fIndex_spec (lam τ : ℚ) {k : ℕ} (q : Fin k → ℚ) (ht : 0 ≤ fTarget lam τ q) :
    fTest lam τ q (fIndex lam τ q) = true ∧
      (fIndex lam τ q + 1 = 2 * 2 ^ fGrid τ ∨ fTest lam τ q (fIndex lam τ q + 1) = false) ∧
      fIndex lam τ q + 1 ≤ 2 * 2 ^ fGrid τ := by
  refine bisect_spec _ _ _ _ _ ?_ (Or.inl rfl) (by positivity) le_rfl ?_
  · simp [fTest, SpolyQ, ht]
  · rw [fSteps, pow_succ]; omega

lemma angF_lt_two {lam : ℝ} (hlam : lam ≤ 4) {k : ℕ} (y : Fin k → ℝ) :
    0 ≤ angF lam y ∧ angF lam y < 2 := by
  refine ⟨angF_nonneg lam y, ?_⟩
  have h1 := angF_le lam y
  have hs : √lam ≤ 2 := by
    rw [show (2 : ℝ) = √4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, sqrt_sq (by norm_num)]]
    exact sqrt_le_sqrt hlam
  have h2 : arsinh √lam ≤ arsinh 2 := arsinh_le_arsinh.mpr hs
  have h3 := arsinh_lt_self (by norm_num : (0 : ℝ) < 2)
  linarith

/-- **Correctness of `evalFQ`.** -/
theorem abs_evalFQ_sub_angF_le {lam τ : ℚ} (hlam0 : 0 ≤ lam) (hlam : lam ≤ 4) (hτ : 0 < τ)
    {k : ℕ} (q : Fin k → ℚ) :
    |(evalFQ lam τ q : ℝ) - angF (lam : ℝ) (fun i => (q i : ℝ))| ≤ τ := by
  set tol := fTol k τ with htol
  set m := fOrder k τ with hm
  set e := fGrid τ with he
  set r := fIndex lam τ q with hr
  have htol0 : 0 < tol := fTol_pos hτ
  have hOK : OrderOK m (tol : ℝ) := orderOK_truncOrder htol0
  -- the real data
  set b₀ : ℝ := (lowerSqrt lam tol : ℝ) with hb₀
  set P : ℝ := ∏ i, (cosh (q i : ℝ))⁻¹ with hP
  set Ph : ℝ := ∏ i, (Cpoly m (q i : ℝ))⁻¹ with hPh
  set t : ℝ := (fTarget lam τ q : ℝ) with ht
  have htP : t = b₀ * Ph := by
    rw [ht, fTarget]; push_cast; rfl
  have hlamR0 : (0 : ℝ) ≤ lam := by exact_mod_cast hlam0
  have hlamR : (lam : ℝ) ≤ 4 := by exact_mod_cast hlam
  have hsl : √(lam : ℝ) ≤ 2 := by
    rw [show (2 : ℝ) = √4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, sqrt_sq (by norm_num)]]
    exact sqrt_le_sqrt hlamR
  have hb0 : 0 ≤ b₀ := by rw [hb₀]; exact_mod_cast lowerSqrt_nonneg _ _
  have hb1 : b₀ ≤ √(lam : ℝ) := lowerSqrt_le_sqrt hlam0 tol
  have hb2 : √(lam : ℝ) - b₀ ≤ tol := sqrt_sub_lowerSqrt_le hlam0 htol0
  have hP0 : 0 < P := prod_sech_pos _
  have hP1 : P ≤ 1 := prod_sech_le_one _
  have hPh0 : 0 < Ph := prod_pos fun i _ => inv_pos.mpr (Cpoly_pos m _)
  have hPh1 : Ph ≤ 1 :=
    prod_le_one₀ (fun i _ => (inv_pos.mpr (Cpoly_pos m _)).le)
      (fun i _ => inv_le_one_of_one_le₀ (one_le_Cpoly m _))
  have hdiff : |Ph - P| ≤ k * tol := by
    have h := Check.abs_prod_sub_prod_le univ (fun i => (Cpoly m (q i : ℝ))⁻¹)
      (fun i => (cosh (q i : ℝ))⁻¹)
      (fun i _ => by
        rw [abs_of_pos (inv_pos.mpr (Cpoly_pos m _))]
        exact inv_le_one_of_one_le₀ (one_le_Cpoly m _))
      (fun i _ => by
        rw [abs_of_pos (inv_pos.mpr (cosh_pos _))]
        exact inv_le_one_of_one_le₀ (one_le_cosh _))
    refine le_trans h ?_
    have : ∑ i : Fin k, |(Cpoly m (q i : ℝ))⁻¹ - (cosh (q i : ℝ))⁻¹| ≤ ∑ _i : Fin k, (tol : ℝ) :=
      sum_le_sum fun i _ => abs_inv_Cpoly_sub_sech_le hOK _
    simpa using this
  -- `u* = F(q)` and `sinh u* = √lam P`
  set us := angF (lam : ℝ) (fun i => (q i : ℝ)) with hus
  have hus2 := angF_lt_two hlamR (fun i => (q i : ℝ))
  have hsus : sinh us = √(lam : ℝ) * P := by rw [hus, angF, sinh_arsinh]
  have htol2 : (tol : ℝ) ≥ 0 := by exact_mod_cast htol0.le
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hst : |sinh us - t| ≤ (2 * k + 1) * tol := by
    rw [hsus, htP]
    have e1 : √(lam : ℝ) * P - b₀ * Ph = (√(lam : ℝ) - b₀) * P + b₀ * (P - Ph) := by ring
    rw [e1]
    refine le_trans (abs_add_le _ _) ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (by linarith : 0 ≤ √(lam : ℝ) - b₀), abs_of_pos hP0,
      abs_of_nonneg hb0, abs_sub_comm]
    have h1 : (√(lam : ℝ) - b₀) * P ≤ tol := by nlinarith
    have h2 : b₀ * |Ph - P| ≤ 2 * (k * tol) := by
      apply mul_le_mul (by linarith) hdiff (abs_nonneg _) (by norm_num)
    linarith
  -- the bisection
  have ht0 : 0 ≤ fTarget lam τ q := by
    unfold fTarget
    apply mul_nonneg (lowerSqrt_nonneg _ _)
    exact prod_nonneg fun i _ => (inv_pos.mpr (CpolyQ_pos _ _)).le
  obtain ⟨hlo, hhi, hle⟩ := fIndex_spec lam τ q ht0
  rw [← hr] at hlo hhi hle
  set B : ℝ := (2 : ℝ) ^ e with hB
  have hB0 : 0 < B := by positivity
  have hBinv : B⁻¹ ≤ (τ : ℝ) / 2 := by
    have := inv_two_pow_gridExp_le_real (tol := τ / 2) (by positivity)
    rw [hB, he, fGrid]; push_cast at this; exact this
  set u : ℝ := (r : ℝ) / B with hu
  set u' : ℝ := ((r : ℝ) + 1) / B with hu'
  have huu' : u' = u + B⁻¹ := by rw [hu, hu']; field_simp
  have hu0 : 0 ≤ u := by positivity
  have hu'2 : u' ≤ 2 := by
    rw [hu', div_le_iff₀ hB0]
    have : ((r + 1 : ℕ) : ℝ) ≤ ((2 * 2 ^ e : ℕ) : ℝ) := by exact_mod_cast hle
    push_cast at this; linarith
  have hBi0 : 0 < B⁻¹ := inv_pos.mpr hB0
  have hu2 : u ≤ 2 := by linarith
  -- the test at `r` and `r + 1`, in `ℝ`
  have hcu : (((r : ℚ) / 2 ^ e : ℚ) : ℝ) = u := by rw [hu, hB]; push_cast; rfl
  have hcu' : ((((r + 1 : ℕ) : ℚ) / 2 ^ e : ℚ) : ℝ) = u' := by rw [hu', hB]; push_cast; rfl
  have hSu : Spoly m u ≤ t := by
    have h := hlo
    simp only [fTest, decide_eq_true_eq] at h
    have h' : ((SpolyQ m ((r : ℚ) / 2 ^ e) : ℚ) : ℝ) ≤ (fTarget lam τ q : ℝ) :=
      Rat.cast_le.mpr h
    rw [SpolyQ_cast, hcu] at h'
    exact h'
  have hSu' : u' = 2 ∨ t < Spoly m u' := by
    rcases hhi with h | h
    · left
      rw [hu', div_eq_iff hB0.ne']
      have : ((r + 1 : ℕ) : ℝ) = ((2 * 2 ^ e : ℕ) : ℝ) := by rw [h]
      push_cast at this; rw [this, hB]
    · right
      simp only [fTest, decide_eq_false_iff_not, not_le] at h
      have h' : (fTarget lam τ q : ℝ) < ((SpolyQ m (((r + 1 : ℕ) : ℚ) / 2 ^ e) : ℚ) : ℝ) :=
        Rat.cast_lt.mpr h
      rw [SpolyQ_cast, hcu'] at h'
      exact h'
  -- polynomial estimates at `u`, `u'`, `u*`
  have hS_us := abs_Spoly_sub_sinh_le hOK (x := us) (by rw [abs_of_nonneg hus2.1]; linarith)
  have hS_u := abs_Spoly_sub_sinh_le hOK (x := u) (by rw [abs_of_nonneg hu0]; linarith)
  -- upper bound `u ≤ u* + (2k+2) tol`
  have hup : u ≤ us + (2 * k + 2) * tol := by
    rcases le_or_gt u us with h | h
    · nlinarith
    · have hmono := Spoly_sub_ge m h.le
      have := (abs_le.mp hS_us).1
      have := (abs_le.mp hst).1
      linarith
  -- lower bound `u' ≥ u* − (2k+2) tol`
  have hdown : us - (2 * k + 2) * tol ≤ u' := by
    rcases le_or_gt us u' with h | h
    · nlinarith
    · rcases hSu' with h2 | h2
      · linarith [hus2.2]
      · have hmono := Spoly_sub_ge m h.le
        have := (abs_le.mp hS_us).2
        have := (abs_le.mp hst).2
        linarith
  -- assemble
  have htolk : (2 * (k : ℝ) + 2) * tol = τ / 4 := by
    rw [htol, fTol]; push_cast; field_simp; ring
  have hval : (evalFQ lam τ q : ℝ) = u := by
    rw [evalFQ, hu, hB, ← hr, ← he]; push_cast; ring
  rw [hval, abs_le]
  have hτ0 : (0 : ℝ) < τ := by exact_mod_cast hτ
  rw [htolk] at hup hdown
  constructor <;> linarith

/-- `evalFQ` is a dyadic number in `[0, 2]`. -/
theorem evalFQ_mem (lam τ : ℚ) {k : ℕ} (q : Fin k → ℚ) :
    0 ≤ evalFQ lam τ q ∧ evalFQ lam τ q ≤ 2 := by
  have ht0 : 0 ≤ fTarget lam τ q := by
    unfold fTarget
    apply mul_nonneg (lowerSqrt_nonneg _ _)
    exact prod_nonneg fun i _ => (inv_pos.mpr (CpolyQ_pos _ _)).le
  obtain ⟨-, -, hle⟩ := fIndex_spec lam τ q ht0
  unfold evalFQ
  refine ⟨by positivity, ?_⟩
  rw [div_le_iff₀ (by positivity)]
  have : ((fIndex lam τ q + 1 : ℕ) : ℚ) ≤ ((2 * 2 ^ fGrid τ : ℕ) : ℚ) := by exact_mod_cast hle
  push_cast at this
  linarith

/-- The bisection index stays below `2·2^{fGrid τ}` (bit length of the output numerator). -/
theorem fIndex_lt (lam τ : ℚ) {k : ℕ} (q : Fin k → ℚ) : fIndex lam τ q < 2 * 2 ^ fGrid τ := by
  have ht0 : 0 ≤ fTarget lam τ q := by
    unfold fTarget
    apply mul_nonneg (lowerSqrt_nonneg _ _)
    exact prod_nonneg fun i _ => (inv_pos.mpr (CpolyQ_pos _ _)).le
  obtain ⟨-, -, hle⟩ := fIndex_spec lam τ q ht0
  omega

/-- **`F` at the critical activity**: `|evalF d τ q − F(q)| ≤ τ` for `d ≥ 2`, `τ > 0`. -/
theorem abs_evalF_sub_angF_le {d : ℕ} (hd : 2 ≤ d) {τ : ℚ} (hτ : 0 < τ) (q : Fin d → ℚ) :
    |(evalF d τ q : ℝ) - angF (lamC d) (fun i => (q i : ℝ))| ≤ τ := by
  have h := abs_evalFQ_sub_angF_le (lamQ_nonneg hd) (lamQ_le_four hd) hτ q
  rwa [lamQ_cast] at h

/-! ### The top ratio -/

/-- Tolerance for `sech ≈ 1/C` in the top ratio: `θ/(16Δ)`. -/
def topTol (D : ℕ) (θ : ℚ) : ℚ := θ / (16 * (D : ℚ))

/-- Series order used for the top ratio. -/
def topOrder (D : ℕ) (θ : ℚ) : ℕ := truncOrder (topTol D θ)

/-- The approximate odds `lam ∏_i C(y_i)^{-2}`. -/
def topOdds (lam : ℚ) (D : ℕ) (θ : ℚ) {k : ℕ} (y : Fin k → ℚ) : ℚ :=
  lam * ∏ i, ((CpolyQ (topOrder D θ) (y i))⁻¹) ^ 2

/-- **The top ratio** `1 + λ ∏ sech² y_i`, within `θ`, already projected into `[1, 1 + λ]`. -/
def topRatioQ (lam : ℚ) (D : ℕ) (θ : ℚ) {k : ℕ} (y : Fin k → ℚ) : ℚ :=
  1 + min lam (roundDown (topOdds lam D θ y) (θ / 2))

/-- The top ratio at the critical activity, `Δ = d + 1`. -/
def topRatio (d : ℕ) (θ : ℚ) {k : ℕ} (y : Fin k → ℚ) : ℚ := topRatioQ (lamQ d) (d + 1) θ y

theorem topRatioQ_mem {lam : ℚ} (hlam0 : 0 ≤ lam) (D : ℕ) (θ : ℚ) {k : ℕ} (y : Fin k → ℚ) :
    1 ≤ topRatioQ lam D θ y ∧ topRatioQ lam D θ y ≤ 1 + lam := by
  unfold topRatioQ
  have h0 : 0 ≤ topOdds lam D θ y := by
    unfold topOdds
    exact mul_nonneg hlam0 (prod_nonneg fun i _ => sq_nonneg _)
  have h1 := roundDown_nonneg h0 (θ / 2)
  constructor
  · have : 0 ≤ min lam (roundDown (topOdds lam D θ y) (θ / 2)) := le_min hlam0 h1
    linarith
  · have := min_le_left lam (roundDown (topOdds lam D θ y) (θ / 2))
    linarith

/-- **Correctness of the top ratio.** -/
theorem abs_topRatioQ_sub_le {lam θ : ℚ} (hlam0 : 0 ≤ lam) (hlam : lam ≤ 4) (hθ : 0 < θ)
    {D k : ℕ} (hD : 0 < D) (hk : k ≤ D) (y : Fin k → ℚ) :
    |(topRatioQ lam D θ y : ℝ) - (1 + (lam : ℝ) * ∏ i, ((cosh (y i : ℝ))⁻¹) ^ 2)| ≤ θ := by
  set tol := topTol D θ with htol
  set m := topOrder D θ with hm
  have htol0 : 0 < tol := by rw [htol, topTol]; positivity
  have hOK : OrderOK m (tol : ℝ) := orderOK_truncOrder htol0
  have hlamR0 : (0 : ℝ) ≤ lam := by exact_mod_cast hlam0
  have hlamR : (lam : ℝ) ≤ 4 := by exact_mod_cast hlam
  set T : ℝ := (lam : ℝ) * ∏ i, ((cosh (y i : ℝ))⁻¹) ^ 2 with hT
  set A : ℝ := (topOdds lam D θ y : ℝ) with hA
  have hA' : A = (lam : ℝ) * ∏ i, ((Cpoly m (y i : ℝ))⁻¹) ^ 2 := by
    rw [hA, topOdds]; push_cast; rfl
  -- factor bounds
  have hsq : ∀ i, |((Cpoly m (y i : ℝ))⁻¹) ^ 2 - ((cosh (y i : ℝ))⁻¹) ^ 2| ≤ 2 * tol := by
    intro i
    have ha0 := inv_pos.mpr (Cpoly_pos m (y i : ℝ))
    have ha1 := inv_le_one_of_one_le₀ (one_le_Cpoly m (y i : ℝ))
    have hs0 := inv_pos.mpr (cosh_pos (y i : ℝ))
    have hs1 := inv_le_one_of_one_le₀ (one_le_cosh (y i : ℝ))
    have hd := abs_inv_Cpoly_sub_sech_le hOK (y i : ℝ)
    rw [sq_sub_sq, abs_mul, abs_of_pos (by linarith : (0 : ℝ) < _ + _)]
    nlinarith [abs_nonneg ((Cpoly m (y i : ℝ))⁻¹ - (cosh (y i : ℝ))⁻¹)]
  have hprod : |∏ i, ((Cpoly m (y i : ℝ))⁻¹) ^ 2 - ∏ i, ((cosh (y i : ℝ))⁻¹) ^ 2| ≤
      k * (2 * tol) := by
    have h := Check.abs_prod_sub_prod_le univ (fun i => ((Cpoly m (y i : ℝ))⁻¹) ^ 2)
      (fun i => ((cosh (y i : ℝ))⁻¹) ^ 2)
      (fun i _ => by
        rw [abs_of_nonneg (sq_nonneg _)]
        exact pow_le_one₀ (inv_pos.mpr (Cpoly_pos m _)).le
          (inv_le_one_of_one_le₀ (one_le_Cpoly m _)))
      (fun i _ => by
        rw [abs_of_nonneg (sq_nonneg _)]
        exact pow_le_one₀ (inv_pos.mpr (cosh_pos _)).le (inv_le_one_of_one_le₀ (one_le_cosh _)))
    refine le_trans h ?_
    have : ∑ i : Fin k, |((Cpoly m (y i : ℝ))⁻¹) ^ 2 - ((cosh (y i : ℝ))⁻¹) ^ 2| ≤
        ∑ _i : Fin k, 2 * (tol : ℝ) := sum_le_sum fun i _ => hsq i
    simpa using this
  have hktol : (k : ℝ) * (2 * tol) ≤ θ / 8 := by
    have hkD : (k : ℝ) ≤ D := by exact_mod_cast hk
    have hD0 : (0 : ℝ) < D := by exact_mod_cast hD
    have e : (tol : ℝ) = θ / (16 * D) := by rw [htol, topTol]; push_cast; ring
    rw [e]
    have hθ0 : (0 : ℝ) < θ := by exact_mod_cast hθ
    rw [show (k : ℝ) * (2 * (θ / (16 * D))) = (k / D) * (θ / 8) by field_simp; ring]
    have : (k : ℝ) / D ≤ 1 := by rw [div_le_one hD0]; exact hkD
    nlinarith
  have hAT : |A - T| ≤ θ / 2 := by
    rw [hA', hT, ← mul_sub, abs_mul, abs_of_nonneg hlamR0]
    have := le_trans hprod hktol
    nlinarith [abs_nonneg (∏ i, ((Cpoly m (y i : ℝ))⁻¹) ^ 2 - ∏ i, ((cosh (y i : ℝ))⁻¹) ^ 2)]
  -- rounding
  set ρ := roundDown (topOdds lam D θ y) (θ / 2) with hρ
  have hρ1 : (ρ : ℝ) ≤ A := by rw [hA]; exact_mod_cast roundDown_le _ _
  have hρ2 : A - θ / 2 < ρ := by
    have := sub_lt_roundDown (x := topOdds lam D θ y) (δ := θ / 2) (by positivity)
    rw [hA]; exact_mod_cast this
  have hT_le : T ≤ lam := by
    rw [hT]
    have : ∏ i, ((cosh (y i : ℝ))⁻¹) ^ 2 ≤ 1 :=
      prod_le_one₀ (fun i _ => sq_nonneg _)
        (fun i _ => pow_le_one₀ (inv_pos.mpr (cosh_pos _)).le
          (inv_le_one_of_one_le₀ (one_le_cosh _)))
    nlinarith
  unfold topRatioQ
  rw [← hρ]
  push_cast
  have hAT' := abs_le.mp hAT
  rcases le_total (lam : ℝ) ρ with h | h
  · rw [min_eq_left h, abs_le]; constructor <;> linarith
  · rw [min_eq_right h, abs_le]; constructor <;> linarith

/-- **The top ratio at the critical activity** (`Δ = d + 1`, at most `Δ` angles). -/
theorem abs_topRatio_sub_le {d : ℕ} (hd : 2 ≤ d) {θ : ℚ} (hθ : 0 < θ) {k : ℕ} (hk : k ≤ d + 1)
    (y : Fin k → ℚ) :
    |(topRatio d θ y : ℝ) - (1 + lamC d * ∏ i, ((cosh (y i : ℝ))⁻¹) ^ 2)| ≤ θ := by
  have h := abs_topRatioQ_sub_le (lamQ_nonneg hd) (lamQ_le_four hd) hθ (Nat.succ_pos d) hk y
  rwa [lamQ_cast] at h

/-! ### Projections -/

/-- Projection of an angle estimate onto `[0, 2]`. -/
def projAngle (x : ℚ) : ℚ := clampQ 0 2 x

/-- Projection of a ratio estimate onto `[1, 1 + λ_c(d)]`. -/
def projRatio (d : ℕ) (x : ℚ) : ℚ := clampQ 1 (1 + lamQ d) x

theorem abs_projAngle_sub_le (x : ℚ) {t : ℝ} (h0 : 0 ≤ t) (h2 : t ≤ 2) :
    |(projAngle x : ℝ) - t| ≤ |(x : ℝ) - t| :=
  abs_clampQ_sub_le x (by simpa using h0) (by simpa using h2)

theorem abs_projRatio_sub_le (d : ℕ) (x : ℚ) {t : ℝ} (h1 : 1 ≤ t) (h2 : t ≤ 1 + lamC d) :
    |(projRatio d x : ℝ) - t| ≤ |(x : ℝ) - t| :=
  abs_clampQ_sub_le x (by simpa using h1) (by push_cast; exact h2)

end CriticalCounting.Walks.HardCore.Arith
