import CritFPTAS.SCObsDefsPlan

/-!
# SC-OBS (obligation `scobs`): node `lr_conj` (node file)

Frozen statement: `CritFPTAS.SCObs.lr_conj : LrConjStmt` (`lean/CritFPTAS/SCObsSubNodes.lean:28`;
proposition `LrConjStmt`, `lean/CritFPTAS/SCObsDefsPlan.lean:112`); report
`formalization/reports/SCOBS-design.md` §11.3 (node table, hint) and §12.lr_conj.
May assume: none.

**Source** (observations.md §3): "On the box the conjugate at `i` has strong convexity at least
`2C/w_i` … Its derivative is the inverse of `x↦θw_i(x³+B_ix)`, whose slope on the inverse image is
at most `w_i(3θ^{1/3}h_0^{2/3}+θB_i)`."

**Proof.** Write `f(y) = θw(y³+By) = φ'(y)` for `φ(x) = θw(x⁴/4+Bx²/2)` (`phiO`).
* Bregman identity (`lr_conj_bregman`): `(f(y)y − φ(y)) − (f(y)x − φ(x)) =
  θw((x−y)²((x+y)²+2y²)/4 + B(x−y)²/2) ≥ 0`, so `x ↦ f(y)x − φ(x)` is maximal at `y`; hence
  `φ^*(f(y)) = f(y)y − φ(y)` (`IsGreatest.csSup_eq`), the range is bounded above, and (2) is
  `le_csSup` once every `h` is some `f(y)`.
* (1): `f` is continuous, `f(M) ≥ h ≥ f(−M)` for `M = |h|/(θw) + 1`; `intermediate_value_Icc`.
  `f` is strictly increasing (`Odd.strictMono_pow`).
* (4): for `h = f(y)`, `h' = f(y')`, the Bregman inequality twice gives
  `0 ≤ φ^*(h') − φ^*(h) − (h'−h)y ≤ (y'−y)(h'−h)`; if `|h'−h| < δ = min(f(y+c)−f(y), f(y)−f(y−c))`
  then `|y'−y| ≤ c` by monotonicity, so the remainder is `≤ c|h'−h|`
  (`hasDerivAt_iff_isLittleO`, `Asymptotics.isLittleO_iff`). No inverse-function machinery needed.
* (5): with `h = f(a)`, `h' = f(b)`, the left side is the Bregman divergence
  `φ^*(h') − φ^*(h) − a(h'−h) = θw(a−b)²(P/4 + B/2)`, `P = a²+2ab+3b²`, and
  `h'−h = θw(b−a)(Q+B)`, `Q = a²+ab+b²`. On the box `θ|y|³ ≤ h₀`, hence `θy² ≤ m := θ^{1/3}h₀^{2/3}`
  (`m³ = θh₀²`, `le_of_pow_le_pow_left₀`). The claim reduces to the polynomial inequality
  `θ(Q+B)² ≤ (3m+θB)(P/2+B)`, which is the identity
  `(3m+θB)(P/2+B) − θ(Q+B)² = ½[(3m−2θa²−θb²)P + θ((a−b)b)²] + B[(3m−2θa²−θb²) + θ(a−b)²/2]`
  with `3m − 2θa² − θb² ≥ 0` and `P = (a+b)² + 2b² ≥ 0` (`lr_conj_strong`). This replaces the
  planner's integration route (no `MonotoneOn.convexOn_of_deriv` needed).
* (6): `10θw((x²+B)a²+a⁴) − (φ(x+2a) − φ(x) − 2af(x)) = θw(4(a(x−a))² + 2a⁴ + 8Ba²) ≥ 0`.

Reuse (exact names): Mathlib `IsGreatest.csSup_eq`, `le_csSup`, `intermediate_value_Icc`,
`Odd.strictMono_pow`, `hasDerivAt_iff_isLittleO`, `Asymptotics.isLittleO_iff`,
`Metric.ball_mem_nhds`, `Real.rpow_inv_natCast_pow`, `Real.rpow_mul_natCast`, `Real.rpow_natCast`,
`le_of_pow_le_pow_left₀`, `div_le_iff₀`; the conjugate pattern of `N.lr_terminal`
(`SCObsN_done.lean`, the square identity `(y−x)²((y+x)²+2x²)`).
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace CritFPTAS.SCObs.N

/-- Bregman identity for `φ(x) = θw(x⁴/4 + Bx²/2)` at the tangent point `y`. -/
theorem lr_conj_bregman (θ wi B x y : ℝ) :
    (θ * wi * (y ^ 3 + B * y) * y - phiO θ wi B y) -
        (θ * wi * (y ^ 3 + B * y) * x - phiO θ wi B x) =
      θ * wi * ((x - y) ^ 2 * ((x + y) ^ 2 + 2 * y ^ 2) / 4 + B * (x - y) ^ 2 / 2) := by
  unfold phiO; ring

/-- `x ↦ φ'(y) x − φ(x)` is maximal at `x = y`. -/
theorem lr_conj_tangent {θ wi B : ℝ} (hθ : 0 < θ) (hw : 0 < wi) (hB : 0 ≤ B) (x y : ℝ) :
    θ * wi * (y ^ 3 + B * y) * x - phiO θ wi B x ≤
      θ * wi * (y ^ 3 + B * y) * y - phiO θ wi B y := by
  have h := lr_conj_bregman θ wi B x y
  have : 0 ≤ θ * wi * ((x - y) ^ 2 * ((x + y) ^ 2 + 2 * y ^ 2) / 4 + B * (x - y) ^ 2 / 2) := by
    positivity
  linarith

/-- Fenchel equality: `φ^*(φ'(y)) = φ'(y) y − φ(y)`. -/
theorem lr_conj_star_eq {θ wi B : ℝ} (hθ : 0 < θ) (hw : 0 < wi) (hB : 0 ≤ B) (y : ℝ) :
    phiStarO θ wi B (θ * wi * (y ^ 3 + B * y)) =
      θ * wi * (y ^ 3 + B * y) * y - phiO θ wi B y := by
  unfold phiStarO
  refine IsGreatest.csSup_eq ⟨⟨y, rfl⟩, ?_⟩
  rintro _ ⟨x, rfl⟩
  exact lr_conj_tangent hθ hw hB x y

/-- `φ'` is strictly increasing. -/
theorem lr_conj_strictMono {θ wi B : ℝ} (hθ : 0 < θ) (hw : 0 < wi) (hB : 0 ≤ B) :
    StrictMono (fun y : ℝ => θ * wi * (y ^ 3 + B * y)) := by
  intro a b hab
  have h3 : a ^ 3 < b ^ 3 := Odd.strictMono_pow (by decide) hab
  have hB' : B * a ≤ B * b := mul_le_mul_of_nonneg_left hab.le hB
  exact mul_lt_mul_of_pos_left (by linarith) (mul_pos hθ hw)

/-- `φ'` is onto (IVT on `[−M, M]`, `M = |h|/(θw) + 1`). -/
theorem lr_conj_surj {θ wi B : ℝ} (hθ : 0 < θ) (hw : 0 < wi) (hB : 0 ≤ B) (h : ℝ) :
    ∃ y : ℝ, θ * wi * (y ^ 3 + B * y) = h := by
  have hc0 : 0 < θ * wi := mul_pos hθ hw
  have hq0 : 0 ≤ |h| / (θ * wi) := div_nonneg (abs_nonneg h) hc0.le
  have hcM : θ * wi * (|h| / (θ * wi) + 1) = |h| + θ * wi := by
    rw [mul_add, mul_div_cancel₀ _ hc0.ne', mul_one]
  have hM1 : (1 : ℝ) ≤ |h| / (θ * wi) + 1 := by linarith
  have hM3 : |h| / (θ * wi) + 1 ≤ (|h| / (θ * wi) + 1) ^ 3 := by
    nlinarith [mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ |h| / (θ * wi) + 1)
      (by linarith : (0 : ℝ) ≤ |h| / (θ * wi))) (by linarith : (0 : ℝ) ≤ |h| / (θ * wi) + 2)]
  have hBM : 0 ≤ B * (|h| / (θ * wi) + 1) := mul_nonneg hB (by linarith)
  have hge : θ * wi * (|h| / (θ * wi) + 1) ≤
      θ * wi * ((|h| / (θ * wi) + 1) ^ 3 + B * (|h| / (θ * wi) + 1)) :=
    mul_le_mul_of_nonneg_left (by linarith) hc0.le
  have hup : h ≤ θ * wi * ((|h| / (θ * wi) + 1) ^ 3 + B * (|h| / (θ * wi) + 1)) := by
    linarith [le_abs_self h]
  have hlo : θ * wi * ((-(|h| / (θ * wi) + 1)) ^ 3 + B * (-(|h| / (θ * wi) + 1))) ≤ h := by
    have e : θ * wi * ((-(|h| / (θ * wi) + 1)) ^ 3 + B * (-(|h| / (θ * wi) + 1))) =
        -(θ * wi * ((|h| / (θ * wi) + 1) ^ 3 + B * (|h| / (θ * wi) + 1))) := by ring
    rw [e]
    linarith [neg_abs_le h]
  have hcont : ContinuousOn (fun y : ℝ => θ * wi * (y ^ 3 + B * y))
      (Set.Icc (-(|h| / (θ * wi) + 1)) (|h| / (θ * wi) + 1)) :=
    (by fun_prop : Continuous (fun y : ℝ => θ * wi * (y ^ 3 + B * y))).continuousOn
  obtain ⟨y, -, hy⟩ := intermediate_value_Icc (by linarith) hcont ⟨hlo, hup⟩
  exact ⟨y, hy⟩

/-- The two-sided bound on the increment of `φ^*` between `φ'(y)` and `φ'(y')`. -/
theorem lr_conj_sandwich {θ wi B : ℝ} (hθ : 0 < θ) (hw : 0 < wi) (hB : 0 ≤ B) (y y' : ℝ) :
    0 ≤ phiStarO θ wi B (θ * wi * (y' ^ 3 + B * y')) - phiStarO θ wi B (θ * wi * (y ^ 3 + B * y)) -
        (θ * wi * (y' ^ 3 + B * y') - θ * wi * (y ^ 3 + B * y)) * y ∧
      phiStarO θ wi B (θ * wi * (y' ^ 3 + B * y')) - phiStarO θ wi B (θ * wi * (y ^ 3 + B * y)) -
        (θ * wi * (y' ^ 3 + B * y') - θ * wi * (y ^ 3 + B * y)) * y ≤
        (y' - y) * (θ * wi * (y' ^ 3 + B * y') - θ * wi * (y ^ 3 + B * y)) := by
  rw [lr_conj_star_eq hθ hw hB y, lr_conj_star_eq hθ hw hB y']
  have t1 := lr_conj_tangent hθ hw hB y y'
  have t2 := lr_conj_tangent hθ hw hB y' y
  constructor <;> nlinarith [t1, t2]

/-- (4): `(φ^*)'(φ'(y)) = y`. -/
theorem lr_conj_deriv {θ wi B : ℝ} (hθ : 0 < θ) (hw : 0 < wi) (hB : 0 ≤ B) (y : ℝ) :
    HasDerivAt (phiStarO θ wi B) y (θ * wi * (y ^ 3 + B * y)) := by
  have hmono := lr_conj_strictMono hθ hw hB
  rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  have hδ1 : 0 < θ * wi * ((y + c) ^ 3 + B * (y + c)) - θ * wi * (y ^ 3 + B * y) := by
    have := hmono (show y < y + c by linarith); simp only at this; linarith
  have hδ2 : 0 < θ * wi * (y ^ 3 + B * y) - θ * wi * ((y - c) ^ 3 + B * (y - c)) := by
    have := hmono (show y - c < y by linarith); simp only at this; linarith
  have hδ0 := lt_min hδ1 hδ2
  filter_upwards [Metric.ball_mem_nhds (θ * wi * (y ^ 3 + B * y)) hδ0] with h' hh'
  rw [Metric.mem_ball, Real.dist_eq] at hh'
  obtain ⟨y', rfl⟩ := lr_conj_surj hθ hw hB h'
  have hm1 := min_le_left (θ * wi * ((y + c) ^ 3 + B * (y + c)) - θ * wi * (y ^ 3 + B * y))
    (θ * wi * (y ^ 3 + B * y) - θ * wi * ((y - c) ^ 3 + B * (y - c)))
  have hm2 := min_le_right (θ * wi * ((y + c) ^ 3 + B * (y + c)) - θ * wi * (y ^ 3 + B * y))
    (θ * wi * (y ^ 3 + B * y) - θ * wi * ((y - c) ^ 3 + B * (y - c)))
  have habs := abs_lt.mp hh'
  have hyc : |y' - y| ≤ c := by
    rw [abs_le]
    constructor
    · by_contra hlt
      push Not at hlt
      have := hmono (show y' < y - c by linarith)
      simp only at this
      linarith
    · by_contra hlt
      push Not at hlt
      have := hmono (show y + c < y' by linarith)
      simp only at this
      linarith
  obtain ⟨s1, s2⟩ := lr_conj_sandwich hθ hw hB y y'
  rw [Real.norm_eq_abs, Real.norm_eq_abs, smul_eq_mul, abs_of_nonneg s1]
  calc _ ≤ (y' - y) * (θ * wi * (y' ^ 3 + B * y') - θ * wi * (y ^ 3 + B * y)) := s2
    _ ≤ |y' - y| * |θ * wi * (y' ^ 3 + B * y') - θ * wi * (y ^ 3 + B * y)| := by
        rw [← abs_mul]; exact le_abs_self _
    _ ≤ c * |θ * wi * (y' ^ 3 + B * y') - θ * wi * (y ^ 3 + B * y)| :=
        mul_le_mul_of_nonneg_right hyc (abs_nonneg _)

/-- On the box: `|φ'(y)| ≤ h₀w ⇒ θy² ≤ θ^{1/3}h₀^{2/3}`. -/
theorem lr_conj_box {θ wi B h₀ : ℝ} (hθ : 0 < θ) (hw : 0 < wi) (hB : 0 ≤ B) (hh₀ : 0 < h₀)
    (y : ℝ) (hy : |θ * wi * (y ^ 3 + B * y)| ≤ h₀ * wi) :
    θ * y ^ 2 ≤ θ ^ ((1 : ℝ) / 3) * h₀ ^ ((2 : ℝ) / 3) := by
  have hc0 : 0 < θ * wi := mul_pos hθ hw
  have e : |θ * wi * (y ^ 3 + B * y)| = θ * wi * (|y| * (y ^ 2 + B)) := by
    rw [show y ^ 3 + B * y = y * (y ^ 2 + B) by ring, abs_mul, abs_of_pos hc0, abs_mul,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ y ^ 2 + B)]
  rw [e] at hy
  have hy3 : |y| ^ 3 ≤ |y| * (y ^ 2 + B) := by
    rw [show |y| ^ 3 = |y| * |y| ^ 2 by ring, sq_abs]
    nlinarith [abs_nonneg y, mul_nonneg (abs_nonneg y) hB]
  have h1 : (θ * |y| ^ 3) * wi ≤ h₀ * wi := by
    have := mul_le_mul_of_nonneg_left hy3 hc0.le
    nlinarith
  have h2 : θ * |y| ^ 3 ≤ h₀ := le_of_mul_le_mul_right h1 hw
  have h3 : 0 ≤ θ * |y| ^ 3 := by positivity
  -- `m³ = θ h₀²`
  have e1 : (θ ^ ((1 : ℝ) / 3)) ^ 3 = θ := by
    rw [show (1 : ℝ) / 3 = ((3 : ℕ) : ℝ)⁻¹ by norm_num]
    exact Real.rpow_inv_natCast_pow hθ.le (by norm_num)
  have e2 : (h₀ ^ ((2 : ℝ) / 3)) ^ 3 = h₀ ^ 2 := by
    rw [← Real.rpow_mul_natCast hh₀.le, show (2 : ℝ) / 3 * ((3 : ℕ) : ℝ) = ((2 : ℕ) : ℝ) by
      norm_num, Real.rpow_natCast]
  have hm0 : 0 ≤ θ ^ ((1 : ℝ) / 3) * h₀ ^ ((2 : ℝ) / 3) := by positivity
  refine le_of_pow_le_pow_left₀ (n := 3) (by norm_num) hm0 ?_
  have e3 : (θ * y ^ 2) ^ 3 = θ * (θ * |y| ^ 3) ^ 2 := by
    rw [show (θ * |y| ^ 3) ^ 2 = θ ^ 2 * (|y| ^ 2) ^ 3 by ring, sq_abs]; ring
  rw [e3, mul_pow (θ ^ ((1 : ℝ) / 3)) (h₀ ^ ((2 : ℝ) / 3)) 3, e1, e2]
  have : (θ * |y| ^ 3) ^ 2 ≤ h₀ ^ 2 := pow_le_pow_left₀ h3 h2 2
  exact mul_le_mul_of_nonneg_left this hθ.le

/-- (5), polynomial core: the Bregman divergence of `φ` dominates `(φ'(b) − φ'(a))²/(2w(3st+θB))`
when `θa² ≤ st` and `θb² ≤ st`. -/
theorem lr_conj_strong {θ wi B : ℝ} (hθ : 0 < θ) (hw : 0 < wi) (hB : 0 ≤ B) (s t a b : ℝ)
    (ha : θ * a ^ 2 ≤ s * t) (hb : θ * b ^ 2 ≤ s * t) :
    (θ * wi * (b ^ 3 + B * b) - θ * wi * (a ^ 3 + B * a)) ^ 2 ≤
      ((θ * wi * (b ^ 3 + B * b) * b - phiO θ wi B b) -
          (θ * wi * (a ^ 3 + B * a) * a - phiO θ wi B a) -
          a * (θ * wi * (b ^ 3 + B * b) - θ * wi * (a ^ 3 + B * a))) *
        (2 * wi * (3 * s * t + θ * B)) := by
  have hE : 0 ≤ 3 * (s * t) - 2 * θ * a ^ 2 - θ * b ^ 2 := by linarith
  have hP : 0 ≤ a ^ 2 + 2 * a * b + 3 * b ^ 2 := by nlinarith [sq_nonneg (a + b), sq_nonneg b]
  have inner : 0 ≤ (3 * (s * t) + θ * B) * ((a ^ 2 + 2 * a * b + 3 * b ^ 2) / 2 + B) -
      θ * (a ^ 2 + a * b + b ^ 2 + B) ^ 2 := by
    nlinarith [mul_nonneg hE hP, mul_nonneg hθ.le (sq_nonneg ((a - b) * b)), mul_nonneg hB hE,
      mul_nonneg hB (mul_nonneg hθ.le (sq_nonneg (a - b)))]
  have key : ((θ * wi * (b ^ 3 + B * b) * b - phiO θ wi B b) -
          (θ * wi * (a ^ 3 + B * a) * a - phiO θ wi B a) -
          a * (θ * wi * (b ^ 3 + B * b) - θ * wi * (a ^ 3 + B * a))) *
        (2 * wi * (3 * s * t + θ * B)) -
      (θ * wi * (b ^ 3 + B * b) - θ * wi * (a ^ 3 + B * a)) ^ 2 =
      θ * wi ^ 2 * (a - b) ^ 2 * ((3 * (s * t) + θ * B) * ((a ^ 2 + 2 * a * b + 3 * b ^ 2) / 2 + B) -
        θ * (a ^ 2 + a * b + b ^ 2 + B) ^ 2) := by
    unfold phiO; ring
  have : 0 ≤ θ * wi ^ 2 * (a - b) ^ 2 * ((3 * (s * t) + θ * B) *
      ((a ^ 2 + 2 * a * b + 3 * b ^ 2) / 2 + B) - θ * (a ^ 2 + a * b + b ^ 2 + B) ^ 2) :=
    mul_nonneg (by positivity) inner
  linarith

/-- (6): the quartic expansion bound. -/
theorem lr_conj_quartic {θ wi B : ℝ} (hθ : 0 < θ) (hw : 0 < wi) (hB : 0 ≤ B) (x a : ℝ) :
    phiO θ wi B (x + 2 * a) - phiO θ wi B x - 2 * a * (θ * wi * (x ^ 3 + B * x)) ≤
      10 * θ * wi * ((x ^ 2 + B) * a ^ 2 + a ^ 4) := by
  have key : 10 * θ * wi * ((x ^ 2 + B) * a ^ 2 + a ^ 4) -
      (phiO θ wi B (x + 2 * a) - phiO θ wi B x - 2 * a * (θ * wi * (x ^ 3 + B * x))) =
      θ * wi * (4 * (a * (x - a)) ^ 2 + 2 * a ^ 4 + 8 * B * a ^ 2) := by
    unfold phiO; ring
  have : 0 ≤ θ * wi * (4 * (a * (x - a)) ^ 2 + 2 * a ^ 4 + 8 * B * a ^ 2) := by positivity
  linarith

/-- **LR-CONJ** (observations.md §3): "On the box the conjugate at `i` has strong convexity at
least `2C/w_i` … Its derivative is the inverse of `x↦θw_i(x³+B_ix)`, whose slope on the inverse
image is at most `w_i(3θ^{1/3}h_0^{2/3}+θB_i)`." May assume: none. -/
theorem lr_conj : LrConjStmt := by
  intro θ wi B hθ hw hB
  refine ⟨lr_conj_surj hθ hw hB, ?_, ?_, lr_conj_deriv hθ hw hB, ?_, lr_conj_quartic hθ hw hB⟩
  · intro h x
    obtain ⟨y, rfl⟩ := lr_conj_surj hθ hw hB h
    unfold phiStarO
    refine le_csSup ⟨θ * wi * (y ^ 3 + B * y) * y - phiO θ wi B y, ?_⟩ ⟨x, rfl⟩
    rintro _ ⟨z, rfl⟩
    exact lr_conj_tangent hθ hw hB z y
  · intro y
    rw [lr_conj_star_eq hθ hw hB y]; ring
  · intro h₀ hh₀ h h' y hh hh' hy
    obtain ⟨y', rfl⟩ := lr_conj_surj hθ hw hB h'
    subst hy
    have b1 := lr_conj_box hθ hw hB hh₀ y hh
    have b2 := lr_conj_box hθ hw hB hh₀ y' hh'
    have hpos : 0 < 2 * wi * (3 * θ ^ ((1 : ℝ) / 3) * h₀ ^ ((2 : ℝ) / 3) + θ * B) := by
      have : 0 < θ ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hθ _
      have : 0 < h₀ ^ ((2 : ℝ) / 3) := Real.rpow_pos_of_pos hh₀ _
      have : 0 ≤ θ * B := mul_nonneg hθ.le hB
      positivity
    rw [div_le_iff₀ hpos, lr_conj_star_eq hθ hw hB y, lr_conj_star_eq hθ hw hB y']
    exact lr_conj_strong hθ hw hB _ _ y y' b1 b2

/-- The same theorem under the name requested by the prover task (`lr_conj_proof`). -/
theorem lr_conj_proof : LrConjStmt := lr_conj

end CritFPTAS.SCObs.N
