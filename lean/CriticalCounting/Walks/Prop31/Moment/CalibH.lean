import CriticalCounting.Walks.Prop31.Moment.PowerMean

/-!
# Moment/CalibH: the radial calibration `h` (B4.1.1)

Lane L10 of the Prop 3.1 campaign. Paper (`critical-counting-walks.tex`, §9.1, tex 712–722):

> Use small fixed `κ_0 > 0`, then `b = C_0 P_1` with large fixed `C_0`, and put
> `h(X) = (κ_0/b)(√(1 + b²|X|²) − 1)` … The radial function `h` is convex and `κ_0`-Lipschitz,
> with Hessian at least `c κ_0 b I` on the ball of radius `2/b`.

Points `X ∈ ℝ²` are written as two reals `(x₁, x₂)` (Euclidean norm `√(x₁² + x₂²)`); slot families
as two functions `p q : Fin d → ℝ`, `X_i = (p_i, q_i)`, `X̄ = (E p, E q)`, `V_X = E_i|X_i − X̄|²`.

Main statements (`κ_0 ≥ 0`, `b > 0`):
* `calibH_nonneg`, `calibH_le_quad`: `0 ≤ h(X) ≤ κ_0 b |X|²/2`;
* `calibH_lip`: `|h(X) − h(X')| ≤ κ_0 |X − X'|`; `calibH_neg`: `h(−X) = h(X)`;
* `calibH_jensen` (convexity): `h(X̄) ≤ E_i h(X_i)`;
* `calibH_strong` (strong convexity on the `1/b` ball): if `|X_i| ≤ 1/b` for all `i`, then
  `h(X̄) + (κ_0 b/6) V_X ≤ E_i h(X_i)`;
* `msq_eq`: `E_i|X_i|² = |X̄|² + V_X`.

Deviation: strong convexity is proved directly in averaged form on the ball of radius `1/b`
(all that B4.1.3(b) uses), with constant `κ_0 b/6` (blueprint: Hessian `≥ κ_0 b 5^{−3/2}` on the
`2/b` ball); the proof is algebraic (`√(1+|u|²)√(1+|v|²) ≥ 1 + u·v + |u − v|²/4` for `|u|,|v| ≤ 1`).
-/

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Finset Real

namespace CriticalCounting.Walks.Prop31.Moment

/-- The calibration `h(X) = (κ_0/b)(√(1 + b²(x₁² + x₂²)) − 1)`. -/
def calibH (κ0 b x1 x2 : ℝ) : ℝ := κ0 / b * (√(1 + b ^ 2 * (x1 ^ 2 + x2 ^ 2)) - 1)

variable {κ0 b : ℝ}

lemma calibH_nonneg (hκ : 0 ≤ κ0) (hb : 0 < b) (x1 x2 : ℝ) : 0 ≤ calibH κ0 b x1 x2 := by
  unfold calibH
  apply mul_nonneg (div_nonneg hκ hb.le)
  rw [sub_nonneg, Real.le_sqrt (by norm_num) (by positivity)]
  nlinarith [sq_nonneg x1, sq_nonneg x2, sq_nonneg b]

lemma calibH_zero : calibH κ0 b 0 0 = 0 := by simp [calibH]

lemma calibH_neg (x1 x2 : ℝ) : calibH κ0 b (-x1) (-x2) = calibH κ0 b x1 x2 := by
  simp [calibH]

/-- `h(X) ≤ κ_0 b |X|²/2`. -/
lemma calibH_le_quad (hκ : 0 ≤ κ0) (hb : 0 < b) (x1 x2 : ℝ) :
    calibH κ0 b x1 x2 ≤ κ0 * b * (x1 ^ 2 + x2 ^ 2) / 2 := by
  unfold calibH
  set t := b ^ 2 * (x1 ^ 2 + x2 ^ 2) with ht
  have ht0 : 0 ≤ t := by positivity
  have hs : √(1 + t) ≤ 1 + t / 2 := by
    rw [Real.sqrt_le_left (by positivity)]; nlinarith
  have h1 : κ0 / b * (√(1 + t) - 1) ≤ κ0 / b * (t / 2) :=
    mul_le_mul_of_nonneg_left (by linarith) (div_nonneg hκ hb.le)
  have e : κ0 / b * (t / 2) = κ0 * b * (x1 ^ 2 + x2 ^ 2) / 2 := by
    rw [ht]; field_simp
  linarith

/-- The key product bound: `√(1+|u|²)√(1+|v|²) ≥ 1 + u·v`. -/
lemma sqrt_mul_ge (u1 u2 v1 v2 : ℝ) :
    1 + (u1 * v1 + u2 * v2) ≤ √(1 + (u1 ^ 2 + u2 ^ 2)) * √(1 + (v1 ^ 2 + v2 ^ 2)) := by
  rw [← Real.sqrt_mul (by positivity)]
  apply Real.le_sqrt_of_sq_le
  nlinarith [sq_nonneg (u1 - v1), sq_nonneg (u2 - v2), sq_nonneg (u1 * v2 - u2 * v1)]

/-- `κ_0`-Lipschitz: `|h(X) − h(X')| ≤ κ_0 |X − X'|`. -/
lemma calibH_lip (hκ : 0 ≤ κ0) (hb : 0 < b) (x1 x2 y1 y2 : ℝ) :
    |calibH κ0 b x1 x2 - calibH κ0 b y1 y2| ≤ κ0 * √((x1 - y1) ^ 2 + (x2 - y2) ^ 2) := by
  set s := √(1 + b ^ 2 * (x1 ^ 2 + x2 ^ 2)) with hs
  set s' := √(1 + b ^ 2 * (y1 ^ 2 + y2 ^ 2)) with hs'
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs0' : 0 ≤ s' := Real.sqrt_nonneg _
  have hss : s ^ 2 = 1 + b ^ 2 * (x1 ^ 2 + x2 ^ 2) := Real.sq_sqrt (by positivity)
  have hss' : s' ^ 2 = 1 + b ^ 2 * (y1 ^ 2 + y2 ^ 2) := Real.sq_sqrt (by positivity)
  have hm := sqrt_mul_ge (b * x1) (b * x2) (b * y1) (b * y2)
  have e1 : 1 + ((b * x1) ^ 2 + (b * x2) ^ 2) = 1 + b ^ 2 * (x1 ^ 2 + x2 ^ 2) := by ring
  have e2 : 1 + ((b * y1) ^ 2 + (b * y2) ^ 2) = 1 + b ^ 2 * (y1 ^ 2 + y2 ^ 2) := by ring
  rw [e1, e2, ← hs, ← hs'] at hm
  -- `(s − s')² ≤ b² |X − X'|²`
  have hdiff : |s - s'| ≤ b * √((x1 - y1) ^ 2 + (x2 - y2) ^ 2) := by
    rw [← Real.sqrt_sq hb.le, ← Real.sqrt_mul (sq_nonneg b), ← Real.sqrt_sq_eq_abs]
    apply Real.sqrt_le_sqrt
    nlinarith
  unfold calibH
  rw [← hs, ← hs']
  have e : κ0 / b * (s - 1) - κ0 / b * (s' - 1) = κ0 / b * (s - s') := by ring
  rw [e, abs_mul, abs_of_nonneg (div_nonneg hκ hb.le)]
  calc κ0 / b * |s - s'| ≤ κ0 / b * (b * √((x1 - y1) ^ 2 + (x2 - y2) ^ 2)) :=
        mul_le_mul_of_nonneg_left hdiff (div_nonneg hκ hb.le)
    _ = _ := by field_simp

lemma sqrt_sq_add_le (a c : ℝ) : √(a ^ 2 + c ^ 2) ≤ |a| + |c| := by
  rw [Real.sqrt_le_left (by positivity)]
  nlinarith [abs_nonneg a, abs_nonneg c, sq_abs a, sq_abs c, abs_mul_abs_self a,
    abs_mul_abs_self c, mul_nonneg (abs_nonneg a) (abs_nonneg c)]

variable {d : ℕ} [NeZero d]

/-- `E_i|X_i|² = |X̄|² + V_X`. -/
lemma msq_eq (p q : Fin d → ℝ) :
    (∑ i, (p i ^ 2 + q i ^ 2)) / d =
      (((∑ i, p i) / d) ^ 2 + ((∑ i, q i) / d) ^ 2) +
        (∑ i, ((p i - (∑ k, p k) / d) ^ 2 + (q i - (∑ k, q k) / d) ^ 2)) / d := by
  have hp := varU_eq p ((∑ k, p k) / d)
  have hq := varU_eq q ((∑ k, q k) / d)
  simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero] at hp hq
  rw [sum_add_distrib, sum_add_distrib, add_div, add_div, ← hp, ← hq]
  unfold varU; ring

/-- Convexity (Jensen): `h(X̄) ≤ E_i h(X_i)`. -/
theorem calibH_jensen (hκ : 0 ≤ κ0) (hb : 0 < b) (p q : Fin d → ℝ) :
    calibH κ0 b ((∑ i, p i) / d) ((∑ i, q i) / d) ≤ (∑ i, calibH κ0 b (p i) (q i)) / d := by
  have hd := d_pos (d := d)
  -- Minkowski for the vectors `(1/d, b|p_i|/d, b|q_i|/d)`
  set f : Fin d → Fin 3 → ℝ := fun i k =>
    if k = 0 then 1 / d else if k = 1 then b * |p i| / d else b * |q i| / d with hf
  have hf0 : ∀ i k, 0 ≤ f i k := by
    intro i k; simp only [hf]; split_ifs <;> positivity
  have hM := mink_sum univ univ f hf0 (p := 2) (by norm_num)
  simp only [Fin.sum_univ_three, hf] at hM
  simp only [Fin.isValue, ↓reduceIte, one_ne_zero, Fin.reduceEq] at hM
  have hr2 : ∀ t : ℝ, t ^ (2 : ℝ) = t ^ 2 := fun t => rpow_two t
  simp_rw [hr2] at hM
  simp only [← Real.sqrt_eq_rpow] at hM
  -- right side: `Σ_i (1/d) √(1 + b²|X_i|²)`
  have eR : ∀ i, √((1 / (d : ℝ)) ^ 2 + (b * |p i| / d) ^ 2 + (b * |q i| / d) ^ 2) =
      √(1 + b ^ 2 * (p i ^ 2 + q i ^ 2)) / d := by
    intro i
    rw [Real.sqrt_eq_iff_mul_self_eq_of_pos (by positivity)]
    · rw [div_mul_div_comm, Real.mul_self_sqrt (by positivity)]
      field_simp; rw [sq_abs, sq_abs]; ring
  simp_rw [eR] at hM
  -- left side: `≥ √(1 + b²|X̄|²)`
  have eL1 : ∑ _i : Fin d, (1 / (d : ℝ)) = 1 := by
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp
  rw [eL1] at hM
  have habs : ∀ v : Fin d → ℝ, |(∑ i, v i) / d| ≤ ∑ i, b * |v i| / d / b := by
    intro v
    have : ∑ i, b * |v i| / d / b = (∑ i, |v i|) / d := by
      rw [← sum_div, ← sum_div, ← mul_sum]; field_simp
    rw [this, abs_div, abs_of_pos hd]
    exact div_le_div_of_nonneg_right (abs_sum_le_sum_abs _ _) hd.le
  have hL : √(1 + b ^ 2 * (((∑ i, p i) / d) ^ 2 + ((∑ i, q i) / d) ^ 2)) ≤
      √(1 ^ 2 + (∑ i, b * |p i| / d) ^ 2 + (∑ i, b * |q i| / d) ^ 2) := by
    apply Real.sqrt_le_sqrt
    have h1 := habs p
    have h2 := habs q
    have e1 : ∑ i, b * |p i| / d / b = (∑ i, b * |p i| / d) / b := by rw [sum_div]
    have e2 : ∑ i, b * |q i| / d / b = (∑ i, b * |q i| / d) / b := by rw [sum_div]
    rw [e1] at h1; rw [e2] at h2
    have k1 : b * |(∑ i, p i) / d| ≤ ∑ i, b * |p i| / d := by
      rwa [le_div_iff₀ hb, mul_comm] at h1
    have k2 : b * |(∑ i, q i) / d| ≤ ∑ i, b * |q i| / d := by
      rwa [le_div_iff₀ hb, mul_comm] at h2
    have k1' := pow_le_pow_left₀ (by positivity) k1 2
    have k2' := pow_le_pow_left₀ (by positivity) k2 2
    rw [mul_pow, sq_abs] at k1' k2'
    nlinarith
  have hfin := hL.trans hM
  unfold calibH
  rw [← sum_div] at hfin
  have e3 : (∑ i, κ0 / b * (√(1 + b ^ 2 * (p i ^ 2 + q i ^ 2)) - 1)) / d =
      κ0 / b * ((∑ i, √(1 + b ^ 2 * (p i ^ 2 + q i ^ 2))) / d - 1) := by
    rw [← mul_sum, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  rw [e3]
  exact mul_le_mul_of_nonneg_left (by linarith) (div_nonneg hκ hb.le)

/-- Pointwise strong convexity of `s(u) = √(1+|u|²)` on the unit ball:
`s(v) ≥ s(u) + u·(v−u)/s(u) + |v−u|²/6` for `|u|, |v| ≤ 1`. -/
lemma sqrt_strong (u1 u2 v1 v2 : ℝ) (hu : u1 ^ 2 + u2 ^ 2 ≤ 1) (hv : v1 ^ 2 + v2 ^ 2 ≤ 1) :
    √(1 + (u1 ^ 2 + u2 ^ 2)) + (u1 * (v1 - u1) + u2 * (v2 - u2)) / √(1 + (u1 ^ 2 + u2 ^ 2)) +
      ((v1 - u1) ^ 2 + (v2 - u2) ^ 2) / 6 ≤ √(1 + (v1 ^ 2 + v2 ^ 2)) := by
  set su := √(1 + (u1 ^ 2 + u2 ^ 2)) with hsu
  set sv := √(1 + (v1 ^ 2 + v2 ^ 2)) with hsv
  have hsu1 : 1 ≤ su := by rw [hsu, Real.le_sqrt (by norm_num) (by positivity)]; nlinarith
  have hsu2 : su ≤ 3 / 2 := by
    rw [hsu, Real.sqrt_le_left (by norm_num)]; nlinarith
  have hsv0 : 0 ≤ sv := Real.sqrt_nonneg _
  have hsuq : su ^ 2 = 1 + (u1 ^ 2 + u2 ^ 2) := Real.sq_sqrt (by positivity)
  have hsvq : sv ^ 2 = 1 + (v1 ^ 2 + v2 ^ 2) := Real.sq_sqrt (by positivity)
  set A := 1 + (u1 * v1 + u2 * v2) with hA
  set δ2 := (v1 - u1) ^ 2 + (v2 - u2) ^ 2 with hδ
  have hcs : (u1 * v1 + u2 * v2) ^ 2 ≤ 1 := by
    nlinarith [sq_nonneg (u1 * v2 - u2 * v1), sq_nonneg (u1 ^ 2 + u2 ^ 2 - (v1 ^ 2 + v2 ^ 2))]
  have hA0 : 0 ≤ A := by
    rw [hA]; nlinarith [sq_nonneg (u1 * v1 + u2 * v2 + 1)]
  -- `su · sv ≥ A + δ²/4`
  have hprod : A + δ2 / 4 ≤ su * sv := by
    have hsq : (A + δ2 / 4) ^ 2 ≤ (su * sv) ^ 2 := by
      rw [mul_pow, hsuq, hsvq, hA, hδ]
      nlinarith [sq_nonneg (u1 * v2 - u2 * v1), sq_nonneg (v1 - u1), sq_nonneg (v2 - u2),
        mul_nonneg (sq_nonneg (v1 - u1)) (sq_nonneg (v2 - u2))]
    exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).mp hsq
  have hAeq : A = su ^ 2 + (u1 * (v1 - u1) + u2 * (v2 - u2)) := by rw [hsuq, hA]; ring
  have hsu0 : 0 < su := by linarith
  have key : su + (u1 * (v1 - u1) + u2 * (v2 - u2)) / su + δ2 / (4 * su) ≤ sv := by
    refine le_of_mul_le_mul_left ?_ hsu0
    have e : su * (su + (u1 * (v1 - u1) + u2 * (v2 - u2)) / su + δ2 / (4 * su)) = A + δ2 / 4 := by
      rw [hAeq]; field_simp
    rw [e]; linarith
  have hδ0 : 0 ≤ δ2 := by positivity
  have h6 : δ2 / 6 ≤ δ2 / (4 * su) := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]; nlinarith
  linarith

/-- **Strong convexity on the `1/b` ball** (B4.1.1(c), averaged form used in B4.1.3(b)):
if `|X_i| ≤ 1/b` for all `i`, then `h(X̄) + (κ_0 b/6) V_X ≤ E_i h(X_i)`. -/
theorem calibH_strong (hκ : 0 ≤ κ0) (hb : 0 < b) (p q : Fin d → ℝ)
    (hsmall : ∀ i, p i ^ 2 + q i ^ 2 ≤ 1 / b ^ 2) :
    calibH κ0 b ((∑ i, p i) / d) ((∑ i, q i) / d) +
        κ0 * b / 6 * ((∑ i, ((p i - (∑ k, p k) / d) ^ 2 + (q i - (∑ k, q k) / d) ^ 2)) / d) ≤
      (∑ i, calibH κ0 b (p i) (q i)) / d := by
  have hd := d_pos (d := d)
  set mp := (∑ k, p k) / d with hmp
  set mq := (∑ k, q k) / d with hmq
  set V := (∑ i, ((p i - mp) ^ 2 + (q i - mq) ^ 2)) / d with hV
  have hb2 : 0 < b ^ 2 := by positivity
  have hv : ∀ i, (b * p i) ^ 2 + (b * q i) ^ 2 ≤ 1 := by
    intro i
    have h := hsmall i
    rw [le_div_iff₀ hb2] at h
    have e : (b * p i) ^ 2 + (b * q i) ^ 2 = (p i ^ 2 + q i ^ 2) * b ^ 2 := by ring
    rw [e]; exact h
  have hmsq := msq_eq p q
  rw [← hmp, ← hmq, ← hV] at hmsq
  have hV0 : 0 ≤ V := div_nonneg (sum_nonneg fun i _ => by positivity) hd.le
  have hu : (b * mp) ^ 2 + (b * mq) ^ 2 ≤ 1 := by
    have h1 : (∑ i, (p i ^ 2 + q i ^ 2)) / d ≤ 1 / b ^ 2 := by
      rw [div_le_iff₀ hd]
      calc ∑ i, (p i ^ 2 + q i ^ 2) ≤ ∑ _i : Fin d, 1 / b ^ 2 := sum_le_sum fun i _ => hsmall i
        _ = 1 / b ^ 2 * d := by simp [mul_comm]
    have h2 : mp ^ 2 + mq ^ 2 ≤ 1 / b ^ 2 := by linarith
    rw [le_div_iff₀ hb2] at h2
    have e : (b * mp) ^ 2 + (b * mq) ^ 2 = (mp ^ 2 + mq ^ 2) * b ^ 2 := by ring
    rw [e]; exact h2
  have hpt := fun i => sqrt_strong (b * mp) (b * mq) (b * p i) (b * q i) hu (hv i)
  have hsum := sum_le_sum fun i (_ : i ∈ univ) => hpt i
  rw [sum_add_distrib, sum_add_distrib] at hsum
  set su := √(1 + ((b * mp) ^ 2 + (b * mq) ^ 2)) with hsu
  have hlin : ∑ i, ((b * mp) * (b * p i - b * mp) + (b * mq) * (b * q i - b * mq)) / su = 0 := by
    rw [← sum_div]
    have hp' : ∑ i, (b * p i - b * mp) = 0 := by
      rw [sum_sub_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, hmp]
      field_simp; ring
    have hq' : ∑ i, (b * q i - b * mq) = 0 := by
      rw [sum_sub_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, hmq]
      field_simp; ring
    have : ∑ i, ((b * mp) * (b * p i - b * mp) + (b * mq) * (b * q i - b * mq)) = 0 := by
      rw [sum_add_distrib, ← mul_sum, ← mul_sum, hp', hq']; ring
    rw [this, zero_div]
  have hS : ∑ i, ((p i - mp) ^ 2 + (q i - mq) ^ 2) = V * d := by rw [hV]; field_simp
  have hquad : ∑ i, ((b * p i - b * mp) ^ 2 + (b * q i - b * mq) ^ 2) / 6 = b ^ 2 / 6 * (V * d) := by
    have e : ∀ i, ((b * p i - b * mp) ^ 2 + (b * q i - b * mq) ^ 2) / 6 =
        b ^ 2 / 6 * ((p i - mp) ^ 2 + (q i - mq) ^ 2) := fun i => by ring
    simp_rw [e]; rw [← mul_sum, hS]
  have hconst : ∑ _i : Fin d, su = d * su := by simp
  rw [hlin, hquad, hconst] at hsum
  have he : ∀ i, √(1 + ((b * p i) ^ 2 + (b * q i) ^ 2)) = √(1 + b ^ 2 * (p i ^ 2 + q i ^ 2)) :=
    fun i => by congr 1; ring
  simp_rw [he] at hsum
  have hsu' : su = √(1 + b ^ 2 * (mp ^ 2 + mq ^ 2)) := by rw [hsu]; congr 1; ring
  -- divide by `d` and multiply by `κ_0/b`
  have hkey : su + b ^ 2 * V / 6 ≤ (∑ i, √(1 + b ^ 2 * (p i ^ 2 + q i ^ 2))) / d := by
    rw [le_div_iff₀ hd]; nlinarith
  unfold calibH
  rw [← hsu']
  have e3 : (∑ i, κ0 / b * (√(1 + b ^ 2 * (p i ^ 2 + q i ^ 2)) - 1)) / d =
      κ0 / b * ((∑ i, √(1 + b ^ 2 * (p i ^ 2 + q i ^ 2))) / d - 1) := by
    rw [← mul_sum, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  rw [e3]
  have hk : 0 ≤ κ0 / b := div_nonneg hκ hb.le
  have := mul_le_mul_of_nonneg_left hkey hk
  have e4 : κ0 / b * (su + b ^ 2 * V / 6) = κ0 / b * (su - 1) + κ0 * b / 6 * V + κ0 / b := by
    field_simp; ring
  have e5 : κ0 / b * ((∑ i, √(1 + b ^ 2 * (p i ^ 2 + q i ^ 2))) / d - 1) =
      κ0 / b * ((∑ i, √(1 + b ^ 2 * (p i ^ 2 + q i ^ 2))) / d) - κ0 / b := by ring
  linarith

end CriticalCounting.Walks.Prop31.Moment
