import CriticalCounting.Walks.Prop31.Moment.PowerMean

/-!
# Moment/Phi: the function `φ(x) = (x² + a²)^{r/2} − a^r` (B4.1.11 (i)–(iii))

Lane L10 of the Prop 3.1 campaign. Paper (`critical-counting-walks.tex`, §9.1, tex 741–743):

> Set `φ(x) = (x² + a²)^{r/2} − a^r`. Jensen for `φ(t^{1/r})`, convex since it is a shifted
> `ℓ^{2/r}` norm, followed by the concave tangent in squared norm at `N_r²`, gives
> `E_i φ(x_i) − φ(‖Z‖) ≥ m^{r−2}((c/P_1)e² − PD(Z)² − PI)`. The tangent slope is comparable to
> `m^{r−2}` since `‖Z‖ ≲ max_i x_i`. … retaining the initial term `φ(‖Z_0‖) ≍ l_0^{r−2}‖Z_0‖²`.
> Bound `φ(x) ≤ x^r` …

Main statements (`1 ≤ r ≤ 2`, `a > 0`, `x_i ≥ 0`, `N_r = pm r x`):
* `phi_jensen` (i): `φ(N_r) ≤ E_i φ(x_i)` (Minkowski in `ℓ^{2/r}(ℝ²)`, `mink_sum`);
* `rpow_tangent` (ii): `y^p ≤ Y^p + p Y^{p−1}(y − Y)` for `0 ≤ p ≤ 1`, `Y > 0`, `y ≥ 0`
  (concave tangent, valid for either sign of `y − Y`);
* `phi_gain` (i)–(iv) combined: if `a + x_i ≤ m` for all `i`, `m² ≤ Λ (N_r² + a²)` with `Λ ≥ 1`,
  and `N_r² − z² ≥ A₊ − A₋` with `A₊, A₋ ≥ 0`, then
  `E_i φ(x_i) − φ(z) ≥ m^{r−2}(A₊/2 − Λ A₋)`;
* `phi_lower`: `φ(x) ≥ ½ (a + x)^{r−2} x²`; `phi_le_rpow`: `φ(x) ≤ x^r`; `phi_nonneg`.

Deviation: the slope comparability (iii) is stated with an explicit comparison constant `Λ`
(supplied in `RowGain` from `‖Z‖ ≤ C_K max_i x_i`); the paper's constant `C` is `Λ`.
-/

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Finset Real

namespace CriticalCounting.Walks.Prop31.Moment

/-- `φ(x) = (x² + a²)^{r/2} − a^r`. -/
def phiF (a r x : ℝ) : ℝ := (x ^ 2 + a ^ 2) ^ (r / 2) - a ^ r

lemma sq_rpow_half {x : ℝ} (hx : 0 ≤ x) (r : ℝ) : (x ^ 2) ^ (r / 2) = x ^ r := by
  rw [← rpow_natCast, ← rpow_mul hx]; congr 1; push_cast; ring

lemma phi_nonneg {a r x : ℝ} (ha : 0 ≤ a) (hr : 0 ≤ r) : 0 ≤ phiF a r x := by
  unfold phiF
  rw [sub_nonneg, ← sq_rpow_half ha r]
  exact rpow_le_rpow (sq_nonneg a) (by nlinarith [sq_nonneg x]) (by linarith)

/-- `φ(x) ≤ x^r` (subadditivity of `t ↦ t^{r/2}`). -/
lemma phi_le_rpow {a r x : ℝ} (ha : 0 ≤ a) (hx : 0 ≤ x) (hr0 : 0 ≤ r) (hr2 : r ≤ 2) :
    phiF a r x ≤ x ^ r := by
  unfold phiF
  have h := Real.rpow_add_le_add_rpow (sq_nonneg x) (sq_nonneg a) (p := r / 2) (by linarith)
    (by linarith)
  rw [sq_rpow_half hx, sq_rpow_half ha] at h
  linarith

/-- (ii) The concave tangent: `y^p ≤ Y^p + p Y^{p−1} (y − Y)` for `0 ≤ p ≤ 1`, `Y > 0`, `y ≥ 0`. -/
lemma rpow_tangent {p y Y : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hy : 0 ≤ y) (hY : 0 < Y) :
    y ^ p ≤ Y ^ p + p * Y ^ (p - 1) * (y - Y) := by
  have h := rpow_one_add_le_one_add_mul_self (s := y / Y - 1)
    (by have := div_nonneg hy hY.le; linarith) hp0 hp1
  rw [add_sub_cancel] at h
  have e1 : y ^ p = Y ^ p * (y / Y) ^ p := by
    rw [← mul_rpow hY.le (div_nonneg hy hY.le)]; congr 1; field_simp
  have e2 : p * Y ^ (p - 1) * (y - Y) = Y ^ p * (p * (y / Y - 1)) := by
    rw [rpow_sub_one hY.ne']; field_simp
  rw [e1, e2]
  have := mul_le_mul_of_nonneg_left h (rpow_nonneg hY.le p)
  linarith

/-- `φ(x) ≥ ½ (a + x)^{r−2} x²` (concavity at `x²`). -/
lemma phi_lower {a r x : ℝ} (ha : 0 < a) (hx : 0 ≤ x) (hr1 : 1 ≤ r) (hr2 : r ≤ 2) :
    (a + x) ^ (r - 2) * x ^ 2 / 2 ≤ phiF a r x := by
  set Y := x ^ 2 + a ^ 2 with hY
  have hY0 : 0 < Y := by positivity
  have ht := rpow_tangent (p := r / 2) (y := a ^ 2) (Y := Y) (by linarith) (by linarith)
    (sq_nonneg a) hY0
  rw [sq_rpow_half ha.le] at ht
  -- `Y^{r/2−1} ≥ (a+x)^{r−2}`
  have hYle : Y ≤ (a + x) ^ 2 := by rw [hY]; nlinarith
  have hpow : ((a + x) ^ 2) ^ (r / 2 - 1) ≤ Y ^ (r / 2 - 1) :=
    rpow_le_rpow_of_nonpos hY0 hYle (by linarith)
  have e : ((a + x) ^ 2) ^ (r / 2 - 1) = (a + x) ^ (r - 2) := by
    rw [← rpow_natCast, ← rpow_mul (by linarith)]; congr 1; push_cast; ring
  rw [e] at hpow
  have hax : 0 ≤ (a + x) ^ (r - 2) := rpow_nonneg (by linarith) _
  unfold phiF
  rw [← hY]
  have h1 : (a + x) ^ (r - 2) * x ^ 2 / 2 ≤ r / 2 * Y ^ (r / 2 - 1) * x ^ 2 := by
    have h2 : (a + x) ^ (r - 2) / 2 ≤ r / 2 * Y ^ (r / 2 - 1) := by
      have : (a + x) ^ (r - 2) / 2 ≤ r / 2 * (a + x) ^ (r - 2) := by nlinarith
      exact this.trans (mul_le_mul_of_nonneg_left hpow (by linarith))
    have := mul_le_mul_of_nonneg_right h2 (sq_nonneg x)
    linarith
  have e3 : a ^ 2 - Y = -x ^ 2 := by rw [hY]; ring
  rw [e3] at ht
  linarith

variable {d : ℕ} [NeZero d]

/-- (i) Jensen: `φ(N_r) ≤ E_i φ(x_i)` (`N_r = pm r x`, `1 ≤ r ≤ 2`). -/
theorem phi_jensen {a r : ℝ} (ha : 0 ≤ a) (hr1 : 1 ≤ r) (hr2 : r ≤ 2) (x : Fin d → ℝ)
    (hx : ∀ i, 0 ≤ x i) :
    phiF a r (pm r x) ≤ (∑ i, phiF a r (x i)) / d := by
  have hd := d_pos (d := d)
  have hr0 : 0 < r := by linarith
  set p := 2 / r with hp
  have hp1 : 1 ≤ p := by rw [hp, le_div_iff₀ hr0]; linarith
  have hp0 : 0 < p := by linarith
  have hpr : r * p = 2 := by rw [hp]; field_simp
  have h1p : 1 / p = r / 2 := by rw [hp]; field_simp
  set f : Fin d → Fin 2 → ℝ := fun i k => if k = 0 then x i ^ r / d else a ^ r / d with hf
  have hf0 : ∀ i k, 0 ≤ f i k := by
    intro i k; simp only [hf]; split_ifs
    · exact div_nonneg (rpow_nonneg (hx i) r) hd.le
    · exact div_nonneg (rpow_nonneg ha r) hd.le
  have hM := mink_sum univ univ f hf0 hp1
  simp only [Fin.sum_univ_two, hf] at hM
  simp only [Fin.isValue, ↓reduceIte, one_ne_zero] at hM
  have hA0 : 0 ≤ (∑ i, x i ^ r) / d := avg_rpow_nonneg hx r
  have hpow : ∀ b : ℝ, 0 ≤ b → (b ^ r) ^ p = b ^ 2 := fun b hb => by
    rw [← rpow_mul hb, hpr, rpow_two]
  -- left side
  have eL1 : ∑ i, x i ^ r / d = (∑ i, x i ^ r) / d := by rw [sum_div]
  have eL2 : ∑ _i : Fin d, a ^ r / (d : ℝ) = a ^ r := by
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp
  have eN : ((∑ i, x i ^ r) / d) ^ p = pm r x ^ 2 := by
    rw [← pm_rpow hx hr0.ne', ← rpow_mul (pm_nonneg hx r), hpr, rpow_two]
  rw [eL1, eL2, eN, hpow a ha, h1p] at hM
  -- right side
  have eR : ∀ i, ((x i ^ r / d) ^ p + (a ^ r / d) ^ p) ^ (r / 2) =
      (x i ^ 2 + a ^ 2) ^ (r / 2) / d := by
    intro i
    rw [← h1p, div_rpow (rpow_nonneg (hx i) r) hd.le, div_rpow (rpow_nonneg ha r) hd.le, hpow _ (hx i),
      hpow _ ha, ← add_div, div_rpow (by positivity) (rpow_nonneg hd.le p), ← rpow_mul hd.le,
      mul_one_div_cancel hp0.ne', rpow_one]
  simp_rw [eR] at hM
  rw [← sum_div] at hM
  unfold phiF
  have e3 : (∑ i, ((x i ^ 2 + a ^ 2) ^ (r / 2) - a ^ r)) / d =
      (∑ i, (x i ^ 2 + a ^ 2) ^ (r / 2)) / d - a ^ r := by
    rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp
  rw [e3]
  linarith

/-- **(B4.1.11)** The φ-increment at one row: with `N_r = pm r x`, if `a + x_i ≤ m` for all `i`,
`m² ≤ Λ (N_r² + a²)` (`Λ ≥ 1`) and `A₊ − A₋ ≤ N_r² − z²` (`A₊, A₋ ≥ 0`), then
`m^{r−2} (A₊/2 − Λ A₋) ≤ E_i φ(x_i) − φ(z)`. -/
theorem phi_gain {a r : ℝ} (ha : 0 < a) (hr1 : 1 ≤ r) (hr2 : r ≤ 2) (x : Fin d → ℝ)
    (hx : ∀ i, 0 ≤ x i) {z m Λ Ap Am : ℝ} (hz : 0 ≤ z) (hm1 : ∀ i, a + x i ≤ m) (hΛ : 1 ≤ Λ)
    (hm2 : m ^ 2 ≤ Λ * (pm r x ^ 2 + a ^ 2)) (hAp : 0 ≤ Ap) (hAm : 0 ≤ Am)
    (hgap : Ap - Am ≤ pm r x ^ 2 - z ^ 2) :
    m ^ (r - 2) * (Ap / 2 - Λ * Am) ≤ (∑ i, phiF a r (x i)) / d - phiF a r z := by
  have hJ := phi_jensen ha.le hr1 hr2 x hx
  set N := pm r x with hN
  have hN0 : 0 ≤ N := pm_nonneg hx r
  have i0 : Fin d := ⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩
  have hm0 : 0 < m := lt_of_lt_of_le (by linarith [hx i0]) (hm1 i0)
  have hNle : N ≤ m - a := pm_le_of_le hx (by linarith) fun i => by linarith [hm1 i]
  set Y := N ^ 2 + a ^ 2 with hY
  have hY0 : 0 < Y := by positivity
  set κ := r / 2 * Y ^ (r / 2 - 1) with hκ
  have hκ0 : 0 ≤ κ := mul_nonneg (by linarith) (rpow_nonneg hY0.le _)
  -- tangent at `N_r²`
  have ht := rpow_tangent (p := r / 2) (y := z ^ 2 + a ^ 2) (Y := Y) (by linarith) (by linarith)
    (by positivity) hY0
  have hdiff : κ * (N ^ 2 - z ^ 2) ≤ phiF a r N - phiF a r z := by
    unfold phiF; rw [← hY]
    have e : z ^ 2 + a ^ 2 - Y = -(N ^ 2 - z ^ 2) := by rw [hY]; ring
    rw [e, ← hκ] at ht
    linarith
  -- slope comparability
  have hm_sq : Y ≤ m ^ 2 := by
    have : N + a ≤ m := by linarith
    rw [hY]; nlinarith
  have hlow : m ^ (r - 2) / 2 ≤ κ := by
    have h1 : (m ^ 2) ^ (r / 2 - 1) ≤ Y ^ (r / 2 - 1) := rpow_le_rpow_of_nonpos hY0 hm_sq (by linarith)
    have e : (m ^ 2) ^ (r / 2 - 1) = m ^ (r - 2) := by
      rw [← rpow_natCast, ← rpow_mul hm0.le]; congr 1; push_cast; ring
    rw [e] at h1
    have h2 : 0 ≤ m ^ (r - 2) := rpow_nonneg hm0.le _
    rw [hκ]; nlinarith
  have hup : κ ≤ Λ * m ^ (r - 2) := by
    have hΛ0 : 0 < Λ := by linarith
    have h1 : m ^ 2 / Λ ≤ Y := by rw [div_le_iff₀ hΛ0]; linarith
    have h1' : Y ^ (r / 2 - 1) ≤ (m ^ 2 / Λ) ^ (r / 2 - 1) :=
      rpow_le_rpow_of_nonpos (by positivity) h1 (by linarith)
    have e : (m ^ 2 / Λ) ^ (r / 2 - 1) = m ^ (r - 2) * Λ ^ (1 - r / 2) := by
      rw [div_rpow (by positivity) hΛ0.le, ← rpow_natCast, ← rpow_mul hm0.le, div_eq_mul_inv,
        ← rpow_neg hΛ0.le]
      congr 2 <;> push_cast <;> ring
    rw [e] at h1'
    have hΛp : Λ ^ (1 - r / 2) ≤ Λ := by
      calc Λ ^ (1 - r / 2) ≤ Λ ^ (1 : ℝ) := rpow_le_rpow_of_exponent_le hΛ (by linarith)
        _ = Λ := rpow_one Λ
    have h2 : 0 ≤ m ^ (r - 2) := rpow_nonneg hm0.le _
    have h3 : Y ^ (r / 2 - 1) ≤ m ^ (r - 2) * Λ := h1'.trans (mul_le_mul_of_nonneg_left hΛp h2)
    have h4 : 0 ≤ Y ^ (r / 2 - 1) := rpow_nonneg hY0.le _
    rw [hκ]; nlinarith
  have hfin : m ^ (r - 2) * (Ap / 2 - Λ * Am) ≤ κ * (N ^ 2 - z ^ 2) := by
    have h1 : κ * (Ap - Am) ≤ κ * (N ^ 2 - z ^ 2) := mul_le_mul_of_nonneg_left hgap hκ0
    have h2 : m ^ (r - 2) / 2 * Ap ≤ κ * Ap := mul_le_mul_of_nonneg_right hlow hAp
    have h3 : κ * Am ≤ Λ * m ^ (r - 2) * Am := mul_le_mul_of_nonneg_right hup hAm
    nlinarith
  linarith

end CriticalCounting.Walks.Prop31.Moment
