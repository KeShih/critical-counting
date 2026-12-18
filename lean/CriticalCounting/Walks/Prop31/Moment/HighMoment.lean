import CriticalCounting.Walks.Prop31.Moment.Calib

/-!
# Moment/HighMoment: the high moment close to one, (eq:highmoment) (B4.1.5)

Lane L10 of the Prop 3.1 campaign. Paper (`critical-counting-walks.tex`, §9.1, tex 716, 722):

> `E_i K_i^{P_1} ≤ 1` if all child offsets have modulus at most `1/b`.    (eq:highmoment)
> … For (eq:highmoment), `u_i = log b_i + l_i` has mean at most `−cB² + (C − cb)κ_0 V_X` by
> Jensen, and oscillation `O(√V_X)` by smoothness near neutrality. As `P_1 √V_X ≲ 1/C_0`, centered
> Taylor expansion gives `log E_i e^{P_1 u_i} ≤ P_1 ū + C P_1² V_X ≤ 0`. Blocked rows are immediate.

Main statement **`highmoment`**: for `0 < κ_0 ≤ kap d` there is an explicit `C_0 = hmC0 d κ_0` such
that for every `P_1 ≥ 1`, every `b ≥ C_0 P_1`, and children `y, y' ∈ Box` with all offsets
`|X_i|² = (y_i − y_*)² + (y'_i − y_*)² ≤ 1/b²`: `E_i K_i^{P_1} ≤ 1` (`J = 0`); `highmoment_J`
adds the blocked rows `J = 1` (`K = 0`).

Constants: `c_1 = c_b y_*/2` (lower bound of the chord slopes in the small box, L8's
`secant_ge_lin`), `C_3 = d/c_1 + κ_0` (oscillation constant: `|u_i − u_k| ≤ C_3|X_i − X_k|`),
`C_0 = max(2/y_*, 2C_3, 6C_3²/κ_0)`.

Deviation (review R-B4a item 6): stated for `0 < κ_0 ≤ kap d` (the realcal range) rather than for
all `κ_0 > 0`, because the mean bound uses `E l_i ≤ 2dκ_0B_0² − (κ_0 b/6)V_X` (reflected-offset
route, see `CalibL`), whose first term is absorbed by `−c'B_0²/2` once `2dκ_0 ≤ c'/4`. The paper only
uses (eq:highmoment) with the calibration slope of (eq:realcal), so nothing is lost. Also, any
`b ≥ C_0P_1` is allowed (the paper takes `b = C_0P_1`).
-/

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Finset Real
open CriticalCounting CriticalCounting.AngularLoss CriticalCounting.AngularLoss.RealPair
open CriticalCounting.AngularLoss.Chord

namespace CriticalCounting.Walks.Prop31.Moment

/-- `c_1 = c_b y_*/2`. -/
def c1H (d : ℕ) : ℝ := Sec8.cb d * yStar d / 2

/-- `C_3 = d/c_1 + κ_0`. -/
def C3H (d : ℕ) (κ0 : ℝ) : ℝ := d / c1H d + κ0

/-- `C_0 = max(2/y_*, 2C_3, 6C_3²/κ_0)`. -/
def hmC0 (d : ℕ) (κ0 : ℝ) : ℝ := max (2 / yStar d) (max (2 * C3H d κ0) (6 * C3H d κ0 ^ 2 / κ0))

variable {d : ℕ} [NeZero d]

/-- `log x − log y ≤ |x − y|/c` for `x, y ≥ c > 0`, both directions. -/
lemma abs_log_sub_le {x y c : ℝ} (hc : 0 < c) (hx : c ≤ x) (hy : c ≤ y) :
    |log x - log y| ≤ |x - y| / c := by
  have hx0 : 0 < x := hc.trans_le hx
  have hy0 : 0 < y := hc.trans_le hy
  have one : ∀ a b : ℝ, 0 < a → c ≤ b → log a - log b ≤ |a - b| / c := by
    intro a b ha hb
    have hb0 : 0 < b := hc.trans_le hb
    rw [← log_div ha.ne' hb0.ne']
    refine (log_le_sub_one_of_pos (div_pos ha hb0)).trans ?_
    rw [div_sub_one hb0.ne']
    exact (div_le_div_of_nonneg_right (le_abs_self _) hb0.le).trans
      (div_le_div_of_nonneg_left (abs_nonneg _) hc hb)
  rw [abs_le]; constructor
  · have := one y x hy0 hx; rw [abs_sub_comm] at this; linarith
  · exact one x y hx0 hy

/-- Centered Taylor expansion: `E_i e^{P u_i} ≤ exp(P ū + P² V)` if `|P(u_i − ū)| ≤ 1` and
`Var u ≤ V`. -/
lemma exp_moment (u : Fin d → ℝ) {P V : ℝ} (hP : 0 ≤ P)
    (hx : ∀ i, |P * (u i - (∑ k, u k) / d)| ≤ 1) (hvar : varU u ≤ V) :
    (∑ i, exp (P * u i)) / d ≤ exp (P * ((∑ k, u k) / d) + P ^ 2 * V) := by
  have hd0 := d_pos (d := d)
  set ub := (∑ k, u k) / d with hub
  have hexp : ∀ i, exp (P * (u i - ub)) ≤ 1 + P * (u i - ub) + (P * (u i - ub)) ^ 2 := by
    intro i
    have := (abs_le.mp (abs_exp_sub_one_sub_id_le (hx i))).2
    linarith
  have hsum0 : ∑ i, P * (u i - ub) = 0 := by
    rw [← mul_sum, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, hub]
    field_simp; ring
  have hsumsq : ∑ i, (P * (u i - ub)) ^ 2 = P ^ 2 * (d * varU u) := by
    have hv := varU_eq u ub
    rw [hub, sub_self] at hv
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero] at hv
    rw [hv, ← hub]
    simp_rw [mul_pow]; rw [← mul_sum]; field_simp
  have h1 := sum_le_sum fun i (_ : i ∈ univ) => hexp i
  rw [sum_add_distrib, sum_add_distrib, hsum0, hsumsq] at h1
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, add_zero] at h1
  have h2 : (∑ i, exp (P * (u i - ub))) / d ≤ 1 + P ^ 2 * V := by
    rw [div_le_iff₀ hd0]
    have := mul_le_mul_of_nonneg_left hvar (by positivity : (0 : ℝ) ≤ P ^ 2 * d)
    nlinarith
  have h4 := add_one_le_exp (P ^ 2 * V)
  have hsplit : (∑ i, exp (P * u i)) / d = exp (P * ub) * ((∑ i, exp (P * (u i - ub))) / d) := by
    rw [mul_div_assoc', mul_sum]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    rw [← exp_add]; congr 1; ring
  rw [hsplit, exp_add]
  exact mul_le_mul_of_nonneg_left (by linarith) (exp_pos _).le

/-- Pairwise control of the variance. -/
lemma varU_le_of_pairs (u p q : Fin d → ℝ) {C : ℝ}
    (h : ∀ i k, (u i - u k) ^ 2 ≤ C ^ 2 * ((p i - p k) ^ 2 + (q i - q k) ^ 2)) :
    varU u ≤ C ^ 2 * (varU p + varU q) := by
  have h1 := sum_pairs u
  have h2 := sum_pairs p
  have h3 := sum_pairs q
  have hsum : ∑ i, ∑ k, (u i - u k) ^ 2 ≤
      C ^ 2 * (∑ i, ∑ k, (p i - p k) ^ 2 + ∑ i, ∑ k, (q i - q k) ^ 2) := by
    rw [← sum_add_distrib, mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [← sum_add_distrib, mul_sum]
    exact sum_le_sum fun k _ => h i k
  rw [h1, h2, h3] at hsum
  have hd2 : 0 < 2 * (d : ℝ) ^ 2 := by have := d_pos (d := d); positivity
  have : 2 * (d : ℝ) ^ 2 * varU u ≤ 2 * (d : ℝ) ^ 2 * (C ^ 2 * (varU p + varU q)) := by
    have e : C ^ 2 * (2 * (d : ℝ) ^ 2 * varU p + 2 * (d : ℝ) ^ 2 * varU q) =
        2 * (d : ℝ) ^ 2 * (C ^ 2 * (varU p + varU q)) := by ring
    linarith
  exact le_of_mul_le_mul_left this hd2

/-- Centering from a pairwise bound. -/
lemma abs_sub_mean_le (u : Fin d → ℝ) {M : ℝ} (h : ∀ i k, |u i - u k| ≤ M) (i : Fin d) :
    |u i - (∑ k, u k) / d| ≤ M := by
  have hd0 := d_pos (d := d)
  have e : u i - (∑ k, u k) / d = (∑ k, (u i - u k)) / d := by
    rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  rw [e, abs_div, abs_of_pos hd0, div_le_iff₀ hd0]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ k, |u i - u k| ≤ ∑ _k : Fin d, M := sum_le_sum fun k _ => h i k
    _ = M * d := by simp [mul_comm]

/-- Oscillation of `u = log b + l` at one pair of slots. -/
lemma osc_pt {si sk li lk c κ N D : ℝ} (hc : 0 < c) (hi : c ≤ si) (hk : c ≤ sk)
    (hs : |si - sk| ≤ D * N) (hl : |li - lk| ≤ κ * N) :
    |(log si + li) - (log sk + lk)| ≤ (D / c + κ) * N := by
  have h1 := abs_log_sub_le hc hi hk
  have h5 : |log si - log sk| ≤ D / c * N := by
    refine h1.trans ?_
    rw [div_le_iff₀ hc]
    have : D / c * N * c = D * N := by field_simp
    rw [this]; exact hs
  have e : (log si + li) - (log sk + lk) = (log si - log sk) + (li - lk) := by ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [add_mul]; linarith

/-- The small box and the lower bound on the chord slopes. -/
lemma hm_box (hd : 2 ≤ d) {κ0 : ℝ} {P1 : ℕ} (hP : 1 ≤ P1) {b : ℝ} (hbC : hmC0 d κ0 * P1 ≤ b)
    {y y' : Fin d → ℝ} (hy : Box y) (hy' : Box y')
    (hsmall : ∀ i, (y i - yStar d) ^ 2 + (y' i - yStar d) ^ 2 ≤ 1 / b ^ 2) :
    0 < b ∧ ∀ i, c1H d ≤ secant y y' i := by
  have hys := yStar_pos hd
  have hcb := Sec8.cb_pos hd
  have hC0a : 2 / yStar d ≤ hmC0 d κ0 := le_max_left _ _
  have hP1 : (1 : ℝ) ≤ P1 := by exact_mod_cast hP
  have hC0pos : 0 < hmC0 d κ0 := lt_of_lt_of_le (by positivity) hC0a
  have hbge : hmC0 d κ0 ≤ b := le_trans (le_mul_of_one_le_right hC0pos.le hP1) hbC
  have hb : 0 < b := hC0pos.trans_le hbge
  refine ⟨hb, ?_⟩
  have hinv : 1 / b ≤ yStar d / 2 := by
    rw [div_le_iff₀ hb]; rw [div_le_iff₀ hys] at hC0a; nlinarith
  have hab : ∀ x : ℝ, x ^ 2 ≤ 1 / b ^ 2 → |x| ≤ 1 / b := by
    intro x hx
    have : x ^ 2 ≤ (1 / b) ^ 2 := by rwa [div_pow, one_pow]
    exact abs_le.mpr (abs_le_of_sq_le_sq' this (by positivity))
  intro i
  have h1 := hab _ ((le_add_of_nonneg_right (sq_nonneg _)).trans (hsmall i))
  have h2 := hab _ ((le_add_of_nonneg_left (sq_nonneg _)).trans (hsmall i))
  have hyi := (abs_le.mp h1).1
  have hyi' := (abs_le.mp h2).1
  have h := Sec8.secant_ge_lin hd hy hy' i
  have : Sec8.cb d * (yStar d / 2) ≤ Sec8.cb d * ((y i + y' i) / 2) :=
    mul_le_mul_of_nonneg_left (by linarith) hcb.le
  unfold c1H; linarith

lemma V_eq (y y' : Fin d → ℝ) :
    (∑ i, ((y i - yStar d - (∑ k, (y k - yStar d)) / d) ^ 2 +
      (y' i - yStar d - (∑ k, (y' k - yStar d)) / d) ^ 2)) / d =
      varU (fun i => y i - yStar d) + varU (fun i => y' i - yStar d) := by
  have hpv := varU_eq (fun i => y i - yStar d) ((∑ k, (y k - yStar d)) / d)
  have hqv := varU_eq (fun i => y' i - yStar d) ((∑ k, (y' k - yStar d)) / d)
  simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero]
    at hpv hqv
  rw [hpv, hqv, sum_add_distrib, add_div]

/-- The mean of `u_i = log b_i + l_i` in the small box: `ū ≤ −(κ_0 b/6) V_X`. -/
lemma hm_mean (hd : 2 ≤ d) {κ0 b : ℝ} (hκ0 : 0 < κ0) (hκ : κ0 ≤ kap d) (hb : 0 < b)
    {y y' : Fin d → ℝ} (hy : Box y) (hy' : Box y')
    (hsmall : ∀ i, (y i - yStar d) ^ 2 + (y' i - yStar d) ^ 2 ≤ 1 / b ^ 2)
    (hs0 : ∀ i, 0 < secant y y' i) :
    (∑ i, (log (secant y y' i) + lcorr d κ0 b y y' i)) / d ≤
      -(κ0 * b / 6 * (varU (fun i => y i - yStar d) + varU (fun i => y' i - yStar d))) := by
  obtain ⟨-, -, -, hk4⟩ := kap_le hd hκ hκ0.le
  have hd0 := d_pos (d := d)
  have hms := Sec8.secant_ms_le hd hy hy'
  have hlm := lcorr_mean_le_strong hd hκ0.le hb y y' hsmall
  rw [V_eq] at hlm
  unfold slotAvg at hms
  have hB0 := Sec8.B0sq_nonneg y y'
  have hlog : ∀ i, log (secant y y' i) ≤ (secant y y' i ^ 2 - 1) / 2 := by
    intro i
    have h := log_le_sub_one_of_pos (pow_pos (hs0 i) 2)
    rw [Real.log_pow] at h; push_cast at h; linarith
  have h1 : ∑ i, log (secant y y' i) ≤ ∑ i, (secant y y' i ^ 2 - 1) / 2 :=
    sum_le_sum fun i _ => hlog i
  have h2 : ∑ i, (secant y y' i ^ 2 - 1) / 2 = (∑ i, secant y y' i ^ 2 - d) / 2 := by
    rw [← sum_div, sum_sub_distrib]; simp
  rw [div_le_iff₀ hd0] at hms
  rw [sum_add_distrib, add_div]
  have h4 : (∑ i, log (secant y y' i)) / d ≤ -(Sec8.cP d * Sec8.B0sq y y') / 2 := by
    rw [div_le_iff₀ hd0]; nlinarith
  have h5 : 2 * d * κ0 * Sec8.B0sq y y' ≤ Sec8.cP d / 4 * Sec8.B0sq y y' :=
    mul_le_mul_of_nonneg_right hk4 hB0
  have h6 : 0 ≤ Sec8.cP d * Sec8.B0sq y y' := mul_nonneg (Sec8.cP_pos hd).le hB0
  linarith

/-- **(eq:highmoment)** (B4.1.5), live rows. -/
theorem highmoment (hd : 2 ≤ d) {κ0 : ℝ} (hκ0 : 0 < κ0) (hκ : κ0 ≤ kap d) {P1 : ℕ} (hP : 1 ≤ P1)
    {b : ℝ} (hbC : hmC0 d κ0 * P1 ≤ b) {y y' : Fin d → ℝ} (hy : Box y) (hy' : Box y')
    (hsmall : ∀ i, (y i - yStar d) ^ 2 + (y' i - yStar d) ^ 2 ≤ 1 / b ^ 2) :
    (∑ i, calibK d κ0 b y y' 0 i ^ P1) / d ≤ 1 := by
  obtain ⟨hb, hs_ge⟩ := hm_box hd hP hbC hy hy' hsmall
  have hc1 : 0 < c1H d := by
    unfold c1H; have := yStar_pos hd; have := Sec8.cb_pos hd; positivity
  have hs0 : ∀ i, 0 < secant y y' i := fun i => hc1.trans_le (hs_ge i)
  have hC3 : 0 < C3H d κ0 := by unfold C3H; have := d_pos (d := d); positivity
  have hC0b : 2 * C3H d κ0 ≤ hmC0 d κ0 := (le_max_left _ _).trans (le_max_right _ _)
  have hC0c : 6 * C3H d κ0 ^ 2 / κ0 ≤ hmC0 d κ0 := (le_max_right _ _).trans (le_max_right _ _)
  have hK : ∀ i, calibK d κ0 b y y' 0 i ^ P1 =
      exp (P1 * (log (secant y y' i) + lcorr d κ0 b y y' i)) := by
    intro i
    rw [calibK_zero, exp_nat_mul, exp_add, exp_log (hs0 i)]
  rw [sum_congr rfl fun i _ => hK i]
  -- oscillation
  have hosc : ∀ i k, |(log (secant y y' i) + lcorr d κ0 b y y' i) -
      (log (secant y y' k) + lcorr d κ0 b y y' k)| ≤
      C3H d κ0 * √((y i - y k) ^ 2 + (y' i - y' k) ^ 2) := fun i k =>
    osc_pt hc1 (hs_ge i) (hs_ge k) (secant_sub_le hd y y' i k) (lcorr_sub_le hκ0.le hb y y' i k)
  have hN : ∀ i k, √((y i - y k) ^ 2 + (y' i - y' k) ^ 2) ≤ 2 / b := by
    intro i k
    rw [Real.sqrt_le_left (by positivity)]
    have hi := hsmall i
    have hk := hsmall k
    have h1 : (y i - y k) ^ 2 + (y' i - y' k) ^ 2 ≤
        2 * ((y i - yStar d) ^ 2 + (y' i - yStar d) ^ 2) +
          2 * ((y k - yStar d) ^ 2 + (y' k - yStar d) ^ 2) := by
      nlinarith [sq_nonneg (y i - yStar d + (y k - yStar d)),
        sq_nonneg (y' i - yStar d + (y' k - yStar d))]
    calc (y i - y k) ^ 2 + (y' i - y' k) ^ 2 ≤ 2 * (1 / b ^ 2) + 2 * (1 / b ^ 2) := by linarith
      _ = (2 / b) ^ 2 := by ring
  have hvar := varU_le_of_pairs (fun i => log (secant y y' i) + lcorr d κ0 b y y' i)
    (fun i => y i - yStar d) (fun i => y' i - yStar d) (C := C3H d κ0) (fun i k => by
      have h := hosc i k
      have h2 := sq_le_sq' (by linarith [(abs_le.mp h).1]) (abs_le.mp h).2
      rw [mul_pow, Real.sq_sqrt (by positivity)] at h2
      have e : (y i - yStar d - (y k - yStar d)) ^ 2 + (y' i - yStar d - (y' k - yStar d)) ^ 2 =
          (y i - y k) ^ 2 + (y' i - y' k) ^ 2 := by ring
      linarith [h2])
  have hx : ∀ i, |(P1 : ℝ) * ((log (secant y y' i) + lcorr d κ0 b y y' i) -
      (∑ k, (log (secant y y' k) + lcorr d κ0 b y y' k)) / d)| ≤ 1 := by
    intro i
    have h1 := abs_sub_mean_le (fun i => log (secant y y' i) + lcorr d κ0 b y y' i)
      (M := 2 * C3H d κ0 / b) (fun i k => by
        refine (hosc i k).trans ?_
        have := mul_le_mul_of_nonneg_left (hN i k) hC3.le
        exact this.trans (le_of_eq (by ring))) i
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ P1)]
    have h2 : (P1 : ℝ) * (2 * C3H d κ0 / b) ≤ 1 := by
      rw [mul_div_assoc', div_le_one hb]
      have := mul_le_mul_of_nonneg_right hC0b (by positivity : (0 : ℝ) ≤ P1)
      linarith
    exact (mul_le_mul_of_nonneg_left h1 (by positivity)).trans h2
  have hE := exp_moment (fun i => log (secant y y' i) + lcorr d κ0 b y y' i)
    (P := (P1 : ℝ)) (by positivity) hx hvar
  refine hE.trans (exp_le_one_iff.mpr ?_)
  have hA := hm_mean hd hκ0 hκ hb hy hy' hsmall hs0
  set V := varU (fun i => y i - yStar d) + varU (fun i => y' i - yStar d) with hV
  have hV0 : 0 ≤ V := add_nonneg (varU_nonneg _) (varU_nonneg _)
  have h1 := mul_le_mul_of_nonneg_left hA (by positivity : (0 : ℝ) ≤ P1)
  have h2 : 6 * C3H d κ0 ^ 2 * P1 ≤ κ0 * b := by
    have := mul_le_mul_of_nonneg_right hC0c (by positivity : (0 : ℝ) ≤ P1)
    have h3 : 6 * C3H d κ0 ^ 2 / κ0 * P1 ≤ b := this.trans hbC
    rw [div_mul_eq_mul_div, div_le_iff₀ hκ0] at h3; linarith
  have h3 : (P1 : ℝ) * (6 * C3H d κ0 ^ 2 * P1) * V ≤ (P1 : ℝ) * (κ0 * b) * V :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (by positivity)) hV0
  nlinarith

/-- **(eq:highmoment)** for `J ∈ {0,1}` (blocked rows have `K = 0`). -/
theorem highmoment_J (hd : 2 ≤ d) {κ0 : ℝ} (hκ0 : 0 < κ0) (hκ : κ0 ≤ kap d) {P1 : ℕ}
    (hP : 1 ≤ P1) {b : ℝ} (hbC : hmC0 d κ0 * P1 ≤ b) {y y' : Fin d → ℝ} (hy : Box y)
    (hy' : Box y') {J : ℝ} (hJ : J = 0 ∨ J = 1)
    (hsmall : J = 0 → ∀ i, (y i - yStar d) ^ 2 + (y' i - yStar d) ^ 2 ≤ 1 / b ^ 2) :
    (∑ i, calibK d κ0 b y y' J i ^ P1) / d ≤ 1 := by
  rcases hJ with rfl | rfl
  · exact highmoment hd hκ0 hκ hP hbC hy hy' (hsmall rfl)
  · simp only [calibK_one]
    rw [zero_pow (by omega), sum_const_zero, zero_div]; norm_num

end CriticalCounting.Walks.Prop31.Moment
