import CriticalCounting.Walks.Prop31.Moment.CalibL

/-!
# Moment/Calib: the calibrated slopes and (eq:realcal) (B4.1.4)

Lane L10 of the Prop 3.1 campaign. Paper (`critical-counting-walks.tex`, §9.1, tex 712–722):

> `h(X) = (κ_0/b)(√(1 + b²|X|²) − 1)`, `W = e^{h(X)}(Y^1 − Y^0)`, `K_i = (1 − J²) b_i e^{h(X) − h(X_i)}`.
> … These coefficients satisfy
>   `E_i K_i² ≤ 1 − cB²,  1 − K̄ ≲ bB²,  max_i |1 − K_i| ≲ B`              (eq:realcal)
> … Expanding `e^{2l_i}` against `b_i² = 1 + O(B)` costs at most `Cκ_0B²` in the averaged square.

Objects: `calibK d κ_0 b y y' J i = (1 − J²) · b_i(y,y') · exp(l_i)` (live-parent formula; `b_i` the
chord slopes `RealPair.secant`, `l_i = lcorr`), `B² = B_0² + J` with `B_0² = Sec8.B0sq y y'`,
`J ∈ {0,1}`, `y, y' ∈ Box = [0,2]^d` (angles of the two recursions' children; absent children = 0).

Main statement **`realcal`** (for every `b > 0` and every `0 < κ_0 ≤ kap d`, `kap d` explicit):
* `K_i ≥ 0`;
* `E_i K_i² ≤ 1 − cR d · B²` (`cR d = min(c'/2, 1/9)`, `c' = Sec8.cP d`, fixed);
* `(1 − K_i)² ≤ CR d · B²` (`CR d = 8d³ + 6d²·Cl2 d`, fixed; i.e. `max|1 − K_i| ≲ B`);
* `1 − K̄ ≤ CRbar d κ_0 b · B²`, `CRbar = C_1 + dκ_0 b(32d² + d + 2)/2` (`≲ b`).

Deviations: none in the statement (constants explicit; only `1 − K̄` carries `b`, as in the paper).
The proof uses `l_i² ≤ Cl2 κ_0² B_0²` and AM–GM with weight `κ_0` for the cross term
(`2|b_i − 1||l_i| ≤ κ_0(b_i−1)² + l_i²/κ_0`), and `E l_i ≤ 2dκ_0 B_0²` (`CalibL`).
-/

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Finset Real
open CriticalCounting CriticalCounting.AngularLoss CriticalCounting.AngularLoss.RealPair
open CriticalCounting.AngularLoss.Chord

namespace CriticalCounting.Walks.Prop31.Moment

/-- The calibrated slope `K_i = (1 − J²) b_i e^{l_i}`. -/
def calibK (d : ℕ) (κ0 b : ℝ) (y y' : Fin d → ℝ) (J : ℝ) (i : Fin d) : ℝ :=
  (1 - J ^ 2) * secant y y' i * exp (lcorr d κ0 b y y' i)

/-- `Kx = 4d + (d+1)(4d² + Cl2) + 4d² Cl2`. -/
def Kx (d : ℕ) : ℝ := 4 * d + (d + 1) * (4 * (d : ℝ) ^ 2 + Cl2 d) + 4 * (d : ℝ) ^ 2 * Cl2 d

/-- The admissible calibration slopes: `κ_0 ≤ kap d = min(c'/(2Kx), 1/(32 Cl2))`. -/
def kap (d : ℕ) : ℝ := min (Sec8.cP d / (2 * Kx d)) (1 / (32 * Cl2 d))

/-- `cR d = min(c'/2, 1/9)`. -/
def cR (d : ℕ) : ℝ := min (Sec8.cP d / 2) (1 / 9)

/-- `CR d = 8d³ + 6d² Cl2`. -/
def CR (d : ℕ) : ℝ := 8 * (d : ℝ) ^ 3 + 6 * (d : ℝ) ^ 2 * Cl2 d

/-- `CRbar d κ_0 b = C_1 + d κ_0 b (32d² + d + 2)/2`. -/
def CRbar (d : ℕ) (κ0 b : ℝ) : ℝ := Sec8.C1 d + d * κ0 * b * (32 * (d : ℝ) ^ 2 + d + 2) / 2

variable {d : ℕ}

lemma Kx_pos (hd : 2 ≤ d) : 4 * (d : ℝ) ≤ Kx d := by
  unfold Kx
  have hC := (Cl2_ge_one (d := d))
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have h1 : 0 ≤ ((d : ℝ) + 1) * (4 * (d : ℝ) ^ 2 + Cl2 d) :=
    mul_nonneg (by linarith) (by nlinarith)
  have h2 : 0 ≤ 4 * (d : ℝ) ^ 2 * Cl2 d := mul_nonneg (by positivity) (by linarith)
  linarith

lemma kap_pos (hd : 2 ≤ d) : 0 < kap d := by
  have h1 := Sec8.cP_pos hd
  have h2 := Kx_pos hd
  have h3 := (Cl2_ge_one (d := d))
  have hd0 : (0 : ℝ) < d := Sec8.d_pos hd
  have hK : 0 < Kx d := by linarith
  have hC : 0 < Cl2 d := by linarith
  unfold kap
  exact lt_min (div_pos h1 (by linarith)) (div_pos one_pos (by linarith))

lemma kap_le (hd : 2 ≤ d) {κ0 : ℝ} (hκ : κ0 ≤ kap d) (hκ0 : 0 ≤ κ0) :
    κ0 * Kx d ≤ Sec8.cP d / 2 ∧ κ0 * (32 * Cl2 d) ≤ 1 ∧ κ0 ≤ 1 ∧ 2 * d * κ0 ≤ Sec8.cP d / 4 := by
  have hK := Kx_pos hd
  have hd0 : (0 : ℝ) < d := Sec8.d_pos hd
  have hKp : 0 < Kx d := by linarith
  have hC := (Cl2_ge_one (d := d))
  have h1 : κ0 ≤ Sec8.cP d / (2 * Kx d) := hκ.trans (min_le_left _ _)
  have h2 : κ0 ≤ 1 / (32 * Cl2 d) := hκ.trans (min_le_right _ _)
  have hcP := Sec8.cP_pos hd
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [le_div_iff₀ (by positivity)] at h1; linarith
  · rw [le_div_iff₀ (by positivity)] at h2; linarith
  · have : 1 / (32 * Cl2 d) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    linarith
  · have h3 : κ0 * Kx d ≤ Sec8.cP d / 2 := by rw [le_div_iff₀ (by positivity)] at h1; linarith
    have h4 : κ0 * (4 * d) ≤ κ0 * Kx d := mul_le_mul_of_nonneg_left hK hκ0
    nlinarith

variable [NeZero d]

/-- `|l_i| ≤ 1/2` for `κ_0 ≤ kap d` on the box. -/
lemma abs_lcorr_le_half (hd : 2 ≤ d) {κ0 b : ℝ} (hκ0 : 0 ≤ κ0) (hκ : κ0 ≤ kap d) (hb : 0 < b)
    {y y' : Fin d → ℝ} (hy : Box y) (hy' : Box y') (i : Fin d) : |lcorr d κ0 b y y' i| ≤ 1 / 2 := by
  obtain ⟨-, h2, h3, -⟩ := kap_le hd hκ hκ0
  have hl := lcorr_sq_le hd hκ0 hb hy hy' i
  have hB := Sec8.B0sq_le_eight hd hy hy'
  have hB0 := Sec8.B0sq_nonneg y y'
  have hC := (Cl2_ge_one (d := d))
  have h4 : Cl2 d * κ0 ^ 2 * Sec8.B0sq y y' ≤ 1 / 4 := by
    have : Cl2 d * κ0 ^ 2 * Sec8.B0sq y y' ≤ Cl2 d * κ0 ^ 2 * 8 :=
      mul_le_mul_of_nonneg_left hB (by positivity)
    have h5 : Cl2 d * κ0 ^ 2 * 8 = (κ0 * (32 * Cl2 d)) * κ0 / 4 := by ring
    have h6 : (κ0 * (32 * Cl2 d)) * κ0 ≤ 1 * 1 :=
      mul_le_mul h2 h3 hκ0 (by norm_num)
    linarith
  have : lcorr d κ0 b y y' i ^ 2 ≤ (1 / 2) ^ 2 := by nlinarith
  exact abs_le_of_sq_le_sq' this (by norm_num) |> fun h => abs_le.mpr h

/-- Pointwise expansion of `(s e^l)²` (B4.1.4). -/
lemma ksq_pt {s l κ D : ℝ} (hs0 : 0 ≤ s) (hsD : s ≤ D) (hl : |l| ≤ 1 / 2) (hκ : 0 < κ) :
    (s * exp l) ^ 2 ≤ s ^ 2 + 2 * l + (D + 1) * κ * (s - 1) ^ 2 +
      ((D + 1) / κ + 4 * D ^ 2) * l ^ 2 := by
  have h2l : |2 * l| ≤ 1 := by rw [abs_mul]; norm_num; linarith
  have he := abs_exp_sub_one_sub_id_le h2l
  have he' : exp (2 * l) ≤ 1 + 2 * l + 4 * l ^ 2 := by
    have := (abs_le.mp he).2; nlinarith
  have hsq : (s * exp l) ^ 2 = s ^ 2 * exp (2 * l) := by
    rw [mul_pow, ← exp_nat_mul]; push_cast; ring_nf
  rw [hsq]
  have h1 : s ^ 2 * exp (2 * l) ≤ s ^ 2 * (1 + 2 * l + 4 * l ^ 2) :=
    mul_le_mul_of_nonneg_left he' (sq_nonneg s)
  -- cross term
  have hD0 : 0 ≤ D := hs0.trans hsD
  have hcross : 2 * (s ^ 2 - 1) * l ≤ (D + 1) * (κ * (s - 1) ^ 2 + l ^ 2 / κ) := by
    have ha : |2 * (s ^ 2 - 1) * l| ≤ 2 * (D + 1) * (|s - 1| * |l|) := by
      rw [show 2 * (s ^ 2 - 1) * l = 2 * (s + 1) * ((s - 1) * l) by ring, abs_mul, abs_mul,
        abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_of_nonneg (by linarith : 0 ≤ s + 1)]
      have : 0 ≤ |s - 1| * |l| := by positivity
      nlinarith
    have hg : 2 * (|s - 1| * |l|) ≤ κ * (s - 1) ^ 2 + l ^ 2 / κ := by
      have h0 : 0 ≤ (κ * |s - 1| - |l|) ^ 2 := sq_nonneg _
      have e : (κ * |s - 1| - |l|) ^ 2 = κ ^ 2 * (s - 1) ^ 2 + l ^ 2 - 2 * κ * (|s - 1| * |l|) := by
        rw [sub_sq, mul_pow, sq_abs, sq_abs]; ring
      have key : 2 * (|s - 1| * |l|) * κ ≤ (κ * (s - 1) ^ 2 + l ^ 2 / κ) * κ := by
        rw [add_mul, div_mul_cancel₀ _ hκ.ne']; nlinarith
      exact le_of_mul_le_mul_right key hκ
    have := (le_abs_self _).trans ha
    nlinarith
  have hl2 : 4 * s ^ 2 * l ^ 2 ≤ 4 * D ^ 2 * l ^ 2 := by
    have : s ^ 2 ≤ D ^ 2 := pow_le_pow_left₀ hs0 hsD 2
    nlinarith [sq_nonneg l]
  have e : s ^ 2 * (1 + 2 * l + 4 * l ^ 2) = s ^ 2 + 2 * l + 2 * (s ^ 2 - 1) * l + 4 * s ^ 2 * l ^ 2 := by
    ring
  have e2 : ((D + 1) / κ + 4 * D ^ 2) * l ^ 2 = (D + 1) * (l ^ 2 / κ) + 4 * D ^ 2 * l ^ 2 := by
    field_simp
  rw [e2]
  nlinarith

/-- Pointwise: `(1 − s e^l)² ≤ 2(1 − s)² + 6 D² l²`. -/
lemma one_sub_k_pt {s l D : ℝ} (hs0 : 0 ≤ s) (hsD : s ≤ D) (hl : |l| ≤ 1 / 2) :
    (1 - s * exp l) ^ 2 ≤ 2 * (1 - s) ^ 2 + 6 * D ^ 2 * l ^ 2 := by
  have hl1 : |l| ≤ 1 := by linarith
  have he := abs_exp_sub_one_sub_id_le hl1
  have he2 : (exp l - 1) ^ 2 ≤ 3 * l ^ 2 := by
    have h1 : |exp l - 1| ≤ |l| + l ^ 2 := by
      have := abs_add_le (exp l - 1 - l) l
      rw [sub_add_cancel] at this; linarith
    have h2 : |l| + l ^ 2 ≤ 3 / 2 * |l| := by
      rw [← sq_abs]; nlinarith [abs_nonneg l]
    have h3 : |exp l - 1| ≤ 3 / 2 * |l| := h1.trans h2
    have := sq_le_sq' (by linarith [abs_nonneg (exp l - 1), (abs_le.mp h3).1]) (abs_le.mp h3).2
    rw [mul_pow, sq_abs] at this; nlinarith [sq_nonneg l]
  have e : 1 - s * exp l = (1 - s) - s * (exp l - 1) := by ring
  rw [e]
  have h4 : ((1 - s) - s * (exp l - 1)) ^ 2 ≤ 2 * (1 - s) ^ 2 + 2 * (s * (exp l - 1)) ^ 2 := by
    nlinarith [sq_nonneg ((1 - s) + s * (exp l - 1))]
  have h5 : (s * (exp l - 1)) ^ 2 ≤ D ^ 2 * (3 * l ^ 2) := by
    rw [mul_pow]; exact mul_le_mul (pow_le_pow_left₀ hs0 hsD 2) he2 (sq_nonneg _) (sq_nonneg _)
  nlinarith

/-- **(eq:realcal)**, live rows (`J = 0`). -/
theorem realcal_live (hd : 2 ≤ d) {κ0 b : ℝ} (hκ0 : 0 < κ0) (hκ : κ0 ≤ kap d) (hb : 0 < b)
    {y y' : Fin d → ℝ} (hy : Box y) (hy' : Box y') :
    (∑ i, (secant y y' i * exp (lcorr d κ0 b y y' i)) ^ 2) / d ≤
        1 - Sec8.cP d / 2 * Sec8.B0sq y y' ∧
      (∀ i, (1 - secant y y' i * exp (lcorr d κ0 b y y' i)) ^ 2 ≤ CR d * Sec8.B0sq y y') ∧
      1 - (∑ i, secant y y' i * exp (lcorr d κ0 b y y' i)) / d ≤ CRbar d κ0 b * Sec8.B0sq y y' := by
  obtain ⟨hk1, hk2, hk3, hk4⟩ := kap_le hd hκ hκ0.le
  have hd0 := d_pos (d := d)
  have hD : (0 : ℝ) ≤ d := hd0.le
  have hB0 : 0 ≤ Sec8.B0sq y y' := Sec8.B0sq_nonneg y y'
  have hs0 : ∀ i, 0 ≤ secant y y' i := fun i => Sec8.secant_nonneg' hd hy hy' i
  have hsD : ∀ i, secant y y' i ≤ d := fun i => Sec8.secant_le_d hd y y' i
  have hlh : ∀ i, |lcorr d κ0 b y y' i| ≤ 1 / 2 := fun i => abs_lcorr_le_half hd hκ0.le hκ hb hy hy' i
  have hl2 : ∀ i, lcorr d κ0 b y y' i ^ 2 ≤ Cl2 d * κ0 ^ 2 * Sec8.B0sq y y' :=
    fun i => lcorr_sq_le hd hκ0.le hb hy hy' i
  have habs : ∀ i, |lcorr d κ0 b y y' i| ≤
      κ0 * b * (32 * (d : ℝ) ^ 2 + d + 2) * Sec8.B0sq y y' / 2 :=
    fun i => abs_lcorr_le hd hκ0.le hb hy hy' i
  have hms := Sec8.secant_ms_le hd hy hy'
  have hdev := Sec8.secant_dev_le hd y y'
  have hmean := Sec8.mean_secant_bounds hd y y'
  have hlm := lcorr_mean_le hd hκ0.le hb y y'
  unfold slotAvg at hms hdev hmean
  set B := Sec8.B0sq y y' with hBdef
  set s := secant y y' with hsdef
  set l := lcorr d κ0 b y y' with hldef
  refine ⟨?_, ?_, ?_⟩
  · -- `E K² ≤ 1 − (c'/2) B`
    have hpt := fun i => ksq_pt (κ := κ0) (hs0 i) (hsD i) (hlh i) hκ0
    have hsum := sum_le_sum fun i (_ : i ∈ univ) => hpt i
    rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum] at hsum
    have hL2 : ∑ i, l i ^ 2 ≤ d * (Cl2 d * κ0 ^ 2 * B) := by
      calc ∑ i, l i ^ 2 ≤ ∑ _i : Fin d, Cl2 d * κ0 ^ 2 * B := sum_le_sum fun i _ => hl2 i
        _ = d * (Cl2 d * κ0 ^ 2 * B) := by simp
    have hcoef : 0 ≤ ((d : ℝ) + 1) / κ0 + 4 * (d : ℝ) ^ 2 := by positivity
    have hA := mul_le_mul_of_nonneg_left hL2 hcoef
    have hms' : ∑ i, s i ^ 2 ≤ d * (1 - Sec8.cP d * B) := by
      rw [div_le_iff₀ hd0] at hms; linarith
    have hdev' : ∑ i, (s i - 1) ^ 2 ≤ d * (4 * (d : ℝ) ^ 2 * B) := by
      rw [div_le_iff₀ hd0] at hdev; linarith
    have hlm' : ∑ i, l i ≤ d * (2 * d * κ0 * B) := by
      rw [div_le_iff₀ hd0] at hlm; linarith
    have hdv := mul_le_mul_of_nonneg_left hdev' (by positivity : (0 : ℝ) ≤ ((d : ℝ) + 1) * κ0)
    have e1 : (((d : ℝ) + 1) / κ0 + 4 * (d : ℝ) ^ 2) * (d * (Cl2 d * κ0 ^ 2 * B)) =
        d * ((d + 1) * Cl2 d * κ0 * B + 4 * d ^ 2 * Cl2 d * κ0 ^ 2 * B) := by
      field_simp
    have hκK : κ0 * (4 * d + (d + 1) * (4 * (d : ℝ) ^ 2 + Cl2 d) + 4 * (d : ℝ) ^ 2 * Cl2 d * κ0) *
        B ≤ Sec8.cP d / 2 * B := by
      apply mul_le_mul_of_nonneg_right _ hB0
      have hC := (Cl2_ge_one (d := d))
      have h1 : 4 * (d : ℝ) ^ 2 * Cl2 d * κ0 ≤ 4 * (d : ℝ) ^ 2 * Cl2 d :=
        mul_le_of_le_one_right (by positivity) hk3
      have h2 : κ0 * (4 * d + (d + 1) * (4 * (d : ℝ) ^ 2 + Cl2 d) + 4 * (d : ℝ) ^ 2 * Cl2 d * κ0) ≤
          κ0 * Kx d := by
        apply mul_le_mul_of_nonneg_left _ hκ0.le; unfold Kx; linarith
      linarith
    have hdK := mul_le_mul_of_nonneg_left hκK hD
    rw [div_le_iff₀ hd0]
    rw [e1] at hA
    linarith
  · -- `(1 − K_i)² ≤ CR B`
    intro i
    have h1 := one_sub_k_pt (hs0 i) (hsD i) (hlh i)
    have h2 : (1 - s i) ^ 2 ≤ 4 * (d : ℝ) ^ 3 * B := by
      have h0 : (s i - 1) ^ 2 ≤ ∑ k, (s k - 1) ^ 2 :=
        single_le_sum (f := fun k => (s k - 1) ^ 2) (fun k _ => sq_nonneg _) (mem_univ i)
      rw [div_le_iff₀ hd0] at hdev
      have e : (1 - s i) ^ 2 = (s i - 1) ^ 2 := by ring
      have e2 : 4 * (d : ℝ) ^ 2 * B * d = 4 * (d : ℝ) ^ 3 * B := by ring
      linarith
    have h3 : l i ^ 2 ≤ Cl2 d * B := by
      have hk : κ0 ^ 2 ≤ 1 := by nlinarith
      have hC := (Cl2_ge_one (d := d))
      have := mul_le_mul_of_nonneg_left hk (by positivity : (0 : ℝ) ≤ Cl2 d * B)
      have e : Cl2 d * κ0 ^ 2 * B = Cl2 d * B * κ0 ^ 2 := by ring
      linarith [hl2 i]
    have h4 : 6 * (d : ℝ) ^ 2 * l i ^ 2 ≤ 6 * (d : ℝ) ^ 2 * (Cl2 d * B) :=
      mul_le_mul_of_nonneg_left h3 (by positivity)
    unfold CR; linarith
  · -- `1 − K̄ ≤ CRbar B`
    have hpt : ∀ i, s i - d * |l i| ≤ s i * exp (l i) := by
      intro i
      have h1 : 1 + l i ≤ exp (l i) := by linarith [add_one_le_exp (l i)]
      have h2 : s i * (1 + l i) ≤ s i * exp (l i) := mul_le_mul_of_nonneg_left h1 (hs0 i)
      have h3 : s i * |l i| ≤ d * |l i| := mul_le_mul_of_nonneg_right (hsD i) (abs_nonneg _)
      have h4 : s i * (-|l i|) ≤ s i * l i := mul_le_mul_of_nonneg_left (neg_abs_le _) (hs0 i)
      linarith
    have hsum := sum_le_sum fun i (_ : i ∈ univ) => hpt i
    rw [sum_sub_distrib, ← mul_sum] at hsum
    have hsabs : ∑ i, |l i| ≤ d * (κ0 * b * (32 * (d : ℝ) ^ 2 + d + 2) * B / 2) := by
      calc ∑ i, |l i| ≤ ∑ _i : Fin d, κ0 * b * (32 * (d : ℝ) ^ 2 + d + 2) * B / 2 :=
            sum_le_sum fun i _ => habs i
        _ = _ := by simp
    have hK : (∑ i, s i) / d - ∑ i, |l i| ≤ (∑ i, s i * exp (l i)) / d := by
      have := div_le_div_of_nonneg_right hsum hd0.le
      have e : (∑ i, s i - d * ∑ i, |l i|) / d = (∑ i, s i) / d - ∑ i, |l i| := by field_simp
      linarith
    have hm2 := hmean.2
    unfold CRbar
    have e3 : d * (κ0 * b * (32 * (d : ℝ) ^ 2 + d + 2) * B / 2) =
        d * κ0 * b * (32 * (d : ℝ) ^ 2 + d + 2) / 2 * B := by ring
    nlinarith

lemma calibK_zero (κ0 b : ℝ) (y y' : Fin d → ℝ) (i : Fin d) :
    calibK d κ0 b y y' 0 i = secant y y' i * exp (lcorr d κ0 b y y' i) := by
  simp [calibK]

lemma calibK_one (κ0 b : ℝ) (y y' : Fin d → ℝ) (i : Fin d) : calibK d κ0 b y y' 1 i = 0 := by
  simp [calibK]

/-- **(eq:realcal)** (B4.1.4): for `J ∈ {0,1}`, `B² = B_0² + J`, `0 < κ_0 ≤ kap d`, every `b > 0`:
`K_i ≥ 0`, `E_i K_i² ≤ 1 − cR·B²`, `(1 − K_i)² ≤ CR·B²`, `1 − K̄ ≤ CRbar κ_0 b · B²`. -/
theorem realcal (hd : 2 ≤ d) {κ0 b : ℝ} (hκ0 : 0 < κ0) (hκ : κ0 ≤ kap d) (hb : 0 < b)
    {y y' : Fin d → ℝ} (hy : Box y) (hy' : Box y') {J : ℝ} (hJ : J = 0 ∨ J = 1) :
    (∀ i, 0 ≤ calibK d κ0 b y y' J i) ∧
      (∑ i, calibK d κ0 b y y' J i ^ 2) / d ≤ 1 - cR d * (Sec8.B0sq y y' + J) ∧
      (∀ i, (1 - calibK d κ0 b y y' J i) ^ 2 ≤ CR d * (Sec8.B0sq y y' + J)) ∧
      1 - (∑ i, calibK d κ0 b y y' J i) / d ≤ CRbar d κ0 b * (Sec8.B0sq y y' + J) := by
  have hd0 := d_pos (d := d)
  have hB0 := Sec8.B0sq_nonneg y y'
  have hB8 := Sec8.B0sq_le_eight hd hy hy'
  have hcR1 : cR d ≤ Sec8.cP d / 2 := min_le_left _ _
  have hcR2 : cR d ≤ 1 / 9 := min_le_right _ _
  have hC := (Cl2_ge_one (d := d))
  have hd2 : (2 : ℝ) ≤ d := Sec8.two_le_d hd
  have hCR : 1 ≤ CR d := by
    unfold CR
    have h3 : (1 : ℝ) ≤ (d : ℝ) ^ 3 := one_le_pow₀ (by linarith)
    have : (8 : ℝ) ≤ 8 * (d : ℝ) ^ 3 := by linarith
    have : 0 ≤ 6 * (d : ℝ) ^ 2 * Cl2 d := mul_nonneg (by positivity) (by linarith)
    linarith
  have hCRbar : 1 ≤ CRbar d κ0 b := by
    unfold CRbar Sec8.C1
    have : 0 ≤ (d : ℝ) * κ0 * b * (32 * (d : ℝ) ^ 2 + d + 2) / 2 := by positivity
    nlinarith
  rcases hJ with rfl | rfl
  · obtain ⟨h1, h2, h3⟩ := realcal_live hd hκ0 hκ hb hy hy'
    simp only [calibK_zero, add_zero]
    refine ⟨fun i => mul_nonneg (Sec8.secant_nonneg' hd hy hy' i) (exp_pos _).le, ?_, h2, h3⟩
    have := mul_le_mul_of_nonneg_right hcR1 hB0
    linarith
  · simp only [calibK_one]
    refine ⟨fun _ => le_rfl, ?_, fun _ => ?_, ?_⟩
    · simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sum_const_zero,
        zero_div, sub_nonneg]
      have := mul_le_mul_of_nonneg_left (by linarith : Sec8.B0sq y y' + 1 ≤ 9)
        (le_trans (by unfold cR; exact le_min (by have := Sec8.cP_pos hd; linarith) (by norm_num))
          (le_refl (cR d)))
      nlinarith
    · simp only [sub_zero, one_pow]; nlinarith
    · simp only [sum_const_zero, zero_div, sub_zero]; nlinarith

/-- (eq:realcal) in the exact form of L4's `RowHyp.row1`/`row2` (pointwise in the assignment):
`E K² ≤ 1 − cR·B²` and `(1 − K̄) + (1 − K_i)² ≤ (CRbar + CR)·B²` with `B² = B_0² + J`. -/
theorem realcal_rowform (hd : 2 ≤ d) {κ0 b : ℝ} (hκ0 : 0 < κ0) (hκ : κ0 ≤ kap d) (hb : 0 < b)
    {y y' : Fin d → ℝ} (hy : Box y) (hy' : Box y') {J : ℝ} (hJ : J = 0 ∨ J = 1) :
    (∑ i, calibK d κ0 b y y' J i ^ 2) / d ≤ 1 - cR d * (√(Sec8.B0sq y y' + J)) ^ 2 ∧
      ∀ i, (1 - (∑ k, calibK d κ0 b y y' J k) / d) + (1 - calibK d κ0 b y y' J i) ^ 2 ≤
        (CRbar d κ0 b + CR d) * (√(Sec8.B0sq y y' + J)) ^ 2 := by
  obtain ⟨-, h2, h3, h4⟩ := realcal hd hκ0 hκ hb hy hy' hJ
  have hB : 0 ≤ Sec8.B0sq y y' + J := by
    rcases hJ with rfl | rfl <;> linarith [Sec8.B0sq_nonneg y y']
  rw [Real.sq_sqrt hB]
  exact ⟨h2, fun i => by have := h3 i; linarith⟩

end CriticalCounting.Walks.Prop31.Moment
