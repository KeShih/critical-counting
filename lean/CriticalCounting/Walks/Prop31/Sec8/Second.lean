import CriticalCounting.Walks.Prop31.Sec8.Lemma81
import CriticalCounting.Walks.Prop31.Sec8.Power

/-!
# Sec8/Second: second-factor rows (B3 S8.21 (row)), hitting martingales (S8.13(d))

Lane L8. Paper (§8, "Two factors", tex 665–668):

> For the second factor first use the diagonal row `f b_i h_i^{σ_1}/K_i(v)` with
> `B² = B_0² + J + Var h`. Concavity gives `E_i h_i^{2σ_1} ≤ 1 - (c_d/P_1) Var h`. In both cases
> the remaining bound in (eq:row) follows by Taylor expansion at `h = 𝟏` and boundedness away from it.

and (tex 671): "A target stop requires `max s_j ≥ a` on the original path, of probability at most
`h_j/a`" (stopping the martingale).

Main statements:
* `QdS P y i = (1-J²) b_i / K_i(π b)` (the diagonal second-factor row), `QdS_bounds`;
* `tilted_row1`, `tilted_row2` (scalar core of S8.21 (row) for any tilt `h` with `E h = 1`,
  `0 ≤ h ≤ d`, exponent `0 < σ ≤ 1/2`);
* `second_row1`, `second_row2`: (eq:row) for `K_i = h_i^σ Q_i` with `B² = B_0² + J + Var h`,
  constants `c₂ = min(c_Q/2, q(1-q)/(4d²), 1/(9+d²))`, `q = 2σ`, and `C₂ = 6 + 2d + dC_Q + 16d²C_Q²`;
* `secRow_adj`: the adjoint relation of `secRow`;
* `tE_mart`, `prob_le_mart` (S8.13(d), optional stopping on the finite tree).
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset Real
open CriticalCounting CriticalCounting.AngularLoss CriticalCounting.AngularLoss.RealPair
open CriticalCounting.AngularLoss.Chord

namespace CriticalCounting.Walks.Prop31.Sec8

open Transport

variable {d : ℕ} {ι : Type} [Fintype ι] {w : ι → ℝ}

/-! ### Scalar core with a tilt -/

/-- `(h^σ)² = h^{2σ}`. -/
lemma rpow_sq {h σ : ℝ} (h0 : 0 ≤ h) : (h ^ σ) ^ 2 = h ^ (2 * σ) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul h0]; push_cast; ring_nf

lemma rpow_le_d {h σ : ℝ} (hd1 : 1 ≤ (d : ℝ)) (h0 : 0 ≤ h) (hhd : h ≤ d) (hσ0 : 0 ≤ σ)
    (hσ1 : σ ≤ 1) : h ^ σ ≤ d := by
  calc h ^ σ ≤ (d : ℝ) ^ σ := Real.rpow_le_rpow h0 hhd hσ0
    _ ≤ (d : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hd1 hσ1
    _ = d := Real.rpow_one _

/-- (eq:row), first inequality, scalar core: `E (h^σ Q)² ≤ (1-x)(1 - q(1-q)/(2d²) Var h)`. -/
lemma tilted_row1 (hd : 2 ≤ d) {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1 / 2) {h Q : Fin d → ℝ}
    (hm : slotAvg h = 1) (h0 : ∀ i, 0 ≤ h i) (hD : ∀ i, h i ≤ d) {x : ℝ} (hx1 : x ≤ 1)
    (hQ0 : ∀ i, 0 ≤ Q i) (hQ1 : ∀ i, Q i ≤ 1 - x) :
    (∑ i, (h i ^ σ * Q i) ^ 2) / d ≤
      (1 - x) ^ 2 * (1 - 2 * σ * (1 - 2 * σ) / (2 * (d : ℝ) ^ 2) * var h) := by
  have hx0 : 0 ≤ 1 - x := by linarith
  have hpt : ∀ i, (h i ^ σ * Q i) ^ 2 ≤ (1 - x) ^ 2 * h i ^ (2 * σ) := by
    intro i
    rw [mul_pow, rpow_sq (h0 i), mul_comm]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hQ0 i) (hQ1 i) 2)
      (Real.rpow_nonneg (h0 i) _)
  have hs := sum_le_sum fun i (_ : i ∈ univ) => hpt i
  rw [← mul_sum] at hs
  have hu := mean_rpow_upper hd (q := 2 * σ) (by linarith) (by linarith) hm h0 hD
  unfold slotAvg at hu
  calc (∑ i, (h i ^ σ * Q i) ^ 2) / d ≤ (1 - x) ^ 2 * (∑ i, h i ^ (2 * σ)) / d :=
        div_le_div_of_nonneg_right hs (Nat.cast_nonneg _)
    _ = (1 - x) ^ 2 * ((∑ i, h i ^ (2 * σ)) / d) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hu (sq_nonneg _)

/-- (eq:row), second inequality, scalar core. -/
lemma tilted_row2 (hd : 2 ≤ d) {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) {h Q : Fin d → ℝ}
    (hm : slotAvg h = 1) (h0 : ∀ i, 0 ≤ h i) (hD : ∀ i, h i ≤ d) {X : ℝ} (hX : 0 ≤ X)
    (hQ0 : ∀ i, 0 ≤ Q i) (hQ1 : ∀ i, 1 - Q i ≤ X) (hQ2 : ∀ i, Q i ≤ 1) (i : Fin d) :
    (1 - (∑ j, h j ^ σ * Q j) / d) + (1 - h i ^ σ * Q i) ^ 2 ≤
      (4 + 2 * d) * var h + d * X + 2 * (d : ℝ) ^ 2 * X ^ 2 := by
  have hd0 := d_pos hd
  have hd1 : (1 : ℝ) ≤ d := by linarith [two_le_d hd]
  have hσp : ∀ j, 0 ≤ h j ^ σ := fun j => Real.rpow_nonneg (h0 j) _
  have hσd : ∀ j, h j ^ σ ≤ d := fun j => rpow_le_d hd1 (h0 j) (hD j) hσ0.le hσ1
  -- mean part
  have hl := mean_rpow_lower hd hσ0 hσ1 hm h0
  unfold slotAvg at hl
  have hmean : (∑ j, h j ^ σ) / d - (∑ j, h j ^ σ * Q j) / d ≤ d * X := by
    rw [← sub_div, ← sum_sub_distrib, div_le_iff₀ hd0]
    calc ∑ j, (h j ^ σ - h j ^ σ * Q j) ≤ ∑ _j : Fin d, (d : ℝ) * X :=
          sum_le_sum fun j _ => by
            rw [show h j ^ σ - h j ^ σ * Q j = h j ^ σ * (1 - Q j) by ring]
            exact mul_le_mul (hσd j) (hQ1 j) (by linarith [hQ2 j]) hd0.le
      _ = d * X * d := by simp; ring
  -- pointwise part
  have hdev : (h i - 1) ^ 2 ≤ d * var h := by
    rw [var_of_mean_one hd hm]
    unfold slotAvg
    rw [mul_div_cancel₀ _ hd0.ne']
    exact single_le_sum (f := fun j => (h j - 1) ^ 2) (fun _ _ => sq_nonneg _) (mem_univ i)
  have hr := abs_rpow_sub_one_le hσ0.le hσ1 (h0 i)
  have hr2 : (1 - h i ^ σ) ^ 2 ≤ (h i - 1) ^ 2 := by
    rw [← sq_abs, ← sq_abs (h i - 1), abs_sub_comm]
    exact pow_le_pow_left₀ (abs_nonneg _) hr 2
  have hpt : (1 - h i ^ σ * Q i) ^ 2 ≤ 2 * (h i - 1) ^ 2 + 2 * (d : ℝ) ^ 2 * X ^ 2 := by
    have e : 1 - h i ^ σ * Q i = (1 - h i ^ σ) + h i ^ σ * (1 - Q i) := by ring
    have h2 : (h i ^ σ * (1 - Q i)) ^ 2 ≤ (d : ℝ) ^ 2 * X ^ 2 := by
      rw [mul_pow]
      exact mul_le_mul (pow_le_pow_left₀ (hσp i) (hσd i) 2)
        (pow_le_pow_left₀ (by linarith [hQ2 i]) (hQ1 i) 2) (sq_nonneg _) (sq_nonneg _)
    rw [e]
    nlinarith [sq_nonneg ((1 - h i ^ σ) - h i ^ σ * (1 - Q i))]
  have hv := var_nonneg h
  nlinarith

/-! ### The diagonal second-factor row -/

variable {P : CmpData d ι}

/-- The diagonal second-factor row `Q_i = (1-J²) b_i / K_i(π b)`. -/
def QdS (P : CmpData d ι) (y : Word d) (i : Fin d) : ι → ℝ := fun x =>
  (1 - P.J y x ^ 2) * secant (P.ch1 y x) (P.ch2 y x) i /
    Kf d (center (secant (P.ch1 y x) (P.ch2 y x))) i

lemma QdS_J0 {y : Word d} {x : ι} (h : P.J y x = 0) (i : Fin d) :
    QdS P y i x = secant (P.ch1 y x) (P.ch2 y x) i /
      Kf d (center (secant (P.ch1 y x) (P.ch2 y x))) i := by
  simp [QdS, h]

lemma QdS_J1 {y : Word d} {x : ι} (h : P.J y x = 1) (i : Fin d) : QdS P y i x = 0 := by
  simp [QdS, h]

/-- The second-factor `B`: `B² = B_0² + J + Var h`. -/
def BS (P : CmpData d ι) (t : Word d → Fin d → ℝ) (y : Word d) : ι → ℝ := fun x =>
  √(B0sq (P.ch1 y x) (P.ch2 y x) + P.J y x + var (t y))

/-- `c₂ = min(c_Q/2, q(1-q)/(4d²), 1/(9+d²))`, `q = 2σ`. -/
def c2S (d : ℕ) (σ : ℝ) : ℝ :=
  min (cQ d / 2) (min (2 * σ * (1 - 2 * σ) / (4 * (d : ℝ) ^ 2)) (1 / (9 + (d : ℝ) ^ 2)))
/-- `C₂ = 6 + 2d + d C_Q + 16 d² C_Q²`. -/
def C2S (d : ℕ) : ℝ := 6 + 2 * d + d * CQ d + 16 * (d : ℝ) ^ 2 * CQ d ^ 2

lemma cQ_le (hd : 2 ≤ d) : cQ d * 8 ≤ 1 := by
  unfold cQ cP
  have hg : 1 ≤ gapDen d := by
    unfold gapDen
    have h1 : 1 ≤ cosh (2 : ℝ) := one_le_cosh _
    have h2 : 1 ≤ cosh (2 : ℝ) ^ 4 := one_le_pow₀ h1
    have h3 : (2 : ℝ) ≤ d := two_le_d hd
    nlinarith
  have hd0 := d_pos hd
  rw [div_mul_eq_mul_div, div_le_one (by positivity)]
  rw [div_mul_eq_mul_div, mul_comm]
  rw [div_le_iff₀ (by positivity)]
  nlinarith

/-- S8.21 (row), first inequality. -/
theorem second_row1 (hd : 2 ≤ d) (H : CmpHyp P) {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1 / 2)
    {h : Fin d → ℝ} (hm : slotAvg h = 1) (h0 : ∀ i, 0 ≤ h i) (hD : ∀ i, h i ≤ d)
    (y : Word d) (x : ι) :
    (∑ i, (h i ^ σ * QdS P y i x) ^ 2) / d ≤
      1 - c2S d σ * (B0sq (P.ch1 y x) (P.ch2 y x) + P.J y x + var h) := by
  have hB := B0sq_nonneg (P.ch1 y x) (P.ch2 y x)
  have hB8 := B0sq_le_eight hd (H.ch1_box y x) (H.ch2_box y x)
  have hv0 := var_nonneg h
  have hd0 := d_pos hd
  have hvd : var h ≤ (d : ℝ) ^ 2 := by
    rw [var_of_mean_one hd hm]
    refine slotAvg_le_const hd _ fun i => ?_
    have a1 := h0 i; have a2 := hD i
    nlinarith [mul_nonneg (show 0 ≤ (d : ℝ) - h i + 1 by linarith)
      (show 0 ≤ (d : ℝ) + h i - 1 by linarith [two_le_d hd])]
  have hc2pos : 0 ≤ c2S d σ := by
    unfold c2S
    have := cQ_pos hd
    refine le_min (by positivity) (le_min ?_ (by positivity))
    have : 0 ≤ 1 - 2 * σ := by linarith
    positivity
  rcases H.J01 y x with hJ | hJ
  · simp only [QdS_J0 hJ, hJ, add_zero]
    have r0 := fun i => (ratio_chord_bounds hd (H.ch1_box y x) (H.ch2_box y x) i).1
    have r1 := fun i => (ratio_chord_bounds hd (H.ch1_box y x) (H.ch2_box y x) i).2.1
    have hx1 : cQ d * B0sq (P.ch1 y x) (P.ch2 y x) ≤ 1 := by
      have := cQ_le hd; have := cQ_pos hd; nlinarith
    have hx0 : 0 ≤ cQ d * B0sq (P.ch1 y x) (P.ch2 y x) := mul_nonneg (cQ_pos hd).le hB
    have h1 := tilted_row1 hd hσ0 hσ1 hm h0 hD hx1 (fun i => r0 i) (fun i => r1 i)
    set X := cQ d * B0sq (P.ch1 y x) (P.ch2 y x)
    set Y := 2 * σ * (1 - 2 * σ) / (2 * (d : ℝ) ^ 2) * var h
    have hY0 : 0 ≤ Y := by
      have : 0 ≤ 1 - 2 * σ := by linarith
      positivity
    have hY1 : Y ≤ 1 := by
      have hq : 2 * σ * (1 - 2 * σ) ≤ 1 / 4 := by nlinarith [sq_nonneg (4 * σ - 1)]
      have : Y ≤ (1 / 4) / (2 * (d : ℝ) ^ 2) * (d : ℝ) ^ 2 := by
        apply mul_le_mul (div_le_div_of_nonneg_right hq (by positivity)) hvd hv0 (by positivity)
      have e : (1 / 4) / (2 * (d : ℝ) ^ 2) * (d : ℝ) ^ 2 = 1 / 8 := by field_simp; ring
      linarith
    have hprod : (1 - X) ^ 2 * (1 - Y) ≤ 1 - X / 2 - Y / 2 := by
      nlinarith [mul_nonneg hx0 hY0, mul_nonneg hx0 (sub_nonneg.mpr hx1)]
    have hcX : c2S d σ * B0sq (P.ch1 y x) (P.ch2 y x) ≤ X / 2 := by
      have : c2S d σ ≤ cQ d / 2 := min_le_left _ _
      have := mul_le_mul_of_nonneg_right this hB
      simp only [X]; linarith
    have hcY : c2S d σ * var h ≤ Y / 2 := by
      have : c2S d σ ≤ 2 * σ * (1 - 2 * σ) / (4 * (d : ℝ) ^ 2) :=
        (min_le_right _ _).trans (min_le_left _ _)
      have := mul_le_mul_of_nonneg_right this hv0
      simp only [Y]
      have e : 2 * σ * (1 - 2 * σ) / (4 * (d : ℝ) ^ 2) * var h =
          2 * σ * (1 - 2 * σ) / (2 * (d : ℝ) ^ 2) * var h / 2 := by field_simp; ring
      linarith
    nlinarith
  · simp only [QdS_J1 hJ, hJ, mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      sum_const_zero, zero_div]
    have : c2S d σ ≤ 1 / (9 + (d : ℝ) ^ 2) := (min_le_right _ _).trans (min_le_right _ _)
    have h9 : c2S d σ * (B0sq (P.ch1 y x) (P.ch2 y x) + 1 + var h) ≤
        1 / (9 + (d : ℝ) ^ 2) * (9 + (d : ℝ) ^ 2) := by
      apply mul_le_mul this (by linarith) (by linarith) (by positivity)
    rw [div_mul_cancel₀ _ (by positivity)] at h9
    linarith

/-- S8.21 (row), second inequality. -/
theorem second_row2 (hd : 2 ≤ d) (H : CmpHyp P) {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≤ 1)
    {h : Fin d → ℝ} (hm : slotAvg h = 1) (h0 : ∀ i, 0 ≤ h i) (hD : ∀ i, h i ≤ d)
    (y : Word d) (x : ι) (i : Fin d) :
    (1 - (∑ j, h j ^ σ * QdS P y j x) / d) + (1 - h i ^ σ * QdS P y i x) ^ 2 ≤
      C2S d * (B0sq (P.ch1 y x) (P.ch2 y x) + P.J y x + var h) := by
  have hB := B0sq_nonneg (P.ch1 y x) (P.ch2 y x)
  have hB8 := B0sq_le_eight hd (H.ch1_box y x) (H.ch2_box y x)
  have hv0 := var_nonneg h
  have hd0 := d_pos hd
  have hCQ := CQ_pos hd
  rcases H.J01 y x with hJ | hJ
  · simp only [QdS_J0 hJ, hJ, add_zero]
    have hQ2 : ∀ j, secant (P.ch1 y x) (P.ch2 y x) j /
        Kf d (center (secant (P.ch1 y x) (P.ch2 y x))) j ≤ 1 := fun j => by
      have := (ratio_chord_bounds hd (H.ch1_box y x) (H.ch2_box y x) j).2.1
      have := mul_nonneg (cQ_pos hd).le hB
      linarith
    have h2 := tilted_row2 hd hσ0 hσ1 hm h0 hD (mul_nonneg hCQ.le hB)
      (fun j => (ratio_chord_bounds hd (H.ch1_box y x) (H.ch2_box y x) j).1)
      (fun j => (ratio_chord_bounds hd (H.ch1_box y x) (H.ch2_box y x) j).2.2) hQ2 i
    refine h2.trans ?_
    set Bq := B0sq (P.ch1 y x) (P.ch2 y x)
    have hBB : Bq ^ 2 ≤ 8 * Bq := by nlinarith
    have hX2 : 2 * (d : ℝ) ^ 2 * (CQ d * Bq) ^ 2 ≤ 16 * (d : ℝ) ^ 2 * CQ d ^ 2 * Bq := by
      rw [mul_pow]
      have := mul_le_mul_of_nonneg_left hBB (mul_nonneg (sq_nonneg (d : ℝ)) (sq_nonneg (CQ d)))
      nlinarith
    unfold C2S
    nlinarith [mul_nonneg (mul_nonneg hd0.le hCQ.le) hv0,
      mul_nonneg (mul_nonneg (sq_nonneg (d : ℝ)) (sq_nonneg (CQ d))) hv0, mul_nonneg hd0.le hB,
      mul_nonneg (mul_nonneg (sq_nonneg (d : ℝ)) (sq_nonneg (CQ d))) hB]
  · simp only [QdS_J1 hJ, hJ, mul_zero, sum_const_zero, zero_div, sub_zero]
    unfold C2S
    nlinarith [mul_nonneg hd0.le hCQ.le, mul_nonneg (sq_nonneg (d : ℝ)) (sq_nonneg (CQ d))]

/-- The adjoint relation of the second-factor rows. -/
lemma secRow_adj (Λ : LiftSys ι w) (s : Bool) (Q Qd : Word d → Fin d → ι → ℝ)
    (t : Word d → Fin d → ℝ) (B : Word d → ι → ℝ) (D : Word d → Seminorm ℂ (ι → ℂ))
    (y : Word d) (i : Fin d) (u z : ι → ℂ) :
    ip w ((secRow Λ s Q Qd t B D y).A i u) z = ip w u ((secRow Λ s Q Qd t B D y).As i z) := by
  simp only [secRow, LinearMap.smul_apply]
  rw [ip_smul_left, ip_smul_right, Complex.conj_ofReal]
  congr 1
  have := Λ.err_adj s (Q y i) u z
  simp only [LiftSys.err, LinearMap.sub_apply, dgL_apply] at this ⊢
  rw [ip_sub_left, ip_sub_right, Λ.Lr_adj, ip_dg_left]

/-! ### S8.13(d): optional stopping on the finite tree -/

/-- A martingale has `tE s = s v`. -/
lemma tE_mart (stop : Word d → Bool) {s : Word d → ℝ} :
    ∀ (n : ℕ) (v : Word d), (∀ x : Word d, x.length < n → stop (v ++ x) = false →
      s (v ++ x) = (∑ i, s (v ++ x ++ [i])) / d) → tE stop s v n = s v
  | 0, v, _ => rfl
  | n + 1, v, hm => by
    by_cases hs : stop v = true
    · exact tE_of_stop stop hs _
    · have hsf : stop v = false := by simpa using hs
      rw [tE_succ_of_not stop _ hsf]
      have h0 := hm [] (by simp) (by simpa using hsf)
      simp only [List.append_nil] at h0
      rw [h0]
      congr 1
      refine sum_congr rfl fun i _ => tE_mart stop n (v ++ [i]) fun x hx hs' => ?_
      have := hm ([i] ++ x) (by simp; omega) (by simpa using hs')
      simpa using this

/-- **S8.13(d)**: if the event `E` forces `s ≥ a` at terminal nodes, `P(E) ≤ s(v)/a`. -/
lemma prob_le_mart (stop : Word d → Bool) {s E : Word d → ℝ} {a : ℝ} (ha : 0 < a) (v : Word d)
    (n : ℕ) (hm : ∀ x : Word d, x.length < n → stop (v ++ x) = false →
      s (v ++ x) = (∑ i, s (v ++ x ++ [i])) / d)
    (hE : ∀ y, E y ≤ s y / a) : tE stop E v n ≤ s v / a := by
  have h1 := tE_mono stop (g := E) (g' := fun y => a⁻¹ * s y) (v := v) (n := n)
    (fun x _ _ => by rw [inv_mul_eq_div]; exact hE _)
  rw [tE_mul_left, tE_mart stop n v hm, inv_mul_eq_div] at h1
  exact h1

end CriticalCounting.Walks.Prop31.Sec8
