import CriticalCounting.HardCore.Forecast.Motion

/-!
# D.2: (A4) and (A4e) from backward (T1)–(T3) at `p = 2`, by raw telescoping

Paper (App. D.2, "Comparison with sources" and "Changing a shared row"):

> Apply backward (T1)–(T3) with `p = 2`. Writing `m = E_i Z_vi`, `B_0 = Σ_v P(v)‖r_v‖²`,
> `Σ_v P(v)[E_i‖Z_vi − m‖² + ‖Bm‖² + D_v(m)²] ≤ C(B_0 + E‖Z_end‖²)`.            (A4)
> Indeed telescope the drift, absorbing the squared `D_v(Z_v)` sum by (T3);
> `D_v(m) ≤ D_v(Z_v) + Cβ‖m − Z_v‖`. Stops are frozen thereafter.
> [Changing a shared row] ... the same two charts as in (A4) satisfy
> `Σ_v P(v) E_i‖(H̃_i(y,y′) − H̃_i(y,y))u‖² ≤ C_H(B_0 + E‖Z_end‖²)`.            (A4e)
> ... The resulting norm costs `C_H(‖Bm‖ + D(m))`; use `D(m) ≤ D(Z) + β‖m − Z‖` and
> (T1)–(T3) at `p = 2`, or (A4).

Backward (T1) (paper, start of D.2), with `e² = E_i‖Z_i − m‖² + ‖Bm‖²` and
`S = e² + D(Z)² + ‖r_0‖²`: `Δ = E_i‖Z_i‖² − ‖Z‖² ≥ ce² − C(D(Z)² + ‖r_0‖²)` and
`E_i‖Z_i − Z‖² ≤ CS` (so `‖m − Z‖² ≤ CS` by Jensen). (T3) at `p = 2`:
`E Σ_j D_j(Z_j)² ≤ J(Z) ≤ Cβ²Λ²(U + E‖Z_0‖²)`, `U = E Σ_j S_j`.

What is proved. On an abstract `d`-ary state tree with the raw (unkilled, unnormalized)
slot weights `d^{-t}` of `RawRowTrial.raw` (the paper's `P(v)`), and with
`Motion.level child sq n s` (the expected square at depth `n`, which is `E‖Z_end‖²` once
`n` exceeds the depth of the comparison tree, stops being frozen) as the boundary term:
* `raw_telescope`: `raw_n(E_i g(child) − g)(s) = level_n g (s) − g(s)` exactly.
* `a4_algebra`: the absorption arithmetic, with explicit constants.
* `a4_of_backward`: the row hypotheses `BackwardRows` (the two lines of backward (T1) at every
  row) and `T3Absorb` (the (T3) bound from the comparison's start, with small factor
  `η ≤ c/(8C)`), together with `D(m)² ≤ 2D(Z)² + 2β′²‖m − Z‖²`, give (A4) in the form `A4Bound`
  with constant `4C(1 + 2β′²C)/c`, for every horizon `n`.
* `a4e_of_a4`: the pointwise "changing a shared row" bound `cost_v ≤ C_H(e_v² + D_v(m)²)`
  together with (A4) gives (A4e) (`A4eRaw`), constant `C_H·K`.

Deviations / what stays open.
* The lifted operators are not formalized: `sq, e2, dZ, dm, src, mz, cost` are abstract
  nonnegative row functions standing for `‖Z_v‖², e_v², D_v(Z_v)², D_v(m_v)², ‖r_v‖²,
  ‖m_v − Z_v‖², E_i‖(H̃_i(y,y′) − H̃_i(y,y))u‖²`. Backward (T1) and (T3) are hypotheses
  (`BackwardRows`, `T3Absorb`), as is the pointwise row factorization of "changing a shared
  row" (hypothesis `hrow` of `a4e_of_a4`). None of these is proved here; their proofs in the
  paper use the lifted calculus (A3b)/(A3c), (U1), (U6), which are not formalized.
* `T3Absorb` is required at every horizon `n` (the truncated tree is again a finite tree).
* The boundary term is `level_n sq`, not a separately defined end functional; with frozen
  stops and dead (zero) leaves below exhaustion it equals the paper's `E‖Z_end‖²` for `n`
  beyond the depth of the tree.
-/

noncomputable section
open Finset

namespace CriticalCounting.HardCore.D2.Transport
open CriticalCounting.RawRowTrial CriticalCounting.RawRowTrial.Motion CriticalCounting.AngularLoss

variable {d : ℕ} {S : Type*} (child : S → Fin d → S)

/-! ## Raw calculus -/

theorem raw_telescope (g : S → ℝ) (n : ℕ) (s : S) :
    raw child (fun v => slotAvg (fun i => g (child v i)) - g v) n s =
      level child g n s - g s := by
  induction n generalizing s with
  | zero => simp [raw, level]
  | succ n ih =>
    rw [raw, level]
    simp_rw [ih]
    rw [slotAvg_sub]
    ring

theorem raw_lin (a b : ℝ) (f g : S → ℝ) (n : ℕ) (s : S) :
    raw child (fun v => a * f v + b * g v) n s = a * raw child f n s + b * raw child g n s := by
  induction n generalizing s with
  | zero => simp [raw]
  | succ n ih =>
    simp only [raw, ih, slotAvg_add, slotAvg_mul]
    ring

theorem raw_const_mul (a : ℝ) (f : S → ℝ) (n : ℕ) (s : S) :
    raw child (fun v => a * f v) n s = a * raw child f n s := by
  simpa using raw_lin child a 0 f f n s

theorem level_mono {f g : S → ℝ} (h : ∀ s, f s ≤ g s) (n : ℕ) (s : S) :
    level child f n s ≤ level child g n s := by
  induction n generalizing s with
  | zero => exact h s
  | succ n ih => exact slotAvg_mono fun i => ih _

theorem level_nonneg {f : S → ℝ} (hf : ∀ s, 0 ≤ f s) (n : ℕ) (s : S) :
    0 ≤ level child f n s := by
  induction n generalizing s with
  | zero => exact hf s
  | succ n ih =>
    exact div_nonneg (sum_nonneg fun i _ => ih _) (Nat.cast_nonneg _)

/-- Raw sums of nonnegative charges grow with the horizon. -/
theorem raw_le_raw {f : S → ℝ} (hf : ∀ s, 0 ≤ f s) {n m : ℕ} (h : n ≤ m) (s : S) :
    raw child f n s ≤ raw child f m s := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (raw_step child hf _ s)

/-! ## The row hypotheses -/

/-- Backward (T1) at every row of one comparison, `p = 2`: the gap line
`E_i‖Z_i‖² − ‖Z‖² ≥ ce² − C(D(Z)² + ‖r_0‖²)` and the mean line `‖m − Z‖² ≤ C·S`.
Frozen stops satisfy both with all terms zero. -/
structure BackwardRows (sq e2 dZ src mz : S → ℝ) (c C : ℝ) : Prop where
  sq_nonneg : ∀ v, 0 ≤ sq v
  e2_nonneg : ∀ v, 0 ≤ e2 v
  dZ_nonneg : ∀ v, 0 ≤ dZ v
  src_nonneg : ∀ v, 0 ≤ src v
  gap : ∀ v, c * e2 v - C * (dZ v + src v) ≤ slotAvg (fun i => sq (child v i)) - sq v
  mean : ∀ v, mz v ≤ C * (e2 v + dZ v + src v)

/-- (T3) at `p = 2` from the comparison start `s`: `J(Z) ≤ η(U + ‖Z_s‖²)` with
`U = Σ_v P(v)(e_v² + D_v(Z_v)² + ‖r_v‖²)`, at every horizon. In the paper `η = Cβ²Λ²`. -/
def T3Absorb (sq e2 dZ src : S → ℝ) (η : ℝ) (s : S) : Prop :=
  ∀ n, raw child dZ n s ≤
    η * (raw child e2 n s + raw child dZ n s + raw child src n s + sq s)

/-- (A4) in raw form from the start `s`, constant `K`, boundary `level_n sq`. -/
def A4Bound (sq e2 dm src : S → ℝ) (K : ℝ) (s : S) : Prop :=
  ∀ n, raw child (fun v => e2 v + dm v) n s ≤
    K * (raw child src n s + level child sq n s)

/-- (A4e) in raw form from the start `s`: the row cost of changing a shared row,
`cost_v = E_i‖(H̃_i(y,y′) − H̃_i(y,y))u‖²`, against the same source and boundary. -/
def A4eRaw (sq src cost : S → ℝ) (K : ℝ) (s : S) : Prop :=
  ∀ n, raw child cost n s ≤ K * (raw child src n s + level child sq n s)

/-! ## The absorption arithmetic -/

/-- Telescoped gap, (T3) absorption, mean line and the `D(m)` shift give
`c(R + D_m) ≤ 4C(1 + 2β′²C)(S_r + L)`. -/
theorem a4_algebra {c C η β' R Dz Sr Lv s0 Mz Dm : ℝ}
    (hc : 0 < c) (hc1 : c ≤ 1) (hC : 1 ≤ C) (hη0 : 0 ≤ η) (hη : η * (8 * C) ≤ c)
    (hR0 : 0 ≤ R) (hD0 : 0 ≤ Dz) (hS0 : 0 ≤ Sr) (hL0 : 0 ≤ Lv) (hs0 : 0 ≤ s0)
    (tele : c * R - C * (Dz + Sr) ≤ Lv - s0)
    (t3 : Dz ≤ η * (R + Dz + Sr + s0))
    (hmean : Mz ≤ C * (R + Dz + Sr))
    (hdm : Dm ≤ 2 * Dz + 2 * β' ^ 2 * Mz) :
    c * (R + Dm) ≤ 4 * C * (1 + 2 * β' ^ 2 * C) * (Sr + Lv) := by
  have hC0 : (0:ℝ) ≤ C := by linarith
  have hC1 : (0:ℝ) ≤ C - 1 := by linarith
  have hηC : η * C ≤ c / 8 := by linarith
  have hηc : η ≤ c / 8 := by linarith [mul_nonneg hη0 hC1]
  have s0b : s0 ≤ Lv + C * Dz + C * Sr := by linarith [mul_nonneg hc.le hR0]
  have e1 := mul_le_mul_of_nonneg_left s0b hη0
  have b1 : (η * C) * Dz ≤ (1/8) * Dz := mul_le_mul_of_nonneg_right (by linarith) hD0
  have b2 : η * Dz ≤ (1/8) * Dz := mul_le_mul_of_nonneg_right (by linarith) hD0
  have b3 : η * Sr ≤ (c/8) * Sr := mul_le_mul_of_nonneg_right hηc hS0
  have b4 : (η * C) * Sr ≤ (c/8) * Sr := mul_le_mul_of_nonneg_right hηC hS0
  have b5 : η * Lv ≤ (c/8) * Lv := mul_le_mul_of_nonneg_right hηc hL0
  have hD : Dz ≤ (4/3) * (η * R) + (c/3) * Sr + (c/6) * Lv := by linarith
  have tele2 : c * R ≤ Lv + C * Dz + C * Sr := by linarith
  have hCD := mul_le_mul_of_nonneg_left hD hC0
  have b6 : (η * C) * R ≤ (c/8) * R := mul_le_mul_of_nonneg_right hηC hR0
  have hCc : C * c ≤ C := by linarith [mul_nonneg hC0 (sub_nonneg.mpr hc1)]
  have b7 : (C * c) * Sr ≤ C * Sr := mul_le_mul_of_nonneg_right hCc hS0
  have b8 : (C * c) * Lv ≤ C * Lv := mul_le_mul_of_nonneg_right hCc hL0
  have hR : c * R ≤ (8/5) * C * (Lv + Sr) := by
    linarith [mul_nonneg hC1 hL0, mul_nonneg hC0 hL0, mul_nonneg hC0 hS0]
  have hX : 0 ≤ Lv + Sr := by linarith
  have hηR : η * R ≤ (1/5) * (Lv + Sr) := by
    have h1 : η * (c * R) ≤ η * ((8/5) * C * (Lv + Sr)) := mul_le_mul_of_nonneg_left hR hη0
    have h2 := mul_le_mul_of_nonneg_right hηC hX
    have h3 : c * (η * R) ≤ c * ((1/5) * (Lv + Sr)) := by linarith
    exact le_of_mul_le_mul_left h3 hc
  have hcS : c * Sr ≤ 1 * Sr := mul_le_mul_of_nonneg_right hc1 hS0
  have hcL : c * Lv ≤ 1 * Lv := mul_le_mul_of_nonneg_right hc1 hL0
  have hDz : Dz ≤ (3/5) * (Lv + Sr) := by linarith
  have hcD : c * Dz ≤ 1 * Dz := mul_le_mul_of_nonneg_right hc1 hD0
  have hcDz : c * Dz ≤ (3/5) * (Lv + Sr) := by linarith
  have hMz : c * Mz ≤ C * ((8/5) * C * (Lv + Sr) + (3/5) * (Lv + Sr) + Sr) := by
    have h1 := mul_le_mul_of_nonneg_left hmean hc.le
    have h2 := mul_le_mul_of_nonneg_left hR hC0
    have h3 := mul_le_mul_of_nonneg_left hcDz hC0
    have h4 := mul_le_mul_of_nonneg_left hcS hC0
    linarith
  have hCX : 0 ≤ C * (Lv + Sr) := mul_nonneg hC0 hX
  have hM2 : C * ((8/5) * C * (Lv + Sr) + (3/5) * (Lv + Sr) + Sr) ≤
      (16/5) * C * C * (Lv + Sr) := by
    have h1 := mul_nonneg hC1 hCX
    have h2 : C * Sr ≤ C * (Lv + Sr) := mul_le_mul_of_nonneg_left (by linarith) hC0
    linarith
  have hβ : 0 ≤ β' ^ 2 := sq_nonneg β'
  have hfin := mul_le_mul_of_nonneg_left hdm hc.le
  have hM3 : 2 * β' ^ 2 * (c * Mz) ≤ 2 * β' ^ 2 * ((16/5) * C * C * (Lv + Sr)) :=
    mul_le_mul_of_nonneg_left (hMz.trans hM2) (by positivity)
  have hpos : 0 ≤ β' ^ 2 * (C * (C * (Lv + Sr))) := by positivity
  have hXC := mul_nonneg hC1 hX
  linarith

/-! ## (A4) and (A4e) -/

/-- (A4) from backward (T1) rows and the (T3) absorption at the comparison start. -/
theorem a4_of_backward {sq e2 dZ src mz dm : S → ℝ} {c C η β' : ℝ}
    (hc : 0 < c) (hc1 : c ≤ 1) (hC : 1 ≤ C) (hη0 : 0 ≤ η) (hη : η * (8 * C) ≤ c)
    (rows : BackwardRows child sq e2 dZ src mz c C) {s : S}
    (hT3 : T3Absorb child sq e2 dZ src η s)
    (hdm : ∀ v, dm v ≤ 2 * dZ v + 2 * β' ^ 2 * mz v) :
    A4Bound child sq e2 dm src (4 * C * (1 + 2 * β' ^ 2 * C) / c) s := by
  intro n
  have tele : c * raw child e2 n s - C * (raw child dZ n s + raw child src n s) ≤
      level child sq n s - sq s := by
    have h := raw_mono child (fun v => by
      have := rows.gap v
      linarith : ∀ v, c * e2 v + (-C) * (dZ v + src v) ≤
        slotAvg (fun i => sq (child v i)) - sq v) n s
    rw [raw_lin, raw_telescope] at h
    have hadd : raw child (fun v => dZ v + src v) n s = raw child dZ n s + raw child src n s :=
      raw_add child dZ src n s
    rw [hadd] at h
    linarith
  have hmean : raw child mz n s ≤ C * (raw child e2 n s + raw child dZ n s + raw child src n s) := by
    have h := raw_mono child (fun v => (rows.mean v).trans_eq
      (show C * (e2 v + dZ v + src v) = C * e2 v + C * (dZ v + src v) by ring)) n s
    rw [raw_lin, raw_add] at h
    linarith
  have hdm' : raw child dm n s ≤ 2 * raw child dZ n s + 2 * β' ^ 2 * raw child mz n s := by
    have h := raw_mono child hdm n s
    rwa [raw_lin] at h
  have key := a4_algebra hc hc1 hC hη0 hη (raw_nonneg child rows.e2_nonneg n s)
    (raw_nonneg child rows.dZ_nonneg n s) (raw_nonneg child rows.src_nonneg n s)
    (level_nonneg child rows.sq_nonneg n s) (rows.sq_nonneg s) tele (hT3 n) hmean hdm'
  rw [raw_add, div_mul_eq_mul_div, le_div_iff₀ hc]
  linarith

/-- (A4e) from (A4) and the pointwise cost of changing a shared row,
`cost_v ≤ C_H(e_v² + D_v(m)²)` (the paper's `C_H(‖Bm‖ + D(m))`, squared). -/
theorem a4e_of_a4 {sq e2 dm src cost : S → ℝ} {K CH : ℝ} {s : S} (hCH : 0 ≤ CH)
    (hA4 : A4Bound child sq e2 dm src K s) (hrow : ∀ v, cost v ≤ CH * (e2 v + dm v)) :
    A4eRaw child sq src cost (CH * K) s := by
  intro n
  have h := raw_mono child hrow n s
  rw [raw_const_mul] at h
  refine h.trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (hA4 n) hCH

/-- The composite: backward (T1), (T3), the `D(m)` shift and the row factorization give
(A4e) with constant `C_H · 4C(1 + 2β′²C)/c`. -/
theorem a4e_of_backward {sq e2 dZ src mz dm cost : S → ℝ} {c C η β' CH : ℝ}
    (hc : 0 < c) (hc1 : c ≤ 1) (hC : 1 ≤ C) (hη0 : 0 ≤ η) (hη : η * (8 * C) ≤ c)
    (hCH : 0 ≤ CH) (rows : BackwardRows child sq e2 dZ src mz c C) {s : S}
    (hT3 : T3Absorb child sq e2 dZ src η s)
    (hdm : ∀ v, dm v ≤ 2 * dZ v + 2 * β' ^ 2 * mz v)
    (hrow : ∀ v, cost v ≤ CH * (e2 v + dm v)) :
    A4eRaw child sq src cost (CH * (4 * C * (1 + 2 * β' ^ 2 * C) / c)) s :=
  a4e_of_a4 child hCH (a4_of_backward child hc hc1 hC hη0 hη rows hT3 hdm) hrow

end CriticalCounting.HardCore.D2.Transport
