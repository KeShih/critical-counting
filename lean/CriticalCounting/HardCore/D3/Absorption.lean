import CriticalCounting.HardCore.Forecast.Motion
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# (U11) from the local high-moment loss (U10), the local cold comparison and (U12)

Paper (App. D.3, lines ~1330–1352):

> Fix a > 0, M = max(‖Z‖, max_i x_i), ω(M) = (M+a)^{r−2}, ϕ(z) = (z²+a²)^{r/2} − a^r. …
>   E_i ϕ(x_i) − ϕ(‖Z‖) ≥ ω(M)[(c/P)e² − pD(Z)² − C‖ΠZ‖²].                        (U10)
> … Whenever ‖ΠZ‖² ≤ p(D(Z)² + I), this implies
>   E Σ_{t<σ} ω(M_t)(e_t² + D_t(Z_t)²) ≤ p(E‖Z_σ‖^r + a^{r−2} E Σ_{t<σ} I_t).        (U11)
> Indeed writing U, J for the two weighted sums, (T3) at exponent r gives
>   J ≤ pβ²[U + J + Eϕ(‖Z_0‖)],                                                    (U12)
> … Telescope (U10), retain the initial term and absorb (U12). Use ϕ(z) ≤ z^r and bound only
> the cold weight by a^{r−2}.

and (U7) (line ~1290):

>   ‖A_i w‖ + ‖A_i^* w‖ ≤ p(D(w) + β‖Bw‖),
>   |⟨z, Āw⟩| ≤ p[D(z)D(w) + D(z)‖Bw‖ + ‖Bz‖D(w) + β‖Bz‖‖Bw‖].                       (U7)

Main results.
* `level_sub_eq_raw`: the exact telescope `E Φ(Z_n) − Φ(Z_0) = E Σ_{t<n} (E_iΦ(Z_{t,i}) − Φ(Z_t))`
  on a raw `d`-ary tree (`Motion.level`, `RawRowTrial.raw`); stops are encoded in the state.
* `telescoped` (the paper's step "(1)" of the Dot note U11-Weighted-Absorption):
  `A·U + Φ₀ ≤ Φ_σ + (B + F p_c)·J + F p_c a^{r−2} E Σ I`.
* `u11_of_u10`: **(U10) + (C) + (U12) ⇒ (U11)** with `p₁₁ = 6 max(1, F p_c)/min(A, 1)` under
  `Γ ≤ 1/2`, `4Γ(B + F p_c) ≤ min(A,1)`.
* `phi_le`, `phi_nonneg`, `omega_le`: `ϕ(z) ≤ z^r`, `ϕ ≥ 0`, `ω(M) ≤ a^{r−2}`; and
  `u11_concrete`: the conclusion with `E‖Z_σ‖^r` for an inner-product-space valued process.
* `U7Row`, `U10Local`, `ColdLocal`, `U12`: the statements, as `Prop`s on an abstract row
  process (the level at which the Dot proof of (U11) consumes them).

Deviations / scope. The process lives on an abstract raw `d`-ary tree `child : S → Fin d → S`
with uniform slot weights (the paper's raw law); the stop `σ` is encoded in the state (stopped
states have zero costs and frozen children, so (U10) holds there with both sides zero). The
Hilbert-space row inequality (U10) (from (U4), (U5), (U8), (U9)) and the varying-input
estimate (U12) (dyadic fixed-input embedding and discounted resets, §§4–6 of the Dot note) are
**not** proved: they are the `Prop`s `U10Local` and `U12`. `U7Row` states (U7) for abstract
operators on a real inner product space; the physical lifted calibrated slopes are not
constructed here. The adjoint bound is stated in dual form.

Review note (adversarial referee, 2026-12-13). `u11_of_u10` and `u11_concrete` prove the
absorption algebra (U10) + cold comparison + (U12) ⇒ (U11) on an abstract raw tree. None of the
Props is instantiated on the physical process; all are trivially satisfied by `ω = 0`, and
`U7Row` is unused and satisfied by `A = 0`.
-/

noncomputable section

open Finset

namespace CriticalCounting.HardCore.D3

open CriticalCounting.AngularLoss CriticalCounting.RawRowTrial

section Telescope

variable {d : ℕ} {S : Type*} (child : S → Fin d → S)

/-- Exact telescope of a potential along the raw tree. -/
theorem level_sub_eq_raw (Φ : S → ℝ) (n : ℕ) (s : S) :
    Motion.level child Φ n s - Φ s =
      raw child (fun t => slotAvg (fun i => Φ (child t i)) - Φ t) n s := by
  induction n generalizing s with
  | zero => simp [Motion.level, raw]
  | succ n ih =>
    have h (i : Fin d) : Motion.level child Φ n (child s i) =
        Φ (child s i) + raw child (fun t => slotAvg (fun i => Φ (child t i)) - Φ t) n
          (child s i) := by linarith [ih (child s i)]
    rw [Motion.level, raw]
    simp_rw [h]
    rw [slotAvg_add]
    ring

theorem raw_scale (r : ℝ) (f : S → ℝ) (n : ℕ) (s : S) :
    raw child (fun t => r * f t) n s = r * raw child f n s := by
  induction n generalizing s with
  | zero => simp [raw]
  | succ n ih => simp only [raw, ih, slotAvg_mul, mul_add]

theorem raw_sub (f g : S → ℝ) (n : ℕ) (s : S) :
    raw child (fun t => f t - g t) n s = raw child f n s - raw child g n s := by
  induction n generalizing s with
  | zero => simp [raw]
  | succ n ih => simp only [raw, ih, slotAvg_sub]; ring

theorem level_nonneg {Φ : S → ℝ} (hΦ : ∀ s, 0 ≤ Φ s) (n : ℕ) (s : S) :
    0 ≤ Motion.level child Φ n s := by
  induction n generalizing s with
  | zero => exact hΦ s
  | succ n ih =>
    rw [Motion.level]
    exact div_nonneg (sum_nonneg fun i _ => ih _) (Nat.cast_nonneg _)

theorem level_mono {Φ Ψ : S → ℝ} (h : ∀ s, Φ s ≤ Ψ s) (n : ℕ) (s : S) :
    Motion.level child Φ n s ≤ Motion.level child Ψ n s := by
  induction n generalizing s with
  | zero => exact h s
  | succ n ih => rw [Motion.level, Motion.level]; exact slotAvg_mono fun i => ih _

end Telescope

section Absorb

variable {d : ℕ} {S : Type*} (child : S → Fin d → S)
  (Φ ω e2 D2 Pi2 I : S → ℝ)

/-- **(U10)**, the local high-moment loss at every (active or stopped) state:
`E_iϕ(x_i) − ϕ(‖Z‖) ≥ ω(M)[A e² − B D(Z)² − F‖ΠZ‖²]`. -/
def U10Local (A B F : ℝ) : Prop :=
  ∀ s, ω s * (A * e2 s - B * D2 s - F * Pi2 s) ≤ slotAvg (fun i => Φ (child s i)) - Φ s

/-- The local cold comparison (C): `‖ΠZ‖² ≤ p_c (D(Z)² + I)`. -/
def ColdLocal (pc : ℝ) : Prop := ∀ s, Pi2 s ≤ pc * (D2 s + I s)

/-- **(U12)**, the varying-input estimate: `J ≤ Γ (U + J + ϕ(‖Z₀‖))` with `Γ = pβ²`, where
`U = E Σ ω e²`, `J = E Σ ω D(Z)²` up to the horizon. -/
def U12 (Γ : ℝ) (n : ℕ) (s : S) : Prop :=
  raw child (fun t => ω t * D2 t) n s ≤
    Γ * (raw child (fun t => ω t * e2 t) n s + raw child (fun t => ω t * D2 t) n s + Φ s)

/-- **(U11)** with constant `p₁₁` and cold weight bound `wmax = a^{r−2}`, in potential form
(`Φ = ϕ(‖Z‖)`; see `u11_concrete` for `E‖Z_σ‖^r`). -/
def U11 (p11 wmax : ℝ) (n : ℕ) (s : S) : Prop :=
  raw child (fun t => ω t * e2 t) n s + raw child (fun t => ω t * D2 t) n s ≤
    p11 * (Motion.level child Φ n s + wmax * raw child I n s)

variable {child Φ ω e2 D2 Pi2 I}

/-- The stopped telescope of (U10) with the cold comparison: step (1) of the Dot note. -/
theorem telescoped {A B F pc wmax : ℝ} (hF : 0 ≤ F) (hpc : 0 ≤ pc)
    (hω : ∀ s, 0 ≤ ω s) (hωmax : ∀ s, ω s ≤ wmax) (hI : ∀ s, 0 ≤ I s)
    (h10 : U10Local child Φ ω e2 D2 Pi2 A B F) (hC : ColdLocal D2 Pi2 I pc) (n : ℕ) (s : S) :
    A * raw child (fun t => ω t * e2 t) n s + Φ s ≤
      Motion.level child Φ n s + (B + F * pc) * raw child (fun t => ω t * D2 t) n s +
        F * pc * wmax * raw child I n s := by
  have ht := level_sub_eq_raw child Φ n s
  have hl : raw child (fun t => ω t * (A * e2 t - B * D2 t - F * Pi2 t)) n s ≤
      Motion.level child Φ n s - Φ s := by
    rw [ht]; exact raw_mono child h10 n s
  have hpt (t : S) : ω t * (A * e2 t - B * D2 t - F * Pi2 t) ≥
      A * (ω t * e2 t) - (B + F * pc) * (ω t * D2 t) - F * pc * wmax * I t := by
    have h1 : ω t * Pi2 t ≤ ω t * (pc * (D2 t + I t)) := mul_le_mul_of_nonneg_left (hC t) (hω t)
    have h2 : ω t * I t ≤ wmax * I t := mul_le_mul_of_nonneg_right (hωmax t) (hI t)
    have h3 := mul_le_mul_of_nonneg_left h2 (mul_nonneg hF hpc)
    have h4 := mul_le_mul_of_nonneg_left h1 hF
    nlinarith
  have hr := raw_mono child hpt n s
  rw [raw_sub, raw_sub, raw_scale, raw_scale, raw_scale] at hr
  linarith

/-- **(U10) + (C) + (U12) ⇒ (U11).** -/
theorem u11_of_u10 {A B F pc wmax Γ : ℝ} (hA : 0 < A) (hB : 0 ≤ B) (hF : 0 ≤ F) (hpc : 0 ≤ pc)
    (hω : ∀ s, 0 ≤ ω s) (hωmax : ∀ s, ω s ≤ wmax) (hwmax : 0 ≤ wmax)
    (he : ∀ s, 0 ≤ e2 s) (hD : ∀ s, 0 ≤ D2 s) (hI : ∀ s, 0 ≤ I s) (hΦ : ∀ s, 0 ≤ Φ s)
    (hΓ : Γ ≤ 1 / 2) (hsmall : 4 * Γ * (B + F * pc) ≤ min A 1)
    (h10 : U10Local child Φ ω e2 D2 Pi2 A B F) (hC : ColdLocal D2 Pi2 I pc)
    {n : ℕ} {s : S} (h12 : U12 child Φ ω e2 D2 Γ n s) :
    U11 child Φ ω e2 D2 I (6 * max 1 (F * pc) / min A 1) wmax n s := by
  set U := raw child (fun t => ω t * e2 t) n s
  set J := raw child (fun t => ω t * D2 t) n s
  set ΦN := Motion.level child Φ n s
  set Ir := raw child I n s
  have hU : 0 ≤ U := raw_nonneg child (fun t => mul_nonneg (hω t) (he t)) n s
  have hJ : 0 ≤ J := raw_nonneg child (fun t => mul_nonneg (hω t) (hD t)) n s
  have hIr : 0 ≤ Ir := raw_nonneg child hI n s
  have hΦN : 0 ≤ ΦN := level_nonneg child hΦ n s
  have hΦ0 := hΦ s
  have h1 := telescoped hF hpc hω hωmax hI h10 hC n s
  have h12' : J ≤ Γ * (U + J + Φ s) := h12
  set m := min A 1
  have hm0 : 0 < m := lt_min hA one_pos
  have hmA : m ≤ A := min_le_left _ _
  have hm1 : m ≤ 1 := min_le_right _ _
  set B' := B + F * pc
  have hB' : 0 ≤ B' := add_nonneg hB (mul_nonneg hF hpc)
  -- J ≤ 2Γ(U + Φ₀)
  have hJ2 : J ≤ 2 * Γ * (U + Φ s) := by nlinarith
  have hBJ : B' * J ≤ m / 2 * (U + Φ s) := by
    have := mul_le_mul_of_nonneg_left hJ2 hB'
    have hUΦ : 0 ≤ U + Φ s := by linarith
    nlinarith
  set X := ΦN + F * pc * wmax * Ir
  have hmain : m / 2 * (U + Φ s) ≤ X := by
    have : m * U ≤ A * U := mul_le_mul_of_nonneg_right hmA hU
    have : m * Φ s ≤ Φ s := by nlinarith
    nlinarith
  have hUle : U ≤ 2 * X / m := by rw [le_div_iff₀ hm0]; nlinarith
  have hΦle : Φ s ≤ 2 * X / m := by rw [le_div_iff₀ hm0]; nlinarith
  have hJle : J ≤ U + Φ s := by nlinarith
  have hX : X ≤ max 1 (F * pc) * (ΦN + wmax * Ir) := by
    have hwI : 0 ≤ wmax * Ir := mul_nonneg hwmax hIr
    have a1 : ΦN ≤ max 1 (F * pc) * ΦN := le_mul_of_one_le_left hΦN (le_max_left _ _)
    have a2 : F * pc * (wmax * Ir) ≤ max 1 (F * pc) * (wmax * Ir) :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) hwI
    nlinarith
  show U + J ≤ 6 * max 1 (F * pc) / m * (ΦN + wmax * Ir)
  have hsum : U + J ≤ 6 * X / m := by
    have : U + J ≤ 2 * U + Φ s := by linarith
    have e : 6 * X / m = 3 * (2 * X / m) := by ring
    linarith
  refine hsum.trans ?_
  rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hm0]
  nlinarith

end Absorb

section Concrete

open Real

/-- `ϕ(z) = (z² + a²)^{r/2} − a^r ≤ z^r` for `0 < r ≤ 2`. -/
theorem phi_le {z a r : ℝ} (hz : 0 ≤ z) (ha : 0 ≤ a) (hr0 : 0 < r) (hr2 : r ≤ 2) :
    (z ^ 2 + a ^ 2) ^ (r / 2) - a ^ r ≤ z ^ r := by
  have h := NNReal.rpow_add_le_add_rpow ⟨z ^ 2, sq_nonneg z⟩ ⟨a ^ 2, sq_nonneg a⟩
    (p := r / 2) (by linarith) (by linarith)
  have h' : (z ^ 2 + a ^ 2) ^ (r / 2) ≤ (z ^ 2) ^ (r / 2) + (a ^ 2) ^ (r / 2) := by
    exact_mod_cast h
  have e1 : (z ^ 2) ^ (r / 2) = z ^ r := by
    rw [← rpow_natCast, ← rpow_mul hz]; norm_num; ring_nf
  have e2 : (a ^ 2) ^ (r / 2) = a ^ r := by
    rw [← rpow_natCast, ← rpow_mul ha]; norm_num; ring_nf
  linarith

theorem phi_nonneg {z a r : ℝ} (ha : 0 ≤ a) (hr0 : 0 < r) :
    0 ≤ (z ^ 2 + a ^ 2) ^ (r / 2) - a ^ r := by
  have e2 : (a ^ 2) ^ (r / 2) = a ^ r := by
    rw [← rpow_natCast, ← rpow_mul ha]; norm_num; ring_nf
  have : (a ^ 2) ^ (r / 2) ≤ (z ^ 2 + a ^ 2) ^ (r / 2) :=
    rpow_le_rpow (sq_nonneg a) (by linarith [sq_nonneg z]) (by linarith)
  linarith

/-- `ω(M) = (M + a)^{r−2} ≤ a^{r−2}` for `M ≥ 0`, `a > 0`, `r ≤ 2`. -/
theorem omega_le {M a r : ℝ} (hM : 0 ≤ M) (ha : 0 < a) (hr2 : r ≤ 2) :
    (M + a) ^ (r - 2) ≤ a ^ (r - 2) :=
  rpow_le_rpow_of_nonpos ha (by linarith) (by linarith)

variable {d : ℕ} {S : Type*} (child : S → Fin d → S) {E : Type*} [NormedAddCommGroup E]

/-- **(U11)** for an inner-product-space valued process with the paper's `ϕ` and `ω`: if the
local loss (U10) and the cold comparison hold with `ω(M) = (M + a)^{r−2}`, `M ≥ 0`, and (U12)
holds, then `E Σ ω(M)(e² + D²) ≤ p₁₁(E‖Z_σ‖^r + a^{r−2} E Σ I)`. -/
theorem u11_concrete (Z : S → E) (Mx e2 D2 Pi2 I : S → ℝ) {a r A B F pc Γ : ℝ}
    (ha : 0 < a) (hr0 : 0 < r) (hr2 : r ≤ 2) (hA : 0 < A) (hB : 0 ≤ B) (hF : 0 ≤ F)
    (hpc : 0 ≤ pc) (hM : ∀ s, 0 ≤ Mx s) (he : ∀ s, 0 ≤ e2 s) (hD : ∀ s, 0 ≤ D2 s)
    (hI : ∀ s, 0 ≤ I s) (hΓ : Γ ≤ 1 / 2) (hsmall : 4 * Γ * (B + F * pc) ≤ min A 1)
    (h10 : U10Local child (fun s => (‖Z s‖ ^ 2 + a ^ 2) ^ (r / 2) - a ^ r)
      (fun s => (Mx s + a) ^ (r - 2)) e2 D2 Pi2 A B F)
    (hC : ColdLocal D2 Pi2 I pc) {n : ℕ} {s : S}
    (h12 : U12 child (fun s => (‖Z s‖ ^ 2 + a ^ 2) ^ (r / 2) - a ^ r)
      (fun s => (Mx s + a) ^ (r - 2)) e2 D2 Γ n s) :
    raw child (fun t => (Mx t + a) ^ (r - 2) * e2 t) n s +
      raw child (fun t => (Mx t + a) ^ (r - 2) * D2 t) n s ≤
      6 * max 1 (F * pc) / min A 1 *
        (Motion.level child (fun t => ‖Z t‖ ^ r) n s + a ^ (r - 2) * raw child I n s) := by
  have hw : ∀ s, 0 ≤ (Mx s + a) ^ (r - 2) := fun s =>
    rpow_nonneg (add_nonneg (hM s) ha.le) _
  have h := u11_of_u10 hA hB hF hpc hw (fun s => omega_le (hM s) ha hr2)
    (rpow_nonneg ha.le _) he hD hI (fun s => phi_nonneg ha.le hr0) hΓ hsmall h10 hC h12
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have := level_mono child (fun t => phi_le (norm_nonneg (Z t)) ha.le hr0 hr2) n s
  linarith

end Concrete

section RowProps

variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **(U7)** at one row, for abstract operators: `A i = ã#_i − a#_i` (lifted minus real
calibrated slope), `B` the offset multiplier, `D` the two-sign perturbation seminorm, `p` the
polynomial and `β` the trial tolerance. The adjoint bound `‖A_i^* w‖ ≤ …` is stated in dual
form; `Ā = E_i A_i`. -/
def U7Row (A : Fin d → E →ₗ[ℝ] E) (B : E →ₗ[ℝ] E) (D : E → ℝ) (p β : ℝ) : Prop :=
  (∀ i w, ‖A i w‖ ≤ p * (D w + β * ‖B w‖)) ∧
  (∀ i z w, |inner ℝ (A i z) w| ≤ ‖z‖ * (p * (D w + β * ‖B w‖))) ∧
  (∀ z w, |inner ℝ z ((d : ℝ)⁻¹ • ∑ i, A i w)| ≤
    p * (D z * D w + D z * ‖B w‖ + ‖B z‖ * D w + β * ‖B z‖ * ‖B w‖))

end RowProps

end CriticalCounting.HardCore.D3
