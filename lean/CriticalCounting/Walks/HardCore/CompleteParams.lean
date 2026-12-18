import CriticalCounting.Walks.HardCore.CompleteRefs
import CriticalCounting.Walks.HardCore.AcceptProduct
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Walks/HardCore/CompleteParams: polynomial orders suffice (the arithmetic of §3.3)

Paper: *Critical Ising and hard-core counting by compressing walks* (December 2026), §3.3:

> Use Proposition 3.1 to choose `h` polynomially large in `1 + log((n+2)/ε)` ... This is possible
> since `log(1/τ)` grows only logarithmically with `h`. ... This proves (3.11) for sufficiently
> large polynomial `h`, since `J = O_Δ(1 + log(1/θ) + log(h+1))` and `τ = θ²/(h+1)`.
> Put `θ = ε/(16Δ(n+2)²)`. ... `τ = θ²/(h+1)`.

## Results

With `L = 1 + log((n+2)/ε)` (`Lpar`), `θ = thetaPar d n ε`, `τ = θ²/(h+1)` (`tauOf`) and the
constants `C, K` of Proposition 3.1 for the neighbourhood `U0 d`:

* `params_h`: if `c₁ L^{K+5} ≤ h` (`c1par d C K`), then the references of `F` are admissible
  (`RefOK C K n 12 τ h τ`) and, for the least truncation order `m` (`OrderOK m τ` and
  `m = 4 ∨ τ < 4(2/3)^{m−1}`), `Kacc d · (n+2) · J⁵ · τ ≤ θ`.
* `params_l`: if moreover `c₂ ((h+1) L)^{K+1} ≤ l` (`c2par d C K`), the auxiliary references are
  admissible (`RefOK C K n (MuC d) (τ/(1+A_h)) l τ`).

Generic analytic lemmas: `log_pow_le_sqrt` (`(log x)^N ≤ (2N+2)^N √x` for `x ≥ 1`),
`add_pow_le_two_pow`, `absorb_sqrt` (`k₁ + k₂√(h+1) ≤ h/2` for `h ≥ 4k₁ + 16k₂² + 1`),
`J_le_of_min` (`2m+1 ≤ 9 + 6 log(4/τ)` for the least `m`).

## Deviations

* The polynomial bounds are explicit (`c1par`, `c2par`, exponents `K + 5`, `K + 1`) but crude.
* The least truncation order is encoded by `m = 4 ∨ τ < 4(2/3)^{m−1}` (with `OrderOK m τ`); it
  is the paper's "least `m ≥ 4` with `4(2/3)^m ≤ τ`".
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace CriticalCounting.Walks.HardCore

open Finset Real CriticalCounting

/-! ### Generic analytic lemmas -/

lemma half_le_log_two : (1 : ℝ) / 2 ≤ Real.log 2 := by
  have := Real.log_two_gt_d9; linarith

lemma log_two_le_one : Real.log 2 ≤ 1 := by
  have := Real.log_two_lt_d9; linarith

/-- `(log x)^N ≤ (2N+2)^N √x` for `x ≥ 1`. -/
lemma log_pow_le_sqrt (N : ℕ) {x : ℝ} (hx : 1 ≤ x) :
    Real.log x ^ N ≤ (2 * N + 2) ^ N * √x := by
  have hx0 : 0 ≤ x := by linarith
  set ε : ℝ := 1 / (2 * N + 2) with hε
  have hε0 : 0 < ε := by rw [hε]; positivity
  have hlog0 : 0 ≤ Real.log x := Real.log_nonneg hx
  have h1 : Real.log x ≤ (2 * N + 2) * x ^ ε := by
    have := Real.log_le_rpow_div hx0 hε0
    rw [hε, div_div_eq_mul_div, div_one, mul_comm] at this
    rwa [hε]
  have h2 : Real.log x ^ N ≤ ((2 * N + 2) * x ^ ε) ^ N := pow_le_pow_left₀ hlog0 h1 N
  have h3 : (x ^ ε) ^ N ≤ √x := by
    rw [← Real.rpow_mul_natCast hx0, Real.sqrt_eq_rpow]
    apply Real.rpow_le_rpow_of_exponent_le hx
    rw [hε, div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  calc Real.log x ^ N ≤ ((2 * N + 2) * x ^ ε) ^ N := h2
    _ = (2 * N + 2) ^ N * (x ^ ε) ^ N := mul_pow _ _ _
    _ ≤ (2 * N + 2) ^ N * √x := mul_le_mul_of_nonneg_left h3 (by positivity)

/-- `(u + v)^N ≤ 2^N (u^N + v^N)` for `u, v ≥ 0`. -/
lemma add_pow_le_two_pow (N : ℕ) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    (u + v) ^ N ≤ 2 ^ N * (u ^ N + v ^ N) := by
  have h1 : u + v ≤ 2 * max u v := by
    have := le_max_left u v; have := le_max_right u v; linarith
  have h2 : max u v ^ N ≤ u ^ N + v ^ N := by
    rcases le_total u v with h | h
    · rw [max_eq_right h]; have := pow_nonneg hu N; linarith
    · rw [max_eq_left h]; have := pow_nonneg hv N; linarith
  calc (u + v) ^ N ≤ (2 * max u v) ^ N := pow_le_pow_left₀ (by positivity) h1 N
    _ = 2 ^ N * max u v ^ N := mul_pow _ _ _
    _ ≤ 2 ^ N * (u ^ N + v ^ N) := mul_le_mul_of_nonneg_left h2 (by positivity)

/-- `k₁ + k₂ √(h+1) ≤ h/2` once `h ≥ 4k₁ + 16k₂² + 1`. -/
lemma absorb_sqrt {k₁ k₂ h : ℝ} (hk₁ : 0 ≤ k₁) (hk₂ : 0 ≤ k₂) (hh : 4 * k₁ + 16 * k₂ ^ 2 + 1 ≤ h) :
    k₁ + k₂ * √(h + 1) ≤ h / 2 := by
  have h0 : 0 ≤ h := by nlinarith
  have hA : k₁ ≤ h / 4 := by nlinarith
  have hB : k₂ * √(h + 1) ≤ h / 4 := by
    have hsq : (k₂ * √(h + 1)) ^ 2 ≤ (h / 4) ^ 2 := by
      rw [mul_pow, sq_sqrt (by linarith)]
      have : 16 * k₂ ^ 2 ≤ h := by nlinarith
      nlinarith
    exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num)).mp hsq
  linarith

/-- The least truncation order: `2m + 1 ≤ 9 + 6 log(4/τ)`. -/
lemma J_le_of_min {m : ℕ} {τ : ℝ} (hτ0 : 0 < τ) (hτ4 : τ ≤ 4)
    (hmin : m = 4 ∨ τ < 4 * (2 / 3 : ℝ) ^ (m - 1)) :
    (2 * m + 1 : ℝ) ≤ 9 + 6 * Real.log (4 / τ) := by
  have hl0 : 0 ≤ Real.log (4 / τ) := Real.log_nonneg (by rw [le_div_iff₀ hτ0]; linarith)
  rcases hmin with rfl | hlt
  · push_cast; linarith
  · rcases Nat.eq_zero_or_pos m with rfl | hm
    · push_cast; linarith
    · obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
      simp only [Nat.add_sub_cancel] at hlt
      -- `k log(3/2) < log(4/τ)` and `log(3/2) ≥ 1/3`
      have h1 : Real.log τ < Real.log 4 + k * Real.log (2 / 3) := by
        have := Real.log_lt_log hτ0 hlt
        rwa [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at this
      have h23 : Real.log (2 / 3) = -Real.log (3 / 2) := by
        rw [← Real.log_inv]; norm_num
      have h32 : (1 : ℝ) / 3 ≤ Real.log (3 / 2) := by
        have := Real.one_sub_inv_le_log_of_pos (x := 3 / 2) (by norm_num)
        norm_num at this ⊢; linarith
      have h4 : Real.log (4 / τ) = Real.log 4 - Real.log τ := Real.log_div (by norm_num) hτ0.ne'
      have hk : (k : ℝ) * (1 / 3) ≤ k * Real.log (3 / 2) :=
        mul_le_mul_of_nonneg_left h32 (Nat.cast_nonneg k)
      push_cast
      nlinarith

/-! ### The trial parameters -/

/-- `L = 1 + log((n+2)/ε)`. -/
def Lpar (n : ℕ) (ε : ℝ) : ℝ := 1 + Real.log ((n + 2) / ε)

/-- `log(16(d+1))`. -/
def lamD (d : ℕ) : ℝ := Real.log (16 * (d + 1))

/-- The paper's `τ = θ²/(h+1)` with `θ = ε/(16Δ(n+2)²)`. -/
def tauOf (d n : ℕ) (ε : ℝ) (h : ℕ) : ℝ := thetaPar d n ε ^ 2 / (h + 1)

/-- `max C 0`. -/
def Cpos (C : ℝ) : ℝ := max C 0

/-- The exponent `K + 5` of the bound on `h`. -/
def NK (K : ℕ) : ℕ := K + 5

def k0par (d : ℕ) (C : ℝ) : ℝ := Cpos C + 1 + 7776 * Kacc d

def k2par (d : ℕ) (C : ℝ) (K : ℕ) : ℝ := k0par d C * 2 ^ NK K * (2 * NK K + 2) ^ NK K

/-- The coefficient of the polynomial bound `h ≥ c₁ L^{K+5}`. -/
def c1par (d : ℕ) (C : ℝ) (K : ℕ) : ℝ :=
  4 * k0par d C * 2 ^ NK K * (9 + 2 * lamD d) ^ NK K + 16 * k2par d C K ^ 2 + 1

def Y0par (d : ℕ) : ℝ := 26 + d + 2 * lamD d + 2 * Real.log (d + 1)

/-- The coefficient of the polynomial bound `l ≥ c₂ ((h+1) L)^{K+1}`. -/
def c2par (d : ℕ) (C : ℝ) (K : ℕ) : ℝ := 2 * (18 + d + 2 * lamD d + Cpos C * Y0par d ^ K)

lemma Cpos_nonneg (C : ℝ) : 0 ≤ Cpos C := le_max_right _ _

lemma lamD_nonneg (d : ℕ) : 0 ≤ lamD d := Real.log_nonneg (by have := (Nat.cast_nonneg d : (0:ℝ) ≤ d); linarith)

lemma k0par_pos (d : ℕ) (C : ℝ) : 0 < k0par d C := by
  unfold k0par; have := Cpos_nonneg C; have := Kacc_nonneg d; positivity

lemma k2par_nonneg (d : ℕ) (C : ℝ) (K : ℕ) : 0 ≤ k2par d C K := by
  unfold k2par; have := k0par_pos d C; positivity

lemma one_le_c1par (d : ℕ) (C : ℝ) (K : ℕ) : 1 ≤ c1par d C K := by
  unfold c1par; have := k0par_pos d C; have := lamD_nonneg d; have := k2par_nonneg d C K
  have : 0 ≤ 4 * k0par d C * 2 ^ NK K * (9 + 2 * lamD d) ^ NK K := by positivity
  nlinarith

lemma Y0par_nonneg (d : ℕ) : 0 ≤ Y0par d := by
  unfold Y0par; have := lamD_nonneg d
  have : 0 ≤ Real.log ((d : ℝ) + 1) := Real.log_nonneg (by have := (Nat.cast_nonneg d : (0:ℝ) ≤ d); linarith)
  positivity

lemma c2par_nonneg (d : ℕ) (C : ℝ) (K : ℕ) : 0 ≤ c2par d C K := by
  unfold c2par; have := lamD_nonneg d; have := Cpos_nonneg C; have := Y0par_nonneg d; positivity

section Basic

variable {n : ℕ} {ε : ℝ}

lemma one_le_Lpar (hε0 : 0 < ε) (hε1 : ε ≤ 1) : 1 ≤ Lpar n ε := by
  unfold Lpar
  have : 1 ≤ ((n : ℝ) + 2) / ε := by
    rw [le_div_iff₀ hε0]; have := (Nat.cast_nonneg n : (0:ℝ) ≤ n); linarith
  linarith [Real.log_nonneg this]

lemma log_n2_le_Lpar (hε0 : 0 < ε) (hε1 : ε ≤ 1) : Real.log ((n : ℝ) + 2) ≤ Lpar n ε := by
  unfold Lpar
  have h2 : (0 : ℝ) < n + 2 := by positivity
  have : Real.log ((n : ℝ) + 2) ≤ Real.log (((n : ℝ) + 2) / ε) :=
    Real.log_le_log h2 (by rw [le_div_iff₀ hε0]; nlinarith)
  linarith

lemma thetaPar_pos (d : ℕ) (hε0 : 0 < ε) : 0 < thetaPar d n ε := by
  unfold thetaPar; positivity

lemma n2_theta_le_one (d : ℕ) (hε1 : ε ≤ 1) : ((n : ℝ) + 2) * thetaPar d n ε ≤ 1 := by
  unfold thetaPar
  have h2 : (0 : ℝ) < n + 2 := by positivity
  rw [mul_div_assoc', div_le_one (by positivity)]
  have : (1 : ℝ) ≤ 16 * (d + 1) * (n + 2) := by
    have := (Nat.cast_nonneg d : (0:ℝ) ≤ d); nlinarith
  nlinarith

lemma neg_log_theta_le (d : ℕ) (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    -Real.log (thetaPar d n ε) ≤ lamD d + 2 * Lpar n ε := by
  unfold thetaPar lamD Lpar
  have h2 : (0 : ℝ) < n + 2 := by positivity
  have hd1 : (0 : ℝ) < 16 * (d + 1) := by positivity
  rw [Real.log_div hε0.ne' (by positivity), Real.log_mul hd1.ne' (by positivity), Real.log_pow,
    Real.log_div h2.ne' hε0.ne']
  have hε : Real.log ε ≤ 0 := Real.log_nonpos hε0.le hε1
  push_cast
  linarith

lemma tauOf_pos (d : ℕ) (hε0 : 0 < ε) (h : ℕ) : 0 < tauOf d n ε h := by
  unfold tauOf; have := thetaPar_pos (n := n) d hε0; positivity

lemma tauOf_le (d : ℕ) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (h : ℕ) : tauOf d n ε h ≤ 1 / 2 := by
  unfold tauOf
  have hθ := thetaPar_pos (n := n) d hε0
  have hθ1 : thetaPar d n ε ≤ 1 / 2 := by
    have := n2_theta_le_one (n := n) d hε1
    have : (2 : ℝ) ≤ n + 2 := by have := (Nat.cast_nonneg n : (0:ℝ) ≤ n); linarith
    nlinarith
  have hh : (1 : ℝ) ≤ h + 1 := by have := (Nat.cast_nonneg h : (0:ℝ) ≤ h); linarith
  rw [div_le_iff₀ (by linarith)]
  nlinarith

lemma neg_log_tau_le (d : ℕ) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (h : ℕ) :
    -Real.log (tauOf d n ε h) ≤ Real.log ((h : ℝ) + 1) + 2 * lamD d + 4 * Lpar n ε := by
  unfold tauOf
  have hθ := thetaPar_pos (n := n) d hε0
  rw [Real.log_div (by positivity) (by positivity), Real.log_pow]
  have := neg_log_theta_le (n := n) d hε0 hε1
  push_cast
  linarith

end Basic

lemma log_twelve_le : Real.log 12 ≤ 3 := by
  have h1 : Real.log 12 ≤ Real.log 16 := Real.log_le_log (by norm_num) (by norm_num)
  have h2 : Real.log 16 = 4 * Real.log 2 := by
    rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; norm_num
  have := Real.log_two_lt_d9
  linarith

lemma log_four_le : Real.log 4 ≤ 3 / 2 := by
  have h2 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  have := Real.log_two_lt_d9
  linarith

/-- **The order `h`**: for `h ≥ c₁ L^{K+5}` the references of `F` are admissible and the final
acceptance inequality `Kacc d (n+2) J⁵ τ ≤ θ` holds for the least truncation order. -/
theorem params_h {d : ℕ} (C : ℝ) (K n : ℕ) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    {h : ℕ} (hh : c1par d C K * Lpar n ε ^ NK K ≤ h) :
    RefOK C K n 12 (tauOf d n ε h) h (tauOf d n ε h) ∧
    ∀ m : ℕ, (m = 4 ∨ tauOf d n ε h < 4 * (2 / 3 : ℝ) ^ (m - 1)) →
      Kacc d * (((n + 1 : ℕ) : ℝ) + 1) * (2 * m + 1) ^ 5 * tauOf d n ε h ≤ thetaPar d n ε := by
  set L := Lpar n ε with hLdef
  set τ := tauOf d n ε h with hτdef
  set N := NK K with hN
  have hL1 : 1 ≤ L := one_le_Lpar hε0 hε1
  have hτ0 : 0 < τ := tauOf_pos d hε0 h
  have hτ1 : τ ≤ 1 / 2 := tauOf_le d hε0 hε1 h
  have hlam := lamD_nonneg d
  have hh0 : (0 : ℝ) ≤ h := Nat.cast_nonneg h
  have hlogh : 0 ≤ Real.log ((h : ℝ) + 1) := Real.log_nonneg (by linarith)
  set b : ℝ := 4 + 2 * lamD d + 5 * L with hb
  set X : ℝ := b + Real.log ((h : ℝ) + 1) with hX
  have hb0 : 0 ≤ b := by rw [hb]; linarith
  have hX1 : 1 ≤ X := by rw [hX, hb]; linarith
  have hk0 := k0par_pos d C
  -- the key absorption: `k₀ X^N ≤ h/2`
  have hkey : k0par d C * X ^ N ≤ (h : ℝ) / 2 := by
    have h1 : X ^ N ≤ 2 ^ N * (b ^ N + Real.log ((h : ℝ) + 1) ^ N) :=
      add_pow_le_two_pow N hb0 hlogh
    have h2 : Real.log ((h : ℝ) + 1) ^ N ≤ (2 * N + 2) ^ N * √((h : ℝ) + 1) :=
      log_pow_le_sqrt N (by linarith)
    have h3 : b ^ N ≤ (9 + 2 * lamD d) ^ N * L ^ N := by
      rw [← mul_pow]
      apply pow_le_pow_left₀ hb0
      rw [hb]; nlinarith
    have h4 : k0par d C * X ^ N ≤ k0par d C * 2 ^ N * (9 + 2 * lamD d) ^ N * L ^ N
        + k2par d C K * √((h : ℝ) + 1) := by
      unfold k2par
      rw [← hN]
      calc k0par d C * X ^ N ≤ k0par d C * (2 ^ N * (b ^ N + Real.log ((h : ℝ) + 1) ^ N)) :=
            mul_le_mul_of_nonneg_left h1 hk0.le
        _ ≤ k0par d C * (2 ^ N * ((9 + 2 * lamD d) ^ N * L ^ N
              + (2 * N + 2) ^ N * √((h : ℝ) + 1))) := by gcongr
        _ = _ := by ring
    have hLN : 1 ≤ L ^ N := one_le_pow₀ hL1
    have habs := absorb_sqrt (k₁ := k0par d C * 2 ^ N * (9 + 2 * lamD d) ^ N * L ^ N)
      (k₂ := k2par d C K) (h := h) (by positivity) (k2par_nonneg d C K) (by
        refine le_trans ?_ hh
        unfold c1par
        rw [← hN]
        have hk2 := k2par_nonneg d C K
        have e : 4 * k0par d C * 2 ^ N * (9 + 2 * lamD d) ^ N * L ^ N
            = 4 * (k0par d C * 2 ^ N * (9 + 2 * lamD d) ^ N * L ^ N) := by ring
        have : 16 * k2par d C K ^ 2 + 1 ≤ (16 * k2par d C K ^ 2 + 1) * L ^ N := by nlinarith
        nlinarith)
    linarith
  have hXN : ∀ k ≤ N, X ^ k ≤ X ^ N := fun k hk => pow_le_pow_right₀ hX1 hk
  have hlog2 := half_le_log_two
  constructor
  · -- the references of `F`
    set Λ := 1 + Real.log (((n : ℝ) + 2) * 12 / τ) with hΛ
    have hn2 : (0 : ℝ) < n + 2 := by positivity
    have hΛe : Real.log (((n : ℝ) + 2) * 12 / τ) = Real.log ((n : ℝ) + 2) + Real.log 12
        - Real.log τ := by
      rw [Real.log_div (by positivity) hτ0.ne', Real.log_mul hn2.ne' (by norm_num)]
    have hΛ0 : 0 ≤ Λ := by
      have : 1 ≤ ((n : ℝ) + 2) * 12 / τ := by
        rw [le_div_iff₀ hτ0]; nlinarith
      linarith [Real.log_nonneg this]
    have hΛX : Λ ≤ X := by
      rw [hΛ, hΛe, hX, hb]
      have := log_n2_le_Lpar (n := n) hε0 hε1
      have := neg_log_tau_le (n := n) d hε0 hε1 h
      have := log_twelve_le
      rw [← hτdef] at *
      linarith
    have hCΛ : C * Λ ^ K ≤ Cpos C * X ^ N := by
      calc C * Λ ^ K ≤ Cpos C * Λ ^ K :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hΛ0 _)
        _ ≤ Cpos C * X ^ K := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hΛ0 hΛX K)
            (Cpos_nonneg C)
        _ ≤ Cpos C * X ^ N := mul_le_mul_of_nonneg_left (hXN K (by rw [hN, NK]; omega))
            (Cpos_nonneg C)
    have hCX : Cpos C * X ^ N + X ≤ k0par d C * X ^ N := by
      unfold k0par
      have := hXN 1 (by rw [hN, NK]; omega)
      rw [pow_one] at this
      have := Kacc_nonneg d
      have : 0 ≤ 7776 * Kacc d * X ^ N := by positivity
      nlinarith
    refine ⟨?_, ?_⟩
    · show C * Λ ^ K ≤ h
      nlinarith [Cpos_nonneg C, pow_nonneg (by linarith : (0:ℝ) ≤ X) N]
    · show Real.log 12 + C * Λ ^ K ≤ h * Real.log 2 + Real.log τ
      have := neg_log_tau_le (n := n) d hε0 hε1 h
      have := log_twelve_le
      rw [← hτdef] at *
      have hXb : 3 + (Real.log ((h : ℝ) + 1) + 2 * lamD d + 4 * L) ≤ X := by rw [hX, hb]; linarith
      have : (h : ℝ) / 2 ≤ h * Real.log 2 := by nlinarith
      linarith
  · intro m hmin
    have hJ := J_le_of_min hτ0 (by linarith) hmin
    have h4τ : Real.log (4 / τ) = Real.log 4 - Real.log τ := Real.log_div (by norm_num) hτ0.ne'
    have hJX : (2 * m + 1 : ℝ) ≤ 6 * X := by
      have := neg_log_tau_le (n := n) d hε0 hε1 h
      have := log_four_le
      rw [← hτdef] at *
      rw [hX, hb]
      linarith
    have hJ5 : (2 * m + 1 : ℝ) ^ 5 ≤ 7776 * X ^ N := by
      have h1 : (2 * m + 1 : ℝ) ^ 5 ≤ (6 * X) ^ 5 :=
        pow_le_pow_left₀ (by positivity) hJX 5
      have h2 : X ^ 5 ≤ X ^ N := hXN 5 (by rw [hN, NK]; omega)
      calc (2 * m + 1 : ℝ) ^ 5 ≤ (6 * X) ^ 5 := h1
        _ = 7776 * X ^ 5 := by ring
        _ ≤ 7776 * X ^ N := by linarith
    have hKJ : Kacc d * (2 * m + 1 : ℝ) ^ 5 ≤ (h : ℝ) + 1 := by
      have hK := Kacc_nonneg d
      have : Kacc d * (2 * m + 1 : ℝ) ^ 5 ≤ k0par d C * X ^ N := by
        unfold k0par
        have := Cpos_nonneg C
        have h1 : Kacc d * (2 * m + 1 : ℝ) ^ 5 ≤ Kacc d * (7776 * X ^ N) :=
          mul_le_mul_of_nonneg_left hJ5 hK
        have : 0 ≤ X ^ N := by positivity
        nlinarith
      linarith
    have hθ := thetaPar_pos (n := n) d hε0
    have hnθ := n2_theta_le_one (n := n) d hε1
    rw [hτdef]
    unfold tauOf
    have hh1 : (0 : ℝ) < h + 1 := by linarith
    push_cast
    rw [show Kacc d * ((n : ℝ) + 1 + 1) * (2 * m + 1) ^ 5 * (thetaPar d n ε ^ 2 / (h + 1))
        = (Kacc d * (2 * m + 1) ^ 5 / (h + 1)) * (((n : ℝ) + 2) * thetaPar d n ε) * thetaPar d n ε
        by field_simp; ring]
    have h1 : Kacc d * (2 * m + 1 : ℝ) ^ 5 / (h + 1) ≤ 1 := by rw [div_le_one hh1]; exact hKJ
    have h0 : 0 ≤ Kacc d * (2 * m + 1 : ℝ) ^ 5 / (h + 1) := by
      have := Kacc_nonneg d; positivity
    calc (Kacc d * (2 * m + 1) ^ 5 / (h + 1)) * (((n : ℝ) + 2) * thetaPar d n ε) * thetaPar d n ε
        ≤ 1 * 1 * thetaPar d n ε := by
          gcongr
      _ = thetaPar d n ε := by ring

lemma log_MuC_le (d : ℕ) : Real.log (MuC d) ≤ 13 + d := by
  unfold MuC
  have h54 : Real.log (5 / 4 : ℝ) ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (x := 5 / 4) (by norm_num); linarith
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity),
    Real.log_pow, Real.log_exp]
  have := log_two_le_one
  have : (d : ℝ) * Real.log (5 / 4) ≤ d * 1 := mul_le_mul_of_nonneg_left h54 (Nat.cast_nonneg d)
  linarith

lemma log_one_add_Acoef_le (d n h : ℕ) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    Real.log (1 + Acoef d n h) ≤ 3 + h + (2 * h + 2) * (Real.log ((d : ℝ) + 1) + Lpar n ε) := by
  have hA3 := three_le_Acoef d n h
  have h1 : Real.log (1 + Acoef d n h) ≤ Real.log (2 * Acoef d n h) :=
    Real.log_le_log (by linarith) (by linarith)
  have hd1 : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  have hn2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  have e : Real.log (2 * Acoef d n h) = Real.log 2 + Real.log 3 + h * Real.log 2
      + (2 * h + 2) * (Real.log ((d : ℝ) + 1) + Real.log ((n : ℝ) + 2)) := by
    unfold Acoef
    push_cast
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by norm_num) (by positivity), Real.log_pow, Real.log_pow,
      Real.log_mul hd1.ne' hn2.ne']
    push_cast
    ring
  have hl2 := log_two_le_one
  have hl3 : Real.log 3 ≤ 2 := by
    have := Real.log_le_sub_one_of_pos (x := 3) (by norm_num); linarith
  have hlog2 : 0 ≤ Real.log 2 := by have := half_le_log_two; linarith
  have hn := log_n2_le_Lpar (n := n) hε0 hε1
  have hh0 : (0 : ℝ) ≤ h := Nat.cast_nonneg h
  have : (h : ℝ) * Real.log 2 ≤ h * 1 := mul_le_mul_of_nonneg_left hl2 hh0
  have : (2 * (h : ℝ) + 2) * Real.log ((n : ℝ) + 2) ≤ (2 * h + 2) * Lpar n ε :=
    mul_le_mul_of_nonneg_left hn (by positivity)
  rw [e] at h1
  nlinarith

/-- **The order `l`**: for `l ≥ c₂ ((h+1) L)^{K+1}` the auxiliary references (accuracy
`τ/(1+A_h)`, bound `MuC d`) are admissible. -/
theorem params_l {d : ℕ} (C : ℝ) (K n : ℕ) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    {h l : ℕ} (hl : c2par d C K * (((h : ℝ) + 1) * Lpar n ε) ^ (K + 1) ≤ l) :
    RefOK C K n (MuC d) (tauOf d n ε h / (1 + Acoef d n h)) l (tauOf d n ε h) := by
  set L := Lpar n ε with hLdef
  set τ := tauOf d n ε h with hτdef
  set A := Acoef d n h with hAdef
  have hL1 : 1 ≤ L := one_le_Lpar hε0 hε1
  have hτ0 : 0 < τ := tauOf_pos d hε0 h
  have hA3 : 3 ≤ A := three_le_Acoef d n h
  have hlam := lamD_nonneg d
  have hh0 : (0 : ℝ) ≤ h := Nat.cast_nonneg h
  have hMu := two_le_MuC d
  set Z : ℝ := ((h : ℝ) + 1) * L with hZ
  have hZ1 : 1 ≤ Z := by rw [hZ]; nlinarith
  have hLZ : L ≤ Z := by rw [hZ]; nlinarith
  have hhZ : (h : ℝ) ≤ Z := by rw [hZ]; nlinarith
  have hlogd : 0 ≤ Real.log ((d : ℝ) + 1) :=
    Real.log_nonneg (by have := (Nat.cast_nonneg d : (0:ℝ) ≤ d); linarith)
  set Λ := 1 + Real.log (((n : ℝ) + 2) * MuC d / (τ / (1 + A))) with hΛ
  have hn2 : (0 : ℝ) < n + 2 := by positivity
  have hΛe : Real.log (((n : ℝ) + 2) * MuC d / (τ / (1 + A)))
      = Real.log ((n : ℝ) + 2) + Real.log (MuC d) + Real.log (1 + A) - Real.log τ := by
    rw [div_div_eq_mul_div, Real.log_div (by positivity) hτ0.ne',
      Real.log_mul (by positivity) (by positivity), Real.log_mul hn2.ne' (by positivity)]
  have hΛ0 : 0 ≤ Λ := by
    have : 1 ≤ ((n : ℝ) + 2) * MuC d / (τ / (1 + A)) := by
      have hτ1 : τ ≤ 1 / 2 := tauOf_le d hε0 hε1 h
      rw [le_div_iff₀ (by positivity)]
      have : τ / (1 + A) ≤ τ := div_le_self hτ0.le (by linarith)
      nlinarith
    linarith [Real.log_nonneg this]
  have hΛZ : Λ ≤ Y0par d * Z := by
    rw [hΛ, hΛe]
    have h1 := log_n2_le_Lpar (n := n) hε0 hε1
    have h2 := log_MuC_le d
    have h3 := log_one_add_Acoef_le d n h hε0 hε1
    have h4 := neg_log_tau_le (n := n) d hε0 hε1 h
    have h5 : Real.log ((h : ℝ) + 1) ≤ h := by
      have := Real.log_le_sub_one_of_pos (x := (h : ℝ) + 1) (by linarith); linarith
    rw [← hτdef, ← hAdef, ← hLdef] at *
    unfold Y0par
    have e1 : (2 * (h : ℝ) + 2) * (Real.log ((d : ℝ) + 1) + L)
        = 2 * Real.log ((d : ℝ) + 1) * ((h : ℝ) + 1) + 2 * Z := by rw [hZ]; ring
    have e2 : 2 * Real.log ((d : ℝ) + 1) * ((h : ℝ) + 1) ≤ 2 * Real.log ((d : ℝ) + 1) * Z := by
      apply mul_le_mul_of_nonneg_left _ (by positivity); rw [hZ]; nlinarith
    have e3 : (17 + (d : ℝ) + 2 * lamD d) ≤ (17 + (d : ℝ) + 2 * lamD d) * Z := by
      have : 0 ≤ 17 + (d : ℝ) + 2 * lamD d := by positivity
      nlinarith
    nlinarith
  have hCΛ : C * Λ ^ K ≤ Cpos C * Y0par d ^ K * Z ^ (K + 1) := by
    have hZK : Z ^ K ≤ Z ^ (K + 1) := pow_le_pow_right₀ hZ1 (by omega)
    calc C * Λ ^ K ≤ Cpos C * Λ ^ K :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hΛ0 _)
      _ ≤ Cpos C * (Y0par d * Z) ^ K :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hΛ0 hΛZ K) (Cpos_nonneg C)
      _ = Cpos C * Y0par d ^ K * Z ^ K := by rw [mul_pow]; ring
      _ ≤ Cpos C * Y0par d ^ K * Z ^ (K + 1) :=
          mul_le_mul_of_nonneg_left hZK (by have := Cpos_nonneg C; have := Y0par_nonneg d; positivity)
  have hZK1 : Z ≤ Z ^ (K + 1) := by
    calc Z = Z ^ 1 := (pow_one Z).symm
      _ ≤ Z ^ (K + 1) := pow_le_pow_right₀ hZ1 (by omega)
  set W : ℝ := Z ^ (K + 1) with hW
  have hW1 : 1 ≤ W := one_le_pow₀ hZ1
  have hl' : c2par d C K * W ≤ l := hl
  have e : c2par d C K * W = 2 * ((18 + (d : ℝ) + 2 * lamD d) * W)
      + 2 * (Cpos C * Y0par d ^ K * W) := by unfold c2par; ring
  have hpos : 0 ≤ Cpos C * Y0par d ^ K * W := by
    have := Cpos_nonneg C; have := Y0par_nonneg d; positivity
  have hc0 : 0 ≤ 13 + (d : ℝ) + 2 * lamD d := by positivity
  have hcW : (13 + (d : ℝ) + 2 * lamD d) * 1 ≤ (13 + (d : ℝ) + 2 * lamD d) * W :=
    mul_le_mul_of_nonneg_left hW1 hc0
  have e2 : (18 + (d : ℝ) + 2 * lamD d) * W = (13 + (d : ℝ) + 2 * lamD d) * W + 5 * W := by ring
  refine ⟨?_, ?_⟩
  · show C * Λ ^ K ≤ l
    have : 0 ≤ (18 + (d : ℝ) + 2 * lamD d) * W := by positivity
    linarith
  · show Real.log (MuC d) + C * Λ ^ K ≤ l * Real.log 2 + Real.log τ
    have h2 := log_MuC_le d
    have h4 := neg_log_tau_le (n := n) d hε0 hε1 h
    have h5 : Real.log ((h : ℝ) + 1) ≤ h := by
      have := Real.log_le_sub_one_of_pos (x := (h : ℝ) + 1) (by linarith); linarith
    rw [← hτdef, ← hLdef] at h4
    have hlog2 := half_le_log_two
    have hl0 : (0 : ℝ) ≤ l := Nat.cast_nonneg l
    have hl2 : (l : ℝ) * (1 / 2) ≤ l * Real.log 2 := mul_le_mul_of_nonneg_left hlog2 hl0
    linarith

end CriticalCounting.Walks.HardCore
