import CriticalCounting.HardCore.Forecast.AllStart
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Uniform numerical choices for the order induction (Appendix E)

Paper (Appendix E, "Order induction" and "Replacements and chronology"): *"Use common exponents
throughout: `L^{C1}` for the squared column bound and `L^{-C2}` for the required perturbation norm.
Choose `α` a sufficiently small inverse polynomial last, so the gates meet their thresholds and
`α L^{C1/2} (1 + log R) ≤ L^{-C2}`"*; *"Thus order `k = ⌈C R²/α²⌉` suffices to make the squared tail
`e^{-aL}`"*; *"Both orders fit a common `h = L^{O_Δ(1)}`"*.

This module contains only real and natural-number arithmetic. It proves the elementary facts used
to fill the numerical fields of `Physical.LevelInput` and `Physical.Program` with parameters chosen
before the graph:

* `padExp_pow_le`, `cells_le_two_mul`, `padExp_le_card`, `padExp_le_two_L`: the number of dyadic
  levels is at most `2L` and at most `n`, and every level has at most `2n` cells;
* `sum_choose_le`, `weight_le_one`, `penalty_pay`: the crude bad-base penalty of
  `PositiveStack.penalty` is paid by `τ = e^{-v}` with `v = R log(8n) + log(1 + M*²)`;
* `jcut`, `validity_pay`, `level_cost`: the selector-recovery cost of one level is at most
  `e^{-3L}` once the extra order `j = jcut` is used;
* `absorb`: a constant factor is absorbed into the exponent, `c L^e ≤ L^{e + log₂ c}` for `L ≥ 2`.

Deviations from the paper: we take `a = 1` in `cutoff R α a` and `R = ⌈3L + c_R⌉` (the paper takes
`R = ⌈C₀ L⌉` and `a₀ = 20/C₀`); the number of levels is bounded by `2L` rather than by `e^Λ`;
the sum `Σ_{i ≤ k} C(m,i) 2^i` is bounded crudely by `(k+1)(2m+1)^k`. These only change constants.
-/

noncomputable section

namespace CriticalCounting.HardCore.Induction

open Finset Real ForecastLayers

/-! ## Levels and cells -/

theorem padExp_pow_le {t : ℕ} (ht : 1 ≤ t) : 2 ^ PortNumbering.padExp t ≤ 2 * t := by
  unfold PortNumbering.padExp
  rcases Nat.lt_or_ge 1 t with h | h
  · have h1 := Nat.pow_pred_clog_lt_self (b := 2) (by norm_num) h
    have h2 : 0 < Nat.clog 2 t := Nat.clog_pos (by norm_num) h
    have h3 : 2 ^ Nat.clog 2 t = 2 * 2 ^ (Nat.clog 2 t).pred := by
      conv_lhs => rw [← Nat.succ_pred_eq_of_pos h2]
      rw [pow_succ']
    omega
  · have : t = 1 := by omega
    subst this
    simp

theorem padExp_le_self (t : ℕ) : PortNumbering.padExp t ≤ t := by
  unfold PortNumbering.padExp
  exact Nat.clog_le_of_le_pow (Nat.lt_two_pow_self).le

theorem one_le_of_level {t : ℕ} (r : Fin (PortNumbering.padExp t)) : 1 ≤ t := by
  have h := padExp_le_self t
  have := r.isLt
  omega

theorem cells_le_two_mul {t : ℕ} (r : Fin (PortNumbering.padExp t)) :
    ForecastLayers.Dyadic.cells r ≤ 2 * t := by
  unfold ForecastLayers.Dyadic.cells
  exact (Nat.pow_le_pow_right (by norm_num) (Nat.sub_le _ _)).trans
    (padExp_pow_le (one_le_of_level r))

/-- The paper's `L ≥ 2 + log(n + H + 2)` makes the number of levels polynomial. -/
theorem padExp_le_two_L {t n : ℕ} {L : ℝ} (htn : t ≤ n)
    (hL : Real.log (2 * (n : ℝ) + 3) ≤ L) :
    (PortNumbering.padExp t : ℝ) ≤ 2 * L := by
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hL0 : 0 ≤ L := le_trans (Real.log_nonneg (by linarith)) hL
  rcases Nat.eq_zero_or_pos (PortNumbering.padExp t) with h | h
  · rw [h]
    simp only [Nat.cast_zero]
    linarith
  · have ht : 1 ≤ t := by
      by_contra h'
      have h0 : t = 0 := by omega
      subst h0
      simp [PortNumbering.padExp] at h
    have hp := padExp_pow_le ht
    have hpR : ((2 ^ PortNumbering.padExp t : ℕ) : ℝ) ≤ 2 * (n : ℝ) + 3 := by
      have : 2 ^ PortNumbering.padExp t ≤ 2 * n + 3 := by omega
      exact_mod_cast this
    have hlog := Real.log_le_log (by positivity) hpR
    rw [Nat.cast_pow, Real.log_pow, Nat.cast_ofNat] at hlog
    have h2 := Real.log_two_gt_d9
    have hp0 : (0 : ℝ) ≤ (PortNumbering.padExp t : ℝ) := Nat.cast_nonneg _
    nlinarith

theorem padExp_le_card {t n : ℕ} (htn : t ≤ n) :
    (PortNumbering.padExp t : ℝ) ≤ n := by
  exact_mod_cast (padExp_le_self t).trans htn

/-! ## The bad-base penalty -/

theorem sum_choose_le (m k : ℕ) :
    ∑ i ∈ range (k + 1), (m.choose i : ℝ) * 2 ^ i ≤ ((k : ℝ) + 1) * (2 * m + 1) ^ k := by
  calc
    _ ≤ ∑ _i ∈ range (k + 1), ((2 * (m : ℝ) + 1)) ^ k := by
      refine sum_le_sum fun i hi => ?_
      have hik : i ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hi)
      have h1 : (m.choose i : ℝ) ≤ (m : ℝ) ^ i := by exact_mod_cast Nat.choose_le_pow m i
      have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg _
      calc (m.choose i : ℝ) * 2 ^ i ≤ (m : ℝ) ^ i * 2 ^ i :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = (2 * (m : ℝ)) ^ i := by ring
        _ ≤ (2 * (m : ℝ) + 1) ^ i := pow_le_pow_left₀ (by positivity) (by linarith) i
        _ ≤ (2 * (m : ℝ) + 1) ^ k := pow_le_pow_right₀ (by linarith) hik
    _ = _ := by
      rw [sum_const, card_range, nsmul_eq_mul]
      push_cast
      ring

theorem weight_le_one {α : ℝ} (h0 : 0 < α) (h1 : α ≤ 1) (R : ℕ) :
    Triangular.weight α R ≤ 1 := by
  unfold Triangular.weight
  have hf : (1 : ℝ) ≤ Real.sqrt (Nat.factorial R : ℝ) := by
    rw [Real.one_le_sqrt]
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero R)
  rw [div_le_one (by linarith)]
  exact (pow_le_one₀ h0.le h1).trans hf

/-- The exceptional-base exponent: `τ = e^{-v}` pays the crude `2^R` penalty. -/
def tailExp (R n : ℕ) (Ms : ℝ) : ℝ := R * Real.log (8 * n) + Real.log (1 + Ms ^ 2)

theorem penalty_pay {α Ms : ℝ} (h0 : 0 < α) (h1 : α ≤ 1) {m n R : ℕ}
    (hm : m ≤ 2 * n) (hn : 1 ≤ n) :
    ForecastSwap.PositiveStack.penalty m R α Ms * Real.exp (-tailExp R n Ms) ≤ 1 := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h8 : (0 : ℝ) < 8 * n := by positivity
  have he : Real.exp (tailExp R n Ms) = (8 * (n : ℝ)) ^ R * (1 + Ms ^ 2) := by
    unfold tailExp
    rw [Real.exp_add, ← Real.log_pow, Real.exp_log (by positivity),
      Real.exp_log (by positivity)]
  rw [Real.exp_neg, he, ← div_eq_mul_inv, div_le_one (by positivity)]
  unfold ForecastSwap.PositiveStack.penalty
  have hw := weight_le_one h0 h1 R
  have hw0 : 0 ≤ Triangular.weight α R := (Triangular.weight_pos h0 R).le
  have hc : (m.choose R : ℝ) ≤ (2 * (n : ℝ)) ^ R := by
    have h := Nat.choose_le_pow m R
    have h' : m ^ R ≤ (2 * n) ^ R := Nat.pow_le_pow_left hm R
    exact_mod_cast h.trans h'
  have hsq : (Triangular.weight α R * (2 ^ R * Ms)) ^ 2 ≤ (2 ^ R) ^ 2 * (1 + Ms ^ 2) := by
    rw [mul_pow, mul_pow]
    have hw2 : Triangular.weight α R ^ 2 ≤ 1 := pow_le_one₀ hw0 hw
    calc Triangular.weight α R ^ 2 * ((2 ^ R) ^ 2 * Ms ^ 2) ≤ 1 * ((2 ^ R) ^ 2 * Ms ^ 2) :=
          mul_le_mul_of_nonneg_right hw2 (by positivity)
      _ ≤ (2 ^ R) ^ 2 * (1 + Ms ^ 2) := by nlinarith [pow_pos (show (0:ℝ) < 2 by norm_num) R]
  calc (m.choose R : ℝ) * (Triangular.weight α R * (2 ^ R * Ms)) ^ 2
      ≤ (2 * (n : ℝ)) ^ R * ((2 ^ R) ^ 2 * (1 + Ms ^ 2)) :=
        mul_le_mul hc hsq (sq_nonneg _) (by positivity)
    _ = (8 * (n : ℝ)) ^ R * (1 + Ms ^ 2) := by
      have h4 : ((2 : ℝ) ^ R) ^ 2 = 4 ^ R := by
        rw [← pow_mul, mul_comm, pow_mul]
        norm_num
      calc (2 * (n : ℝ)) ^ R * ((2 ^ R) ^ 2 * (1 + Ms ^ 2))
          = (2 * (n : ℝ)) ^ R * 4 ^ R * (1 + Ms ^ 2) := by rw [h4]; ring
        _ = ((2 * (n : ℝ)) * 4) ^ R * (1 + Ms ^ 2) := by rw [mul_pow (2 * (n : ℝ)) 4 R]
        _ = _ := by rw [show (2 * (n : ℝ)) * 4 = 8 * n by ring]

/-! ## The selector-recovery cost of one level -/

/-- The extra order `j` of `BranchMixed.Order`: it pays the recovery term of `validityCost`
against `e^{-3L}/3`, for at most `2n` cells. -/
def jcut (M : ℝ) (k n : ℕ) (L : ℝ) : ℕ :=
  ⌈(Real.log 96 + 2 * Real.log M + 2 * Real.log ((k : ℝ) + 1) +
    2 * k * Real.log (4 * n + 1) + 3 * L) / Real.log (257 / 256)⌉₊

theorem log_ratio_pos : 0 < Real.log (257 / 256 : ℝ) := Real.log_pos (by norm_num)

theorem validity_pay {M L e : ℝ} (hM : 1 ≤ M) {m n k : ℕ} (hm : m ≤ 2 * n) :
    4 * validityCost m (jcut M k n L) k M 1 e ≤ 8 * e + Real.exp (-(3 * L)) / 3 := by
  unfold validityCost
  set ℓ := Real.log (257 / 256 : ℝ)
  have hℓ : 0 < ℓ := log_ratio_pos
  set X := Real.log 96 + 2 * Real.log M + 2 * Real.log ((k : ℝ) + 1) +
    2 * k * Real.log (4 * n + 1) + 3 * L with hX
  have hj : X ≤ ℓ * ((jcut M k n L).succ : ℝ) := by
    have h1 : X / ℓ ≤ (jcut M k n L : ℝ) := Nat.le_ceil _
    have h2 := (div_le_iff₀ hℓ).mp h1
    push_cast
    nlinarith
  set S := ∑ i ∈ range (k + 1), (m.choose i : ℝ) * 2 ^ i
  have hS0 : 0 ≤ S := sum_nonneg fun i _ => by positivity
  have hm' : 2 * (m : ℝ) + 1 ≤ 4 * n + 1 := by
    have : (m : ℝ) ≤ 2 * n := by exact_mod_cast hm
    linarith
  have hS : S ≤ ((k : ℝ) + 1) * (4 * n + 1) ^ k :=
    (sum_choose_le m k).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) hm' k) (by positivity))
  -- the recovery term
  have hexp : (M * S) ^ 2 * Real.exp (-ℓ * ((jcut M k n L).succ : ℝ)) ≤
      Real.exp (-(3 * L)) / 96 := by
    have hpos : 0 < M ^ 2 * (((k : ℝ) + 1) * (4 * n + 1) ^ k) ^ 2 := by positivity
    have hEX : Real.exp X = 96 * (M ^ 2 * (((k : ℝ) + 1) * (4 * n + 1) ^ k) ^ 2) *
        Real.exp (3 * L) := by
      rw [hX, Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_add]
      rw [Real.exp_log (by norm_num)]
      rw [show 2 * Real.log M = Real.log (M ^ 2) by rw [Real.log_pow]; push_cast; ring,
        Real.exp_log (by positivity)]
      rw [show 2 * Real.log ((k : ℝ) + 1) = Real.log (((k : ℝ) + 1) ^ 2) by
        rw [Real.log_pow]; push_cast; ring, Real.exp_log (by positivity)]
      rw [show 2 * (k : ℝ) * Real.log (4 * n + 1) = Real.log ((((4 * n + 1 : ℝ)) ^ k) ^ 2) by
        rw [Real.log_pow, Real.log_pow]; push_cast; ring, Real.exp_log (by positivity)]
      ring
    have hle : Real.exp (-ℓ * ((jcut M k n L).succ : ℝ)) ≤ Real.exp (-X) :=
      Real.exp_le_exp.mpr (by linarith)
    have hMS : (M * S) ^ 2 ≤ M ^ 2 * (((k : ℝ) + 1) * (4 * n + 1) ^ k) ^ 2 := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hS0 hS 2) (by positivity)
    calc (M * S) ^ 2 * Real.exp (-ℓ * ((jcut M k n L).succ : ℝ))
        ≤ (M ^ 2 * (((k : ℝ) + 1) * (4 * n + 1) ^ k) ^ 2) * Real.exp (-X) :=
          mul_le_mul hMS hle (Real.exp_pos _).le hpos.le
      _ = Real.exp (-(3 * L)) / 96 := by
        rw [Real.exp_neg, hEX, Real.exp_neg]
        field_simp
  have hmul : (4 : ℝ) * (2 * ((M * S) ^ 2 * (4 * Real.exp (-ℓ * ((jcut M k n L).succ : ℝ))))) ≤
      Real.exp (-(3 * L)) / 3 := by
    nlinarith
  have heq : -Real.log (257 / 256) * ((jcut M k n L).succ : ℝ) =
      -ℓ * ((jcut M k n L).succ : ℝ) := rfl
  rw [heq]
  nlinarith

/-- One level: four times the selector-recovery and twice the discard cost of `componentCost`. -/
theorem level_cost {M L disc e : ℝ} (hM : 1 ≤ M) {m n k : ℕ} (hm : m ≤ 2 * n)
    (hdisc : M ^ 2 * disc ≤ Real.exp (-(3 * L)) / 12)
    (herr : 8 * e ≤ Real.exp (-(3 * L)) / 3) :
    2 * (2 * (M ^ 2 * disc) + 2 * validityCost m (jcut M k n L) k M 1 e) ≤
      Real.exp (-(3 * L)) := by
  have h := validity_pay (L := L) (e := e) hM (k := k) hm
  nlinarith

/-! ## Polynomial bookkeeping -/

/-- A constant factor is absorbed by the exponent once `L ≥ 2`. -/
theorem absorb {c e L : ℝ} (hc : 1 ≤ c) (hL : 2 ≤ L) :
    c * L ^ e ≤ L ^ (e + Real.logb 2 c) := by
  have hL0 : 0 < L := by linarith
  rw [Real.rpow_add hL0, mul_comm]
  apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hL0.le _)
  have hlog : 0 ≤ Real.logb 2 c := Real.logb_nonneg (by norm_num) hc
  calc c = (2 : ℝ) ^ Real.logb 2 c := (Real.rpow_logb (by norm_num) (by norm_num)
        (by linarith)).symm
    _ ≤ L ^ Real.logb 2 c := Real.rpow_le_rpow (by norm_num) hL hlog

theorem rpow_mono {L a b : ℝ} (hL : 1 ≤ L) (hab : a ≤ b) : L ^ a ≤ L ^ b :=
  Real.rpow_le_rpow_of_exponent_le hL hab

theorem one_le_rpow' {L a : ℝ} (hL : 1 ≤ L) (ha : 0 ≤ a) : 1 ≤ L ^ a :=
  Real.one_le_rpow hL ha


/-! ## The uniform order, amplitude and degree -/

/-- The activation order `R(L) = ⌈3L + c_R⌉`. -/
def orderR (cR L : ℝ) : ℕ := ⌈3 * L + cR⌉₊

/-- The inverse-polynomial amplitude `α(L) = (D_α L^{E_α})⁻¹`, chosen last. -/
def amp (Dα Eα L : ℝ) : ℝ := (Dα * L ^ Eα)⁻¹

theorem orderR_le {cR L : ℝ} (hcR : 0 ≤ cR) (hL : 1 ≤ L) :
    (orderR cR L : ℝ) ≤ (4 + cR) * L := by
  unfold orderR
  have h := Nat.ceil_lt_add_one (show 0 ≤ 3 * L + cR by linarith)
  nlinarith

theorem orderR_ge (cR L : ℝ) : 3 * L + cR ≤ (orderR cR L : ℝ) := Nat.le_ceil _

/-- The four requirements on `α` and `R`: positivity and `α ≤ 1`, the frozen smallness of
`LevelInput`, and the perturbation tolerance `α L^{C1/2} (1 + log R) ≤ L^{-C2}` of the column
estimate. Here `D_α = 2 d s (5 + c_R)` and `E_α = 1 + C1/2 + C2`. -/
theorem amp_spec {d : ℕ} (hd : 2 ≤ d) {sz C1 C2 cR L : ℝ} (hsz : 1 ≤ sz) (hC1 : 0 ≤ C1)
    (hC2 : 0 ≤ C2) (hcR : 0 ≤ cR) (hL : 2 ≤ L) :
    let α := amp (2 * d * sz * (5 + cR)) (1 + C1 / 2 + C2) L
    let R := orderR cR L
    0 < α ∧ α ≤ 1 ∧
      (d : ℝ) ^ 2 * (((R : ℝ) + 1) * (R * (sz ^ 2 * (α ^ 2 * L ^ C1)))) ≤ 1 / 2 ∧
      α * L ^ (C1 / 2) * (1 + Real.log R) ≤ L ^ (-C2) := by
  intro α R
  have hL0 : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  set c1 := 5 + cR with hc1
  set Dα := 2 * (d : ℝ) * sz * c1 with hDα
  set Eα := 1 + C1 / 2 + C2 with hEα
  have hc1 : 5 ≤ c1 := by linarith
  have hDα1 : 1 ≤ Dα := by
    have : (1 : ℝ) ≤ 2 * (d : ℝ) * sz := by nlinarith
    nlinarith
  have hLE : 1 ≤ L ^ Eα := Real.one_le_rpow hL1 (by positivity)
  have hprod : 0 < Dα * L ^ Eα := by positivity
  have hαdef : α = (Dα * L ^ Eα)⁻¹ := rfl
  have hα0 : 0 < α := inv_pos.mpr hprod
  have hα1 : α ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith)
  have hR := orderR_le hcR hL1
  have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg _
  have hR1 : (R : ℝ) + 1 ≤ c1 * L := by nlinarith
  have hRc : (R : ℝ) ≤ c1 * L := by linarith
  -- powers of L
  have hsplit : L ^ Eα = L * L ^ (C1 / 2) * L ^ C2 := by
    rw [hEα, Real.rpow_add hL0, Real.rpow_add hL0, Real.rpow_one]
  have hC1sq : L ^ C1 = (L ^ (C1 / 2)) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hL0.le]
    norm_num
  have hpC1 : 0 < L ^ (C1 / 2) := Real.rpow_pos_of_pos hL0 _
  have hpC2 : 1 ≤ L ^ C2 := Real.one_le_rpow hL1 hC2
  have hneg : L ^ (-C2) = (L ^ C2)⁻¹ := Real.rpow_neg hL0.le C2
  refine ⟨hα0, hα1, ?_, ?_⟩
  · -- frozen smallness
    have hkey : α * (L * L ^ (C1 / 2)) * Dα ≤ 1 := by
      rw [hαdef, hsplit]
      have h1 : L * L ^ (C1 / 2) * Dα ≤ Dα * (L * L ^ (C1 / 2) * L ^ C2) := by
        have := mul_le_mul_of_nonneg_left hpC2 (show 0 ≤ Dα * (L * L ^ (C1 / 2)) by positivity)
        nlinarith
      rw [show (Dα * (L * L ^ (C1 / 2) * L ^ C2))⁻¹ * (L * L ^ (C1 / 2)) * Dα =
          (L * L ^ (C1 / 2) * Dα) / (Dα * (L * L ^ (C1 / 2) * L ^ C2)) by ring,
        div_le_one (by positivity)]
      exact h1
    have hx : 0 ≤ α * (L * L ^ (C1 / 2)) := by positivity
    have hsq : (α * (L * L ^ (C1 / 2))) ^ 2 * Dα ^ 2 ≤ 1 := by
      have := pow_le_one₀ (by positivity) hkey (n := 2)
      nlinarith
    have hRR : ((R : ℝ) + 1) * R ≤ (c1 * L) ^ 2 := by nlinarith
    rw [hC1sq]
    have hD2 : Dα ^ 2 = 4 * (d : ℝ) ^ 2 * sz ^ 2 * c1 ^ 2 := by rw [hDα]; ring
    calc (d : ℝ) ^ 2 * (((R : ℝ) + 1) * (R * (sz ^ 2 * (α ^ 2 * (L ^ (C1 / 2)) ^ 2))))
        = (d : ℝ) ^ 2 * sz ^ 2 * (((R : ℝ) + 1) * R) * (α ^ 2 * (L ^ (C1 / 2)) ^ 2) := by ring
      _ ≤ (d : ℝ) ^ 2 * sz ^ 2 * (c1 * L) ^ 2 * (α ^ 2 * (L ^ (C1 / 2)) ^ 2) := by
          gcongr
      _ = ((α * (L * L ^ (C1 / 2))) ^ 2 * Dα ^ 2) / 4 := by rw [hD2]; ring
      _ ≤ 1 / 4 := by linarith
      _ ≤ 1 / 2 := by norm_num
  · -- perturbation tolerance
    have hlog : 1 + Real.log R ≤ c1 * L := by
      have : Real.log R ≤ R := by
        rcases Nat.eq_zero_or_pos R with h | h
        · rw [h]; simp
        · have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < R by exact_mod_cast h)
          linarith
      linarith
    have hd1 : 1 ≤ 2 * (d : ℝ) * sz := by nlinarith
    have hαval : α = (Dα * (L * L ^ (C1 / 2) * L ^ C2))⁻¹ := by rw [hαdef, hsplit]
    have hαL : 0 ≤ α * L ^ (C1 / 2) := by positivity
    calc α * L ^ (C1 / 2) * (1 + Real.log R)
        ≤ α * L ^ (C1 / 2) * (c1 * L) := mul_le_mul_of_nonneg_left hlog hαL
      _ = (2 * (d : ℝ) * sz)⁻¹ * (L ^ C2)⁻¹ := by
          rw [hαval, hDα]
          have : (0 : ℝ) < c1 := by linarith
          field_simp
      _ ≤ 1 * (L ^ C2)⁻¹ := by
          gcongr
          exact inv_le_one_of_one_le₀ hd1
      _ = L ^ (-C2) := by rw [one_mul, hneg]

theorem jcut_le {M L : ℝ} {k n : ℕ}
    (hX0 : 0 ≤ Real.log 96 + 2 * Real.log M + 2 * Real.log ((k : ℝ) + 1) +
      2 * k * Real.log (4 * n + 1) + 3 * L) :
    (jcut M k n L : ℝ) ≤ 257 * (Real.log 96 + 2 * Real.log M + 2 * Real.log ((k : ℝ) + 1) +
      2 * k * Real.log (4 * n + 1) + 3 * L) + 1 := by
  unfold jcut
  generalize Real.log 96 + 2 * Real.log M + 2 * Real.log ((k : ℝ) + 1) +
    2 * k * Real.log (4 * n + 1) + 3 * L = X at hX0 ⊢
  have hℓ : 1 / 257 ≤ Real.log (257 / 256 : ℝ) := by
    have := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 257 / 256 by norm_num)
    norm_num at this ⊢
    linarith
  have h1 := Nat.ceil_lt_add_one (div_nonneg hX0 log_ratio_pos.le)
  have h2 : X / Real.log (257 / 256) ≤ 257 * X := by
    rw [div_le_iff₀ log_ratio_pos]
    nlinarith
  linarith

/-- The degree budget: `1 + #levels · (j + k) ≤ (1 + 2A) L^{E₁ + 2}` with explicit constants. -/
def degConst (c0 Dα M : ℝ) : ℝ :=
  1 + 2 * (257 * (98 + 2 * M + 6 * (c0 + 12 * c0 ^ 2 * Dα ^ 2 + 1)) + 1 +
    (c0 + 12 * c0 ^ 2 * Dα ^ 2 + 1))

theorem degConst_ge (c0 Dα M : ℝ) (hc0 : 0 ≤ c0) (hM : 0 ≤ M) : 1 ≤ degConst c0 Dα M := by
  unfold degConst
  nlinarith [sq_nonneg c0, sq_nonneg Dα, mul_nonneg (sq_nonneg c0) (sq_nonneg Dα)]

theorem degree_bound {c0 Dα Eα M L : ℝ} {R lev n : ℕ} (hc0 : 0 ≤ c0) (hDα : 0 < Dα)
    (hEα : 0 ≤ Eα) (hM : 1 ≤ M) (hL : 2 ≤ L)
    (hR : (R : ℝ) ≤ c0 * L) (hlev : (lev : ℝ) ≤ 2 * L)
    (hn : Real.log (2 * (n : ℝ) + 3) ≤ L) {α : ℝ} (hαd : α = (Dα * L ^ Eα)⁻¹) :
    ((1 + lev * (jcut M (ForecastSwap.cutoff R α 1) n L + ForecastSwap.cutoff R α 1) : ℕ) : ℝ) ≤
      degConst c0 Dα M * L ^ (2 * Eα + 4) := by
  have hL0 : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  set E1 := 2 + 2 * Eα with hE1
  have hLE1 : 1 ≤ L ^ E1 := Real.one_le_rpow hL1 (by positivity)
  have hLL : L ≤ L ^ E1 := by
    have := Real.rpow_le_rpow_of_exponent_le hL1 (show (1 : ℝ) ≤ E1 by linarith)
    rwa [Real.rpow_one] at this
  have hL2E : L ^ 2 * L ^ (2 * Eα) = L ^ E1 := by
    rw [hE1, Real.rpow_add hL0, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hαinv : (α ^ 2)⁻¹ = Dα ^ 2 * L ^ (2 * Eα) := by
    have : (L ^ Eα) ^ 2 = L ^ (2 * Eα) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hL0.le]
      norm_num
      ring_nf
    rw [hαd, inv_pow, inv_inv, mul_pow, this]
  set Ak := c0 + 12 * c0 ^ 2 * Dα ^ 2 + 1 with hAk
  -- the cutoff order
  have hk : (ForecastSwap.cutoff R α 1 : ℝ) ≤ Ak * L ^ E1 := by
    have h1 : (ForecastSwap.cutoff R α 1 : ℝ) ≤
        R + (4 * Real.exp 1 * (R : ℝ) ^ 2 / α ^ 2 + 1) := by
      unfold ForecastSwap.cutoff
      rw [Nat.cast_add]
      have := Nat.ceil_lt_add_one (show 0 ≤ 4 * Real.exp 1 * (R : ℝ) ^ 2 / α ^ 2 by positivity)
      linarith
    have he : Real.exp 1 ≤ 3 := (Real.exp_one_lt_d9.trans (by norm_num)).le
    have h2 : 4 * Real.exp 1 * (R : ℝ) ^ 2 / α ^ 2 ≤ 12 * c0 ^ 2 * Dα ^ 2 * L ^ E1 := by
      rw [div_eq_mul_inv, hαinv, ← hL2E]
      have hR2 : (R : ℝ) ^ 2 ≤ c0 ^ 2 * L ^ 2 := by
        have := pow_le_pow_left₀ (Nat.cast_nonneg R) hR 2
        nlinarith
      have hp : 0 ≤ Dα ^ 2 * L ^ (2 * Eα) := by positivity
      calc 4 * Real.exp 1 * (R : ℝ) ^ 2 * (Dα ^ 2 * L ^ (2 * Eα))
          ≤ 4 * 3 * (c0 ^ 2 * L ^ 2) * (Dα ^ 2 * L ^ (2 * Eα)) := by gcongr
        _ = 12 * c0 ^ 2 * Dα ^ 2 * (L ^ 2 * L ^ (2 * Eα)) := by ring
    have h3 : (R : ℝ) ≤ c0 * L ^ E1 := hR.trans (mul_le_mul_of_nonneg_left hLL hc0)
    rw [hAk]
    nlinarith
  generalize ForecastSwap.cutoff R α 1 = k at hk ⊢
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  -- the recovery order
  have hlogn : Real.log (4 * (n : ℝ) + 1) ≤ 2 * L := by
    have h : 4 * (n : ℝ) + 1 ≤ (2 * (n : ℝ) + 3) ^ 2 := by nlinarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]
    have := Real.log_le_log (by positivity) h
    rw [Real.log_pow] at this
    push_cast at this
    linarith
  have hX0 : 0 ≤ Real.log 96 + 2 * Real.log M + 2 * Real.log ((k : ℝ) + 1) +
      2 * k * Real.log (4 * n + 1) + 3 * L := by
    have h1 : 0 ≤ Real.log 96 := Real.log_nonneg (by norm_num)
    have h2 : 0 ≤ Real.log M := Real.log_nonneg hM
    have h3 : 0 ≤ Real.log ((k : ℝ) + 1) := Real.log_nonneg (by linarith)
    have h4 : 0 ≤ Real.log (4 * (n : ℝ) + 1) := Real.log_nonneg (by
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith)
    have h5 : 0 ≤ (k : ℝ) * Real.log (4 * (n : ℝ) + 1) := mul_nonneg hk0 h4
    linarith
  have hXb : Real.log 96 + 2 * Real.log M + 2 * Real.log ((k : ℝ) + 1) +
      2 * k * Real.log (4 * n + 1) + 3 * L ≤ (98 + 2 * M + 6 * Ak) * L ^ (E1 + 1) := by
    have h1 : Real.log 96 ≤ 95 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 96 by norm_num)
      linarith
    have h2 : Real.log M ≤ M := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
    have h3 : Real.log ((k : ℝ) + 1) ≤ k := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < k + 1 by linarith)
      linarith
    have h4 : (k : ℝ) * Real.log (4 * (n : ℝ) + 1) ≤ k * (2 * L) :=
      mul_le_mul_of_nonneg_left hlogn hk0
    have hY1 : (1 : ℝ) ≤ L ^ (E1 + 1) := Real.one_le_rpow hL1 (by positivity)
    have hLp : L ≤ L ^ (E1 + 1) := by
      have := Real.rpow_le_rpow_of_exponent_le hL1 (show (1 : ℝ) ≤ E1 + 1 by linarith)
      rwa [Real.rpow_one] at this
    have hkL : (k : ℝ) * L ≤ Ak * L ^ (E1 + 1) := by
      calc (k : ℝ) * L ≤ Ak * L ^ E1 * L := mul_le_mul_of_nonneg_right hk hL0.le
        _ = Ak * L ^ (E1 + 1) := by rw [Real.rpow_add hL0 E1 1, Real.rpow_one]; ring
    have hkk : (k : ℝ) ≤ k * L := le_mul_of_one_le_right hk0 hL1
    have hM0 : 0 ≤ M := by linarith
    have hMY : M ≤ M * L ^ (E1 + 1) := le_mul_of_one_le_right hM0 hY1
    have hk2 : 2 * (k : ℝ) * Real.log (4 * n + 1) =
        2 * ((k : ℝ) * Real.log (4 * (n : ℝ) + 1)) := by ring
    rw [hk2]
    have hexp : (98 + 2 * M + 6 * Ak) * L ^ (E1 + 1) =
        98 * L ^ (E1 + 1) + 2 * (M * L ^ (E1 + 1)) + 6 * (Ak * L ^ (E1 + 1)) := by ring
    rw [hexp]
    linarith
  have hj := jcut_le hX0
  generalize Real.log 96 + 2 * Real.log M + 2 * Real.log ((k : ℝ) + 1) +
    2 * k * Real.log (4 * n + 1) + 3 * L = X at hX0 hj hXb
  -- assemble
  have hjk : (jcut M k n L : ℝ) + k ≤
      (257 * (98 + 2 * M + 6 * Ak) + 1 + Ak) * L ^ (E1 + 1) := by
    have hLp1 : (1 : ℝ) ≤ L ^ (E1 + 1) := Real.one_le_rpow hL1 (by positivity)
    have hkp : (k : ℝ) ≤ Ak * L ^ (E1 + 1) := by
      refine hk.trans (mul_le_mul_of_nonneg_left ?_ (by rw [hAk]; positivity))
      exact Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
    linarith
  have hfin : (1 : ℝ) + lev * ((jcut M k n L : ℝ) + k) ≤ degConst c0 Dα M * L ^ (2 * Eα + 4) := by
    have hpow : L ^ (2 * Eα + 4) = L * L ^ (E1 + 1) := by
      rw [show 2 * Eα + 4 = 1 + (E1 + 1) by rw [hE1]; ring, Real.rpow_add hL0, Real.rpow_one]
    have hLp1 : (1 : ℝ) ≤ L * L ^ (E1 + 1) := by
      have := Real.one_le_rpow hL1 (show (0:ℝ) ≤ E1 + 1 by positivity)
      nlinarith
    have hlev0 : (0 : ℝ) ≤ lev := Nat.cast_nonneg _
    have hjk0 : (0 : ℝ) ≤ (jcut M k n L : ℝ) + k := by positivity
    have h1 : (lev : ℝ) * ((jcut M k n L : ℝ) + k) ≤
        2 * L * ((257 * (98 + 2 * M + 6 * Ak) + 1 + Ak) * L ^ (E1 + 1)) :=
      mul_le_mul hlev hjk hjk0 (by linarith)
    rw [hpow]
    unfold degConst
    rw [← hAk]
    nlinarith
  rw [Nat.cast_add, Nat.cast_one, Nat.cast_mul, Nat.cast_add]
  exact hfin

end CriticalCounting.HardCore.Induction
