import CritFPTAS.SCClkHardLib
import CritFPTAS.SCClockEst
import Mathlib.Analysis.MeanInequalities

/-!
# CLOCKS-HARD node `c37_gen` (proof; obligation `scclkhard`)

Proves `SCClkHard.C37GenStmt d` (`SCClkHardDefs.lean:398`, `SCClkHardNodes.lean:141`,
`proof/clocks.md:509`), providing `N.c37_gen` (round-1 `PlanSig` signature) and `c37_gen_proof`.
-/

set_option linter.unusedSectionVars false

noncomputable section

namespace CritFPTAS
namespace SCClkHard
namespace N

open Finset SCScores

section aux

/-- Concavity upper bound `x^{c₀} ≤ 1 + c₀(x - 1)` for `x ≥ 0` and `c₀ ∈ [0, 1]` (`proof/clocks.md:509`). -/
theorem c37_gen_rpow_le_linear {x c₀ : ℝ} (hx : 0 ≤ x) (hc0 : 0 ≤ c₀) (hc1 : c₀ ≤ 1) :
    x ^ c₀ ≤ 1 + c₀ * (x - 1) := by
  have h := Real.geom_mean_le_arith_mean2_weighted hc0 (by linarith) hx (by norm_num : (0 : ℝ) ≤ 1)
    (by ring : c₀ + (1 - c₀) = 1)
  rw [Real.one_rpow, mul_one] at h
  linarith

/-- Linear upper bound `x^{c₀} ≤ 1 + B` for `0 ≤ x ≤ B` and `c₀ ∈ [0, 1]` (`proof/clocks.md:509`). -/
theorem c37_gen_rpow_le_one_add {x c₀ B : ℝ} (hx : 0 ≤ x) (hxB : x ≤ B) (hc0 : 0 ≤ c₀)
    (hc1 : c₀ ≤ 1) : x ^ c₀ ≤ 1 + B := by
  have h := c37_gen_rpow_le_linear hx hc0 hc1
  nlinarith

/-- Linear Lipschitz bound `|x^{c₀} - 1| ≤ c₁⁻¹ |x - 1|` for `x ≥ c₁ ∈ (0, 1]` (`proof/clocks.md:509`). -/
theorem c37_gen_abs_rpow_sub_one_le {x c₀ c₁ : ℝ} (hc1 : 0 < c₁) (hc1_le : c₁ ≤ 1) (hx : c₁ ≤ x)
    (hc0 : 0 ≤ c₀) (hc0_le : c₀ ≤ 1) :
    |x ^ c₀ - 1| ≤ (1 / c₁) * |x - 1| := by
  have hx0 : 0 < x := lt_of_lt_of_le hc1 hx
  have h1c1 : 1 ≤ 1 / c₁ := (one_le_div hc1).2 hc1_le
  rw [abs_le]
  constructor
  · rcases le_or_gt 1 x with hx1 | hx1
    · have hge : 1 ≤ x ^ c₀ := Real.one_le_rpow hx1 hc0
      have hnn : 0 ≤ (1 / c₁) * |x - 1| := mul_nonneg (by positivity) (abs_nonneg _)
      linarith
    · have hle1 : x ^ c₀ ≤ 1 := Real.rpow_le_one hx0.le hx1.le hc0
      have hinv := c37_gen_rpow_le_linear (inv_nonneg.mpr hx0.le) hc0 hc0_le
      have hmul : x ^ c₀ * x⁻¹ ^ c₀ = 1 := by
        rw [← Real.mul_rpow hx0.le (inv_nonneg.mpr hx0.le), mul_inv_cancel₀ hx0.ne', Real.one_rpow]
      have hdiff_nn : 0 ≤ x⁻¹ - 1 := by
        have : 1 ≤ x⁻¹ := (one_le_inv₀ hx0).2 hx1.le
        linarith
      have h1 : 1 - x ^ c₀ = x ^ c₀ * (x⁻¹ ^ c₀ - 1) := by linarith
      have h2 : x ^ c₀ * (x⁻¹ ^ c₀ - 1) ≤ x ^ c₀ * (c₀ * (x⁻¹ - 1)) :=
        mul_le_mul_of_nonneg_left (by linarith) (Real.rpow_nonneg hx0.le c₀)
      have h3 : x ^ c₀ * (c₀ * (x⁻¹ - 1)) ≤ 1 * (1 * (x⁻¹ - 1)) :=
        mul_le_mul hle1 (mul_le_mul_of_nonneg_right hc0_le hdiff_nn)
          (mul_nonneg hc0 hdiff_nn) zero_le_one
      have h4 : x⁻¹ - 1 = (1 - x) / x := by field_simp [hx0.ne']
      have h5 : (1 - x) / x ≤ (1 - x) / c₁ :=
        div_le_div_of_nonneg_left (by linarith) hc1 hx
      have h6 : (1 - x) / c₁ = (1 / c₁) * |x - 1| := by
        rw [abs_of_neg (by linarith : x - 1 < 0)]
        ring
      linarith
  · have hlin := c37_gen_rpow_le_linear hx0.le hc0 hc0_le
    have h1 : c₀ * (x - 1) ≤ c₀ * |x - 1| := mul_le_mul_of_nonneg_left (le_abs_self _) hc0
    have h2 : c₀ * |x - 1| ≤ 1 * |x - 1| := mul_le_mul_of_nonneg_right hc0_le (abs_nonneg _)
    have h3 : 1 * |x - 1| ≤ (1 / c₁) * |x - 1| := mul_le_mul_of_nonneg_right h1c1 (abs_nonneg _)
    linarith

/-- Likelihood remainder bound `p (p/p̄)^{c₀} - p - c₀(p - p̄) ≤ (c₀/c₁)(p - p̄)²` (`proof/clocks.md:509`). -/
theorem c37_gen_renyi_term_le {p pb c₀ c₁ : ℝ} (hc1 : 0 < c₁) (hpb : c₁ ≤ pb) (hp : 0 ≤ p)
    (hc0 : 0 ≤ c₀) (hc0_le : c₀ ≤ 1) :
    p * (p / pb) ^ c₀ - p - c₀ * (p - pb) ≤ (c₀ / c₁) * (p - pb) ^ 2 := by
  have hpb0 : 0 < pb := lt_of_lt_of_le hc1 hpb
  have hlin := c37_gen_rpow_le_linear (div_nonneg hp hpb0.le) hc0 hc0_le
  have hmul : p * (p / pb) ^ c₀ ≤ p * (1 + c₀ * (p / pb - 1)) :=
    mul_le_mul_of_nonneg_left hlin hp
  have halg : p * (1 + c₀ * (p / pb - 1)) - p - c₀ * (p - pb) = c₀ * (p - pb) ^ 2 / pb := by
    field_simp [hpb0.ne']
    ring
  have hdiv : c₀ * (p - pb) ^ 2 / pb ≤ c₀ * (p - pb) ^ 2 / c₁ :=
    div_le_div_of_nonneg_left (mul_nonneg hc0 (sq_nonneg _)) hc1 hpb
  calc p * (p / pb) ^ c₀ - p - c₀ * (p - pb)
      ≤ p * (1 + c₀ * (p / pb - 1)) - p - c₀ * (p - pb) := by linarith
    _ = c₀ * (p - pb) ^ 2 / pb := halg
    _ ≤ c₀ * (p - pb) ^ 2 / c₁ := hdiv
    _ = (c₀ / c₁) * (p - pb) ^ 2 := by ring

/-- Quadratic exponential remainder bound `e^t - 1 - t ≤ e^M t²` for `t ≤ M` (`proof/clocks.md:509`). -/
theorem c37_gen_exp_sub_one_sub_le {t M : ℝ} (hM : 0 ≤ M) (ht : t ≤ M) :
    Real.exp t - 1 - t ≤ Real.exp M * t ^ 2 := by
  have h1e : 1 ≤ Real.exp M := Real.one_le_exp hM
  have hepos : 0 ≤ Real.exp M := (Real.exp_pos M).le
  by_cases hlt : t < -1
  · have hexp1 : Real.exp t ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hsq : -t ≤ t ^ 2 := by nlinarith
    have : t ^ 2 ≤ Real.exp M * t ^ 2 := le_mul_of_one_le_left (sq_nonneg t) h1e
    linarith
  · by_cases hgt : 1 < t
    · have hexpM : Real.exp t ≤ Real.exp M := Real.exp_le_exp.mpr ht
      have hsq : 1 ≤ t ^ 2 := by nlinarith
      have : Real.exp M ≤ Real.exp M * t ^ 2 := le_mul_of_one_le_right hepos hsq
      linarith
    · have habs : |t| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
      have hb := Real.exp_bound habs (n := 2) (by norm_num)
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial,
        pow_zero, Nat.cast_one, div_one, pow_one, Nat.succ_eq_add_one, sq_abs] at hb
      have hb' : Real.exp t - 1 - t ≤ t ^ 2 * (3 / 4) := by
        have h := (abs_le.mp hb).2
        norm_num at h ⊢
        linarith
      nlinarith [sq_nonneg t]

/-- Elementary AM-GM step `2 a (b - c) j ≤ (a² + (c - b)²) |j|` (`proof/clocks.md:504`). -/
theorem c37_gen_two_mul_le (a b c j : ℝ) :
    2 * (a * (b - c) * j) ≤ (a ^ 2 + (c - b) ^ 2) * |j| := by
  have h1 : a * (b - c) * j ≤ |a| * |c - b| * |j| := by
    calc a * (b - c) * j ≤ |a * (b - c) * j| := le_abs_self _
      _ = |a| * |c - b| * |j| := by rw [abs_mul, abs_mul, abs_sub_comm]
  have h2 : 2 * (|a| * |c - b|) ≤ a ^ 2 + (c - b) ^ 2 := by
    nlinarith [sq_nonneg (|a| - |c - b|), sq_abs a, sq_abs (c - b)]
  nlinarith [abs_nonneg j]

/-- Elementary AM-GM step `|a| |b| ≤ (a² + b²)/2` (`proof/clocks.md:509`). -/
theorem c37_gen_abs_mul_le_half_sq (a b : ℝ) : |a| * |b| ≤ (a ^ 2 + b ^ 2) / 2 := by
  nlinarith [sq_nonneg (|a| - |b|), sq_abs a, sq_abs b]

/-- Elementary quadratic bound `(2 a + b)² ≤ 8 a² + 2 b²` (`proof/clocks.md:505`). -/
theorem c37_gen_sq_two_add_le (a b : ℝ) : (2 * a + b) ^ 2 ≤ 8 * a ^ 2 + 2 * b ^ 2 := by
  nlinarith [sq_nonneg (2 * a - b)]

/-- Elementary bound `γ² ≤ γ` on `[0, 1]` (`proof/clocks.md:509`). -/
theorem c37_gen_sq_le_self {γ : ℝ} (h0 : 0 ≤ γ) (h1 : γ ≤ 1) : γ ^ 2 ≤ γ := by
  nlinarith

/-- Pointwise cross-term bound for `0 < p` (`proof/clocks.md:509`). -/
theorem c37_gen_part3_pt {p pb γ c₀ c₁ Δ : ℝ} (hc1 : 0 < c₁) (hp : 0 < p) (hp1 : p ≤ 1)
    (hpb1 : pb ≤ 1) (hlb_p : c₁ ≤ p) (hlb_pb : c₁ ≤ pb) (hc0 : 0 ≤ c₀) (hc0_le : c₀ ≤ 1)
    (hγ : 0 < γ) :
    γ * p * ((p / pb) ^ c₀ - 1) * Δ ≤ γ * (1 / (2 * c₁ ^ 2)) * ((p - pb) ^ 2 + Δ ^ 2) := by
  have hc1_le1 : c₁ ≤ 1 := hlb_p.trans hp1
  have hpb0 : 0 < pb := lt_of_lt_of_le hc1 hlb_pb
  have hx_ge : c₁ ≤ p / pb := by
    rw [le_div_iff₀ hpb0]
    calc c₁ * pb ≤ c₁ * 1 := mul_le_mul_of_nonneg_left hpb1 hc1.le
      _ = c₁ := mul_one c₁
      _ ≤ p := hlb_p
  have hrpow := c37_gen_abs_rpow_sub_one_le hc1 hc1_le1 hx_ge hc0 hc0_le
  have hdiff_div : |p / pb - 1| ≤ |p - pb| / c₁ := by
    have heq : p / pb - 1 = (p - pb) / pb := by field_simp [hpb0.ne']
    rw [heq, abs_div, abs_of_pos hpb0]
    exact div_le_div_of_nonneg_left (abs_nonneg _) hc1 hlb_pb
  have hfac : |(p / pb) ^ c₀ - 1| ≤ (1 / c₁ ^ 2) * |p - pb| := by
    calc |(p / pb) ^ c₀ - 1|
        ≤ (1 / c₁) * |p / pb - 1| := hrpow
      _ ≤ (1 / c₁) * (|p - pb| / c₁) := mul_le_mul_of_nonneg_left hdiff_div (by positivity)
      _ = (1 / c₁ ^ 2) * |p - pb| := by ring
  calc γ * p * ((p / pb) ^ c₀ - 1) * Δ
      ≤ |γ * p * ((p / pb) ^ c₀ - 1) * Δ| := le_abs_self _
    _ = γ * p * |(p / pb) ^ c₀ - 1| * |Δ| := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos hγ, abs_of_pos hp]
    _ ≤ γ * 1 * ((1 / c₁ ^ 2) * |p - pb|) * |Δ| := by
        have h1 : γ * p ≤ γ * 1 := mul_le_mul_of_nonneg_left hp1 hγ.le
        have h2 : γ * p * |(p / pb) ^ c₀ - 1| ≤ γ * 1 * ((1 / c₁ ^ 2) * |p - pb|) :=
          mul_le_mul h1 hfac (abs_nonneg _) (by positivity)
        exact mul_le_mul_of_nonneg_right h2 (abs_nonneg _)
    _ = γ * (1 / c₁ ^ 2) * (|p - pb| * |Δ|) := by ring
    _ ≤ γ * (1 / c₁ ^ 2) * (((p - pb) ^ 2 + Δ ^ 2) / 2) :=
        mul_le_mul_of_nonneg_left (c37_gen_abs_mul_le_half_sq (p - pb) Δ) (by positivity)
    _ = γ * (1 / (2 * c₁ ^ 2)) * ((p - pb) ^ 2 + Δ ^ 2) := by ring

/-- Pointwise exponential remainder bound for `0 < p` (`proof/clocks.md:509`). -/
theorem c37_gen_part4_pt {p pb γ c₀ c₁ MΔ Δ : ℝ} (hc1 : 0 < c₁) (hp : 0 < p) (hp1 : p ≤ 1)
    (hlb_pb : c₁ ≤ pb) (hc0 : 0 ≤ c₀) (hc0_le : c₀ ≤ 1) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hMΔ : 0 ≤ MΔ) (hΔ : |Δ| ≤ MΔ) :
    p * (p / pb) ^ c₀ * (Real.exp (γ * Δ) - 1 - γ * Δ) ≤
      (1 + 1 / c₁) * Real.exp MΔ * γ * Δ ^ 2 := by
  have hpb0 : 0 < pb := lt_of_lt_of_le hc1 hlb_pb
  have hx0 : 0 ≤ p / pb := div_nonneg hp.le hpb0.le
  have hγΔ_le : γ * Δ ≤ MΔ := by
    calc γ * Δ ≤ γ * |Δ| := mul_le_mul_of_nonneg_left (le_abs_self _) hγ0.le
      _ ≤ 1 * MΔ := mul_le_mul hγ1 hΔ (abs_nonneg _) zero_le_one
      _ = MΔ := one_mul MΔ
  have hexp := c37_gen_exp_sub_one_sub_le hMΔ hγΔ_le
  have hx_le : p / pb ≤ 1 / c₁ := div_le_div₀ zero_le_one hp1 hc1 hlb_pb
  have hxrpow : (p / pb) ^ c₀ ≤ 1 + 1 / c₁ := c37_gen_rpow_le_one_add hx0 hx_le hc0 hc0_le
  have hpref : p * (p / pb) ^ c₀ ≤ 1 + 1 / c₁ := by
    calc p * (p / pb) ^ c₀ ≤ 1 * (1 + 1 / c₁) :=
          mul_le_mul hp1 hxrpow (Real.rpow_nonneg hx0 _) zero_le_one
      _ = 1 + 1 / c₁ := one_mul _
  have hγsq : (γ * Δ) ^ 2 ≤ γ * Δ ^ 2 := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (c37_gen_sq_le_self hγ0.le hγ1) (sq_nonneg _)
  calc p * (p / pb) ^ c₀ * (Real.exp (γ * Δ) - 1 - γ * Δ)
      ≤ p * (p / pb) ^ c₀ * (Real.exp MΔ * (γ * Δ) ^ 2) :=
        mul_le_mul_of_nonneg_left hexp (mul_nonneg hp.le (Real.rpow_nonneg hx0 _))
    _ ≤ (1 + 1 / c₁) * (Real.exp MΔ * (γ * Δ) ^ 2) :=
        mul_le_mul_of_nonneg_right hpref (by positivity)
    _ ≤ (1 + 1 / c₁) * (Real.exp MΔ * (γ * Δ ^ 2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hγsq (Real.exp_pos MΔ).le)
          (by positivity)
    _ = (1 + 1 / c₁) * Real.exp MΔ * γ * Δ ^ 2 := by ring

/-- Weighted Cauchy-Schwarz inequality on finite sums (`proof/clocks.md:509`). -/
theorem c37_gen_weighted_cs {α : Type*} (s : Finset α) (u w : α → ℝ) (hw : ∀ k ∈ s, 0 ≤ w k) :
    (∑ k ∈ s, w k * u k) ^ 2 ≤ (∑ k ∈ s, w k) * (∑ k ∈ s, w k * u k ^ 2) := by
  have h0 : 0 ≤ ∑ k ∈ s, ∑ l ∈ s, w k * w l * (u k - u l) ^ 2 :=
    sum_nonneg fun k hk => sum_nonneg fun l hl =>
      mul_nonneg (mul_nonneg (hw k hk) (hw l hl)) (sq_nonneg _)
  have hexp : ∑ k ∈ s, ∑ l ∈ s, w k * w l * (u k - u l) ^ 2 =
      2 * ((∑ k ∈ s, w k) * (∑ k ∈ s, w k * u k ^ 2) - (∑ k ∈ s, w k * u k) ^ 2) := by
    have hterm : ∀ k l, w k * w l * (u k - u l) ^ 2 =
        (w k * u k ^ 2) * w l + w k * (w l * u l ^ 2) - 2 * ((w k * u k) * (w l * u l)) := by
      intro k l; ring
    simp_rw [hterm, sum_sub_distrib, sum_add_distrib, ← mul_sum, ← sum_mul]
    ring
  linarith

/-- Schur test `‖Dᵀ d‖₂² ≤ ‖|D|‖_{1→1} ‖|D|‖_{∞→∞} ‖d‖₂²` (`proof/clocks.md:509`). -/
theorem c37_gen_schur_col_sq {α β : Type*} (s : Finset α) (t : Finset β) (d : α → ℝ)
    (D : α → β → ℝ) {Kr Kc : ℝ} (hKc : 0 ≤ Kc)
    (hrow : ∀ a ∈ s, ∑ b ∈ t, |D a b| ≤ Kr) (hcol : ∀ b ∈ t, ∑ a ∈ s, |D a b| ≤ Kc) :
    ∑ b ∈ t, (∑ a ∈ s, d a * D a b) ^ 2 ≤ Kc * Kr * ∑ a ∈ s, d a ^ 2 := by
  have hstep : ∀ b ∈ t, (∑ a ∈ s, d a * D a b) ^ 2 ≤ Kc * ∑ a ∈ s, |D a b| * d a ^ 2 := by
    intro b hb
    have habs : |∑ a ∈ s, d a * D a b| ≤ ∑ a ∈ s, |D a b| * |d a| := by
      calc |∑ a ∈ s, d a * D a b|
          ≤ ∑ a ∈ s, |d a * D a b| := abs_sum_le_sum_abs _ _
        _ = ∑ a ∈ s, |D a b| * |d a| := sum_congr rfl fun a _ => by rw [abs_mul, mul_comm]
    have hsq : (∑ a ∈ s, d a * D a b) ^ 2 ≤ (∑ a ∈ s, |D a b| * |d a|) ^ 2 := by
      rw [← sq_abs (∑ a ∈ s, d a * D a b)]
      exact pow_le_pow_left₀ (abs_nonneg _) habs 2
    have hcs := c37_gen_weighted_cs s (fun a => |d a|) (fun a => |D a b|) (fun _ _ => abs_nonneg _)
    simp_rw [sq_abs] at hcs
    calc (∑ a ∈ s, d a * D a b) ^ 2
        ≤ (∑ a ∈ s, |D a b| * |d a|) ^ 2 := hsq
      _ ≤ (∑ a ∈ s, |D a b|) * (∑ a ∈ s, |D a b| * d a ^ 2) := hcs
      _ ≤ Kc * ∑ a ∈ s, |D a b| * d a ^ 2 :=
          mul_le_mul_of_nonneg_right (hcol b hb)
            (sum_nonneg fun a _ => mul_nonneg (abs_nonneg _) (sq_nonneg _))
  calc ∑ b ∈ t, (∑ a ∈ s, d a * D a b) ^ 2
      ≤ ∑ b ∈ t, Kc * ∑ a ∈ s, |D a b| * d a ^ 2 := sum_le_sum hstep
    _ = Kc * ∑ b ∈ t, ∑ a ∈ s, |D a b| * d a ^ 2 := by rw [← mul_sum]
    _ = Kc * ∑ a ∈ s, ∑ b ∈ t, |D a b| * d a ^ 2 := by rw [sum_comm]
    _ = Kc * ∑ a ∈ s, d a ^ 2 * ∑ b ∈ t, |D a b| := by
        congr 1; refine sum_congr rfl fun a _ => ?_
        rw [mul_sum]; exact sum_congr rfl fun b _ => mul_comm _ _
    _ ≤ Kc * ∑ a ∈ s, d a ^ 2 * Kr :=
        mul_le_mul_of_nonneg_left
          (sum_le_sum fun a ha => mul_le_mul_of_nonneg_left (hrow a ha) (sq_nonneg _)) hKc
    _ = Kc * Kr * ∑ a ∈ s, d a ^ 2 := by rw [← sum_mul]; ring

/-- Intersection of an independent set with a block stays independent (`SCClock.lean:288`). -/
theorem c37_gen_inter_indep {V : Type*} [DecidableEq V] {M : SCClock.ClockData V}
    {A : Finset V} (hA : A ∈ indepSets M.G M.S) (B' : Finset V) :
    A ∩ B' ∈ indepSets (M.restrictB B').G (M.restrictB B').S := by
  have hA' := SCClock.mem_indepSets.mp hA
  exact SCClock.mem_indepSets.mpr ⟨inter_subset_left.trans hA'.1,
    fun x hx z hz => hA'.2 x (mem_inter.mp hx).1 z (mem_inter.mp hz).1⟩

/-- Posterior probability of a pattern indicator lies in `[0, 1]` (`SCClock.lean:288`). -/
theorem c37_gen_postE_patInd_mem_Icc {V : Type*} [DecidableEq V] {M : SCClock.ClockData V}
    (hM : M.Valid) {A' : Finset V} (hA' : A' ∈ indepSets M.G M.S) (k : ℕ) (B' ρ : Finset V) :
    0 ≤ M.postE A' k (patInd B' ρ) ∧ M.postE A' k (patInd B' ρ) ≤ 1 := by
  have h1 := SCClock.ClockData.sum_postLaw hM hA' k
  unfold SCClock.ClockData.postE
  constructor
  · exact sum_nonneg fun I _ =>
      mul_nonneg (SCClock.ClockData.postLaw_nonneg hM A' k I) (by unfold patInd; split_ifs <;> norm_num)
  · calc ∑ I ∈ indepSets M.G M.S, M.postLaw A' k I * patInd B' ρ I
        ≤ ∑ I ∈ indepSets M.G M.S, M.postLaw A' k I := sum_le_sum fun I _ => by
          have := SCClock.ClockData.postLaw_nonneg hM A' k I
          unfold patInd; split_ifs <;> linarith
      _ = 1 := h1

/-- Pattern deviation satisfies `|d_{i,ρ}| ≤ 1` (`proof/clocks.md:505`). -/
theorem c37_gen_abs_devP_le_one {V : Type*} [DecidableEq V]
    {M : SCClock.ClockData V} (hM : M.Valid) (Bs : V → Finset V) {A : Finset V}
    (hA : A ∈ indepSets M.G M.S) (k : ℕ) (i : V) (ρ : Finset V) :
    |devP M Bs A k i ρ| ≤ 1 := by
  have h1 := c37_gen_postE_patInd_mem_Icc hM hA k (Bs i) ρ
  have h2 := c37_gen_postE_patInd_mem_Icc (SCClock.ClockData.restrictB_valid hM (Bs i))
    (c37_gen_inter_indep hA (Bs i)) k (Bs i) ρ
  unfold devP patM patMb
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Full and block announcement rates lie in `[0, 1]` on `B` (`SCClockEst.lean:115`). -/
theorem c37_gen_rates_mem_Icc {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}
    (P : DirectedProblem V d) (l : List V) {M : SCClock.ClockData V} (hM : M.Valid)
    {A : Finset V} (hA : A ∈ indepSets M.G M.S) (k : ℕ) {y : V} (hy : y ∈ hardB P l) :
    (0 ≤ rateJ M A k y ∧ rateJ M A k y ≤ 1) ∧
      (0 ≤ rateB M (sepRoots P l) (SCClkRows.nbH P l) A k y ∧
        rateB M (sepRoots P l) (SCClkRows.nbH P l) A k y ≤ 1) := by
  obtain ⟨i, hi, hyi⟩ := L.mem_hardB.mp hy
  constructor
  · unfold rateJ
    by_cases hyA : y ∈ A
    · simp [hyA]
    · simp only [if_neg hyA]
      exact SCClock.ClockData.postMean_mem_Icc hM hA k y
  · rw [L.rateB_eq M hi hyi A k]
    by_cases hyA : y ∈ A
    · simp [hyA]
    · simp only [hyA, not_false_eq_true, ↓reduceIte]
      exact SCClock.ClockData.postMean_mem_Icc (SCClock.ClockData.restrictB_valid hM _)
        (c37_gen_inter_indep hA _) k y

/-- Jump of `d_{i,ρ}` on an announcement at `y` with positive rates equals `J - J̄` (`proof/clocks.md:505`). -/
theorem c37_gen_devP_insert_sub {V : Type*} [DecidableEq V] {ι : Type*}
    (M : SCClock.ClockData V) (J : Finset ι) (Bs : ι → Finset V) (A : Finset V) (k : ℕ)
    {y : V} (hp : 0 < rateJ M A k y) (hpb : 0 < rateB M J Bs A k y) (i : ι) (ρ : Finset V) :
    devP M Bs (insert y A) k i ρ - devP M Bs A k i ρ =
      jumpJ M Bs A k i ρ y - jumpB M J Bs A k i ρ y := by
  unfold devP jumpJ jumpB
  rw [if_pos hp]
  by_cases hyi : y ∈ Bs i
  · rw [if_pos ⟨hyi, hpb⟩]; ring
  · rw [if_neg (fun h => hyi h.1)]
    have hmb : patMb M Bs (insert y A) k i ρ = patMb M Bs A k i ρ := by
      unfold patMb
      rw [Finset.insert_inter_of_notMem hyi]
    rw [hmb]; ring

/-- Jump `Δ_y S = 2⟨d, D_y⟩ + ‖D_y‖²` for `y` with positive rates (`proof/clocks.md:505`). -/
theorem c37_gen_sDev_insert_sub {V : Type*} [DecidableEq V] {ι : Type*}
    (M : SCClock.ClockData V) (J : Finset ι) (Bs : ι → Finset V) (A : Finset V) (k : ℕ)
    {y : V} (hp : 0 < rateJ M A k y) (hpb : 0 < rateB M J Bs A k y) :
    sDev M J Bs (insert y A) k - sDev M J Bs A k =
      2 * (∑ i ∈ J, ∑ ρ ∈ (Bs i).powerset,
          devP M Bs A k i ρ * (jumpJ M Bs A k i ρ y - jumpB M J Bs A k i ρ y)) +
        ∑ i ∈ J, ∑ ρ ∈ (Bs i).powerset,
          (jumpJ M Bs A k i ρ y - jumpB M J Bs A k i ρ y) ^ 2 := by
  unfold sDev
  rw [← sum_sub_distrib, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_sub_distrib, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun ρ _ => ?_
  have h := c37_gen_devP_insert_sub M J Bs A k hp hpb i ρ
  have h' : devP M Bs (insert y A) k i ρ =
      devP M Bs A k i ρ + (jumpJ M Bs A k i ρ y - jumpB M J Bs A k i ρ y) := by linarith
  rw [h']
  ring

/-- Cancellation of `J` between `driftS` and the linear jump term `2 ∑ p_y ⟨d, D_y⟩` (`proof/clocks.md:504`). -/
theorem c37_gen_driftS_add_linear {V : Type*} [DecidableEq V] {ι : Type*}
    (M : SCClock.ClockData V) (J : Finset ι) (Bs : ι → Finset V) (A : Finset V) (k : ℕ) :
    driftS M J Bs A k +
        2 * ∑ y ∈ M.B, rateJ M A k y *
          (∑ i ∈ J, ∑ ρ ∈ (Bs i).powerset,
            devP M Bs A k i ρ * (jumpJ M Bs A k i ρ y - jumpB M J Bs A k i ρ y)) =
      2 * ∑ i ∈ J, ∑ ρ ∈ (Bs i).powerset, ∑ y ∈ M.B,
        devP M Bs A k i ρ * (rateB M J Bs A k y - rateJ M A k y) * jumpB M J Bs A k i ρ y := by
  have hswap : ∑ y ∈ M.B, rateJ M A k y *
        (∑ i ∈ J, ∑ ρ ∈ (Bs i).powerset,
          devP M Bs A k i ρ * (jumpJ M Bs A k i ρ y - jumpB M J Bs A k i ρ y)) =
      ∑ i ∈ J, ∑ ρ ∈ (Bs i).powerset, ∑ y ∈ M.B,
        devP M Bs A k i ρ * (rateJ M A k y * (jumpJ M Bs A k i ρ y - jumpB M J Bs A k i ρ y)) := by
    calc ∑ y ∈ M.B, rateJ M A k y *
            (∑ i ∈ J, ∑ ρ ∈ (Bs i).powerset,
              devP M Bs A k i ρ * (jumpJ M Bs A k i ρ y - jumpB M J Bs A k i ρ y))
        = ∑ y ∈ M.B, ∑ i ∈ J, ∑ ρ ∈ (Bs i).powerset,
            rateJ M A k y * (devP M Bs A k i ρ *
              (jumpJ M Bs A k i ρ y - jumpB M J Bs A k i ρ y)) := by
          refine sum_congr rfl fun y _ => ?_
          rw [mul_sum]
          exact sum_congr rfl fun i _ => by rw [mul_sum]
      _ = ∑ i ∈ J, ∑ y ∈ M.B, ∑ ρ ∈ (Bs i).powerset,
            rateJ M A k y * (devP M Bs A k i ρ *
              (jumpJ M Bs A k i ρ y - jumpB M J Bs A k i ρ y)) := sum_comm
      _ = ∑ i ∈ J, ∑ ρ ∈ (Bs i).powerset, ∑ y ∈ M.B,
            devP M Bs A k i ρ * (rateJ M A k y *
              (jumpJ M Bs A k i ρ y - jumpB M J Bs A k i ρ y)) := by
          refine sum_congr rfl fun i _ => ?_
          rw [sum_comm]
          exact sum_congr rfl fun ρ _ => sum_congr rfl fun y _ => by ring
  unfold driftS
  rw [hswap, ← mul_add, ← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun ρ _ => ?_
  rw [mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun y _ => by ring

/-- Bilinear drift bound `2 ⟨d, J̄(p̄ - p)⟩ ≤ Cbar (1 + Ccmp) S` (`proof/clocks.md:504`). -/
theorem c37_gen_cross_bound {V : Type*} [DecidableEq V] {ι : Type*}
    (M : SCClock.ClockData V) (J : Finset ι) (Bs : ι → Finset V) (A : Finset V) (k : ℕ)
    {Cbar Ccmp : ℝ} (hCbar : 0 ≤ Cbar)
    (hrow : ∀ i ∈ J, ∀ ρ ∈ (Bs i).powerset, ∑ y ∈ M.B, |jumpB M J Bs A k i ρ y| ≤ Cbar)
    (hcol : ∀ y ∈ M.B, ∑ i ∈ J, ∑ ρ ∈ (Bs i).powerset, |jumpB M J Bs A k i ρ y| ≤ Cbar)
    (hcmp : ∑ y ∈ M.B, (rateJ M A k y - rateB M J Bs A k y) ^ 2 ≤ Ccmp * sDev M J Bs A k) :
    2 * ∑ i ∈ J, ∑ ρ ∈ (Bs i).powerset, ∑ y ∈ M.B,
        devP M Bs A k i ρ * (rateB M J Bs A k y - rateJ M A k y) * jumpB M J Bs A k i ρ y ≤
      Cbar * (1 + Ccmp) * sDev M J Bs A k := by
  have hsum1 : ∑ i ∈ J, ∑ ρ ∈ (Bs i).powerset, ∑ y ∈ M.B,
        devP M Bs A k i ρ ^ 2 * |jumpB M J Bs A k i ρ y| ≤ Cbar * sDev M J Bs A k := by
    calc ∑ i ∈ J, ∑ ρ ∈ (Bs i).powerset, ∑ y ∈ M.B,
          devP M Bs A k i ρ ^ 2 * |jumpB M J Bs A k i ρ y|
        = ∑ i ∈ J, ∑ ρ ∈ (Bs i).powerset,
            devP M Bs A k i ρ ^ 2 * ∑ y ∈ M.B, |jumpB M J Bs A k i ρ y| :=
          sum_congr rfl fun i _ => sum_congr rfl fun ρ _ => (mul_sum _ _ _).symm
      _ ≤ ∑ i ∈ J, ∑ ρ ∈ (Bs i).powerset, devP M Bs A k i ρ ^ 2 * Cbar :=
          sum_le_sum fun i hi => sum_le_sum fun ρ hρ =>
            mul_le_mul_of_nonneg_left (hrow i hi ρ hρ) (sq_nonneg _)
      _ = Cbar * sDev M J Bs A k := by
          unfold sDev; rw [mul_sum]
          refine sum_congr rfl fun i _ => ?_
          rw [mul_sum]
          exact sum_congr rfl fun ρ _ => mul_comm _ _
  have hsum2 : ∑ i ∈ J, ∑ ρ ∈ (Bs i).powerset, ∑ y ∈ M.B,
        (rateJ M A k y - rateB M J Bs A k y) ^ 2 * |jumpB M J Bs A k i ρ y| ≤
      Cbar * (Ccmp * sDev M J Bs A k) := by
    have hswap : ∑ i ∈ J, ∑ ρ ∈ (Bs i).powerset, ∑ y ∈ M.B,
          (rateJ M A k y - rateB M J Bs A k y) ^ 2 * |jumpB M J Bs A k i ρ y| =
        ∑ y ∈ M.B, (rateJ M A k y - rateB M J Bs A k y) ^ 2 *
          ∑ i ∈ J, ∑ ρ ∈ (Bs i).powerset, |jumpB M J Bs A k i ρ y| := by
      calc ∑ i ∈ J, ∑ ρ ∈ (Bs i).powerset, ∑ y ∈ M.B,
            (rateJ M A k y - rateB M J Bs A k y) ^ 2 * |jumpB M J Bs A k i ρ y|
          = ∑ i ∈ J, ∑ y ∈ M.B, ∑ ρ ∈ (Bs i).powerset,
              (rateJ M A k y - rateB M J Bs A k y) ^ 2 * |jumpB M J Bs A k i ρ y| :=
            sum_congr rfl fun i _ => sum_comm
        _ = ∑ y ∈ M.B, ∑ i ∈ J, ∑ ρ ∈ (Bs i).powerset,
              (rateJ M A k y - rateB M J Bs A k y) ^ 2 * |jumpB M J Bs A k i ρ y| :=
            sum_comm
        _ = ∑ y ∈ M.B, (rateJ M A k y - rateB M J Bs A k y) ^ 2 *
              ∑ i ∈ J, ∑ ρ ∈ (Bs i).powerset, |jumpB M J Bs A k i ρ y| := by
            refine sum_congr rfl fun y _ => ?_
            rw [mul_sum]
            exact sum_congr rfl fun i _ => (mul_sum _ _ _).symm
    rw [hswap]
    calc ∑ y ∈ M.B, (rateJ M A k y - rateB M J Bs A k y) ^ 2 *
            ∑ i ∈ J, ∑ ρ ∈ (Bs i).powerset, |jumpB M J Bs A k i ρ y|
        ≤ ∑ y ∈ M.B, (rateJ M A k y - rateB M J Bs A k y) ^ 2 * Cbar :=
          sum_le_sum fun y hy => mul_le_mul_of_nonneg_left (hcol y hy) (sq_nonneg _)
      _ = Cbar * ∑ y ∈ M.B, (rateJ M A k y - rateB M J Bs A k y) ^ 2 := by
          rw [mul_sum]; exact sum_congr rfl fun y _ => mul_comm _ _
      _ ≤ Cbar * (Ccmp * sDev M J Bs A k) := mul_le_mul_of_nonneg_left hcmp hCbar
  calc 2 * ∑ i ∈ J, ∑ ρ ∈ (Bs i).powerset, ∑ y ∈ M.B,
          devP M Bs A k i ρ * (rateB M J Bs A k y - rateJ M A k y) * jumpB M J Bs A k i ρ y
      = ∑ i ∈ J, ∑ ρ ∈ (Bs i).powerset, ∑ y ∈ M.B,
          2 * (devP M Bs A k i ρ * (rateB M J Bs A k y - rateJ M A k y) *
            jumpB M J Bs A k i ρ y) := by
        rw [mul_sum]
        exact sum_congr rfl fun i _ => by rw [mul_sum]; exact sum_congr rfl fun ρ _ => mul_sum _ _ _
    _ ≤ ∑ i ∈ J, ∑ ρ ∈ (Bs i).powerset, ∑ y ∈ M.B,
          (devP M Bs A k i ρ ^ 2 + (rateJ M A k y - rateB M J Bs A k y) ^ 2) *
            |jumpB M J Bs A k i ρ y| :=
        sum_le_sum fun i _ => sum_le_sum fun ρ _ => sum_le_sum fun y _ =>
          c37_gen_two_mul_le _ _ _ _
    _ = (∑ i ∈ J, ∑ ρ ∈ (Bs i).powerset, ∑ y ∈ M.B,
            devP M Bs A k i ρ ^ 2 * |jumpB M J Bs A k i ρ y|) +
          (∑ i ∈ J, ∑ ρ ∈ (Bs i).powerset, ∑ y ∈ M.B,
            (rateJ M A k y - rateB M J Bs A k y) ^ 2 * |jumpB M J Bs A k i ρ y|) := by
        simp_rw [add_mul, sum_add_distrib]
    _ ≤ Cbar * sDev M J Bs A k + Cbar * (Ccmp * sDev M J Bs A k) := add_le_add hsum1 hsum2
    _ = Cbar * (1 + Ccmp) * sDev M J Bs A k := by ring

end aux

set_option linter.unusedVariables false in
/-- Frozen node `c37_gen` in round-1 `PlanSig` signature (`SCClkHardNodes.lean:141`, `proof/clocks.md:509`). -/
theorem c37_gen {d : ℕ} (hd : 2 ≤ d) (hsum : SCClkRows.CovSumStmt d)
    (hdesc : SCClkRows.DescMassStmt d)
    (H_rate_lb : _root_.CritFPTAS.SCClkHard.RateLBStmt d)
    (H_rate_cmp : _root_.CritFPTAS.SCClkHard.RateCmpStmt d)
    (H_c38_bar : _root_.CritFPTAS.SCClkHard.C38BarStmt d)
    (H_c38_row : _root_.CritFPTAS.SCClkHard.C38RowStmt d)
    (H_c38_col : _root_.CritFPTAS.SCClkHard.C38ColStmt d)
    (H_c38_hs : _root_.CritFPTAS.SCClkHard.C38HSStmt d) : C37GenStmt d := by
  obtain ⟨c₁, hc₁, hRateLB⟩ := H_rate_lb
  obtain ⟨Ccmp, hCcmp, hRateCmp⟩ := H_rate_cmp
  obtain ⟨Cbar, hCbar, hBar⟩ := H_c38_bar
  obtain ⟨Crow, hCrow, hRow⟩ := H_c38_row
  obtain ⟨Ccol, hCcol, hCol⟩ := H_c38_col
  obtain ⟨Chs, hChs, hHS⟩ := H_c38_hs
  set Kcol : ℝ := Ccol + Cbar
  set Krow : ℝ := Crow + Cbar
  set MΔ : ℝ := 2 * Kcol + Kcol ^ 2
  set CΔsq : ℝ := 8 * Kcol * Krow + 2 * Kcol ^ 2 * Chs
  set A₁ : ℝ := Ccmp / c₁
  set A₂ : ℝ := Cbar * (1 + Ccmp) + Chs
  set A₃ : ℝ := (Ccmp + CΔsq) / (2 * c₁ ^ 2)
  set A₄ : ℝ := (1 + 1 / c₁) * Real.exp MΔ * CΔsq
  set Lval : ℝ := A₁ + A₂ + A₃ + A₄
  set c₀ : ℝ := Real.exp (-Lval)
  have hKcol0 : 0 ≤ Kcol := by positivity
  have hKrow0 : 0 ≤ Krow := by positivity
  have hMΔ0 : 0 ≤ MΔ := by positivity
  have hCΔsq0 : 0 ≤ CΔsq := by positivity
  have hA₁0 : 0 ≤ A₁ := by positivity
  have hA₂0 : 0 ≤ A₂ := by positivity
  have hA₃0 : 0 ≤ A₃ := by positivity
  have hA₄0 : 0 ≤ A₄ := by positivity
  have hL0 : 0 ≤ Lval := by positivity
  have hc₀_pos : 0 < c₀ := Real.exp_pos (-Lval)
  have hc₀_le1 : c₀ ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  refine ⟨c₀, Lval, Lval, hc₀_pos, hL0, rfl, hL0, ?_⟩
  intro V _ _ P t w hw u hu ZZ hZZ ε hε0 hε1 k hk A hA γ hγ0 hγ1
  set l := SCGreen.barePath P w
  set M := hardExp P l u ε
  set J := sepRoots P l
  set Bs := SCClkRows.nbH P l
  have hu_cube : u ∈ cube (SCForest.exX P l) := L.cube_of_isHardLabel hu
  have hM : M.Valid := L.hardExp_valid hd P l hu_cube hε0 hε1.le
  have hZZ0 : 0 ≤ ZZ := L.rowsLe_nonneg hd hZZ
  have hS0 : 0 ≤ sDev M J Bs A k :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  have hγ_pos : 0 < γ := lt_of_lt_of_le hc₀_pos hγ0
  have hbar_all := hBar V P l u hu_cube ε hε0 hε1.le k A hA
  have hcmp_all : ∑ y ∈ hardB P l, (rateJ M A k y - rateB M J Bs A k y) ^ 2 ≤
      Ccmp * sDev M J Bs A k := hRateCmp V P l u ε k A
  have hhs_all : ∑ i ∈ J, ∑ ρ ∈ (Bs i).powerset, ∑ y ∈ hardB P l,
        (jumpJ M Bs A k i ρ y - jumpB M J Bs A k i ρ y) ^ 2 ≤
      Chs * (ZZ + sDev M J Bs A k) := hHS V P l u hu ZZ hZZ ε hε0 hε1 k hk A hA
  set Dmat : V → Finset V → V → ℝ := fun i ρ y =>
    jumpJ M Bs A k i ρ y - jumpB M J Bs A k i ρ y
  set ay : V → ℝ := fun y =>
    ∑ i ∈ J, ∑ ρ ∈ (Bs i).powerset, devP M Bs A k i ρ * Dmat i ρ y
  set qy : V → ℝ := fun y =>
    ∑ i ∈ J, ∑ ρ ∈ (Bs i).powerset, Dmat i ρ y ^ 2
  set ΔS : V → ℝ := fun y => sDev M J Bs (insert y A) k - sDev M J Bs A k
  -- Row and column L1 bounds for `D = J - J̄`.
  have hDrow : ∀ i ∈ J, ∀ ρ ∈ (Bs i).powerset, ∑ y ∈ hardB P l, |Dmat i ρ y| ≤ Krow := by
    intro i hi ρ hρ
    calc ∑ y ∈ hardB P l, |Dmat i ρ y|
        ≤ ∑ y ∈ hardB P l, (|jumpJ M Bs A k i ρ y| + |jumpB M J Bs A k i ρ y|) :=
          sum_le_sum fun y _ => abs_sub _ _
      _ = (∑ y ∈ hardB P l, |jumpJ M Bs A k i ρ y|) +
            (∑ y ∈ hardB P l, |jumpB M J Bs A k i ρ y|) := sum_add_distrib
      _ ≤ Crow + Cbar := add_le_add
          (hRow V P t w hw u hu ε hε0 hε1 k hk A hA i hi ρ hρ)
          (hbar_all.1 i hi ρ hρ)
  have hDcol : ∀ y ∈ hardB P l, ∑ i ∈ J, ∑ ρ ∈ (Bs i).powerset, |Dmat i ρ y| ≤ Kcol := by
    intro y hy
    calc ∑ i ∈ J, ∑ ρ ∈ (Bs i).powerset, |Dmat i ρ y|
        ≤ ∑ i ∈ J, ∑ ρ ∈ (Bs i).powerset,
            (|jumpJ M Bs A k i ρ y| + |jumpB M J Bs A k i ρ y|) :=
          sum_le_sum fun i _ => sum_le_sum fun ρ _ => abs_sub _ _
      _ = (∑ i ∈ J, ∑ ρ ∈ (Bs i).powerset, |jumpJ M Bs A k i ρ y|) +
            (∑ i ∈ J, ∑ ρ ∈ (Bs i).powerset, |jumpB M J Bs A k i ρ y|) := by
          simp_rw [sum_add_distrib]
      _ ≤ Ccol + Cbar := add_le_add
          (hCol V P t w hw u hu ε hε0 hε1 k hk A hA y hy)
          (hbar_all.2 y hy)
  -- Uniform bounds on `|a_y|`, `q_y`, and `|ΔS_y|`.
  have hay_le : ∀ y ∈ hardB P l, |ay y| ≤ Kcol := by
    intro y hy
    calc |ay y|
        ≤ ∑ i ∈ J, |∑ ρ ∈ (Bs i).powerset, devP M Bs A k i ρ * Dmat i ρ y| :=
          abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ J, ∑ ρ ∈ (Bs i).powerset, |devP M Bs A k i ρ * Dmat i ρ y| :=
          sum_le_sum fun i _ => abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ J, ∑ ρ ∈ (Bs i).powerset, |Dmat i ρ y| := by
          refine sum_le_sum fun i _ => sum_le_sum fun ρ _ => ?_
          rw [abs_mul]
          exact mul_le_of_le_one_left (abs_nonneg _) (c37_gen_abs_devP_le_one hM Bs hA.1 k i ρ)
      _ ≤ Kcol := hDcol y hy
  have hqy_le : ∀ y ∈ hardB P l, qy y ≤ Kcol ^ 2 := by
    intro y hy
    have h1 : qy y ≤ (∑ i ∈ J, ∑ ρ ∈ (Bs i).powerset, |Dmat i ρ y|) ^ 2 := by
      have hinner : ∀ i ∈ J, ∑ ρ ∈ (Bs i).powerset, Dmat i ρ y ^ 2 ≤
          (∑ ρ ∈ (Bs i).powerset, |Dmat i ρ y|) ^ 2 := by
        intro i _
        have := Finset.sum_sq_le_sq_sum_of_nonneg (s := (Bs i).powerset)
          (f := fun ρ => |Dmat i ρ y|) (fun _ _ => abs_nonneg _)
        simpa only [sq_abs] using this
      calc qy y
          ≤ ∑ i ∈ J, (∑ ρ ∈ (Bs i).powerset, |Dmat i ρ y|) ^ 2 := sum_le_sum hinner
        _ ≤ (∑ i ∈ J, ∑ ρ ∈ (Bs i).powerset, |Dmat i ρ y|) ^ 2 :=
            Finset.sum_sq_le_sq_sum_of_nonneg (fun _ _ => sum_nonneg fun _ _ => abs_nonneg _)
    exact h1.trans (pow_le_pow_left₀ (sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _)
      (hDcol y hy) 2)
  have hqy_nonneg : ∀ y, 0 ≤ qy y := fun y =>
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  have hΔS_eq : ∀ y ∈ hardB P l, 0 < rateJ M A k y → ΔS y = 2 * ay y + qy y := by
    intro y hy hp
    have hpb : 0 < rateB M J Bs A k y := (hRateLB V P l u hu ε hε0 hε1 k hk A hA y hy).1.mp hp
    exact c37_gen_sDev_insert_sub M J Bs A k hp hpb
  have hΔS_abs : ∀ y ∈ hardB P l, 0 < rateJ M A k y → |ΔS y| ≤ MΔ := by
    intro y hy hp
    rw [hΔS_eq y hy hp]
    calc |2 * ay y + qy y|
        ≤ |2 * ay y| + |qy y| := abs_add_le _ _
      _ = 2 * |ay y| + qy y := by
          rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_of_nonneg (hqy_nonneg y)]
      _ ≤ 2 * Kcol + Kcol ^ 2 := add_le_add (mul_le_mul_of_nonneg_left (hay_le y hy) (by norm_num))
          (hqy_le y hy)
  -- Sum-of-squares bounds for `a_y`, `q_y`, and `ΔS_y`.
  have hsum_ay_sq : ∑ y ∈ hardB P l, ay y ^ 2 ≤ Kcol * Krow * sDev M J Bs A k := by
    let idx := J.sigma (fun i => (Bs i).powerset)
    have hrow' : ∀ a ∈ idx, ∑ y ∈ hardB P l, |Dmat a.1 a.2 y| ≤ Krow := by
      intro a ha
      exact hDrow a.1 (mem_sigma.mp ha).1 a.2 (mem_sigma.mp ha).2
    have hcol' : ∀ y ∈ hardB P l, ∑ a ∈ idx, |Dmat a.1 a.2 y| ≤ Kcol := by
      intro y hy
      rw [sum_sigma]
      exact hDcol y hy
    have hschur := c37_gen_schur_col_sq idx (hardB P l)
      (fun a => devP M Bs A k a.1 a.2) (fun a y => Dmat a.1 a.2 y) hKcol0 hrow' hcol'
    have hL : ∑ y ∈ hardB P l, (∑ a ∈ idx, devP M Bs A k a.1 a.2 * Dmat a.1 a.2 y) ^ 2 =
        ∑ y ∈ hardB P l, ay y ^ 2 := by
      refine sum_congr rfl fun y _ => ?_
      rw [sum_sigma]
    have hR : ∑ a ∈ idx, devP M Bs A k a.1 a.2 ^ 2 = sDev M J Bs A k := by
      rw [sum_sigma]; rfl
    rw [hL, hR] at hschur
    exact hschur
  have hsum_qy : ∑ y ∈ hardB P l, qy y ≤ Chs * (ZZ + sDev M J Bs A k) := by
    have hswap : ∑ y ∈ hardB P l, qy y =
        ∑ i ∈ J, ∑ ρ ∈ (Bs i).powerset, ∑ y ∈ hardB P l, Dmat i ρ y ^ 2 := by
      unfold qy
      rw [sum_comm]
      exact sum_congr rfl fun i _ => sum_comm
    rw [hswap]
    exact hhs_all
  have hsum_qy_sq : ∑ y ∈ hardB P l, qy y ^ 2 ≤ Kcol ^ 2 * Chs * (ZZ + sDev M J Bs A k) := by
    calc ∑ y ∈ hardB P l, qy y ^ 2
        ≤ ∑ y ∈ hardB P l, Kcol ^ 2 * qy y := sum_le_sum fun y hy => by
          rw [sq]
          exact mul_le_mul_of_nonneg_right (hqy_le y hy) (hqy_nonneg y)
      _ = Kcol ^ 2 * ∑ y ∈ hardB P l, qy y := by rw [← mul_sum]
      _ ≤ Kcol ^ 2 * (Chs * (ZZ + sDev M J Bs A k)) :=
          mul_le_mul_of_nonneg_left hsum_qy (sq_nonneg Kcol)
      _ = Kcol ^ 2 * Chs * (ZZ + sDev M J Bs A k) := by ring
  have hsum_ΔS_sq : ∑ y ∈ hardB P l, (if 0 < rateJ M A k y then ΔS y ^ 2 else 0) ≤
      CΔsq * (ZZ + sDev M J Bs A k) := by
    have hpt : ∀ y ∈ hardB P l,
        (if 0 < rateJ M A k y then ΔS y ^ 2 else 0) ≤ 8 * ay y ^ 2 + 2 * qy y ^ 2 := by
      intro y hy
      split_ifs with hp
      · rw [hΔS_eq y hy hp]
        exact c37_gen_sq_two_add_le (ay y) (qy y)
      · positivity
    have hSle : 8 * (Kcol * Krow * sDev M J Bs A k) ≤
        8 * (Kcol * Krow * (ZZ + sDev M J Bs A k)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
        (by norm_num)
    calc ∑ y ∈ hardB P l, (if 0 < rateJ M A k y then ΔS y ^ 2 else 0)
        ≤ ∑ y ∈ hardB P l, (8 * ay y ^ 2 + 2 * qy y ^ 2) := sum_le_sum hpt
      _ = 8 * (∑ y ∈ hardB P l, ay y ^ 2) + 2 * (∑ y ∈ hardB P l, qy y ^ 2) := by
          rw [sum_add_distrib, ← mul_sum, ← mul_sum]
      _ ≤ 8 * (Kcol * Krow * sDev M J Bs A k) +
            2 * (Kcol ^ 2 * Chs * (ZZ + sDev M J Bs A k)) :=
          add_le_add (mul_le_mul_of_nonneg_left hsum_ay_sq (by norm_num))
            (mul_le_mul_of_nonneg_left hsum_qy_sq (by norm_num))
      _ ≤ 8 * (Kcol * Krow * (ZZ + sDev M J Bs A k)) +
            2 * (Kcol ^ 2 * Chs * (ZZ + sDev M J Bs A k)) :=
          add_le_add_left hSle _
      _ = CΔsq * (ZZ + sDev M J Bs A k) := by ring
  -- Split `genC37` into Parts 1–4 plus `-Lval γ S`.
  set Ry : V → ℝ := fun y =>
    if 0 < rateJ M A k y then
      rateJ M A k y * (rateJ M A k y / rateB M J Bs A k y) ^ c₀ - rateJ M A k y -
        c₀ * (rateJ M A k y - rateB M J Bs A k y)
    else 0
  set Ly : V → ℝ := fun y => if 0 < rateJ M A k y then γ * rateJ M A k y * ΔS y else 0
  set Xy : V → ℝ := fun y =>
    if 0 < rateJ M A k y then
      γ * rateJ M A k y * ((rateJ M A k y / rateB M J Bs A k y) ^ c₀ - 1) * ΔS y
    else 0
  set Ey : V → ℝ := fun y =>
    if 0 < rateJ M A k y then
      rateJ M A k y * (rateJ M A k y / rateB M J Bs A k y) ^ c₀ *
        (Real.exp (γ * ΔS y) - 1 - γ * ΔS y)
    else 0
  have hgen_decomp :
      genC37 M J Bs c₀ Lval γ A k =
        (∑ y ∈ hardB P l, Ry y) +
          (γ * driftS M J Bs A k + ∑ y ∈ hardB P l, Ly y) +
          (∑ y ∈ hardB P l, Xy y) +
          (∑ y ∈ hardB P l, Ey y) -
          Lval * γ * sDev M J Bs A k := by
    have hsum_eq :
        ∑ y ∈ M.B, ((if 0 < rateJ M A k y then
              rateJ M A k y * (rateJ M A k y / rateB M J Bs A k y) ^ c₀ *
                Real.exp (γ * ΔS y)
            else 0) - rateJ M A k y - c₀ * (rateJ M A k y - rateB M J Bs A k y)) =
          (∑ y ∈ hardB P l, Ry y) + (∑ y ∈ hardB P l, Ly y) +
            (∑ y ∈ hardB P l, Xy y) + (∑ y ∈ hardB P l, Ey y) := by
      change ∑ y ∈ hardB P l, _ = _
      rw [← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
      refine sum_congr rfl fun y hy => ?_
      by_cases hp : 0 < rateJ M A k y
      · simp only [Ry, Ly, Xy, Ey, if_pos hp]
        ring
      · have hrates := c37_gen_rates_mem_Icc P l hM hA.1 k hy
        have hlb := (hRateLB V P l u hu ε hε0 hε1 k hk A hA y hy).1
        have hp0 : rateJ M A k y = 0 := le_antisymm (not_lt.mp hp) hrates.1.1
        have hpb0 : rateB M J Bs A k y = 0 :=
          le_antisymm (not_lt.mp (mt hlb.mpr hp)) hrates.2.1
        simp only [Ry, Ly, Xy, Ey, if_neg hp]
        rw [hp0, hpb0]
        ring
    unfold genC37
    change (∑ y ∈ M.B, _) + γ * driftS M J Bs A k - Lval * γ * sDev M J Bs A k = _
    rw [hsum_eq]
    ring
  -- Part 1: Rényi / likelihood remainder `≤ A₁ γ (ZZ + S)`.
  have hPart1 : ∑ y ∈ hardB P l, Ry y ≤ A₁ * γ * (ZZ + sDev M J Bs A k) := by
    have hpt : ∀ y ∈ hardB P l, Ry y ≤ (c₀ / c₁) * (rateJ M A k y - rateB M J Bs A k y) ^ 2 := by
      intro y hy
      by_cases hp : 0 < rateJ M A k y
      · simp only [Ry, if_pos hp]
        have hpb := ((hRateLB V P l u hu ε hε0 hε1 k hk A hA y hy).2 hp).2
        exact c37_gen_renyi_term_le hc₁ hpb hp.le hc₀_pos.le hc₀_le1
      · simp only [Ry, if_neg hp]
        exact mul_nonneg (div_nonneg hc₀_pos.le hc₁.le) (sq_nonneg _)
    calc ∑ y ∈ hardB P l, Ry y
        ≤ ∑ y ∈ hardB P l, (c₀ / c₁) * (rateJ M A k y - rateB M J Bs A k y) ^ 2 := sum_le_sum hpt
      _ = (c₀ / c₁) * ∑ y ∈ hardB P l, (rateJ M A k y - rateB M J Bs A k y) ^ 2 := by rw [← mul_sum]
      _ ≤ (c₀ / c₁) * (Ccmp * sDev M J Bs A k) :=
          mul_le_mul_of_nonneg_left hcmp_all (div_nonneg hc₀_pos.le hc₁.le)
      _ = A₁ * c₀ * sDev M J Bs A k := by ring
      _ ≤ A₁ * γ * (ZZ + sDev M J Bs A k) := by
          have h1 : A₁ * c₀ * sDev M J Bs A k ≤ A₁ * γ * sDev M J Bs A k :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hγ0 hA₁0) hS0
          have h2 : A₁ * γ * sDev M J Bs A k ≤ A₁ * γ * (ZZ + sDev M J Bs A k) :=
            mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hA₁0 hγ_pos.le)
          exact h1.trans h2
  -- Part 2: `γ * driftS + ∑ L_y ≤ A₂ γ (ZZ + S)`.
  have hPart2 : γ * driftS M J Bs A k + ∑ y ∈ hardB P l, Ly y ≤
      A₂ * γ * (ZZ + sDev M J Bs A k) := by
    have hLy_eq : ∑ y ∈ hardB P l, Ly y =
        γ * (2 * ∑ y ∈ hardB P l, rateJ M A k y * ay y +
          ∑ y ∈ hardB P l, if 0 < rateJ M A k y then rateJ M A k y * qy y else 0) := by
      rw [mul_add, mul_sum, mul_sum, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun y hy => ?_
      by_cases hp : 0 < rateJ M A k y
      · simp only [Ly, if_pos hp, hΔS_eq y hy hp]; ring
      · have hp0 : rateJ M A k y = 0 :=
          le_antisymm (not_lt.mp hp) (c37_gen_rates_mem_Icc P l hM hA.1 k hy).1.1
        simp only [Ly, if_neg hp]
        rw [hp0]
        ring
    have hlin_cancel :
        driftS M J Bs A k + 2 * ∑ y ∈ hardB P l, rateJ M A k y * ay y =
          2 * ∑ i ∈ J, ∑ ρ ∈ (Bs i).powerset, ∑ y ∈ hardB P l,
            devP M Bs A k i ρ * (rateB M J Bs A k y - rateJ M A k y) *
              jumpB M J Bs A k i ρ y :=
      c37_gen_driftS_add_linear M J Bs A k
    have hcross :
        2 * ∑ i ∈ J, ∑ ρ ∈ (Bs i).powerset, ∑ y ∈ hardB P l,
            devP M Bs A k i ρ * (rateB M J Bs A k y - rateJ M A k y) *
              jumpB M J Bs A k i ρ y ≤
          Cbar * (1 + Ccmp) * sDev M J Bs A k :=
      c37_gen_cross_bound M J Bs A k hCbar hbar_all.1 hbar_all.2 hcmp_all
    have hq_part : ∑ y ∈ hardB P l, (if 0 < rateJ M A k y then rateJ M A k y * qy y else 0) ≤
        Chs * (ZZ + sDev M J Bs A k) := by
      calc ∑ y ∈ hardB P l, (if 0 < rateJ M A k y then rateJ M A k y * qy y else 0)
          ≤ ∑ y ∈ hardB P l, qy y := sum_le_sum fun y hy => by
            split_ifs
            · exact mul_le_of_le_one_left (hqy_nonneg y)
                (c37_gen_rates_mem_Icc P l hM hA.1 k hy).1.2
            · exact hqy_nonneg y
        _ ≤ Chs * (ZZ + sDev M J Bs A k) := hsum_qy
    have hinner :
        driftS M J Bs A k +
          (2 * ∑ y ∈ hardB P l, rateJ M A k y * ay y +
            ∑ y ∈ hardB P l, if 0 < rateJ M A k y then rateJ M A k y * qy y else 0) ≤
          A₂ * (ZZ + sDev M J Bs A k) := by
      have h1 : Cbar * (1 + Ccmp) * sDev M J Bs A k ≤
          Cbar * (1 + Ccmp) * (ZZ + sDev M J Bs A k) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      calc driftS M J Bs A k +
              (2 * ∑ y ∈ hardB P l, rateJ M A k y * ay y +
                ∑ y ∈ hardB P l, if 0 < rateJ M A k y then rateJ M A k y * qy y else 0)
          = (driftS M J Bs A k + 2 * ∑ y ∈ hardB P l, rateJ M A k y * ay y) +
              ∑ y ∈ hardB P l, if 0 < rateJ M A k y then rateJ M A k y * qy y else 0 := by ring
        _ ≤ Cbar * (1 + Ccmp) * (ZZ + sDev M J Bs A k) + Chs * (ZZ + sDev M J Bs A k) := by
            rw [hlin_cancel]; exact add_le_add (hcross.trans h1) hq_part
        _ = A₂ * (ZZ + sDev M J Bs A k) := by ring
    rw [hLy_eq, ← mul_add]
    calc γ * (driftS M J Bs A k +
            (2 * ∑ y ∈ hardB P l, rateJ M A k y * ay y +
              ∑ y ∈ hardB P l, if 0 < rateJ M A k y then rateJ M A k y * qy y else 0))
        ≤ γ * (A₂ * (ZZ + sDev M J Bs A k)) := mul_le_mul_of_nonneg_left hinner hγ_pos.le
      _ = A₂ * γ * (ZZ + sDev M J Bs A k) := by ring
  -- Part 3: cross term `∑ X_y ≤ A₃ γ (ZZ + S)`.
  have hPart3 : ∑ y ∈ hardB P l, Xy y ≤ A₃ * γ * (ZZ + sDev M J Bs A k) := by
    have hpt : ∀ y ∈ hardB P l,
        Xy y ≤ γ * (1 / (2 * c₁ ^ 2)) *
          ((rateJ M A k y - rateB M J Bs A k y) ^ 2 +
            (if 0 < rateJ M A k y then ΔS y ^ 2 else 0)) := by
      intro y hy
      by_cases hp : 0 < rateJ M A k y
      · simp only [Xy, if_pos hp]
        have hrates := c37_gen_rates_mem_Icc P l hM hA.1 k hy
        have hlb := (hRateLB V P l u hu ε hε0 hε1 k hk A hA y hy).2 hp
        exact c37_gen_part3_pt hc₁ hp hrates.1.2 hrates.2.2 hlb.1 hlb.2 hc₀_pos.le hc₀_le1 hγ_pos
      · simp only [Xy, if_neg hp]
        exact mul_nonneg (by positivity) (add_nonneg (sq_nonneg _) le_rfl)
    calc ∑ y ∈ hardB P l, Xy y
        ≤ ∑ y ∈ hardB P l, γ * (1 / (2 * c₁ ^ 2)) *
            ((rateJ M A k y - rateB M J Bs A k y) ^ 2 +
              (if 0 < rateJ M A k y then ΔS y ^ 2 else 0)) := sum_le_sum hpt
      _ = γ * (1 / (2 * c₁ ^ 2)) *
            ((∑ y ∈ hardB P l, (rateJ M A k y - rateB M J Bs A k y) ^ 2) +
              (∑ y ∈ hardB P l, if 0 < rateJ M A k y then ΔS y ^ 2 else 0)) := by
          rw [← mul_sum, sum_add_distrib]
      _ ≤ γ * (1 / (2 * c₁ ^ 2)) *
            (Ccmp * (ZZ + sDev M J Bs A k) + CΔsq * (ZZ + sDev M J Bs A k)) := by
          refine mul_le_mul_of_nonneg_left (add_le_add ?_ hsum_ΔS_sq) (by positivity)
          exact hcmp_all.trans (mul_le_mul_of_nonneg_left (by linarith) hCcmp)
      _ = A₃ * γ * (ZZ + sDev M J Bs A k) := by ring
  -- Part 4: exponential quadratic remainder `∑ E_y ≤ A₄ γ (ZZ + S)`.
  have hPart4 : ∑ y ∈ hardB P l, Ey y ≤ A₄ * γ * (ZZ + sDev M J Bs A k) := by
    have hpt : ∀ y ∈ hardB P l,
        Ey y ≤ (1 + 1 / c₁) * Real.exp MΔ * γ *
          (if 0 < rateJ M A k y then ΔS y ^ 2 else 0) := by
      intro y hy
      by_cases hp : 0 < rateJ M A k y
      · simp only [Ey, if_pos hp]
        have hrates := c37_gen_rates_mem_Icc P l hM hA.1 k hy
        have hlb := (hRateLB V P l u hu ε hε0 hε1 k hk A hA y hy).2 hp
        exact c37_gen_part4_pt hc₁ hp hrates.1.2 hlb.2 hc₀_pos.le hc₀_le1 hγ_pos hγ1 hMΔ0
          (hΔS_abs y hy hp)
      · simp only [Ey, if_neg hp, mul_zero, le_rfl]
    calc ∑ y ∈ hardB P l, Ey y
        ≤ ∑ y ∈ hardB P l, (1 + 1 / c₁) * Real.exp MΔ * γ *
            (if 0 < rateJ M A k y then ΔS y ^ 2 else 0) := sum_le_sum hpt
      _ = (1 + 1 / c₁) * Real.exp MΔ * γ *
            ∑ y ∈ hardB P l, (if 0 < rateJ M A k y then ΔS y ^ 2 else 0) := by rw [← mul_sum]
      _ ≤ (1 + 1 / c₁) * Real.exp MΔ * γ * (CΔsq * (ZZ + sDev M J Bs A k)) :=
          mul_le_mul_of_nonneg_left hsum_ΔS_sq (by positivity)
      _ = A₄ * γ * (ZZ + sDev M J Bs A k) := by ring
  -- Combine Parts 1–4 with `-Lval γ S`.
  have hcomb : genC37 M J Bs c₀ Lval γ A k ≤ Lval * γ * ZZ := by
    rw [hgen_decomp]
    have hsum4 :
        (∑ y ∈ hardB P l, Ry y) +
          (γ * driftS M J Bs A k + ∑ y ∈ hardB P l, Ly y) +
          (∑ y ∈ hardB P l, Xy y) +
          (∑ y ∈ hardB P l, Ey y) ≤
        Lval * γ * (ZZ + sDev M J Bs A k) := by
      have : Lval * γ * (ZZ + sDev M J Bs A k) =
          A₁ * γ * (ZZ + sDev M J Bs A k) + A₂ * γ * (ZZ + sDev M J Bs A k) +
            A₃ * γ * (ZZ + sDev M J Bs A k) + A₄ * γ * (ZZ + sDev M J Bs A k) := by ring
      linarith
    linarith
  calc genC37 M J Bs c₀ Lval γ A k
      ≤ Lval * γ * ZZ := hcomb
    _ ≤ Lval * 1 * ZZ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hγ1 hL0) hZZ0
    _ = Lval * ZZ := by ring

end N

set_option linter.unusedVariables false in
/-- Frozen node `c37_gen` in the skeleton namespace (`SCClkHardNodes.lean:141`). -/
theorem c37_gen_proof {d : ℕ} (hd : 2 ≤ d) (hsum : SCClkRows.CovSumStmt d)
    (hdesc : SCClkRows.DescMassStmt d)
    (H_rate_lb : _root_.CritFPTAS.SCClkHard.RateLBStmt d)
    (H_rate_cmp : _root_.CritFPTAS.SCClkHard.RateCmpStmt d)
    (H_c38_bar : _root_.CritFPTAS.SCClkHard.C38BarStmt d)
    (H_c38_row : _root_.CritFPTAS.SCClkHard.C38RowStmt d)
    (H_c38_col : _root_.CritFPTAS.SCClkHard.C38ColStmt d)
    (H_c38_hs : _root_.CritFPTAS.SCClkHard.C38HSStmt d) : C37GenStmt d :=
  N.c37_gen hd hsum hdesc H_rate_lb H_rate_cmp H_c38_bar H_c38_row H_c38_col H_c38_hs

end SCClkHard
end CritFPTAS
