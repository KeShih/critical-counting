import CritFPTAS.WalksLowerC
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Summation estimates and the choice of `D₀` (proof of `lem:lowerflow`)
-/

namespace CritFPTAS
namespace Walks

open Finset Filter

lemma sum_pow_le_of_ge {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) (T : Finset ℕ) (m : ℕ)
    (hT : ∀ k ∈ T, m ≤ k) : ∑ k ∈ T, x ^ k ≤ x ^ m / (1 - x) := by
  have hinj : Set.InjOn (fun k => k - m) (T : Set ℕ) := by
    intro k hk k' hk' h; have := hT k hk; have := hT k' hk'; simp only at h; omega
  calc ∑ k ∈ T, x ^ k = ∑ k ∈ T, x ^ m * x ^ (k - m) :=
        Finset.sum_congr rfl fun k hk => by rw [← pow_add]; congr 1; have := hT k hk; omega
    _ = x ^ m * ∑ j ∈ T.image (fun k => k - m), x ^ j := by
        rw [Finset.mul_sum, Finset.sum_image hinj]
    _ ≤ x ^ m * (1 - x)⁻¹ := by
        gcongr
        exact sum_le_hasSum _ (fun j _ => pow_nonneg hx0 j) (hasSum_geometric_of_lt_one hx0 hx1)
    _ = x ^ m / (1 - x) := by rw [div_eq_mul_inv]

/-- `Σ_{k ∈ S, k > α} e^{1-k} ≤ 2 e^{-α}`. -/
lemma sum_exp_tail (S : Finset ℕ) (α : ℕ) :
    ∑ k ∈ S, (if α < k then Real.exp (1 - k) else 0) ≤ 2 * Real.exp (-α) := by
  set x := Real.exp (-1)
  have hx0 : 0 ≤ x := (Real.exp_pos _).le
  have hx1 : x < 1 := by
    simp only [x]; rw [← Real.exp_zero]; exact Real.exp_lt_exp.2 (by norm_num)
  have hxk : ∀ k : ℕ, Real.exp (1 - k) = Real.exp 1 * x ^ k := by
    intro k; simp only [x]; rw [← Real.exp_nat_mul, ← Real.exp_add]; ring_nf
  rw [← Finset.sum_filter]
  simp only [hxk, ← Finset.mul_sum]
  have h1 := sum_pow_le_of_ge hx0 hx1 (S.filter (fun k => α < k)) (α + 1)
    (fun k hk => (Finset.mem_filter.1 hk).2)
  have hxa : x ^ (α + 1) = Real.exp (-α) * x := by
    simp only [x]; rw [← Real.exp_nat_mul, ← Real.exp_add]; push_cast; ring_nf
  have hex : Real.exp 1 * x = 1 := by simp only [x]; rw [← Real.exp_add]; simp
  have hden : 1 / 2 ≤ 1 - x := by
    have : x ≤ 1 / 2 := by
      simp only [x]
      have := Real.add_one_le_exp 1
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]; linarith
    linarith
  calc Real.exp 1 * ∑ k ∈ S.filter (fun k => α < k), x ^ k
      ≤ Real.exp 1 * (x ^ (α + 1) / (1 - x)) := by gcongr
    _ = Real.exp (-α) / (1 - x) := by
        rw [hxa, mul_div_assoc', show Real.exp 1 * (Real.exp (-α) * x) =
          Real.exp (-α) * (Real.exp 1 * x) by ring, hex, mul_one]
    _ ≤ Real.exp (-α) / (1 / 2) := by gcongr
    _ = 2 * Real.exp (-α) := by ring

/-- `x e^{-x} ≤ e^{-x/2}` for `x ≥ 0`. -/
lemma mul_exp_neg_le {x : ℝ} (hx : 0 ≤ x) : x * Real.exp (-x) ≤ Real.exp (-(x / 2)) := by
  have hq := Real.quadratic_le_exp_of_nonneg (x := x / 2) (by linarith)
  have h1 : x ≤ Real.exp (x / 2) := by nlinarith [sq_nonneg (x / 2 - 1)]
  have : Real.exp (-x) = Real.exp (-(x / 2)) * Real.exp (-(x / 2)) := by
    rw [← Real.exp_add]; ring_nf
  rw [this, ← mul_assoc]
  have h2 : x * Real.exp (-(x / 2)) ≤ 1 := by
    calc x * Real.exp (-(x / 2)) ≤ Real.exp (x / 2) * Real.exp (-(x / 2)) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add]; simp
  nlinarith [Real.exp_pos (-(x / 2))]

/-- `Σ_{k ∈ S} 2^k e^{1 - 2^k} ≤ 12`. -/
lemma sum_two_pow_exp (S : Finset ℕ) :
    ∑ k ∈ S, (2 : ℝ) ^ k * Real.exp (1 - 2 ^ k) ≤ 12 := by
  set x := Real.exp (-(1 / 2))
  have hx0 : 0 ≤ x := (Real.exp_pos _).le
  have hx23 : x ≤ 2 / 3 := by
    simp only [x]
    have := Real.quadratic_le_exp_of_nonneg (x := 1 / 2) (by norm_num)
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]; linarith
  have hpt : ∀ k : ℕ, (2 : ℝ) ^ k * Real.exp (1 - 2 ^ k) ≤ Real.exp 1 * x ^ k := by
    intro k
    have h1 := mul_exp_neg_le (x := (2 : ℝ) ^ k) (by positivity)
    have hk : (k : ℝ) ≤ 2 ^ k := by exact_mod_cast (Nat.lt_two_pow_self).le
    have h2 : Real.exp (-((2 : ℝ) ^ k / 2)) ≤ x ^ k := by
      simp only [x]; rw [← Real.exp_nat_mul]; apply Real.exp_le_exp.2; linarith
    rw [show (1 : ℝ) - 2 ^ k = 1 + -(2 ^ k) by ring, Real.exp_add, mul_comm (Real.exp 1),
      ← mul_assoc]
    nlinarith [Real.exp_pos 1]
  refine (Finset.sum_le_sum fun k _ => hpt k).trans ?_
  rw [← Finset.mul_sum]
  have h := sum_pow_le_of_ge hx0 (by linarith) S 0 (fun _ _ => Nat.zero_le _)
  rw [pow_zero] at h
  have he : Real.exp 1 ≤ 4 := by
    have h1 := Real.add_one_le_exp (-(1 / 2))
    have h2 : Real.exp 1 = (Real.exp (-(1 / 2)))⁻¹ ^ 2 := by
      rw [← Real.exp_neg, ← Real.exp_nat_mul]; norm_num
    rw [h2]
    have h3 : (Real.exp (-(1 / 2)))⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ (Real.exp_pos _) (by norm_num)]; linarith
    nlinarith [inv_pos.2 (Real.exp_pos (-(1 / 2)))]
  have h3 : 1 / (1 - x) ≤ 3 := by rw [div_le_iff₀ (by linarith)]; linarith
  calc Real.exp 1 * ∑ k ∈ S, x ^ k ≤ 4 * 3 := mul_le_mul he (h.trans h3)
        (Finset.sum_nonneg fun _ _ => pow_nonneg hx0 _) (by norm_num)
    _ = 12 := by norm_num

/-- Polynomial bound for the (T3) error: `evenErr d (j-1) ≤ C_d j² b^j` (`j ≥ 1`, `b = 1/d`). -/
lemma evenErr_le (hd : 2 ≤ d) {j : ℕ} (hj : 1 ≤ j) :
    evenErr d (j - 1) ≤ (d : ℝ) * (1 + 24 * (1 + 1 / (d : ℝ)) * d) * (j : ℝ) ^ 2 *
      (1 / (d : ℝ)) ^ j := by
  set b : ℝ := 1 / d with hb
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hb0 : 0 < b := by positivity
  have hb1 : b ≤ 1 := by rw [hb, div_le_one (by linarith)]; linarith
  have hbd : b * d = 1 := by rw [hb]; field_simp
  have hsq : Real.sqrt b ^ (2 * (j - 1)) = b ^ (j - 1) := by
    rw [pow_mul, Real.sq_sqrt hb0.le]
  have hj2 : ((2 * (j - 1) + 2 : ℕ) : ℝ) = 2 * j := by
    rw [show 2 * (j - 1) + 2 = 2 * j by omega]; push_cast; ring
  have hpow : ∀ m, b ^ (m + 1) = b * b ^ m := fun m => by rw [pow_succ']
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hj
  simp only [show 1 + i - 1 = i by omega] at hsq hj2 ⊢
  unfold evenErr
  rw [← hb, hj2, hsq]
  have h1 : b ^ (2 * i + 1) ≤ b ^ (1 + i) := pow_le_pow_of_le_one hb0.le hb1 (by omega)
  have hi1 : (1 : ℝ) ≤ ((1 + i : ℕ) : ℝ) := by exact_mod_cast hj
  have hbi : b ^ (1 + i) = b * b ^ i := by rw [add_comm, pow_succ, mul_comm]
  have hbi0 : 0 ≤ b ^ i := pow_nonneg hb0.le i
  have hdb : (d : ℝ) * b ^ (1 + i) = b ^ i := by rw [hbi, ← mul_assoc, mul_comm (d : ℝ), hbd, one_mul]
  have e2 : 6 * (1 + b) / b * (2 * ((1 + i : ℕ) : ℝ)) ^ 2 * b ^ i =
      (d : ℝ) * (24 * (1 + b) * d) * ((1 + i : ℕ) : ℝ) ^ 2 * b ^ (1 + i) := by
    rw [hbi]; field_simp; rw [hb]; field_simp; ring
  rw [e2]
  have e1 : b ^ (2 * i + 1) ≤ (d : ℝ) * ((1 + i : ℕ) : ℝ) ^ 2 * b ^ (1 + i) := by
    calc b ^ (2 * i + 1) ≤ b ^ (1 + i) := h1
      _ ≤ (d : ℝ) * ((1 + i : ℕ) : ℝ) ^ 2 * b ^ (1 + i) := by
        have : (1 : ℝ) ≤ (d : ℝ) * ((1 + i : ℕ) : ℝ) ^ 2 := by nlinarith
        nlinarith [pow_nonneg hb0.le (1 + i)]
  nlinarith [e1]

/-- **Choice of `D₀`** (green.tex: "Choose `D₀` to make the supremum sufficiently small"):
for every `η > 0` there is `D₀ ≥ 1` with `evenErr d (j-1) e^{2·2^k} ≤ η` whenever
`j ≥ D₀ 2^k`. -/
lemma exists_D0 (hd : 2 ≤ d) {η : ℝ} (hη : 0 < η) :
    ∃ D₀ : ℕ, 1 ≤ D₀ ∧ ∀ k j : ℕ, rr D₀ k ≤ j → evenErr d (j - 1) * Real.exp (2 * 2 ^ k) ≤ η := by
  set b : ℝ := 1 / d with hb
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hb0 : 0 < b := by positivity
  set Cd : ℝ := (d : ℝ) * (1 + 24 * (1 + 1 / (d : ℝ)) * d) with hCd
  have hCd0 : 0 < Cd := by positivity
  set t := Real.sqrt b
  have ht0 : 0 ≤ t := Real.sqrt_nonneg b
  have ht1 : t < 1 := by
    have hb1 : b < 1 := by rw [hb, div_lt_one (by linarith)]; linarith
    calc t = Real.sqrt b := rfl
      _ < Real.sqrt 1 := Real.sqrt_lt_sqrt hb0.le hb1
      _ = 1 := Real.sqrt_one
  -- eventually `j² t^j ≤ η / Cd`
  have hlim := tendsto_pow_const_mul_const_pow_of_abs_lt_one 2 (by rwa [abs_of_nonneg ht0])
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1
    (hlim.eventually_le_const (u := η / Cd) (by positivity))
  -- `e^{2/D₀} ≤ √d`
  have hsd : 1 < Real.sqrt d := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_lt_sqrt (by norm_num) (by linarith)
  have hL : 0 < Real.log (Real.sqrt d) := Real.log_pos hsd
  set D₁ : ℕ := ⌈2 / Real.log (Real.sqrt d)⌉₊ + 1
  refine ⟨max (max D₁ N) 1, le_max_right _ _, fun k j hkj => ?_⟩
  set D₀ := max (max D₁ N) 1
  have hD₀1 : 1 ≤ D₀ := le_max_right _ _
  have hD₀D₁ : D₁ ≤ D₀ := le_trans (le_max_left _ _) (le_max_left _ _)
  have hD₀N : N ≤ D₀ := le_trans (le_max_right _ _) (le_max_left _ _)
  have hjD : D₀ ≤ j := le_trans (by unfold rr; exact Nat.le_mul_of_pos_right _ (by positivity))
    hkj
  have hj1 : 1 ≤ j := le_trans hD₀1 hjD
  have hD₀pos : (0 : ℝ) < D₀ := by exact_mod_cast hD₀1
  -- e^{2·2^k} ≤ (e^{2/D₀})^j
  have hk : (2 : ℝ) * 2 ^ k ≤ (j : ℝ) * (2 / D₀) := by
    have : ((D₀ * 2 ^ k : ℕ) : ℝ) ≤ j := by exact_mod_cast hkj
    push_cast at this
    rw [mul_div_assoc', le_div_iff₀ hD₀pos]; nlinarith
  have hexp : Real.exp (2 * 2 ^ k) ≤ Real.exp (2 / D₀) ^ j := by
    rw [← Real.exp_nat_mul]; exact Real.exp_le_exp.2 hk
  have h2D : 2 / (D₀ : ℝ) ≤ Real.log (Real.sqrt d) := by
    have hc := Nat.le_ceil (2 / Real.log (Real.sqrt d))
    have : (D₁ : ℝ) ≤ D₀ := by exact_mod_cast hD₀D₁
    have h3 : 2 / Real.log (Real.sqrt d) ≤ D₀ := by
      calc 2 / Real.log (Real.sqrt d) ≤ ⌈2 / Real.log (Real.sqrt d)⌉₊ := hc
        _ ≤ D₁ := by simp only [D₁]; push_cast; linarith
        _ ≤ D₀ := this
    rw [div_le_iff₀ hD₀pos]; rw [div_le_iff₀ hL] at h3; linarith
  have hE : Real.exp (2 / D₀) ≤ Real.sqrt d := by
    rw [← Real.exp_log (by linarith : (0 : ℝ) < Real.sqrt d)]; exact Real.exp_le_exp.2 h2D
  have hbt : b * Real.sqrt d = t := by
    have hsq : (b * Real.sqrt d) ^ 2 = b := by
      rw [mul_pow, Real.sq_sqrt (by linarith), hb]; field_simp
    calc b * Real.sqrt d = Real.sqrt ((b * Real.sqrt d) ^ 2) :=
          (Real.sqrt_sq (by positivity)).symm
      _ = t := by rw [hsq]
  have hjN := hN j (le_trans hD₀N hjD)
  have hbound := evenErr_le hd hj1
  calc evenErr d (j - 1) * Real.exp (2 * 2 ^ k)
      ≤ (Cd * (j : ℝ) ^ 2 * b ^ j) * Real.exp (2 / D₀) ^ j := by
        apply mul_le_mul hbound hexp (Real.exp_pos _).le (by positivity)
    _ = Cd * ((j : ℝ) ^ 2 * (b * Real.exp (2 / D₀)) ^ j) := by rw [mul_pow]; ring
    _ ≤ Cd * ((j : ℝ) ^ 2 * t ^ j) := by
        gcongr
        rw [← hbt]; exact mul_le_mul_of_nonneg_left hE hb0.le
    _ ≤ Cd * (η / Cd) := by gcongr
    _ = η := by field_simp

end Walks
end CritFPTAS
