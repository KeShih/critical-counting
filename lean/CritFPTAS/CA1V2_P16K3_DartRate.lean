import CritFPTAS.CA1V2_P16K3_DartRows

/-! Absorb the polynomial for the single genuine pair in the two
column prices. This leaves three geometric series in the cost indices,
two in the key lengths, and one in the number of unpinned rows. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.Arrow
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words P16 altAgy altAgy.W2
open P16K.P2cx P16K2Skeptic.DartCX
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

theorem poly_slack {d : ℕ} (hd : 2 ≤ d) (r s : ℕ) :
    (1 + (r : ℝ) + s) ^ 2 * (slack d ^ r * slack d ^ s) ≤
      (1 - decay d)⁻¹ ^ 2 * (decay d ^ r * decay d ^ s) := by
  have hl := decay_lt hd
  have hp := decay_pos d
  have hh : (1 + (r : ℝ) + s) * decay d ^ (r+s) ≤ (1 - decay d)⁻¹ := by
    rw [← one_div,le_div_iff₀ (by linarith : 0 < 1 - decay d),mul_comm]
    exact poly_decay hd r s
  have h4 := pow_le_pow_of_le_one (pow_nonneg hp.le (r+s))
    (pow_le_one₀ hp.le hl.le) (show 1 ≤ 4 by decide)
  rw [pow_one] at h4
  rw [← pow_add,← pow_add,← decay_pow,pow_right_comm]
  refine le_trans ?_ (mul_le_mul (pow_le_pow_left₀ (by positivity) hh 2) h4
    (by positivity) (sq_nonneg _))
  exact le_of_eq (by ring)

theorem cycle_rate {C H τ : ℝ} (hc : 0 ≤ C) (hh : 0 ≤ H)
    (ht : 0 ≤ τ) (ht' : τ < 1) (hcap : C * H ≤ τ ^ 4) (k : ℕ) :
    Real.sqrt (C ^ k * H ^ k) * Real.sqrt (C ^ (k-1) * H ^ (k-1)) ≤ (τ ^ k) ^ 2 := by
  have h (j : ℕ) : Real.sqrt (C ^ j * H ^ j) ≤ (τ ^ j) ^ 2 := by
    rw [← mul_pow,Real.sqrt_le_iff]
    refine ⟨sq_nonneg _,(pow_le_pow_left₀ (mul_nonneg hc hh) hcap j).trans_eq ?_⟩
    rw [pow_right_comm]
    ring
  exact (mul_le_of_le_one_right (Real.sqrt_nonneg _)
    ((h _).trans (pow_le_one₀ (pow_nonneg ht _) (pow_le_one₀ ht ht'.le)))).trans (h k)

theorem DartLabel.bound_poly {d : ℕ} (hd : 2 ≤ d) (l : DartLabel)
    {c ρ U A B : ℝ} (hU : 0 ≤ U) (hB : 0 ≤ B)
    (ha : A ≤ U ^ 2 * (1 + (l.outLen : ℝ) + l.inLen) ^ 4 *
      Real.exp ((c / 2 - 2 * ρ) * l.total))
    (hb : B ≤ U ^ 2 * (1 + (l.outLen : ℝ) + l.inLen) ^ 4 *
      Real.exp ((c / 2 - 2 * ρ) * l.total)) :
    Real.sqrt (Real.sqrt (inPrice d l.outLen * A * (inPrice d l.inLen * B)) *
      Real.exp (-c * l.total / 2)) ≤
      Real.sqrt (inPrice d 0) * U * (1 - decay d)⁻¹ ^ 2 *
        (Real.exp (-ρ) ^ l.total * (decay d ^ l.outLen * decay d ^ l.inLen)) := by
  let P := (1 + (l.outLen : ℝ) + l.inLen) ^ 2
  have ht : U ^ 2 * (1 + (l.outLen : ℝ) + l.inLen) ^ 4 = (U * P) ^ 2 := by
    unfold P
    ring
  rw [ht] at ha hb
  refine (l.bound (d := d) (mul_nonneg hU (sq_nonneg _)) hB ha hb).trans ?_
  have he := mul_le_mul_of_nonneg_left (poly_slack hd l.outLen l.inLen)
    (show 0 ≤ Real.sqrt (inPrice d 0) * U * Real.exp (-ρ) ^ l.total by positivity)
  exact le_trans (le_of_eq (by ring)) (he.trans_eq (by ring))

theorem DartLabel.total_poly {d N : ℕ} (hd : 2 ≤ d) (S : ℕ → Finset DartLabel)
    (hS : ∀ k ∈ range N, ∀ l ∈ S k, l.outCost + l.inCost ≤ l.total)
    (A B : ℕ → DartLabel → ℝ) {c ρ τ U : ℝ} (hρ : 0 < ρ)
    (hU : 0 ≤ U) (ht : 0 ≤ τ) (ht' : τ < 1)
    (hB : ∀ k ∈ range N, ∀ l ∈ S k, 0 ≤ B k l)
    (ha : ∀ k ∈ range N, ∀ l ∈ S k,
      A k l ≤ (U * τ ^ k) ^ 2 * (1 + (l.outLen : ℝ) + l.inLen) ^ 4 *
        Real.exp ((c / 2 - 2 * ρ) * l.total))
    (hb : ∀ k ∈ range N, ∀ l ∈ S k,
      B k l ≤ (U * τ ^ k) ^ 2 * (1 + (l.outLen : ℝ) + l.inLen) ^ 4 *
        Real.exp ((c / 2 - 2 * ρ) * l.total)) :
    (∑ k ∈ range N, ∑ l ∈ S k,
      Real.sqrt (Real.sqrt (inPrice d l.outLen * A k l * (inPrice d l.inLen * B k l)) *
        Real.exp (-c * l.total / 2))) ^ 2 ≤
      (Real.sqrt (inPrice d 0) * U * (1 - τ)⁻¹ *
        ((1 - Real.exp (-ρ))⁻¹ ^ 3 * (1 - decay d)⁻¹ ^ 4)) ^ 2 := by
  have hq := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hρ)
  have hr := decay_lt hd
  have htau : ∑ k ∈ range N, τ ^ k ≤ (1 - τ)⁻¹ :=
    ((summable_geometric_of_lt_one ht ht').sum_le_tsum (range N)
      (fun _ _ => pow_nonneg ht _)).trans (tsum_geometric_of_lt_one ht ht').le
  refine pow_le_pow_left₀ (sum_nonneg fun _ _ => sum_nonneg fun _ _ => Real.sqrt_nonneg _) ?_ 2
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left htau
    (mul_nonneg (Real.sqrt_nonneg _) hU)) (by positivity))
  rw [mul_sum,sum_mul]
  refine sum_le_sum fun k hk => ?_
  refine (sum_le_sum fun l hl => l.bound_poly hd (mul_nonneg hU (pow_nonneg ht _))
    (hB k hk l hl) (ha k hk l hl) (hb k hk l hl)).trans ?_
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left (DartLabel.geometric (S k) (hS k hk)
    (Real.exp_pos _).le hq (decay_pos _).le hr) (by positivity)).trans_eq ?_
  ring

theorem DartLabel.price {d N : ℕ} (l : DartLabel) (k : ℕ)
    {P z C H τ β c ρ : ℝ} (hp : 0 ≤ P) (hz : 0 ≤ z) (hc : 0 ≤ C) (hh : 0 ≤ H)
    (ht : 0 ≤ τ) (ht' : τ < 1) (hcap : C * H ≤ τ ^ 4)
    (hb : 0 ≤ β) (hgap : 2*β ≤ c/2 - 2*ρ) (hl : l.outCost + l.inCost ≤ l.total)
    (n : ℕ) (hn : n ≤ l.total) :
    P * Real.exp (β * n) * Real.sqrt (C ^ k * H ^ k) *
      (P * Real.exp (β * l.outCost) * (P * Real.exp (β * l.inCost)) *
        (countPrice d N l.outLen l.inLen * z) *
          Real.sqrt (C ^ (k-1) * H ^ (k-1))) ≤
      (Real.sqrt (P ^ 3 * countPrice d N 0 0 * z) * τ ^ k) ^ 2 *
        (1 + (l.outLen : ℝ) + l.inLen) ^ 4 * Real.exp ((c / 2 - 2 * ρ) * l.total) := by
  have hs : (n : ℝ) + l.outCost + l.inCost ≤ 2 * l.total := by
    exact_mod_cast (show n + l.outCost + l.inCost ≤ 2 * l.total by omega)
  have he : Real.exp (β*n) * Real.exp (β*l.outCost) * Real.exp (β*l.inCost) ≤
      Real.exp ((c / 2 - 2 * ρ) * l.total) := by
    rw [← Real.exp_add,← Real.exp_add,← mul_add,← mul_add,Real.exp_le_exp]
    refine (mul_le_mul_of_nonneg_left hs hb).trans ?_
    rw [← mul_assoc,mul_comm β]
    exact mul_le_mul_of_nonneg_right hgap (Nat.cast_nonneg _)
  have ht₁ := cycle_rate hc hh ht ht' hcap k
  have hn0 := countPrice_nn d N 0 0
  have hx := mul_le_mul_of_nonneg_left (mul_le_mul he ht₁ (by positivity) (Real.exp_pos _).le)
    (show 0 ≤ P ^ 3 * countPrice d N l.outLen l.inLen * z from
      mul_nonneg (mul_nonneg (by positivity) (countPrice_nn _ _ _ _)) hz)
  rw [mul_pow (Real.sqrt _),Real.sq_sqrt (by positivity)]
  refine le_trans (le_of_eq ?_) (hx.trans_eq ?_)
  · ring
  unfold countPrice
  push_cast
  ring

/-- The factor multiplying the path geometry. -/
def dartRate (d N : ℕ) (P τ ρ : ℝ) :=
  inPrice d 0 * P ^ 3 * countPrice d N 0 0 *
    ((1 - τ)⁻¹ * ((1 - Real.exp (-ρ))⁻¹ ^ 3 * (1 - decay d)⁻¹ ^ 4)) ^ 2

end CritFPTAS.CA1V2J.P16.P16K3.Arrow
end
