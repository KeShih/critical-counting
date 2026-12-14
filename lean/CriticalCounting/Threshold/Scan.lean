import CriticalCounting.Threshold.Rotations

/-!
# One scan and one fixed ordering

The positive comparison system supplies the mass identity and the bounds on
the pair weight. The following argument turns these local hypotheses into a
bound that can be summed over the starting positions of a block.
-/

namespace CriticalCounting.Threshold
open Finset
noncomputable section

/-- Reciprocal of the multiplier paid up to the first n scans. -/
def denom (a : ℕ → ℝ) (n : ℕ) := ∏ j ∈ range n, (1 - 3 / 2 * a j)

def K : ℝ := 100 / 99

lemma denom_succ (a : ℕ → ℝ) (n : ℕ) :
    denom a (n + 1) = denom a n * (1 - 3 / 2 * a n) := prod_range_succ _ _

theorem denom_bounds {d : ℕ} {a : ℕ → ℝ} {D : ℝ}
    (hD : 3 ≤ D) (ha : ∀ j < d, 0 ≤ a j ∧ D * a j ≤ 1) (n : ℕ) (hn : n ≤ d) :
    0 < denom a n ∧ denom a n ≤ 1 ∧ D - 3/2 * n ≤ D * denom a n := by
  induction n with
  | zero => simp [denom]
  | succ n ih =>
    obtain ⟨hp, hq, hr⟩ := ih (by omega)
    obtain ⟨h0, h1⟩ := ha n hn
    have hf : 0 < 1 - 3/2 * a n := by nlinarith
    rw [denom_succ, Nat.cast_succ]
    refine ⟨mul_pos hp hf, ?_, ?_⟩
    · nlinarith
    have hc : D * a n * denom a n ≤ 1 :=
      (mul_le_of_le_one_right (by nlinarith : 0 ≤ D * a n) hq).trans h1
    linarith

private lemma early_polynomial (D i : ℝ) :
    (D - 3/2*i) * (5/8 * coeff D i - (D/4-i)) ≤ D * coeff D i := by
  unfold coeff
  nlinarith only [sq_nonneg (20 * D - 161 * i), sq_nonneg i]

/-- The signed loss at an early scan is absorbed by a triangular correction. -/
theorem scan_credit {D i z a w : ℝ} (hD : 0 < D) (hz : 0 < z) (hz1 : z ≤ 1)
    (hz2 : D - 3/2*i ≤ D*z) (hw : 0 ≤ w) (hl : 5/8*w ≤ a) (hu : a ≤ w) :
    credit D i * w ≤ coeff D i * a / z := by
  rw [le_div_iff₀ hz, mul_right_comm]
  have hcut : credit D i ≤ 5/8 * coeff D i :=
    sub_le_self _ (le_max_right _ _)
  rcases le_total 0 (coeff D i) with hc | hc
  · have h : credit D i * z ≤ 5/8 * coeff D i :=
      (mul_le_mul_of_nonneg_right hcut hz.le).trans
        (mul_le_of_le_one_right (by positivity) hz1)
    linarith only [mul_le_mul_of_nonneg_right h hw, mul_le_mul_of_nonneg_left hl hc]
  have hpos : 0 ≤ D/4 - i := by unfold coeff at hc; linarith
  have hneg : credit D i ≤ 0 := by linarith
  have h : credit D i * z ≤ coeff D i := by
    apply le_of_mul_le_mul_left _ hD
    have h₁ := mul_le_mul_of_nonpos_right hz2 hneg
    have h₂ : (D - 3/2*i) * credit D i ≤ D * coeff D i := by
      unfold credit loss
      rw [max_eq_left hpos]
      exact early_polynomial D i
    linarith only [h₁,h₂]
  exact (mul_le_mul_of_nonneg_right h hw).trans (mul_le_mul_of_nonpos_left hu hc)

/-- Unnormalized one-step inequality before telescoping. -/
lemma scan_drift {D i k a b l r : ℝ} (hk : k = D - i) (hk0 : 0 ≤ k)
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (mass : (k - 1) * l + r = k * (1 + a) * b + (D + i) * a) :
    coeff D i * a + (K - r) ≤
      k * (K - b) * (1 - 3/2*a) - (k - 1) * (K - l) := by
  have h := mul_nonneg (mul_nonneg hk0 ha) hb
  subst k
  unfold coeff K
  linarith only [mass, h]

/-- The mass identity, plus bounds coming from comparing the star with its
two-point correlations after deleting the centre. Arrays are zero-based. -/
structure Row (d : ℕ) where
  a : ℕ → ℝ
  w : ℕ → ℝ
  b : ℕ → ℝ
  r : ℕ → ℝ
  b_bound : ∀ j ≤ d, 0 ≤ b j ∧ b j ≤ 1
  r_bound : ∀ j < d, 0 ≤ r j ∧ r j ≤ 1
  pair : ∀ j < d, 0 ≤ w j ∧ 5/8 * w j ≤ a j ∧ a j ≤ w j ∧
    ((d : ℝ) + 1) * w j ≤ 1
  mass : ∀ j < d, ((d : ℝ) - j - 1) * b (j+1) + r j =
    ((d : ℝ) - j) * (1 + a j) * b j + ((d : ℝ) + 1 + (j + 1 : ℝ)) * a j

variable {d : ℕ}

namespace Row
variable (s : Row d)

theorem bound (hd : 2 ≤ d) (n : ℕ) (hn : n ≤ d) :
    0 < denom s.a n ∧ denom s.a n ≤ 1 ∧
      (d : ℝ) + 1 - 3/2 * n ≤ (d + 1 : ℝ) * denom s.a n := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  apply denom_bounds (by linarith) _ n hn
  intro j hj
  obtain ⟨h₀,h₁,h₂,h₃⟩ := s.pair j hj
  exact ⟨by linarith, (mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ (d : ℝ) + 1)).trans h₃⟩

def remaining (j : ℕ) : ℝ := ((d : ℝ) - j) * (K - s.b j) / denom s.a j

def exitCost (j : ℕ) : ℝ := (K - s.r j) / denom s.a (j+1)

theorem step (hd : 2 ≤ d) (j : ℕ) (hj : j < d) :
    credit (d + 1) (j + 1) * s.w j + s.exitCost j ≤ s.remaining j - s.remaining (j+1) := by
  obtain ⟨hz,hz1,hz2⟩ := s.bound hd (j+1) hj
  rw [Nat.cast_succ] at hz2
  obtain ⟨hw,hl,hu,_⟩ := s.pair j hj
  have h₁ := scan_credit (by positivity : 0 < (d : ℝ) + 1) hz hz1 hz2 hw hl hu
  have hk : 0 ≤ (d : ℝ) - j := sub_nonneg.mpr (by exact_mod_cast hj.le)
  have h₂ := scan_drift (D := (d : ℝ) + 1) (i := j + 1)
    (by ring : (d : ℝ) - j = d + 1 - (j + 1)) hk (by linarith : 0 ≤ s.a j)
    (s.b_bound j hj.le).1 (s.mass j hj)
  have hp := (s.bound hd j hj.le).1
  have h₃ : s.remaining j * denom s.a (j+1) =
      ((d : ℝ) - j) * (K - s.b j) * (1 - 3/2 * s.a j) := by
    rw [remaining, denom_succ, ← mul_assoc, div_mul_cancel₀ _ hp.ne']
  have h₄ : s.remaining (j+1) * denom s.a (j+1) =
      ((d : ℝ) - j - 1) * (K - s.b (j+1)) := by
    rw [remaining, div_mul_cancel₀ _ hz.ne', Nat.cast_succ]
    ring
  apply (mul_le_mul_iff_left₀ hz).mp
  rw [add_mul, sub_mul, h₃, h₄, exitCost, div_mul_cancel₀ _ hz.ne']
  linarith only [(le_div_iff₀ hz).mp h₁, h₂]

/-- The pass terms cancel at successive positions. -/
theorem telescope (hd : 2 ≤ d) :
    (∑ j : Fin d, credit (d+1) (rank j) * s.w j.val) +
      ∑ j : Fin d, s.exitCost j.val ≤ d * (K - s.b 0) := by
  have h := sum_le_sum (s := range d) fun j hj => s.step hd j (mem_range.mp hj)
  have he := sum_range_sub (fun j => -s.remaining j) d
  simp only [neg_sub_neg] at he
  rw [sum_add_distrib, he] at h
  simpa [remaining, denom, ← Fin.sum_univ_eq_sum_range, rank] using h

end Row
end
end CriticalCounting.Threshold
