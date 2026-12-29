import CritFPTAS.WalksLowerA

/-!
# Averaged iterate and stochastic pairing bounds for `Q_R` (proof of `lem:lowerflow`)
-/

namespace CritFPTAS
namespace Walks

open Finset Matrix

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {d : ℕ} (σ : SlotLabel G d) (a : V)

/-- `⟨x, Q_R g⟩ ≥ ⟨x, J g⟩ - 4 r (d+1) M` for `0 ≤ x ≤ M`. -/
lemma pair_Qop_ge (hd : 1 ≤ d) (D₀ k : ℕ) (hr : 1 ≤ rr D₀ k) (x : V × Fin (d + 1) → ℝ)
    (M : ℝ) (hM : 0 ≤ M) (hx0 : ∀ q, 0 ≤ x q) (hxM : ∀ q, x q ≤ M) :
    x ⬝ᵥ (σ.Jm *ᵥ gvec σ a) - 4 * (rr D₀ k : ℝ) * ((d : ℝ) + 1) * M ≤
      x ⬝ᵥ (Qop σ D₀ k *ᵥ gvec σ a) := by
  set r := rr D₀ k
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  unfold Qop
  rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Matrix.sum_mulVec, dotProduct_sum]
  have hterm : ∀ j ∈ Finset.Ico r (2 * r), x ⬝ᵥ (σ.Jm *ᵥ gvec σ a) - 4 * (r : ℝ) * ((d : ℝ) + 1) * M ≤
      x ⬝ᵥ (KK σ (2 * j) *ᵥ gvec σ a) := by
    intro j hj
    rw [Finset.mem_Ico] at hj
    have h := pair_KK_iterate σ a hd (l := 2 * j) (by omega) x M hx0 hxM
    have hj' : ((2 * j : ℕ) : ℝ) - 1 ≤ 4 * r := by
      have : 2 * j ≤ 4 * r := by omega
      have : ((2 * j : ℕ) : ℝ) ≤ 4 * r := by exact_mod_cast this
      linarith
    have hd0 : (0 : ℝ) ≤ (d : ℝ) + 1 := by positivity
    nlinarith [mul_le_mul_of_nonneg_right hj' (mul_nonneg hd0 hM)]
  have hsum := Finset.sum_le_sum hterm
  rw [Finset.sum_const, Nat.card_Ico, show 2 * r - r = r by omega, nsmul_eq_mul] at hsum
  have : (1 / (r : ℝ)) * ((r : ℝ) * (x ⬝ᵥ (σ.Jm *ᵥ gvec σ a) - 4 * r * ((d : ℝ) + 1) * M)) ≤
      1 / (r : ℝ) * ∑ j ∈ Finset.Ico r (2 * r), x ⬝ᵥ (KK σ (2 * j) *ᵥ gvec σ a) :=
    mul_le_mul_of_nonneg_left hsum (by positivity)
  rwa [← mul_assoc, one_div_mul_cancel hr0.ne', one_mul] at this

omit [DecidableRel G.Adj] in
/-- Row sums `≤ 1`: `⟨x, M y⟩ ≤ (Σ x) · max y` for `x ≥ 0`. -/
lemma pair_le_sum_mul_max {M : Matrix (V × Fin (d + 1)) (V × Fin (d + 1)) ℝ}
    (h0 : ∀ i j, 0 ≤ M i j) (hrow : ∀ i, ∑ j, M i j ≤ 1) {x y : V × Fin (d + 1) → ℝ}
    (hx : ∀ i, 0 ≤ x i) {Y : ℝ} (hY0 : 0 ≤ Y) (hy : ∀ j, y j ≤ Y) :
    x ⬝ᵥ (M *ᵥ y) ≤ (∑ i, x i) * Y := by
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hx i)
  calc (M *ᵥ y) i = ∑ j, M i j * y j := rfl
    _ ≤ ∑ j, M i j * Y := Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hy j) (h0 i j)
    _ = (∑ j, M i j) * Y := by rw [Finset.sum_mul]
    _ ≤ 1 * Y := mul_le_mul_of_nonneg_right (hrow i) hY0
    _ = Y := one_mul Y

omit [DecidableRel G.Adj] in
/-- Column sums `≤ 1`: `⟨x, M y⟩ ≤ max x · (Σ y)` for `y ≥ 0`. -/
lemma pair_le_max_mul_sum {M : Matrix (V × Fin (d + 1)) (V × Fin (d + 1)) ℝ}
    (h0 : ∀ i j, 0 ≤ M i j) (hcol : ∀ j, ∑ i, M i j ≤ 1) {x y : V × Fin (d + 1) → ℝ}
    (hy : ∀ j, 0 ≤ y j) {X : ℝ} (hX0 : 0 ≤ X) (hx : ∀ i, x i ≤ X) :
    x ⬝ᵥ (M *ᵥ y) ≤ X * ∑ j, y j := by
  have : x ⬝ᵥ (M *ᵥ y) = y ⬝ᵥ (Mᵀ *ᵥ x) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]
  rw [this, mul_comm]
  exact pair_le_sum_mul_max (fun i j => h0 j i) (fun i => by simpa using hcol i) hy hX0 hx

lemma Qop_row (hd : 1 ≤ d) (D₀ k : ℕ) (i : V × Fin (d + 1)) : ∑ j, Qop σ D₀ k i j ≤ 1 := by
  have := Qop_mulVec_one σ hd D₀ k i
  simpa [Matrix.mulVec, dotProduct] using this

lemma Qop_col (hd : 1 ≤ d) (D₀ k : ℕ) (j : V × Fin (d + 1)) : ∑ i, Qop σ D₀ k i j ≤ 1 := by
  have := Qop_row σ hd D₀ k j
  rw [← Qop_transpose σ D₀ k] at this
  simpa [Matrix.transpose_apply] using this

end Walks
end CritFPTAS
