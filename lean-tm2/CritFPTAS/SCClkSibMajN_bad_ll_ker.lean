import CritFPTAS.SCClkSibMajN_bad_ll_core

/-!
# BAD-L helper (private split of `bad_ll`): per-term bounds and dyadic kernels

* `badll_tau_le`: a pair term is at most (expected row sum of the bad block) × (pointwise maximum of
  the other block), and vanishes unless both blocks contain a long length (`badllChi`).
* `badll_ker_tail`, `badll_ker_R2`: the scale–time kernels after the two-case decay
  (pathpairs.tex "A failed test": "At time `δ` the bound decays exponentially in `b` … if
  `a_1 < b^{α/2}/2` then `bs ≥ √b` … Otherwise there is a small starting row"), summable over the
  two dyadic scales with a factor `2^{-Q}` on the scales beyond `Q`.
AI work, not human-reviewed.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace CritFPTAS
namespace SCClkSib
namespace SM

open Finset SimpleGraph SCClkRows SCClkRows.NP

/-- Some main length of the block `q` is long at step `k`. -/
def badllChi (α δ : ℝ) (j N k q : ℕ) : Prop := ∃ m ∈ badllBlk N q, cutL α δ (j + 1) k < m

section tau

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {T : Finset V} {b : V → ℝ} {α δ : ℝ} {j : ℕ}

theorem badll_blk_zero {f : ℕ → List (Finset V) → List (ℕ × ℕ) → ℕ → V → ℝ} {k : ℕ}
    {r : List (Finset V)} {σ : List (ℕ × ℕ)} {q : ℕ}
    (hf : ∀ m, ¬ cutL α δ (j + 1) k < m → ∀ z, f k r σ m z = 0)
    (hχ : ¬ badllChi α δ j (Fintype.card V) k q) (z : V) :
    ∑ m ∈ badllBlk (Fintype.card V) q, f k r σ m z = 0 :=
  sum_eq_zero fun m hm => hf m (fun h => hχ ⟨m, hm, h⟩) z

open Classical in
/-- **Expected row sum of the bad block times the maximum of the other block.** -/
theorem badll_tau_le (hb : ∀ v, 0 ≤ b v) (hδ : 0 ≤ δ)
    {f₁ f₂ : ℕ → List (Finset V) → List (ℕ × ℕ) → ℕ → V → ℝ}
    (h₁ : ∀ k r σ m z, 0 ≤ f₁ k r σ m z) (h₂ : ∀ k r σ m z, 0 ≤ f₂ k r σ m z)
    (k : ℕ) (σ₁ : List (ℕ × ℕ)) (q₁ : ℕ) (σ₂ : List (ℕ × ℕ)) (q₂ : ℕ)
    (hz₁ : ∀ r ∈ (rdM G T b δ j).recs k, ∀ m, ¬ cutL α δ (j + 1) k < m → ∀ z, f₁ k r σ₁ m z = 0)
    (hz₂ : ∀ r ∈ (rdM G T b δ j).recs k, ∀ m, ¬ cutL α δ (j + 1) k < m → ∀ z, f₂ k r σ₂ m z = 0)
    {β μ : ℝ}
    (hB : ∑ r ∈ (rdM G T b δ j).recs k, (rdM G T b δ j).recordProb r *
      ∑ z, ∑ m ∈ badllBlk (Fintype.card V) q₁, f₁ k r σ₁ m z ≤ β)
    (hM : ∀ r ∈ (rdM G T b δ j).recs k, ∀ z,
      ∑ m ∈ badllBlk (Fintype.card V) q₂, f₂ k r σ₂ m z ≤ μ) (hμ : 0 ≤ μ) :
    badllTau G T b δ j f₁ f₂ k σ₁ q₁ σ₂ q₂ ≤
      (if badllChi α δ j (Fintype.card V) k q₁ ∧ badllChi α δ j (Fintype.card V) k q₂ then
        β * μ else 0) := by
  have hM0 : (rdM G T b δ j).Valid := rdM_valid hb hδ j
  unfold badllTau
  by_cases hχ : badllChi α δ j (Fintype.card V) k q₁ ∧ badllChi α δ j (Fintype.card V) k q₂
  · rw [if_pos hχ]
    calc ∑ r ∈ (rdM G T b δ j).recs k, (rdM G T b δ j).recordProb r *
          ∑ z, (∑ m ∈ badllBlk (Fintype.card V) q₁, f₁ k r σ₁ m z) *
            (∑ m ∈ badllBlk (Fintype.card V) q₂, f₂ k r σ₂ m z)
        ≤ ∑ r ∈ (rdM G T b δ j).recs k, (rdM G T b δ j).recordProb r *
          ((∑ z, ∑ m ∈ badllBlk (Fintype.card V) q₁, f₁ k r σ₁ m z) * μ) := by
          refine sum_le_sum fun r hr => mul_le_mul_of_nonneg_left ?_
            (SCClock.ClockData.recordProb_nonneg hM0 r)
          exact sib_sum_le_rowsum_max _ (fun z _ => sum_nonneg fun m _ => h₁ _ _ _ _ _)
            (fun z _ => hM r hr z)
      _ = (∑ r ∈ (rdM G T b δ j).recs k, (rdM G T b δ j).recordProb r *
          ∑ z, ∑ m ∈ badllBlk (Fintype.card V) q₁, f₁ k r σ₁ m z) * μ := by
          rw [sum_mul]; exact sum_congr rfl fun r _ => by ring
      _ ≤ β * μ := mul_le_mul_of_nonneg_right hB hμ
  · rw [if_neg hχ]
    refine le_of_eq (sum_eq_zero fun r hr => ?_)
    rw [not_and_or] at hχ
    rcases hχ with h | h
    · simp [badll_blk_zero (hz₁ r hr) h]
    · simp [badll_blk_zero (hz₂ r hr) h]

end tau

/-! ## The two-case decay at dyadic scales -/

/-- Long lengths in block `q` at step `k` bound the grid time from below. -/
theorem badll_chi_time {α δ : ℝ} {j N k q : ℕ} (h : badllChi α δ j N k q) :
    (((k : ℝ) + 1) * δ / ((j + 1 : ℕ) : ℝ)) ^ (-α) < 2 * (2 : ℝ) ^ q := by
  obtain ⟨m, hm, hc⟩ := h
  have h1 := rdn_lls_lt_of_cutL_lt j k m hc
  have h2 : (m : ℝ) < 2 * (2 : ℝ) ^ q := by
    have := badll_blk_lt hm
    have : (m : ℝ) < ((2 ^ (q + 1) : ℕ) : ℝ) := by exact_mod_cast this
    push_cast at this; rw [pow_succ] at this; linarith
  linarith

/-- Combined two-case decay: `e^{-c₀t(a+b)} w^{-J} ≤ (n!(2/c₀)^n + 2^J) M^{-x}`. -/
theorem badll_decay2 {α c₀ u t a b w J : ℝ} {n x : ℕ} (hα : 0 < α) (hc₀ : 0 < c₀) (hu : 0 < u)
    (ht : u ≤ 2 * t) (ha : 1 ≤ a) (hb : 1 ≤ b) (hua : u ^ (-α) < 2 * a)
    (hub : u ^ (-α) < 2 * b) (hw : min a b ≤ w) (hJ : 0 ≤ J) (hxn : (x : ℝ) ≤ (n : ℝ) / 2)
    (hxJ : (x : ℝ) ≤ α * J / 2) :
    Real.exp (-(c₀ * t * (a + b))) * w ^ (-J) ≤
      ((n.factorial : ℝ) * (2 / c₀) ^ n + 2 ^ J) * ((max a b) ^ x)⁻¹ := by
  set M := max a b
  have hM1 : 1 ≤ M := le_trans ha (le_max_left a b)
  have hw1 : 1 ≤ w := le_trans (le_min ha hb) hw
  have ht0 : 0 ≤ t := by linarith
  have he1 : Real.exp (-(c₀ * t * (a + b))) ≤ 1 := by
    rw [Real.exp_le_one_iff, neg_nonpos]; have : 0 ≤ a + b := by linarith
    positivity
  have hwJ : w ^ (-J) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hw1 (by linarith)
  have hwJ0 : 0 ≤ w ^ (-J) := Real.rpow_nonneg (by linarith) _
  have hMx : (M ^ x)⁻¹ = (M ^ (x : ℝ))⁻¹ := by rw [Real.rpow_natCast]
  have hK1 : 0 ≤ (n.factorial : ℝ) * (2 / c₀) ^ n := by positivity
  have hK2 : 0 ≤ (2 : ℝ) ^ J := by positivity
  have hMxpos : 0 < M ^ (x : ℝ) := Real.rpow_pos_of_pos (by linarith) _
  by_cases hsm : 2 * min a b ≤ M ^ (α / 2)
  · have h1 := badll_decay_small hα hc₀ hu ht ha hb hua hub hsm n
    have h2 : (M ^ ((n : ℝ) / 2))⁻¹ ≤ (M ^ (x : ℝ))⁻¹ :=
      inv_anti₀ hMxpos (Real.rpow_le_rpow_of_exponent_le hM1 hxn)
    rw [hMx]
    calc Real.exp (-(c₀ * t * (a + b))) * w ^ (-J)
        ≤ Real.exp (-(c₀ * t * (a + b))) * 1 := mul_le_mul_of_nonneg_left hwJ (Real.exp_pos _).le
      _ ≤ (n.factorial : ℝ) * (2 / c₀) ^ n * (M ^ (x : ℝ))⁻¹ := by
          rw [mul_one]; refine h1.trans ?_
          exact mul_le_mul_of_nonneg_left h2 hK1
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (inv_nonneg.mpr hMxpos.le)
  · push Not at hsm
    have h1 := badll_gain hα hJ ha hb hw hsm
    have h2 : (M ^ (α * J / 2))⁻¹ ≤ (M ^ (x : ℝ))⁻¹ :=
      inv_anti₀ hMxpos (Real.rpow_le_rpow_of_exponent_le hM1 hxJ)
    rw [hMx]
    calc Real.exp (-(c₀ * t * (a + b))) * w ^ (-J) ≤ 1 * w ^ (-J) :=
          mul_le_mul_of_nonneg_right he1 hwJ0
      _ ≤ 2 ^ J * (M ^ (x : ℝ))⁻¹ := by
          rw [one_mul]; exact h1.trans (mul_le_mul_of_nonneg_left h2 hK2)
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (inv_nonneg.mpr hMxpos.le)

/-- `M^{-3}`-type decay at dyadic scales is summable: `(max(2^{q₁},2^{q₂})^2)⁻¹ ≤ 2^{-q₁}2^{-q₂}`. -/
theorem badll_max_sq_inv (q₁ q₂ : ℕ) :
    ((max ((2 : ℝ) ^ q₁) ((2 : ℝ) ^ q₂)) ^ 2)⁻¹ ≤ ((1 : ℝ) / 2) ^ q₁ * ((1 : ℝ) / 2) ^ q₂ := by
  have h1 : (2 : ℝ) ^ q₁ * (2 : ℝ) ^ q₂ ≤ (max ((2 : ℝ) ^ q₁) ((2 : ℝ) ^ q₂)) ^ 2 := by
    rw [sq]
    exact mul_le_mul (le_max_left _ _) (le_max_right _ _) (by positivity)
      (le_trans (by positivity) (le_max_left _ _))
  have h2 : ((1 : ℝ) / 2) ^ q₁ * ((1 : ℝ) / 2) ^ q₂ = ((2 : ℝ) ^ q₁ * (2 : ℝ) ^ q₂)⁻¹ := by
    rw [div_pow, div_pow, one_pow, one_pow, mul_inv]; ring
  rw [h2]
  exact inv_anti₀ (by positivity) h1

theorem badll_geom2 (N : ℕ) :
    ∑ q₁ ∈ range N, ∑ q₂ ∈ range N, ((1 : ℝ) / 2) ^ q₁ * ((1 : ℝ) / 2) ^ q₂ ≤ 4 := by
  rw [← sum_mul_sum]
  have h := badll_geom_full N
  have h0 : 0 ≤ ∑ q ∈ range N, ((1 : ℝ) / 2) ^ q := sum_nonneg fun _ _ => by positivity
  nlinarith

end SM
end SCClkSib
end CritFPTAS
