import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic.Module

/-!
# Walks paper §9.2: the slot correction `κ = (3 − d)/4` (blueprint B4.2.5)

Paper (*Critical Ising and hard-core counting by compressing walks*, §9.2 "Cancellation on the
added word"):

> Subtract `κ(d_t − d_{t j_t})` with `κ = (3−d)/4`. These corrections telescope since
> `d_{t j_t} = d_{t+1}` when the word continues. Before choosing the uniform slot `j`, the
> corrected summand has mean
>   `E_j [d_t + Σ_{i<j} d_{ti} − κ(d_t − d_{tj})] = Σ_{i=1}^d ((d−i+κ)/d)(d_{ti} + d_t)`.
> Indeed `1 − κ = (d−1)/2 + κ`. The common component cancels.

Blueprint B4.2.5: for `j ∈ {1..d}` put `s_t(j) := d_t + Σ_{i<j} d_{t,i} − κ(d_t − d_{t,j})`. Then
`(1/d) Σ_j s_t(j) = Σ_i ((d − i + κ)/d)(d_{t,i} + d_t)`; for a block `[t₀, t₁]` of consecutive
departures with `d_{t,j_t} = d_{t+1}` (`t₀ ≤ t < t₁`),
`Σ_t (d_t + Σ_{i<j_t} d_{t,i}) = Σ_t s_t(j_t) + κ(d_{t₀} − d_{t₁,j_{t₁}})`.

## What is proved

The quantities live in an arbitrary real vector space `M` (in §9 they are lifted operators applied
to the input vector `u`, so the identities must hold for vectors, not only scalars).

* `slotCorr d D e j` = `s(j)` with `D = d_t`, `e i = d_{t,i}`.
* `slot_mean`: the mean identity, for every `d ≥ 1` (it is the defining property of `κ`).
* `kappa_eq`: `1 − κ = (d − 1)/2 + κ`, the paper's one-line reason.
* `abs_slotCoeff_le`: every coefficient `(d − i + κ)/d` has absolute value `≤ 1` (`d ≥ 1`), so
  `norm_slot_mean_le`: `‖(1/d) Σ_j s(j)‖ ≤ Σ_i ‖d_{t,i} + d_t‖` (the blueprint's "`|coefficients| ≤ 2`").
* `norm_slotCorr_le`: `‖s(j)‖ ≤ (1 + |κ|)‖d_t‖ + Σ_i ‖d_{t,i}‖ + |κ|‖d_{t,j}‖` (each summand before
  averaging is `O(M_t)` once all `d`'s are).
* `slot_telescope`: the telescoping of the corrections over a block.

## Deviations

* Paper indices `i, j ∈ {1, …, d}` are `Fin d` here; the paper's `i` is `i.val + 1`, so the coefficient
  is `(d − (i + 1) + κ)/d` and `Σ_{i<j}` is `Σ_{i ∈ Iio j}`.
* `E_j` (uniform slot) is written `(d : ℝ)⁻¹ • Σ_j`.
-/

noncomputable section

open Finset

namespace CriticalCounting.Walks.Prop31.Predict

/-- The slot correction `κ = (3 − d)/4`. -/
def kappa (d : ℕ) : ℝ := (3 - (d : ℝ)) / 4

/-- The paper's reason: `1 − κ = (d − 1)/2 + κ`. -/
lemma kappa_eq (d : ℕ) : 1 - kappa d = ((d : ℝ) - 1) / 2 + kappa d := by
  unfold kappa; ring

section Module

variable {M : Type*} [AddCommGroup M] [Module ℝ M] {d : ℕ}

/-- The corrected summand `s(j) = d_t + Σ_{i<j} d_{t,i} − κ(d_t − d_{t,j})`
(`D = d_t`, `e i = d_{t,i}`). -/
def slotCorr (d : ℕ) (D : M) (e : Fin d → M) (j : Fin d) : M :=
  D + ∑ i ∈ Iio j, e i - kappa d • (D - e j)

/-- The coefficient `(d − i + κ)/d` of the paper (paper index `i = i.val + 1`). -/
def slotCoeff (d : ℕ) (i : Fin d) : ℝ := ((d : ℝ) - ((i : ℕ) + 1) + kappa d) / d

/-- Exchange of the two sums: `Σ_j Σ_{i<j} e_i = Σ_i (d − 1 − i) e_i`. -/
lemma sum_sum_Iio (e : Fin d → M) :
    ∑ j : Fin d, ∑ i ∈ Iio j, e i = ∑ i : Fin d, ((d : ℝ) - 1 - (i : ℕ)) • e i := by
  rw [Finset.sum_comm' (t' := univ) (s' := fun i => Ioi i)]
  · refine sum_congr rfl fun i _ => ?_
    rw [sum_const, Fin.card_Ioi, ← Nat.cast_smul_eq_nsmul ℝ]
    congr 1
    have hi : (i : ℕ) + 1 ≤ d := i.isLt
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    simp
  · intro j i
    simp [mem_Iio, mem_Ioi]

lemma sum_coe_fin (d : ℕ) : ∑ i : Fin d, ((i : ℕ) : ℝ) = (d : ℝ) * ((d : ℝ) - 1) / 2 := by
  rw [Fin.sum_univ_eq_sum_range (fun i => (i : ℝ)) d]
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  have h := Finset.sum_range_id_mul_two d
  have h' : ((∑ i ∈ range d, i : ℕ) : ℝ) * 2 = (d : ℝ) * ((d : ℝ) - 1) := by
    rw [← Nat.cast_ofNat, ← Nat.cast_mul, h, Nat.cast_mul, Nat.cast_sub (by omega)]
    simp
  push_cast at h'
  linarith

/-- The coefficients sum to `1 − κ` (this is where `κ = (3 − d)/4` is used). -/
lemma sum_slotCoeff (hd : 0 < d) : ∑ i : Fin d, slotCoeff d i = 1 - kappa d := by
  have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  unfold slotCoeff
  rw [← sum_div, sum_add_distrib, sum_sub_distrib, sum_add_distrib, sum_coe_fin]
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  field_simp
  unfold kappa
  ring

/-- **B4.2.5, the slot-mean identity**: `E_j s(j) = Σ_i ((d − i + κ)/d)(d_{t,i} + d_t)`. -/
theorem slot_mean (hd : 0 < d) (D : M) (e : Fin d → M) :
    ((d : ℝ)⁻¹) • ∑ j : Fin d, slotCorr d D e j = ∑ i : Fin d, slotCoeff d i • (e i + D) := by
  have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  -- left side as a combination of `D` and the `e i`
  have hL : ∑ j : Fin d, slotCorr d D e j =
      ((d : ℝ) - kappa d * d) • D + ∑ i : Fin d, ((d : ℝ) - 1 - (i : ℕ) + kappa d) • e i := by
    unfold slotCorr
    rw [sum_sub_distrib, sum_add_distrib, sum_sum_Iio, ← smul_sum, sum_sub_distrib]
    simp only [sum_const, card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ]
    simp only [add_smul, sum_add_distrib, smul_sub, ← smul_sum]
    module
  have hR : ∑ i : Fin d, slotCoeff d i • (e i + D) =
      (∑ i : Fin d, slotCoeff d i) • D + ∑ i : Fin d, slotCoeff d i • e i := by
    rw [Finset.sum_smul, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [smul_add, add_comm]
  rw [hL, hR, sum_slotCoeff hd, smul_add, smul_sum, smul_smul]
  congr 1
  · congr 1; field_simp
  · refine sum_congr rfl fun i _ => ?_
    rw [smul_smul]; congr 1; unfold slotCoeff; field_simp; ring

/-- Every coefficient is at most one in absolute value (`d ≥ 1`). -/
lemma abs_slotCoeff_le (hd : 0 < d) (i : Fin d) : |slotCoeff d i| ≤ 1 := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hi : ((i : ℕ) : ℝ) + 1 ≤ d := by exact_mod_cast i.isLt
  have hi0 : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
  unfold slotCoeff kappa
  rw [abs_le, le_div_iff₀ (by linarith), div_le_iff₀ (by linarith)]
  constructor <;> linarith

end Module

section Normed

variable {M : Type*} [SeminormedAddCommGroup M] [NormedSpace ℝ M] {d : ℕ}

/-- The mean of the corrected summands is controlled by the sums `d_{t,i} + d_t`. -/
theorem norm_slot_mean_le (hd : 0 < d) (D : M) (e : Fin d → M) :
    ‖((d : ℝ)⁻¹) • ∑ j : Fin d, slotCorr d D e j‖ ≤ ∑ i : Fin d, ‖e i + D‖ := by
  rw [slot_mean hd]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_of_le_one_left (norm_nonneg _) (abs_slotCoeff_le hd i)

/-- Each corrected summand is bounded by the `d`'s at the node. -/
theorem norm_slotCorr_le (D : M) (e : Fin d → M) (j : Fin d) :
    ‖slotCorr d D e j‖ ≤
      (1 + |kappa d|) * ‖D‖ + ∑ i : Fin d, ‖e i‖ + |kappa d| * ‖e j‖ := by
  unfold slotCorr
  have h1 : ‖∑ i ∈ Iio j, e i‖ ≤ ∑ i : Fin d, ‖e i‖ :=
    (norm_sum_le _ _).trans (sum_le_sum_of_subset_of_nonneg (subset_univ _)
      fun _ _ _ => norm_nonneg _)
  have h2 : ‖kappa d • (D - e j)‖ ≤ |kappa d| * ‖D‖ + |kappa d| * ‖e j‖ := by
    rw [norm_smul, Real.norm_eq_abs, ← mul_add]
    exact mul_le_mul_of_nonneg_left (norm_sub_le _ _) (abs_nonneg _)
  calc ‖D + ∑ i ∈ Iio j, e i - kappa d • (D - e j)‖
      ≤ ‖D‖ + ‖∑ i ∈ Iio j, e i‖ + ‖kappa d • (D - e j)‖ :=
        (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ _ := by linarith

/-- **The corrections telescope** over a block `[t₀, t₁]` with `d_{t, j_t} = d_{t+1}`. -/
theorem slot_telescope {M : Type*} [AddCommGroup M] [Module ℝ M]
    (D : ℕ → M) (e : ℕ → Fin d → M) (j : ℕ → Fin d) {t₀ t₁ : ℕ} (h01 : t₀ ≤ t₁)
    (hchain : ∀ t, t₀ ≤ t → t < t₁ → e t (j t) = D (t + 1)) :
    ∑ t ∈ Icc t₀ t₁, (D t + ∑ i ∈ Iio (j t), e t i) =
      ∑ t ∈ Icc t₀ t₁, slotCorr d (D t) (e t) (j t) + kappa d • (D t₀ - e t₁ (j t₁)) := by
  have htel : ∀ s, t₀ ≤ s → s ≤ t₁ →
      ∑ t ∈ Icc t₀ s, (D t - e t (j t)) = D t₀ - e s (j s) := by
    intro s hs hs1
    induction s, hs using Nat.le_induction with
    | base => simp
    | succ s hs ih =>
      rw [sum_Icc_succ_top (by omega), ih (by omega), hchain s hs (by omega)]
      abel
  unfold slotCorr
  simp only [sum_sub_distrib (f := fun t => D t + ∑ i ∈ Iio (j t), e t i), ← smul_sum]
  rw [htel t₁ h01 le_rfl]
  abel

end Normed

end CriticalCounting.Walks.Prop31.Predict
