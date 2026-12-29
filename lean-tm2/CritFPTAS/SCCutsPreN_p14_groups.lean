import CritFPTAS.SCCutsPreStmts
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# CUTS-PRE node [P14-GROUPS] `p14_groups`: proof (the frozen type `P14GroupsStmt`)

Source (cuts.md:138): "From rows in scale `R`, the map `Γ_R^⊤` with outputs multiplied by `√r̄_z` on
`S≤r̄_z<2S` has norm at most `C√(S/R)` by (P9). It vanishes when `S>C'R` by the neighbor comparison of
`V`. Sum the geometrically decaying bounds by convolution in the dyadic indices." Frozen statement
`P14GroupsStmt` (`SCCutsPreStmts.lean`, round-0 sha256 `0221dd06…`). No `may_assume` inputs.

## Proof (constant `K = 2C'C₉²`; a square-root-free form of the dyadic convolution)

Put `y_m(z) = Σ_{k i = m} x_iΓ_{iz} ≥ 0`, so `Σ_i x_iΓ_{iz} = Σ_m y_m(z)`.
* **Group bound.** Testing the group norm against `v = y_m` gives `‖y_m‖² ≤ C₉2^{-m/2}‖x_m‖‖y_m‖`, so
  `Σ_z y_m(z)² ≤ C₉²2^{-m}‖x_m‖²`.
* **Per site.** At `z` only the scales with `y_m(z) ≠ 0` count, and there `r̄_z ≤ C'2^m` (support).
  Titu's lemma with weights `α_m = r̄_z/2^m` gives
  `r̄_z(Σ_m y_m(z))² ≤ (Σ_m α_m)·Σ_m 2^m y_m(z)²`, and `Σ_m α_m ≤ r̄_z 2^{-m₀}·2 ≤ 2C'` (geometric
  tail from the least active scale `m₀`).
* Summing: `Σ_z r̄_z(Σ_ix_iΓ_{iz})² ≤ 2C'Σ_m 2^m Σ_z y_m(z)² ≤ 2C'C₉² Σ_m ‖x_m‖² = 2C'C₉²‖x‖²`.

Reused: Mathlib `Finset.sq_sum_div_le_sum_sq_div` (Titu), `sum_geometric_two_le`,
`Finset.sum_fiberwise_of_maps_to`, `Finset.sum_Ico_eq_sum_range`, `Finset.exists_ne_zero_of_sum_ne_zero`.

Sorry-free; axioms `[propext, Classical.choice, Quot.sound]`.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset

namespace CritFPTAS.SCCutsPre.N

open CritFPTAS.SCCutsPre

/-- A finite set of scales `≥ m₀`: `Σ_{m∈T} 2^{-m} ≤ 2·2^{-m₀}`. -/
lemma sum_half_pow_le {T : Finset ℕ} {m₀ : ℕ} (hT : ∀ m ∈ T, m₀ ≤ m) :
    ∑ m ∈ T, ((1 : ℝ) / 2) ^ m ≤ 2 * ((1 : ℝ) / 2) ^ m₀ := by
  set N := T.sup id + 1 with hN
  have hsub : T ⊆ Ico m₀ N := by
    intro m hm
    refine mem_Ico.2 ⟨hT m hm, ?_⟩
    have : m ≤ T.sup id := Finset.le_sup (f := id) hm
    omega
  calc ∑ m ∈ T, ((1 : ℝ) / 2) ^ m ≤ ∑ m ∈ Ico m₀ N, ((1 : ℝ) / 2) ^ m :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ = ∑ j ∈ range (N - m₀), ((1 : ℝ) / 2) ^ (m₀ + j) := Finset.sum_Ico_eq_sum_range _ _ _
    _ = ((1 : ℝ) / 2) ^ m₀ * ∑ j ∈ range (N - m₀), ((1 : ℝ) / 2) ^ j := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => pow_add _ _ _
    _ ≤ ((1 : ℝ) / 2) ^ m₀ * 2 :=
        mul_le_mul_of_nonneg_left (sum_geometric_two_le _) (by positivity)
    _ = 2 * ((1 : ℝ) / 2) ^ m₀ := by ring

/-- **[P14-GROUPS]**. -/
theorem p14_groups_proof : P14GroupsStmt := by
  intro C₉ C' hC₉ hC'
  refine ⟨2 * C' * C₉ ^ 2, by positivity, ?_⟩
  intro Z ι _ _ _ Γ k rbar hΓ hr hsupp hnorm x hx
  set Ms : Finset ℕ := univ.image k with hMs
  set gm : ℕ → Finset ι := fun m => univ.filter (fun i => k i = m) with hgm
  set y : ℕ → Z → ℝ := fun m z => ∑ i ∈ gm m, x i * Γ i z with hy
  have hy0 : ∀ m z, 0 ≤ y m z := fun m z =>
    Finset.sum_nonneg fun i _ => mul_nonneg (hx i) (hΓ i z)
  have hmaps : ∀ i ∈ (univ : Finset ι), k i ∈ Ms := fun i _ => mem_image_of_mem k (mem_univ i)
  have hsplit : ∀ z, ∑ i, x i * Γ i z = ∑ m ∈ Ms, y m z := fun z =>
    (Finset.sum_fiberwise_of_maps_to hmaps (fun i => x i * Γ i z)).symm
  -- support of `y`
  have hsuppy : ∀ m z, y m z ≠ 0 → rbar z ≤ C' * 2 ^ m := by
    intro m z hne
    obtain ⟨i, hi, hne'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    have hk : k i = m := (mem_filter.1 hi).2
    have := hsupp i z (right_ne_zero_of_mul hne')
    rwa [hk] at this
  -- the group bound
  have hB : ∀ m, ∑ z, y m z ^ 2 ≤ C₉ ^ 2 / 2 ^ m * ∑ i ∈ gm m, x i ^ 2 := by
    intro m
    set S := ∑ z, y m z ^ 2 with hS
    set X := ∑ i ∈ gm m, x i ^ 2 with hX
    set c := C₉ / Real.sqrt (2 ^ m) with hc
    have hS0 : 0 ≤ S := Finset.sum_nonneg fun z _ => sq_nonneg _
    have hX0 : 0 ≤ X := Finset.sum_nonneg fun i _ => sq_nonneg _
    have hc0 : 0 ≤ c := by positivity
    have h := hnorm m x (y m)
    have hl : ∑ i ∈ gm m, ∑ z, |x i| * Γ i z * |y m z| = S := by
      simp only [abs_of_nonneg (hx _), abs_of_nonneg (hy0 _ _)]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [sq, hy, Finset.sum_mul]
    rw [hl] at h
    have hsq : Real.sqrt S ^ 2 = S := Real.sq_sqrt hS0
    rcases (Real.sqrt_nonneg S).eq_or_lt with h0 | hpos
    · have : S = 0 := by rw [← hsq, ← h0]; ring
      rw [this]; positivity
    · have key : Real.sqrt S * Real.sqrt S ≤ c * Real.sqrt X * Real.sqrt S := by
        rw [Real.mul_self_sqrt hS0]; exact h
      have h2 : Real.sqrt S ≤ c * Real.sqrt X := le_of_mul_le_mul_right key hpos
      have h3 : S ≤ (c * Real.sqrt X) ^ 2 := by
        rw [← hsq]; exact pow_le_pow_left₀ (Real.sqrt_nonneg _) h2 2
      rw [mul_pow, Real.sq_sqrt hX0, hc, div_pow, Real.sq_sqrt (by positivity)] at h3
      exact h3
  -- the per-site bound
  have hC : ∀ z, rbar z * (∑ m ∈ Ms, y m z) ^ 2 ≤ 2 * C' * ∑ m ∈ Ms, 2 ^ m * y m z ^ 2 := by
    intro z
    have hR0 : 0 ≤ ∑ m ∈ Ms, (2 : ℝ) ^ m * y m z ^ 2 :=
      Finset.sum_nonneg fun m _ => mul_nonneg (by positivity) (sq_nonneg _)
    rcases (hr z).eq_or_lt with h0 | hpos
    · rw [← h0, zero_mul]; positivity
    set T := Ms.filter (fun m => y m z ≠ 0) with hT
    have hsumT : ∑ m ∈ Ms, y m z = ∑ m ∈ T, y m z := (Finset.sum_filter_ne_zero _).symm
    have hsumT' : ∑ m ∈ T, (2 : ℝ) ^ m * y m z ^ 2 ≤ ∑ m ∈ Ms, (2 : ℝ) ^ m * y m z ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        (fun _ _ _ => mul_nonneg (by positivity) (sq_nonneg _))
    rw [hsumT]
    rcases T.eq_empty_or_nonempty with hTe | hTne
    · rw [hTe, Finset.sum_empty]; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, mul_zero]; positivity
    set m₀ := T.min' hTne with hm₀
    have hm₀T : m₀ ∈ T := T.min'_mem hTne
    have hge : ∀ m ∈ T, m₀ ≤ m := fun m hm => T.min'_le m hm
    have hr₀ : rbar z ≤ C' * 2 ^ m₀ := hsuppy m₀ z (mem_filter.1 hm₀T).2
    -- the weights `α_m = r̄/2^m`
    have hαpos : ∀ m ∈ T, 0 < rbar z / 2 ^ m := fun m _ => by positivity
    have htitu := Finset.sq_sum_div_le_sum_sq_div T (fun m => y m z) hαpos
    have hA : ∑ m ∈ T, rbar z / 2 ^ m ≤ 2 * C' := by
      calc ∑ m ∈ T, rbar z / 2 ^ m = rbar z * ∑ m ∈ T, ((1 : ℝ) / 2) ^ m := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun m _ => by rw [one_div, inv_pow, div_eq_mul_inv]
        _ ≤ rbar z * (2 * ((1 : ℝ) / 2) ^ m₀) :=
            mul_le_mul_of_nonneg_left (sum_half_pow_le hge) (hr z)
        _ = 2 * (rbar z / 2 ^ m₀) := by rw [one_div, inv_pow]; ring
        _ ≤ 2 * C' := by
            refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
            rw [div_le_iff₀ (by positivity)]; exact hr₀
    have hApos : 0 < ∑ m ∈ T, rbar z / 2 ^ m := Finset.sum_pos hαpos hTne
    have hrhs : ∑ m ∈ T, y m z ^ 2 / (rbar z / 2 ^ m) =
        (rbar z)⁻¹ * ∑ m ∈ T, (2 : ℝ) ^ m * y m z ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      field_simp
    rw [hrhs, div_le_iff₀ hApos] at htitu
    calc rbar z * (∑ m ∈ T, y m z) ^ 2
        ≤ rbar z * ((rbar z)⁻¹ * (∑ m ∈ T, (2 : ℝ) ^ m * y m z ^ 2) *
            ∑ m ∈ T, rbar z / 2 ^ m) := mul_le_mul_of_nonneg_left htitu (hr z)
      _ = (∑ m ∈ T, (2 : ℝ) ^ m * y m z ^ 2) * ∑ m ∈ T, rbar z / 2 ^ m := by
          field_simp
      _ ≤ (∑ m ∈ T, (2 : ℝ) ^ m * y m z ^ 2) * (2 * C') :=
          mul_le_mul_of_nonneg_left hA
            (Finset.sum_nonneg fun m _ => mul_nonneg (by positivity) (sq_nonneg _))
      _ ≤ (∑ m ∈ Ms, (2 : ℝ) ^ m * y m z ^ 2) * (2 * C') :=
          mul_le_mul_of_nonneg_right hsumT' (by positivity)
      _ = 2 * C' * ∑ m ∈ Ms, 2 ^ m * y m z ^ 2 := by ring
  -- assemble
  have hX : ∑ m ∈ Ms, ∑ i ∈ gm m, x i ^ 2 = ∑ i, x i ^ 2 :=
    Finset.sum_fiberwise_of_maps_to hmaps (fun i => x i ^ 2)
  calc ∑ z, rbar z * (∑ i, x i * Γ i z) ^ 2
      = ∑ z, rbar z * (∑ m ∈ Ms, y m z) ^ 2 := by simp only [hsplit]
    _ ≤ ∑ z, 2 * C' * ∑ m ∈ Ms, 2 ^ m * y m z ^ 2 := Finset.sum_le_sum fun z _ => hC z
    _ = 2 * C' * ∑ m ∈ Ms, 2 ^ m * ∑ z, y m z ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        simp only [Finset.mul_sum]
    _ ≤ 2 * C' * ∑ m ∈ Ms, 2 ^ m * (C₉ ^ 2 / 2 ^ m * ∑ i ∈ gm m, x i ^ 2) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m _ => ?_) (by positivity)
        exact mul_le_mul_of_nonneg_left (hB m) (by positivity)
    _ = 2 * C' * C₉ ^ 2 * ∑ m ∈ Ms, ∑ i ∈ gm m, x i ^ 2 := by
        have e : ∀ m ∈ Ms, (2 : ℝ) ^ m * (C₉ ^ 2 / 2 ^ m * ∑ i ∈ gm m, x i ^ 2) =
            C₉ ^ 2 * ∑ i ∈ gm m, x i ^ 2 := by
          intro m _; field_simp
        rw [Finset.sum_congr rfl e, ← Finset.mul_sum]; ring
    _ = 2 * C' * C₉ ^ 2 * ∑ i, x i ^ 2 := by rw [hX]

end CritFPTAS.SCCutsPre.N

#print axioms CritFPTAS.SCCutsPre.N.p14_groups_proof
