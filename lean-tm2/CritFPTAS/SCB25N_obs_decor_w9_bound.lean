import CritFPTAS.SCB25Defs

/-!
# SC-B25 node `obs_decor_w9_bound` (`proof/combination.md:110`, `proof/words.md:136–140`)
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.SCB25

open Finset Real

private theorem nat_add_one_le_two_pow (k : ℕ) : ((k : ℝ) + 1) ≤ (2 : ℝ) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    push_cast
    rw [pow_succ]
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
    linarith

private theorem sum_half_pow_le_two (N : ℕ) : ∑ k ∈ range N, ((1 : ℝ) / 2) ^ k ≤ 2 := by
  have h : ∑ k ∈ range N, ((1 : ℝ) / 2) ^ k = 2 - 2 * ((1 : ℝ) / 2) ^ N := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [sum_range_succ, ih, pow_succ]
      ring
  rw [h]
  have : 0 ≤ 2 * ((1 : ℝ) / 2) ^ N := by positivity
  linarith

/-- Proof of node `obs_decor_w9_bound` (`proof/combination.md:110`). -/
theorem obs_decor_w9_bound_proof (hW9 : W9WitnessIface) {ε Cpi B0 : ℝ} (hε : 0 < ε) (hCpi : 0 ≤ Cpi)
    (hB0 : 1 ≤ B0) (cW : ℕ) :
    ∃ (ρ Cdec : ℝ), 0 < ρ ∧ 1 ≤ Cdec ∧
      ∀ (g : ℕ) (Pi : Finset ℕ) (Z : ℝ), 0 ≤ Z → (Pi.card : ℝ) ≤ Cpi * Z →
        ∀ {Dec : Type*} [Fintype Dec] (kD rD : Dec → ℕ) (wtD : Dec → ℝ),
          (∀ D, 0 ≤ wtD D) →
          (∀ D, rD D ≤ cW * (1 + kD D)) →
          (∀ k r, ∑ D ∈ Finset.univ.filter (fun D => kD D = k ∧ rD D = r), wtD D ≤
            B0 ^ (1 + k) * ρ ^ k * ((SC.Words.witnessLists g Pi r).ncard : ℝ)) →
          ∑ D : Dec, wtD D ≤ Cdec * Real.exp (ε * Z) := by
  have hden : 0 < Cpi + 1 := by linarith
  set η := ε / (Cpi + 1) with hηdef
  have hη : 0 < η := div_pos hε hden
  obtain ⟨Cw, hCw1, hCw⟩ := hW9 hη cW
  have hBC1 : 1 ≤ B0 * Cw := by nlinarith
  have hBCpos : 0 < B0 * Cw := by linarith
  set ρ := (4 * (B0 * Cw))⁻¹ with hρdef
  have hρ : 0 < ρ := inv_pos.mpr (by positivity)
  set Cdec := 2 * ((cW : ℝ) + 1) * (B0 * Cw) with hCdecdef
  have hCdec1 : 1 ≤ Cdec := by
    have hcW : (1 : ℝ) ≤ (cW : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) cW]
    nlinarith
  refine ⟨ρ, Cdec, hρ, hCdec1, ?_⟩
  intro g Pi Z hZ hPiZ Dec _ kD rD wtD hwt0 hrD hstrat
  have hηPi : η * (Pi.card : ℝ) ≤ ε * Z := by
    have h1 : η * (Pi.card : ℝ) ≤ η * (Cpi * Z) := mul_le_mul_of_nonneg_left hPiZ hη.le
    have h2 : η * Cpi ≤ ε := by
      rw [hηdef]
      calc ε / (Cpi + 1) * Cpi ≤ ε / (Cpi + 1) * (Cpi + 1) :=
            mul_le_mul_of_nonneg_left (by linarith) (div_nonneg hε.le hden.le)
        _ = ε := div_mul_cancel₀ _ hden.ne'
    calc η * (Pi.card : ℝ) ≤ (η * Cpi) * Z := by linarith
      _ ≤ ε * Z := mul_le_mul_of_nonneg_right h2 hZ
  set Kmax := (Finset.univ : Finset Dec).sup kD
  have hsplit : ∑ D : Dec, wtD D =
      ∑ k ∈ range (Kmax + 1), ∑ r ∈ range (cW * (1 + k) + 1),
        ∑ D ∈ Finset.univ.filter (fun D => kD D = k ∧ rD D = r), wtD D := by
    have h1 : ∑ D : Dec, wtD D =
        ∑ k ∈ range (Kmax + 1), ∑ D ∈ Finset.univ.filter (fun D => kD D = k), wtD D := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := kD)
        (fun D _ => mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := kD) (mem_univ D))))]
    rw [h1]
    refine sum_congr rfl fun k _ => ?_
    have h2 := (Finset.sum_fiberwise_of_maps_to (s := Finset.univ.filter (fun D => kD D = k))
      (t := range (cW * (1 + k) + 1)) (g := rD) (f := wtD) fun D hD => ?_).symm
    · rw [h2]
      refine sum_congr rfl fun r _ => ?_
      rw [Finset.filter_filter]
    · have hkD : kD D = k := (mem_filter.mp hD).2
      exact mem_range.mpr (Nat.lt_succ_of_le (hkD ▸ hrD D))
  rw [hsplit]
  have hterm : ∀ k ∈ range (Kmax + 1), ∀ r ∈ range (cW * (1 + k) + 1),
      ∑ D ∈ Finset.univ.filter (fun D => kD D = k ∧ rD D = r), wtD D ≤
        (B0 * Cw) * ((1 : ℝ) / 4) ^ k * Real.exp (ε * Z) := by
    intro k _ r hr
    have hrle : r ≤ cW * (1 + k) := Nat.lt_succ_iff.mp (mem_range.mp hr)
    have hw := (hCw g Pi k r hrle).2
    have hprod : B0 ^ (1 + k) * ρ ^ k * Cw ^ (1 + k) = (B0 * Cw) * ((1 : ℝ) / 4) ^ k := by
      have hBCne : B0 * Cw ≠ 0 := hBCpos.ne'
      rw [hρdef, pow_add, pow_one, pow_add, pow_one]
      have : B0 * B0 ^ k * ((4 * (B0 * Cw))⁻¹) ^ k * (Cw * Cw ^ k) =
          (B0 * Cw) * (B0 * Cw * (4 * (B0 * Cw))⁻¹) ^ k := by
        rw [mul_pow, mul_pow]; ring
      rw [this]
      congr 2
      field_simp
    calc ∑ D ∈ Finset.univ.filter (fun D => kD D = k ∧ rD D = r), wtD D
        ≤ B0 ^ (1 + k) * ρ ^ k * ((SC.Words.witnessLists g Pi r).ncard : ℝ) := hstrat k r
      _ ≤ B0 ^ (1 + k) * ρ ^ k * (Cw ^ (1 + k) * Real.exp (η * (Pi.card : ℝ))) :=
          mul_le_mul_of_nonneg_left hw (mul_nonneg (pow_nonneg (by linarith) _) (pow_nonneg hρ.le _))
      _ = (B0 ^ (1 + k) * ρ ^ k * Cw ^ (1 + k)) * Real.exp (η * (Pi.card : ℝ)) := by ring
      _ = (B0 * Cw) * ((1 : ℝ) / 4) ^ k * Real.exp (η * (Pi.card : ℝ)) := by rw [hprod]
      _ ≤ (B0 * Cw) * ((1 : ℝ) / 4) ^ k * Real.exp (ε * Z) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hηPi) (by positivity)
  have hk_bd : ∀ k ∈ range (Kmax + 1),
      ∑ r ∈ range (cW * (1 + k) + 1),
        ∑ D ∈ Finset.univ.filter (fun D => kD D = k ∧ rD D = r), wtD D ≤
        ((cW : ℝ) + 1) * (B0 * Cw) * ((1 : ℝ) / 2) ^ k * Real.exp (ε * Z) := by
    intro k hk
    have hcard : ((cW * (1 + k) + 1 : ℕ) : ℝ) ≤ ((cW : ℝ) + 1) * ((k : ℝ) + 1) := by
      push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) cW, Nat.cast_nonneg (α := ℝ) k]
    have hpow : ((k : ℝ) + 1) * ((1 : ℝ) / 4) ^ k ≤ ((1 : ℝ) / 2) ^ k := by
      have h1 := nat_add_one_le_two_pow k
      calc ((k : ℝ) + 1) * ((1 : ℝ) / 4) ^ k ≤ (2 : ℝ) ^ k * ((1 : ℝ) / 4) ^ k :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = (2 * ((1 : ℝ) / 4)) ^ k := (mul_pow _ _ _).symm
        _ = ((1 : ℝ) / 2) ^ k := by norm_num
    calc ∑ r ∈ range (cW * (1 + k) + 1),
          ∑ D ∈ Finset.univ.filter (fun D => kD D = k ∧ rD D = r), wtD D
        ≤ ∑ _r ∈ range (cW * (1 + k) + 1),
            (B0 * Cw) * ((1 : ℝ) / 4) ^ k * Real.exp (ε * Z) :=
          sum_le_sum fun r hr => hterm k hk r hr
      _ = ((cW * (1 + k) + 1 : ℕ) : ℝ) * ((B0 * Cw) * ((1 : ℝ) / 4) ^ k * Real.exp (ε * Z)) := by
          rw [sum_const, card_range, nsmul_eq_mul]
      _ ≤ (((cW : ℝ) + 1) * ((k : ℝ) + 1)) * ((B0 * Cw) * ((1 : ℝ) / 4) ^ k * Real.exp (ε * Z)) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = ((cW : ℝ) + 1) * (B0 * Cw) * (((k : ℝ) + 1) * ((1 : ℝ) / 4) ^ k) * Real.exp (ε * Z) := by
          ring
      _ ≤ ((cW : ℝ) + 1) * (B0 * Cw) * ((1 : ℝ) / 2) ^ k * Real.exp (ε * Z) := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
          exact mul_le_mul_of_nonneg_left hpow (by positivity)
  calc ∑ k ∈ range (Kmax + 1), ∑ r ∈ range (cW * (1 + k) + 1),
        ∑ D ∈ Finset.univ.filter (fun D => kD D = k ∧ rD D = r), wtD D
      ≤ ∑ k ∈ range (Kmax + 1),
          ((cW : ℝ) + 1) * (B0 * Cw) * ((1 : ℝ) / 2) ^ k * Real.exp (ε * Z) :=
        sum_le_sum fun k hk => hk_bd k hk
    _ = ((cW : ℝ) + 1) * (B0 * Cw) * (∑ k ∈ range (Kmax + 1), ((1 : ℝ) / 2) ^ k) *
          Real.exp (ε * Z) := by
        rw [← Finset.sum_mul, ← Finset.mul_sum]
    _ ≤ ((cW : ℝ) + 1) * (B0 * Cw) * 2 * Real.exp (ε * Z) := by
        refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
        exact mul_le_mul_of_nonneg_left (sum_half_pow_le_two (Kmax + 1)) (by positivity)
    _ = Cdec * Real.exp (ε * Z) := by rw [hCdecdef]; ring

end CritFPTAS.SCB25
