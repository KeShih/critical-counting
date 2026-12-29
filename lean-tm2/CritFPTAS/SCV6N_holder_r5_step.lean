import CritFPTAS.SCV6Defs
import Mathlib.Analysis.MeanInequalities

/-!
# SC-V6 node `holder_r5_step`: finite-space Hölder + Jensen bound and reciprocal power bound (`proof/pivots.md:94–101`)
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace CritFPTAS
namespace SCV6
namespace N

open Finset

/-- Weighted Jensen for `x ↦ x^θ` (`0 ≤ θ ≤ 1`) via `Real.geom_mean_le_arith_mean2_weighted`. -/
private lemma rpow_weighted_le {Ω : Type*} [Fintype Ω] (μ f : Ω → ℝ) (θ : ℝ)
    (hμ0 : ∀ ω, 0 ≤ μ ω) (hμ1 : ∑ ω, μ ω = 1) (hf : ∀ ω, 0 < f ω)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    ∑ ω, μ ω * f ω ^ θ ≤ (∑ ω, μ ω * f ω) ^ θ := by
  set S : ℝ := ∑ ω, μ ω * f ω
  have hSpos : 0 < S := by
    have hex : ∃ ω, 0 < μ ω := by
      by_contra h
      push Not at h
      have h0 : ∑ ω, μ ω = 0 := Finset.sum_eq_zero fun ω _ => le_antisymm (h ω) (hμ0 ω)
      linarith
    obtain ⟨ω₀, hω₀⟩ := hex
    exact Finset.sum_pos' (fun ω _ => mul_nonneg (hμ0 ω) (hf ω).le)
      ⟨ω₀, Finset.mem_univ _, mul_pos hω₀ (hf ω₀)⟩
  have hSθ : 0 < S ^ θ := Real.rpow_pos_of_pos hSpos θ
  rw [← div_le_one hSθ, Finset.sum_div]
  have hpt : ∀ ω : Ω, μ ω * f ω ^ θ / S ^ θ ≤ μ ω * (θ * (f ω / S) + (1 - θ)) := by
    intro ω
    have h1 : f ω ^ θ / S ^ θ = (f ω / S) ^ θ * (1 : ℝ) ^ (1 - θ) := by
      rw [Real.one_rpow, mul_one, Real.div_rpow (hf ω).le hSpos.le]
    have h2 : (f ω / S) ^ θ * (1 : ℝ) ^ (1 - θ) ≤ θ * (f ω / S) + (1 - θ) * 1 :=
      Real.geom_mean_le_arith_mean2_weighted hθ0 (by linarith)
        (div_nonneg (hf ω).le hSpos.le) zero_le_one (by ring)
    rw [mul_div_assoc, h1]
    exact mul_le_mul_of_nonneg_left (by linarith) (hμ0 ω)
  calc ∑ ω, μ ω * f ω ^ θ / S ^ θ
      ≤ ∑ ω, μ ω * (θ * (f ω / S) + (1 - θ)) := Finset.sum_le_sum fun ω _ => hpt ω
    _ = θ * (∑ ω, μ ω * f ω) / S + (1 - θ) * ∑ ω, μ ω := by
        simp_rw [mul_add, Finset.sum_add_distrib]
        congr 1
        · rw [Finset.mul_sum, Finset.sum_div]
          refine Finset.sum_congr rfl fun ω _ => by ring
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun ω _ => by ring
    _ = θ * (S / S) + (1 - θ) * 1 := by rw [hμ1, mul_div_assoc]
    _ = 1 := by rw [div_self hSpos.ne']; ring

/-- Weighted Hölder `∑ w · a^γ · b^{1−γ} ≤ (∑ w · a)^γ · (∑ w · b)^{1−γ}` for `0 ≤ γ ≤ 1`. -/
private lemma holder_weighted_le {Ω : Type*} [Fintype Ω] (w a b : Ω → ℝ) (γ : ℝ)
    (hw0 : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω, w ω = 1) (ha : ∀ ω, 0 < a ω) (hb : ∀ ω, 0 < b ω)
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    ∑ ω, w ω * (a ω ^ γ * b ω ^ (1 - γ)) ≤
      (∑ ω, w ω * a ω) ^ γ * (∑ ω, w ω * b ω) ^ (1 - γ) := by
  have hex : ∃ ω, 0 < w ω := by
    by_contra h
    push Not at h
    have h0 : ∑ ω, w ω = 0 := Finset.sum_eq_zero fun ω _ => le_antisymm (h ω) (hw0 ω)
    linarith
  obtain ⟨ω₀, hω₀⟩ := hex
  set S1 : ℝ := ∑ ω, w ω * a ω
  set S2 : ℝ := ∑ ω, w ω * b ω
  have hS1 : 0 < S1 := Finset.sum_pos' (fun ω _ => mul_nonneg (hw0 ω) (ha ω).le)
    ⟨ω₀, Finset.mem_univ _, mul_pos hω₀ (ha ω₀)⟩
  have hS2 : 0 < S2 := Finset.sum_pos' (fun ω _ => mul_nonneg (hw0 ω) (hb ω).le)
    ⟨ω₀, Finset.mem_univ _, mul_pos hω₀ (hb ω₀)⟩
  have hden : 0 < S1 ^ γ * S2 ^ (1 - γ) :=
    mul_pos (Real.rpow_pos_of_pos hS1 _) (Real.rpow_pos_of_pos hS2 _)
  rw [← div_le_one hden, Finset.sum_div]
  have hpt : ∀ ω : Ω, w ω * (a ω ^ γ * b ω ^ (1 - γ)) / (S1 ^ γ * S2 ^ (1 - γ)) ≤
      w ω * (γ * (a ω / S1) + (1 - γ) * (b ω / S2)) := by
    intro ω
    have h1 : a ω ^ γ * b ω ^ (1 - γ) / (S1 ^ γ * S2 ^ (1 - γ)) =
        (a ω / S1) ^ γ * (b ω / S2) ^ (1 - γ) := by
      rw [Real.div_rpow (ha ω).le hS1.le, Real.div_rpow (hb ω).le hS2.le]
      ring
    have h2 : (a ω / S1) ^ γ * (b ω / S2) ^ (1 - γ) ≤ γ * (a ω / S1) + (1 - γ) * (b ω / S2) :=
      Real.geom_mean_le_arith_mean2_weighted hγ0 (by linarith)
        (div_nonneg (ha ω).le hS1.le) (div_nonneg (hb ω).le hS2.le) (by ring)
    rw [mul_div_assoc, h1]
    exact mul_le_mul_of_nonneg_left h2 (hw0 ω)
  calc ∑ ω, w ω * (a ω ^ γ * b ω ^ (1 - γ)) / (S1 ^ γ * S2 ^ (1 - γ))
      ≤ ∑ ω, w ω * (γ * (a ω / S1) + (1 - γ) * (b ω / S2)) :=
        Finset.sum_le_sum fun ω _ => hpt ω
    _ = γ * ((∑ ω, w ω * a ω) / S1) + (1 - γ) * ((∑ ω, w ω * b ω) / S2) := by
        simp_rw [mul_add, Finset.sum_add_distrib]
        congr 1
        · rw [mul_div_assoc', Finset.mul_sum, Finset.sum_div]
          refine Finset.sum_congr rfl fun ω _ => by ring
        · rw [mul_div_assoc', Finset.mul_sum, Finset.sum_div]
          refine Finset.sum_congr rfl fun ω _ => by ring
    _ = γ * 1 + (1 - γ) * 1 := by rw [div_self hS1.ne', div_self hS2.ne']
    _ = 1 := by ring

/-- Finite-space Hölder + Jensen bound for `(R4)/(R5)` and reciprocal power bound (`proof/pivots.md:94–101`). -/
theorem holder_r5_step_proof : HolderR5StepStmt := by
  constructor
  · intro Ω _ w J A γ ξ cA CA Z0 hw0 hw1 hJ hA hγ0 hγ1 hξ0 hξcA hCA hZ0
    dsimp only
    intro hR5a hR5b
    have hcA0 : 0 < cA := lt_of_lt_of_le hξ0 hξcA
    set N : ℝ := ∑ ω, w ω * J ω
    have hNpos : 0 < N := by
      have hex : ∃ ω, 0 < w ω := by
        by_contra h
        push Not at h
        have h0 : ∑ ω, w ω = 0 := Finset.sum_eq_zero fun ω _ => le_antisymm (h ω) (hw0 ω)
        linarith
      obtain ⟨ω₀, hω₀⟩ := hex
      exact Finset.sum_pos' (fun ω _ => mul_nonneg (hw0 ω) (hJ ω).le)
        ⟨ω₀, Finset.mem_univ _, mul_pos hω₀ (hJ ω₀)⟩
    set θ : ℝ := ξ / cA
    have hθ0 : 0 ≤ θ := div_nonneg hξ0.le hcA0.le
    have hθ1 : θ ≤ 1 := (div_le_one hcA0).2 hξcA
    have hexp_pow : ∀ ω, Real.exp (ξ * A ω) = Real.exp (cA * A ω) ^ θ := fun ω => by
      rw [← Real.exp_mul]
      congr 1
      dsimp only [θ]
      field_simp
    -- Bound S₂ = ∑ w · exp(ξ A) ≤ exp(θ CA Z0).
    have hS2 : ∑ ω, w ω * Real.exp (ξ * A ω) ≤ Real.exp (θ * CA * Z0) := by
      simp_rw [hexp_pow]
      calc ∑ ω, w ω * Real.exp (cA * A ω) ^ θ
          ≤ (∑ ω, w ω * Real.exp (cA * A ω)) ^ θ :=
            rpow_weighted_le w (fun ω => Real.exp (cA * A ω)) θ hw0 hw1
              (fun _ => Real.exp_pos _) hθ0 hθ1
        _ ≤ Real.exp (CA * Z0) ^ θ :=
            Real.rpow_le_rpow (Finset.sum_nonneg fun ω _ => mul_nonneg (hw0 ω) (Real.exp_pos _).le)
              hR5a hθ0
        _ = Real.exp (θ * CA * Z0) := by rw [← Real.exp_mul]; congr 1; ring
    -- Bound S₁ = ∑ w · J · exp(ξ A) ≤ N * exp(θ CA Z0).
    let μ : Ω → ℝ := fun ω => w ω * J ω / N
    have hμ0 : ∀ ω, 0 ≤ μ ω := fun ω => div_nonneg (mul_nonneg (hw0 ω) (hJ ω).le) hNpos.le
    have hμ1 : ∑ ω, μ ω = 1 := by
      dsimp only [μ]; rw [← Finset.sum_div, div_self hNpos.ne']
    have hS1_div : (∑ ω, w ω * (J ω * Real.exp (ξ * A ω))) / N ≤ Real.exp (θ * CA * Z0) := by
      have hlhs : (∑ ω, w ω * (J ω * Real.exp (ξ * A ω))) / N =
          ∑ ω, μ ω * Real.exp (cA * A ω) ^ θ := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun ω _ => ?_
        rw [hexp_pow]; dsimp only [μ]; ring
      have hrhs : ∑ ω, μ ω * Real.exp (cA * A ω) =
          (∑ ω, w ω * (J ω * Real.exp (cA * A ω))) / N := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun ω _ => by dsimp only [μ]; ring
      rw [hlhs]
      calc ∑ ω, μ ω * Real.exp (cA * A ω) ^ θ
          ≤ (∑ ω, μ ω * Real.exp (cA * A ω)) ^ θ :=
            rpow_weighted_le μ (fun ω => Real.exp (cA * A ω)) θ hμ0 hμ1
              (fun _ => Real.exp_pos _) hθ0 hθ1
        _ ≤ Real.exp (CA * Z0) ^ θ := by
            rw [hrhs]
            exact Real.rpow_le_rpow
              (div_nonneg (Finset.sum_nonneg fun ω _ =>
                mul_nonneg (hw0 ω) (mul_nonneg (hJ ω).le (Real.exp_pos _).le)) hNpos.le)
              hR5b hθ0
        _ = Real.exp (θ * CA * Z0) := by rw [← Real.exp_mul]; congr 1; ring
    have hS1 : ∑ ω, w ω * (J ω * Real.exp (ξ * A ω)) ≤ N * Real.exp (θ * CA * Z0) := by
      have := (div_le_iff₀ hNpos).1 hS1_div
      linarith
    -- Combine via weighted Hölder.
    have hrew : ∀ ω, w ω * (J ω ^ γ * Real.exp (ξ * A ω)) =
        w ω * ((J ω * Real.exp (ξ * A ω)) ^ γ * Real.exp (ξ * A ω) ^ (1 - γ)) := fun ω => by
      rw [Real.mul_rpow (hJ ω).le (Real.exp_pos _).le, mul_assoc,
        ← Real.rpow_add (Real.exp_pos _)]
      simp
    simp_rw [hrew]
    have hHold := holder_weighted_le w (fun ω => J ω * Real.exp (ξ * A ω))
      (fun ω => Real.exp (ξ * A ω)) γ hw0 hw1
      (fun ω => mul_pos (hJ ω) (Real.exp_pos _)) (fun _ => Real.exp_pos _) hγ0 hγ1
    have hS1nn : 0 ≤ ∑ ω, w ω * (J ω * Real.exp (ξ * A ω)) :=
      Finset.sum_nonneg fun ω _ => mul_nonneg (hw0 ω) (mul_nonneg (hJ ω).le (Real.exp_pos _).le)
    have hS2nn : 0 ≤ ∑ ω, w ω * Real.exp (ξ * A ω) :=
      Finset.sum_nonneg fun ω _ => mul_nonneg (hw0 ω) (Real.exp_pos _).le
    calc ∑ ω, w ω * ((J ω * Real.exp (ξ * A ω)) ^ γ * Real.exp (ξ * A ω) ^ (1 - γ))
        ≤ (∑ ω, w ω * (J ω * Real.exp (ξ * A ω))) ^ γ *
            (∑ ω, w ω * Real.exp (ξ * A ω)) ^ (1 - γ) := hHold
      _ ≤ (N * Real.exp (θ * CA * Z0)) ^ γ * Real.exp (θ * CA * Z0) ^ (1 - γ) :=
          mul_le_mul (Real.rpow_le_rpow hS1nn hS1 hγ0)
            (Real.rpow_le_rpow hS2nn hS2 (by linarith))
            (Real.rpow_nonneg hS2nn _)
            (Real.rpow_nonneg (mul_nonneg hNpos.le (Real.exp_pos _).le) _)
      _ = N ^ γ * (Real.exp (θ * CA * Z0) ^ γ * Real.exp (θ * CA * Z0) ^ (1 - γ)) := by
          rw [Real.mul_rpow hNpos.le (Real.exp_pos _).le, mul_assoc]
      _ = N ^ γ * Real.exp ((CA / cA) * ξ * Z0) := by
          rw [← Real.rpow_add (Real.exp_pos _)]
          simp only [add_sub_cancel, Real.rpow_one]
          congr 2
          dsimp only [θ]
          ring
  · intro N M γ hN hM1 hNinv hγ0 hγ1
    rcases le_or_gt 1 N with hN1 | hN1
    · have h1 : N ^ γ ≤ N := by
        simpa using Real.rpow_le_rpow_of_exponent_le hN1 hγ1
      calc N ^ γ / N ≤ N / N := div_le_div_of_nonneg_right h1 hN.le
        _ = 1 := div_self hN.ne'
        _ ≤ M := hM1
    · have h1 : N ^ γ ≤ 1 := by
        simpa using Real.rpow_le_rpow_of_exponent_ge hN hN1.le hγ0
      calc N ^ γ / N ≤ 1 / N := div_le_div_of_nonneg_right h1 hN.le
        _ = N⁻¹ := one_div N
        _ ≤ M := hNinv

end N
end SCV6
end CritFPTAS
