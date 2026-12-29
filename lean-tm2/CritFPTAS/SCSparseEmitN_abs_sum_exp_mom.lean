import CritFPTAS.SCSparseEmitDefs

/-!
# SPARSE-EMIT node [ABS-SUM-EXP-MOM] `abs_sum_exp_mom` (PROVED)

Proves `AbsSumExpMomStmt` (`SCSparseEmitDefs.lean`, `proof/sparse.md:260–268`).
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace CritFPTAS
namespace SCSparseEmit
namespace N

open Finset

/-- Finite-space `|X|` moment, sum convexity, tilt Cauchy–Schwarz, small-power (`proof/sparse.md:260–268`). -/
theorem abs_sum_exp_mom_proof : AbsSumExpMomStmt := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Part 1: `|X|` exponential moment
    intro Ω _ μ X A K₀ K₁ h hμ0 hμ1 hA hK₀ hK₁ hh hm hsg
    set m : ℝ := ∑ ω, μ ω * X ω
    have hpt : ∀ ω, Real.exp (h * |X ω|) ≤ Real.exp (h * X ω) + Real.exp (-h * X ω) := fun ω => by
      rcases le_or_gt 0 (X ω) with hx | hx
      · rw [abs_of_nonneg hx]; linarith [Real.exp_pos (-h * X ω)]
      · rw [abs_of_neg hx, mul_neg, ← neg_mul]; linarith [Real.exp_pos (h * X ω)]
    have hpm : ∀ s : ℝ, |s| = h →
        ∑ ω, μ ω * Real.exp (s * X ω) ≤ Real.exp ((h * K₀ + h ^ 2 * K₁) * A) := by
      intro s hs
      have hfac : ∑ ω, μ ω * Real.exp (s * X ω) =
          Real.exp (s * m) * ∑ ω, μ ω * Real.exp (s * (X ω - m)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun ω _ => ?_
        rw [← mul_assoc, mul_comm (Real.exp (s * m)) (μ ω), mul_assoc, ← Real.exp_add]
        congr 2; ring
      rw [hfac]
      have hsm : s * m ≤ h * K₀ * A := by
        calc s * m ≤ |s * m| := le_abs_self _
          _ = |s| * |m| := abs_mul s m
          _ = h * |m| := by rw [hs]
          _ ≤ h * (K₀ * A) := mul_le_mul_of_nonneg_left hm hh
          _ = h * K₀ * A := by ring
      have hs2 : s ^ 2 = h ^ 2 := by rw [← sq_abs s, hs]
      have h1 : Real.exp (s * m) ≤ Real.exp (h * K₀ * A) := Real.exp_le_exp.2 hsm
      have h2 := hsg s
      rw [hs2] at h2
      calc Real.exp (s * m) * ∑ ω, μ ω * Real.exp (s * (X ω - m))
          ≤ Real.exp (h * K₀ * A) * Real.exp (h ^ 2 * K₁ * A) :=
            mul_le_mul h1 h2 (Finset.sum_nonneg fun ω _ => mul_nonneg (hμ0 ω) (Real.exp_pos _).le)
              (Real.exp_pos _).le
        _ = Real.exp ((h * K₀ + h ^ 2 * K₁) * A) := by rw [← Real.exp_add]; congr 1; ring
    have hpos := hpm h (abs_of_nonneg hh)
    have hneg := hpm (-h) (by rw [abs_neg, abs_of_nonneg hh])
    calc ∑ ω, μ ω * Real.exp (h * |X ω|)
        ≤ ∑ ω, μ ω * (Real.exp (h * X ω) + Real.exp (-h * X ω)) :=
          Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (hpt ω) (hμ0 ω)
      _ = (∑ ω, μ ω * Real.exp (h * X ω)) + ∑ ω, μ ω * Real.exp (-h * X ω) := by
          simp only [mul_add, Finset.sum_add_distrib]
      _ ≤ 2 * Real.exp ((h * K₀ + h ^ 2 * K₁) * A) := by linarith
      _ = Real.exp (Real.log 2 + (h * K₀ + h ^ 2 * K₁) * A) := by
          rw [Real.exp_add, Real.exp_log (by norm_num)]
      _ ≤ Real.exp ((Real.log 2 + h * K₀ + h ^ 2 * K₁) * A) := by
          refine Real.exp_le_exp.2 ?_
          have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
          nlinarith
  · -- Part 2: Finite-sum exponential moment by Jensen on `exp`
    intro Ω _ K hK μ X A C h hμ0 hμ1 hh hX
    have hKpos : (0 : ℝ) < K := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hK)
    have hpt : ∀ ω, Real.exp (h * ∑ j : Fin K, X j ω) ≤
        ((K : ℝ)⁻¹) * ∑ j : Fin K, Real.exp (((K : ℝ) * h) * X j ω) := fun ω => by
      have hw0 : ∀ j ∈ (univ : Finset (Fin K)), (0 : ℝ) ≤ (K : ℝ)⁻¹ := fun _ _ => inv_nonneg.2 hKpos.le
      have hw1 : ∑ _j ∈ (univ : Finset (Fin K)), (K : ℝ)⁻¹ = 1 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          mul_inv_cancel₀ hKpos.ne']
      have hconv := convexOn_exp.map_sum_le hw0 hw1 (fun _ _ => Set.mem_univ _)
        (p := fun j : Fin K => ((K : ℝ) * h) * X j ω)
      simp only [smul_eq_mul] at hconv
      have harg : ∑ j : Fin K, (K : ℝ)⁻¹ * (((K : ℝ) * h) * X j ω) = h * ∑ j : Fin K, X j ω := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        field_simp [hKpos.ne']
      rw [harg, ← Finset.mul_sum] at hconv
      exact hconv
    calc ∑ ω, μ ω * Real.exp (h * ∑ j : Fin K, X j ω)
        ≤ ∑ ω, μ ω * (((K : ℝ)⁻¹) * ∑ j : Fin K, Real.exp (((K : ℝ) * h) * X j ω)) :=
          Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (hpt ω) (hμ0 ω)
      _ = ((K : ℝ)⁻¹) * ∑ j : Fin K, ∑ ω, μ ω * Real.exp (((K : ℝ) * h) * X j ω) := by
          have hL : ∑ ω, μ ω * ((K : ℝ)⁻¹ * ∑ j : Fin K, Real.exp (((K : ℝ) * h) * X j ω)) =
              ∑ ω, ∑ j : Fin K, μ ω * ((K : ℝ)⁻¹ * Real.exp (((K : ℝ) * h) * X j ω)) :=
            Finset.sum_congr rfl fun ω _ => by
              rw [Finset.mul_sum, Finset.mul_sum]
          rw [hL, Finset.sum_comm, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun ω _ => by ring
      _ ≤ ((K : ℝ)⁻¹) * ∑ _j : Fin K, Real.exp (C ((K : ℝ) * h) * A) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => ?_) (inv_nonneg.2 hKpos.le)
          exact hX j ((K : ℝ) * h) (mul_nonneg hKpos.le hh)
      _ = Real.exp (C ((K : ℝ) * h) * A) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
            inv_mul_cancel₀ hKpos.ne', one_mul]
  · -- Part 3: Tilt Cauchy–Schwarz bound
    intro Ω _ μ f T A C₀ C₂ CT h hμ0 hμ1 hA hC₀ hC₂ hCT hh hT hmean hf2 hT2
    have hden_lb : Real.exp (-C₀ * A) ≤ ∑ ω, μ ω * Real.exp (f ω) := by
      have hj := convexOn_exp.map_sum_le (fun ω _ => hμ0 ω) hμ1 (fun _ _ => Set.mem_univ _) (p := f)
      simp only [smul_eq_mul] at hj
      exact (Real.exp_le_exp.2 hmean).trans hj
    have hden_pos : 0 < ∑ ω, μ ω * Real.exp (f ω) := lt_of_lt_of_le (Real.exp_pos _) hden_lb
    refine ⟨hden_pos, ?_⟩
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset Ω)
      (fun ω => Real.sqrt (μ ω) * Real.exp (f ω))
      (fun ω => Real.sqrt (μ ω) * Real.exp (h * T ω))
    have hL : ∑ ω, (Real.sqrt (μ ω) * Real.exp (f ω)) * (Real.sqrt (μ ω) * Real.exp (h * T ω)) =
        ∑ ω, μ ω * (Real.exp (f ω) * Real.exp (h * T ω)) :=
      Finset.sum_congr rfl fun ω _ => by
        calc (Real.sqrt (μ ω) * Real.exp (f ω)) * (Real.sqrt (μ ω) * Real.exp (h * T ω))
            = (Real.sqrt (μ ω) * Real.sqrt (μ ω)) * (Real.exp (f ω) * Real.exp (h * T ω)) := by ring
          _ = μ ω * (Real.exp (f ω) * Real.exp (h * T ω)) := by rw [Real.mul_self_sqrt (hμ0 ω)]
    have hR1 : ∑ ω, (Real.sqrt (μ ω) * Real.exp (f ω)) ^ 2 = ∑ ω, μ ω * Real.exp (2 * f ω) :=
      Finset.sum_congr rfl fun ω _ => by
        rw [mul_pow, Real.sq_sqrt (hμ0 ω), ← Real.exp_nat_mul]; push_cast; rfl
    have hR2 : ∑ ω, (Real.sqrt (μ ω) * Real.exp (h * T ω)) ^ 2 = ∑ ω, μ ω * Real.exp (2 * h * T ω) :=
      Finset.sum_congr rfl fun ω _ => by
        rw [mul_pow, Real.sq_sqrt (hμ0 ω), ← Real.exp_nat_mul]; push_cast; congr 2; ring
    rw [hL, hR1, hR2] at hcs
    have hnum_sq : (∑ ω, μ ω * (Real.exp (f ω) * Real.exp (h * T ω))) ^ 2 ≤
        (Real.exp (((C₂ + CT) / 2) * A)) ^ 2 := by
      have hprod : (∑ ω, μ ω * Real.exp (2 * f ω)) * (∑ ω, μ ω * Real.exp (2 * h * T ω)) ≤
          Real.exp (C₂ * A) * Real.exp (CT * A) :=
        mul_le_mul hf2 hT2
          (Finset.sum_nonneg fun ω _ => mul_nonneg (hμ0 ω) (Real.exp_pos _).le)
          (Real.exp_pos _).le
      have hexp : Real.exp (C₂ * A) * Real.exp (CT * A) = (Real.exp (((C₂ + CT) / 2) * A)) ^ 2 := by
        rw [← Real.exp_add, ← Real.exp_nat_mul]; push_cast; congr 1; ring
      exact hcs.trans (hprod.trans_eq hexp)
    have hnum_le : ∑ ω, μ ω * (Real.exp (f ω) * Real.exp (h * T ω)) ≤
        Real.exp (((C₂ + CT) / 2) * A) := by
      nlinarith [sq_nonneg (∑ ω, μ ω * (Real.exp (f ω) * Real.exp (h * T ω)) -
        Real.exp (((C₂ + CT) / 2) * A)),
        Finset.sum_nonneg (s := univ) (fun ω _ => mul_nonneg (hμ0 ω)
          (mul_nonneg (Real.exp_pos (f ω)).le (Real.exp_pos (h * T ω)).le)),
        Real.exp_pos (((C₂ + CT) / 2) * A)]
    rw [div_le_iff₀ hden_pos]
    calc ∑ ω, μ ω * (Real.exp (f ω) * Real.exp (h * T ω))
        ≤ Real.exp (((C₂ + CT) / 2) * A) := hnum_le
      _ = Real.exp (((C₂ + 2 * C₀ + CT) / 2) * A) * Real.exp (-C₀ * A) := by
          rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (((C₂ + 2 * C₀ + CT) / 2) * A) * ∑ ω, μ ω * Real.exp (f ω) :=
          mul_le_mul_of_nonneg_left hden_lb (Real.exp_pos _).le
  · -- Part 4: Small-power inequality via convexity of `exp` at `T ω - M` and `0`
    intro Ω _ w T η M hw0 hw1 hT hη0 hη1 hM hbd
    have hpt : ∀ ω, Real.exp (η * (T ω - M)) ≤ η * Real.exp (T ω - M) + (1 - η) := fun ω => by
      have hc := convexOn_exp.2 (Set.mem_univ (T ω - M)) (Set.mem_univ (0 : ℝ))
        hη0 (show (0 : ℝ) ≤ 1 - η by linarith) (by ring)
      simp only [smul_eq_mul, mul_zero, add_zero, Real.exp_zero, mul_one] at hc
      exact hc
    have havg : ∑ ω, w ω * Real.exp (η * (T ω - M)) ≤ 1 := by
      have hnorm : ∑ ω, w ω * Real.exp (T ω - M) ≤ 1 := by
        have h1 : ∑ ω, w ω * Real.exp (T ω - M) =
            Real.exp (-M) * ∑ ω, w ω * Real.exp (T ω) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun ω _ => ?_
          rw [← mul_assoc, mul_comm (Real.exp (-M)) (w ω), mul_assoc, ← Real.exp_add]
          congr 2; ring
        rw [h1]
        calc Real.exp (-M) * ∑ ω, w ω * Real.exp (T ω)
            ≤ Real.exp (-M) * Real.exp M := mul_le_mul_of_nonneg_left hbd (Real.exp_pos _).le
          _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      calc ∑ ω, w ω * Real.exp (η * (T ω - M))
          ≤ ∑ ω, w ω * (η * Real.exp (T ω - M) + (1 - η)) :=
            Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (hpt ω) (hw0 ω)
        _ = η * (∑ ω, w ω * Real.exp (T ω - M)) + (1 - η) * ∑ ω, w ω := by
            rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun ω _ => by ring
        _ ≤ η * 1 + (1 - η) * 1 := by rw [hw1]; nlinarith
        _ = 1 := by ring
    have hfac : ∑ ω, w ω * Real.exp (η * T ω) =
        Real.exp (η * M) * ∑ ω, w ω * Real.exp (η * (T ω - M)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ω _ => ?_
      rw [← mul_assoc, mul_comm (Real.exp (η * M)) (w ω), mul_assoc, ← Real.exp_add]
      congr 2; ring
    rw [hfac]
    calc Real.exp (η * M) * ∑ ω, w ω * Real.exp (η * (T ω - M))
        ≤ Real.exp (η * M) * 1 := mul_le_mul_of_nonneg_left havg (Real.exp_pos _).le
      _ = Real.exp (η * M) := mul_one _

end N
end SCSparseEmit
end CritFPTAS
