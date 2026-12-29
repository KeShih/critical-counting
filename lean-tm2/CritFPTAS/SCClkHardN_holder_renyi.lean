import CritFPTAS.SCClkHardDefs
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow

/-!
# CLOCKS-HARD node `holder_renyi` (proof; obligation `scclkhard`)

Proves `SCClkHard.HolderRenyiStmt` (`SCClkHardDefs.lean:302`, `SCClkHardNodes.lean:70`,
`proof/clocks.md:540`).
-/

set_option linter.unusedSectionVars false

noncomputable section

namespace CritFPTAS
namespace SCClkHard
namespace N

open Finset

/-- Hölder with Rényi divergence and power-mean monotonicity (`SCClkHardNodes.lean:70`). -/
theorem holder_renyi : HolderRenyiStmt := by
  intro α R ν π Q c₀ b hc₀ hqb hbeven hν hπ hπ1 habs
  set p : ℝ := 1 + c₀ with hp_def
  set q : ℝ := (1 + c₀) / c₀ with hq_def
  have hp0 : 0 < p := by positivity
  have hq0 : 0 < q := by positivity
  have hq1 : 1 < q := by
    rw [hq_def, one_lt_div hc₀]
    linarith
  have hb0 : (0 : ℝ) < (b : ℝ) := lt_of_lt_of_le (lt_trans zero_lt_one hq1) hqb
  have hpq : p.HolderConjugate q := by
    refine ⟨?_, hp0, hq0⟩
    rw [hp_def, hq_def, inv_one]
    field_simp
  set f : α → ℝ := fun r => if ν r = 0 then 0 else ν r * π r ^ (-c₀ / p)
  set g : α → ℝ := fun r => π r ^ (1 / q) * |Q r|
  have hf0 : ∀ r ∈ R, 0 ≤ f r := by
    intro r hr
    dsimp only [f]
    split_ifs
    · exact le_rfl
    · exact mul_nonneg (hν r hr) (Real.rpow_nonneg (hπ r hr) _)
  have hg0 : ∀ r ∈ R, 0 ≤ g r := fun r hr =>
    mul_nonneg (Real.rpow_nonneg (hπ r hr) _) (abs_nonneg _)
  have hfg : ∀ r ∈ R, ν r * |Q r| = f r * g r := by
    intro r hr
    dsimp only [f, g]
    split_ifs with hν0
    · simp [hν0]
    · have hπne : π r ≠ 0 := fun h0 => hν0 (habs r hr h0)
      have hπpos : 0 < π r := lt_of_le_of_ne (hπ r hr) (Ne.symm hπne)
      have hexp : -c₀ / p + 1 / q = 0 := by
        rw [hp_def, hq_def]
        field_simp
        ring
      calc ν r * |Q r| = ν r * (1 * |Q r|) := by ring
        _ = ν r * (π r ^ (0 : ℝ) * |Q r|) := by rw [Real.rpow_zero]
        _ = ν r * (π r ^ (-c₀ / p + 1 / q) * |Q r|) := by rw [hexp]
        _ = ν r * (π r ^ (-c₀ / p) * π r ^ (1 / q) * |Q r|) := by rw [Real.rpow_add hπpos]
        _ = ν r * π r ^ (-c₀ / p) * (π r ^ (1 / q) * |Q r|) := by ring
  have hfp : ∀ r ∈ R, f r ^ p = if ν r = 0 then 0 else ν r ^ p * π r ^ (-c₀) := by
    intro r hr
    dsimp only [f]
    split_ifs with hν0
    · exact Real.zero_rpow hp0.ne'
    · rw [Real.mul_rpow (hν r hr) (Real.rpow_nonneg (hπ r hr) _),
        ← Real.rpow_mul (hπ r hr), div_mul_cancel₀ _ hp0.ne']
  have hgq : ∀ r ∈ R, g r ^ q = π r * |Q r| ^ q := by
    intro r hr
    dsimp only [g]
    rw [Real.mul_rpow (Real.rpow_nonneg (hπ r hr) _) (abs_nonneg _),
      one_div, Real.rpow_inv_rpow (hπ r hr) hq0.ne']
  have hholder : ∑ r ∈ R, ν r * |Q r| ≤
      (∑ r ∈ R, if ν r = 0 then 0 else ν r ^ p * π r ^ (-c₀)) ^ (1 / p) *
        (∑ r ∈ R, π r * |Q r| ^ q) ^ (1 / q) := by
    calc ∑ r ∈ R, ν r * |Q r| = ∑ r ∈ R, f r * g r := sum_congr rfl hfg
      _ ≤ (∑ r ∈ R, f r ^ p) ^ (1 / p) * (∑ r ∈ R, g r ^ q) ^ (1 / q) :=
        Real.inner_le_Lp_mul_Lq_of_nonneg R hpq hf0 hg0
      _ = (∑ r ∈ R, if ν r = 0 then 0 else ν r ^ p * π r ^ (-c₀)) ^ (1 / p) *
            (∑ r ∈ R, π r * |Q r| ^ q) ^ (1 / q) := by
        rw [sum_congr rfl hfp, sum_congr rfl hgq]
  have hpm : (∑ r ∈ R, π r * |Q r| ^ q) ^ (1 / q) ≤
      (∑ r ∈ R, π r * Q r ^ b) ^ (1 / (b : ℝ)) := by
    have ht1 : 1 ≤ (b : ℝ) / q := (one_le_div hq0).mpr hqb
    have hz0 : ∀ r ∈ R, 0 ≤ |Q r| ^ q := fun r _ => Real.rpow_nonneg (abs_nonneg _) _
    have hmean := Real.rpow_arith_mean_le_arith_mean_rpow R π (fun r => |Q r| ^ q)
      hπ hπ1 hz0 ht1
    have hrhs : ∑ r ∈ R, π r * (|Q r| ^ q) ^ ((b : ℝ) / q) = ∑ r ∈ R, π r * Q r ^ b := by
      refine sum_congr rfl fun r _ => ?_
      rw [← Real.rpow_mul (abs_nonneg _), mul_div_cancel₀ _ hq0.ne',
        Real.rpow_natCast, hbeven.pow_abs]
    rw [hrhs] at hmean
    have hsum0 : 0 ≤ ∑ r ∈ R, π r * |Q r| ^ q :=
      sum_nonneg fun r hr => mul_nonneg (hπ r hr) (hz0 r hr)
    have hstep := Real.rpow_le_rpow (Real.rpow_nonneg hsum0 _) hmean
      (by positivity : (0 : ℝ) ≤ 1 / (b : ℝ))
    rw [← Real.rpow_mul hsum0] at hstep
    have hexp : (b : ℝ) / q * (1 / (b : ℝ)) = 1 / q := by field_simp
    rwa [hexp] at hstep
  have hR0 : 0 ≤ ∑ r ∈ R, if ν r = 0 then 0 else ν r ^ p * π r ^ (-c₀) := by
    refine sum_nonneg fun r hr => ?_
    split_ifs
    · exact le_rfl
    · exact mul_nonneg (Real.rpow_nonneg (hν r hr) _) (Real.rpow_nonneg (hπ r hr) _)
  have hQ0 : 0 ≤ ∑ r ∈ R, π r * Q r ^ b :=
    sum_nonneg fun r hr => mul_nonneg (hπ r hr) (hbeven.pow_nonneg (Q r))
  have habs_le : |∑ r ∈ R, ν r * Q r| ≤
      (∑ r ∈ R, if ν r = 0 then 0 else ν r ^ p * π r ^ (-c₀)) ^ (1 / p) *
        (∑ r ∈ R, π r * Q r ^ b) ^ (1 / (b : ℝ)) := by
    calc |∑ r ∈ R, ν r * Q r|
        ≤ ∑ r ∈ R, |ν r * Q r| := abs_sum_le_sum_abs _ _
      _ = ∑ r ∈ R, ν r * |Q r| :=
          sum_congr rfl fun r hr => by rw [abs_mul, abs_of_nonneg (hν r hr)]
      _ ≤ (∑ r ∈ R, if ν r = 0 then 0 else ν r ^ p * π r ^ (-c₀)) ^ (1 / p) *
            (∑ r ∈ R, π r * |Q r| ^ q) ^ (1 / q) := hholder
      _ ≤ (∑ r ∈ R, if ν r = 0 then 0 else ν r ^ p * π r ^ (-c₀)) ^ (1 / p) *
            (∑ r ∈ R, π r * Q r ^ b) ^ (1 / (b : ℝ)) :=
          mul_le_mul_of_nonneg_left hpm (Real.rpow_nonneg hR0 _)
  have h2p : (1 / p) * (2 : ℝ) = 2 / (1 + c₀) := by rw [hp_def]; ring
  have h2b : (1 / (b : ℝ)) * (2 : ℝ) = 2 / (b : ℝ) := by ring
  calc (∑ r ∈ R, ν r * Q r) ^ 2 = |∑ r ∈ R, ν r * Q r| ^ 2 := (sq_abs _).symm
    _ ≤ ((∑ r ∈ R, if ν r = 0 then 0 else ν r ^ p * π r ^ (-c₀)) ^ (1 / p) *
          (∑ r ∈ R, π r * Q r ^ b) ^ (1 / (b : ℝ))) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) habs_le 2
    _ = ((∑ r ∈ R, if ν r = 0 then 0 else ν r ^ p * π r ^ (-c₀)) ^ (1 / p)) ^ (2 : ℝ) *
          ((∑ r ∈ R, π r * Q r ^ b) ^ (1 / (b : ℝ))) ^ (2 : ℝ) := by
        rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_natCast]
        norm_num
    _ = (∑ r ∈ R, if ν r = 0 then 0 else ν r ^ (1 + c₀) * π r ^ (-c₀)) ^ (2 / (1 + c₀)) *
          (∑ r ∈ R, π r * Q r ^ b) ^ (2 / (b : ℝ)) := by
        rw [← Real.rpow_mul hR0, ← Real.rpow_mul hQ0, h2p, h2b, hp_def]

end N

/-- Frozen node `holder_renyi` in the skeleton namespace (`SCClkHardNodes.lean:70`). -/
theorem holder_renyi_proof : HolderRenyiStmt :=
  N.holder_renyi

end SCClkHard
end CritFPTAS
