import CritFPTAS.AHClip
import CritFPTAS.AHHolder

/-!
# ahm2b node `clip_wsum` (CLIP-W, v1 sub-node of RD11)

Frozen statement: `AHRDNodes.lean:385` (`CritFPTAS.AH.clip_wsum`); design report
`formalization/reports/AHM2-design.md` §10.1, §11.3–§11.4.  `may_assume`: none.

Source (`proof/readout.md:131`): "For `p'>p≥1` the `p`-error is at most `e^{-b(p'-p)/p}‖Y‖_{p'}^{p'/p}`"
— the finite weighted form of `AHClip.clip_Lp_error`.

Proof: the pointwise bound `‖clip_b Y − Y‖^p ≤ e^{−b(p'−p)} ‖Y‖^{p'}` from `AHClip.clip_bounds`
(as in the proof of `clip_Lp_error`), summed with the weights, then the `1/p`-th power.

Reused: `CritFPTAS.AH.clip_bounds` (AHClip), `CritFPTAS.AH.wNorm` (AHHolder); Mathlib
`Real.rpow_le_rpow`, `Real.rpow_le_rpow_of_nonpos`, `Real.rpow_add`, `Real.mul_rpow`, `Real.rpow_mul`,
`Real.exp_mul`.
-/

namespace CritFPTAS.AH.N

open Finset

theorem clip_wsum {Ω : Type*} [Fintype Ω] (m : Ω → ℝ) (hm : ∀ ω, 0 ≤ m ω) {p p' : ℝ}
    (hp : 1 ≤ p) (hpp' : p < p') (Y : Ω → ℂ) (b : ℝ) :
    wNorm m p (fun ω => clip b (Y ω) - Y ω) ≤
      Real.exp (-b * (p' - p) / p) * wNorm m p' Y ^ (p' / p) := by
  have hp0 : 0 < p := by linarith
  have hp'0 : 0 < p' := by linarith
  have hpt : ∀ ω, ‖clip b (Y ω) - Y ω‖ ^ p ≤ Real.exp (-b * (p' - p)) * ‖Y ω‖ ^ p' := by
    intro ω
    obtain ⟨-, hb2⟩ := clip_bounds b (Y ω)
    split_ifs at hb2 with hle
    · have h0 : ‖clip b (Y ω) - Y ω‖ = 0 := le_antisymm hb2 (norm_nonneg _)
      rw [h0, Real.zero_rpow hp0.ne']
      positivity
    · rw [not_le] at hle
      have hY0 : 0 < ‖Y ω‖ := lt_trans (Real.exp_pos b) hle
      have hneg : ‖Y ω‖ ^ (-(p' - p)) ≤ Real.exp (-b * (p' - p)) := by
        have e1 : Real.exp (-b * (p' - p)) = Real.exp b ^ (-(p' - p)) := by
          rw [← Real.exp_mul]; ring_nf
        rw [e1]
        exact Real.rpow_le_rpow_of_nonpos (Real.exp_pos b) hle.le (by linarith)
      calc ‖clip b (Y ω) - Y ω‖ ^ p ≤ ‖Y ω‖ ^ p :=
            Real.rpow_le_rpow (norm_nonneg _) hb2 hp0.le
        _ = ‖Y ω‖ ^ p' * ‖Y ω‖ ^ (-(p' - p)) := by
            rw [← Real.rpow_add hY0]; ring_nf
        _ ≤ ‖Y ω‖ ^ p' * Real.exp (-b * (p' - p)) :=
            mul_le_mul_of_nonneg_left hneg (Real.rpow_nonneg (norm_nonneg _) _)
        _ = Real.exp (-b * (p' - p)) * ‖Y ω‖ ^ p' := by ring
  have hsum : ∑ ω, m ω * ‖clip b (Y ω) - Y ω‖ ^ p ≤
      Real.exp (-b * (p' - p)) * ∑ ω, m ω * ‖Y ω‖ ^ p' := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun ω _ => ?_
    calc m ω * ‖clip b (Y ω) - Y ω‖ ^ p ≤ m ω * (Real.exp (-b * (p' - p)) * ‖Y ω‖ ^ p') :=
          mul_le_mul_of_nonneg_left (hpt ω) (hm ω)
      _ = Real.exp (-b * (p' - p)) * (m ω * ‖Y ω‖ ^ p') := by ring
  have hS0 : 0 ≤ ∑ ω, m ω * ‖Y ω‖ ^ p' :=
    Finset.sum_nonneg fun ω _ => mul_nonneg (hm ω) (Real.rpow_nonneg (norm_nonneg _) _)
  have hL0 : 0 ≤ ∑ ω, m ω * ‖clip b (Y ω) - Y ω‖ ^ p :=
    Finset.sum_nonneg fun ω _ => mul_nonneg (hm ω) (Real.rpow_nonneg (norm_nonneg _) _)
  unfold wNorm
  calc (∑ ω, m ω * ‖clip b (Y ω) - Y ω‖ ^ p) ^ (1 / p)
      ≤ (Real.exp (-b * (p' - p)) * ∑ ω, m ω * ‖Y ω‖ ^ p') ^ (1 / p) :=
        Real.rpow_le_rpow hL0 hsum (by positivity)
    _ = Real.exp (-b * (p' - p) / p) * ((∑ ω, m ω * ‖Y ω‖ ^ p') ^ (1 / p')) ^ (p' / p) := by
        rw [Real.mul_rpow (Real.exp_pos _).le hS0, ← Real.exp_mul, ← Real.rpow_mul hS0]
        congr 2
        · ring
        · field_simp

end CritFPTAS.AH.N
