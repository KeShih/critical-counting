import CritFPTAS.RD13LDefs

/-!
# RD13 node proof: `nonvac_toy` (P16; `AHM2v2Check.lean` `toy_r19Int`, `Probe2A5Core.lean` `toy_r3`)
-/

noncomputable section

namespace CritFPTAS.RD13L.N

open Finset Real MeasureTheory CritFPTAS.RD13L
open CritFPTAS.Probe2A5 (zWord toyμ toyF)

/-- The toy data satisfy every hypothesis of `rd13_core` with fixed constants, with window sum `(t+1)e^{−1}` (P16; `AHM2v2Check.lean` `toy_r19Int`). -/
theorem nonvac_toy_proof (d : ℕ) : NonVacStmt d := by
  intro Zfam hZ V _ _ P t
  obtain ⟨cQ, CQ, hcQ, hAt⟩ := (Probe2A5.isPathCost_iff_at Zfam).1 hZ
  have hZ1 : ∀ w : Word d t, 1 ≤ zWord P Zfam w := fun w =>
    (hAt V P.GS (fun v => P.GS_degree_le v)).1 _
  refine ⟨Probe2A5.toyμ_nonneg (t + 1), (Probe2A5.toyμ_sum (t + 1)).le, ?_, ?_, ?_, ?_, ?_,
    fun _ _ _ => measurable_of_finite _, fun _ _ _ => measurable_of_finite _, ?_⟩
  · intro w _ σ τ i _
    exact ⟨by simp [toyFc, rowTel], fun r hr => absurd hr (Nat.not_lt_zero r)⟩
  · intro w _ σ τ s hs m' hm'
    show (if σ = true ∧ m' = 1 then (1 : ℝ) else 0) ^ 2 ≤
      1 * ∑ i ∈ (range (t + 1)).filter (fun i => s ≤ i ∧ i + 1 ≤ s + m'),
        (if σ = true then (1 : ℝ) else 0) ^ 2
    have hmem : s ∈ (range (t + 1)).filter (fun i => s ≤ i ∧ i + 1 ≤ s + m') := by
      rw [mem_filter]
      refine ⟨hs, le_rfl, ?_⟩
      have := (mem_Icc.1 hm').1
      omega
    cases σ
    · simp
    · have hle : (if m' = 1 then (1 : ℝ) else 0) ^ 2 ≤ 1 := by split_ifs <;> norm_num
      have hge : (1 : ℝ) ≤ ∑ i ∈ (range (t + 1)).filter (fun i => s ≤ i ∧ i + 1 ≤ s + m'),
          (1 : ℝ) := by
        rw [sum_const, nsmul_eq_mul, mul_one]
        exact_mod_cast card_pos.2 ⟨s, hmem⟩
      simpa using hle.trans hge
  · intro w _ σ τ
    simp [toyFc, AH.bslSumW]
  · intro b₀ hb₀ w hw τ
    show ∑ σ, toyμ (t + 1) σ * Real.exp (Real.exp b₀ * (toyFc d t).score 1 b₀ w σ τ) ≤
      Real.exp (Real.log 2 * (zWord P Zfam w + Probe2A5.biasBare P w))
    have hsc : ∀ σ : Bool, Real.exp b₀ * (toyFc d t).score 1 b₀ w σ τ = 1 * toyF (t + 1) σ := by
      intro σ
      have e : (toyFc d t).score 1 b₀ w σ τ =
          ((t : ℝ) + 1) * (Real.exp (-b₀) * (if σ = true then (1 : ℝ) else 0)) := by
        simp only [FcData.score, toyFc, rowBr, range_zero, sum_empty, add_zero, Nat.cast_one,
          mul_one]
        rw [sum_const, card_range, nsmul_eq_mul]
        push_cast
        cases σ <;> simp
      rw [e]
      have hx : Real.exp b₀ * Real.exp (-b₀) = 1 := by rw [← Real.exp_add]; simp
      cases σ
      · simp [toyF]
      · simp only [toyF, if_true, one_mul]
        push_cast
        calc Real.exp b₀ * (((t : ℝ) + 1) * (Real.exp (-b₀) * 1))
            = ((t : ℝ) + 1) * (Real.exp b₀ * Real.exp (-b₀)) := by ring
          _ = (t : ℝ) + 1 := by rw [hx, mul_one]
    have hb : 0 ≤ Probe2A5.biasBare P w := Probe2A5.biasBare_nonneg P w
    have hl : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    calc ∑ σ, toyμ (t + 1) σ * Real.exp (Real.exp b₀ * (toyFc d t).score 1 b₀ w σ τ)
        = ∑ σ, toyμ (t + 1) σ * Real.exp (1 * toyF (t + 1) σ) := by
          refine sum_congr rfl fun σ _ => ?_
          rw [hsc σ]
      _ ≤ Real.exp (Real.log 2 * (1 + 0)) := Probe2A5.toy_r3 (t + 1)
      _ ≤ Real.exp (Real.log 2 * (zWord P Zfam w + Probe2A5.biasBare P w)) := by
          refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ hl)
          linarith [hZ1 w]
  · intro g B hB hg hm hs
    exact ⟨Probe2A5.integrable_jointLaw (toyμ (t + 1)) (Probe2A5.toyμ_nonneg _) (Measure.dirac ())
      (fun η => g η.1 η.2) hm (fun η => hg _ _) hs,
      Probe2A5.integral_jointLaw_le (toyμ (t + 1)) (Probe2A5.toyμ_nonneg _) (Measure.dirac ())
        (fun η => g η.1 η.2) hB hs⟩
  · intro w
    unfold AH.winSumW
    have h1 : ∀ s' : ℕ, ∑ m' ∈ Icc 1 (t + 1),
        Real.exp (-(1 * (m' : ℝ))) * (toyFc d t).W w true () s' m' ^ 2 = Real.exp (-1) := by
      intro s'
      rw [Finset.sum_eq_single 1]
      · simp [toyFc]
      · intro b _ hb; simp [toyFc, hb]
      · intro h; exact absurd (Finset.mem_Icc.2 ⟨le_rfl, by omega⟩) h
    rw [Finset.sum_congr rfl (fun s' _ => h1 s'), Finset.sum_const, Finset.card_range,
      nsmul_eq_mul]
    push_cast; ring

end CritFPTAS.RD13L.N
