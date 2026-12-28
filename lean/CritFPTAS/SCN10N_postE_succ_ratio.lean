import CritFPTAS.SCN10Defs

/-!
# SCN10 node proof: `postE_succ_ratio`

Proves the frozen node `SCN10Nodes.postE_succ_ratio` (`SCN10Nodes.lean:432`).
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace CritFPTAS.SCN10

open Finset CritFPTAS.SCClock

section Clock

variable {V : Type*} [DecidableEq V] {M : ClockData V}

/-- `SCN10Nodes.lean:432`: one-step discount bounds the posterior mean by `(1−ε)^{±|S|}`. -/
theorem postE_succ_ratio_proof (hM : M.Valid) (hε1 : M.ε < 1) {A : Finset V}
    (hA : A ∈ indepSets M.G M.S) (k : ℕ) (g : Finset V → ℝ) (hg : ∀ I, 0 ≤ g I) :
    (1 - M.ε) ^ M.S.card * M.postE A k g ≤ M.postE A (k + 1) g ∧
      M.postE A (k + 1) g ≤ ((1 - M.ε) ^ M.S.card)⁻¹ * M.postE A k g := by
  rw [ClockData.postE_eq_hcE hM hA k g, ClockData.postE_eq_hcE hM hA (k + 1) g,
    ClockData.actK_succ]
  set b : V → ℝ := M.actK k
  set T : Finset V := M.avail A
  set f : Finset V → ℝ := fun J => g (A ∪ J)
  set r : ℝ := (1 - M.ε) ^ M.S.card
  have hb : ∀ v, 0 ≤ b v := ClockData.actK_nonneg hM k
  have hb' : ∀ v, 0 ≤ disc b M.B M.ε v := by
    intro v
    rw [← ClockData.actK_succ]
    exact ClockData.actK_nonneg hM (k + 1) v
  have h1m_pos : 0 < 1 - M.ε := by linarith
  have h1m_le : 1 - M.ε ≤ 1 := by linarith [hM.eps_nonneg]
  have hr_pos : 0 < r := pow_pos h1m_pos _
  have hw_nonneg : ∀ J : Finset V, 0 ≤ ∏ v ∈ J, b v := fun J => prod_nonneg fun v _ => hb v
  have hfac_bounds : ∀ J ∈ indepSets M.G T,
      r ≤ (1 - M.ε) ^ (J ∩ M.B).card ∧ (1 - M.ε) ^ (J ∩ M.B).card ≤ 1 := by
    intro J hJ
    have hJsub : J ∩ M.B ⊆ M.S := fun u hu =>
      (ClockData.mem_avail.mp ((mem_indepSets.mp hJ).1 (mem_inter.mp hu).1)).1
    exact ⟨pow_le_pow_of_le_one h1m_pos.le h1m_le (card_le_card hJsub),
      pow_le_one₀ h1m_pos.le h1m_le⟩
  have hZw_pos : 0 < Zw M.G b T := Zw_pos hb T
  have hZw'_pos : 0 < Zw M.G (disc b M.B M.ε) T := Zw_pos hb' T
  have hZw_lb : r * Zw M.G b T ≤ Zw M.G (disc b M.B M.ε) T := by
    unfold Zw
    rw [mul_sum]
    refine sum_le_sum fun J hJ => ?_
    rw [prod_disc, mul_comm r]
    exact mul_le_mul_of_nonneg_left (hfac_bounds J hJ).1 (hw_nonneg J)
  have hZw_ub : Zw M.G (disc b M.B M.ε) T ≤ Zw M.G b T := by
    unfold Zw
    refine sum_le_sum fun J hJ => ?_
    rw [prod_disc]
    exact mul_le_of_le_one_right (hw_nonneg J) (hfac_bounds J hJ).2
  set N : ℝ := ∑ J ∈ indepSets M.G T, (∏ v ∈ J, b v) * f J
  set N' : ℝ := ∑ J ∈ indepSets M.G T, (∏ v ∈ J, disc b M.B M.ε v) * f J
  have hN_nonneg : 0 ≤ N := sum_nonneg fun J _ => mul_nonneg (hw_nonneg J) (hg _)
  have hN'_nonneg : 0 ≤ N' :=
    sum_nonneg fun J _ => mul_nonneg (prod_nonneg fun v _ => hb' v) (hg _)
  have hN_lb : r * N ≤ N' := by
    dsimp only [N, N']
    rw [mul_sum]
    refine sum_le_sum fun J hJ => ?_
    rw [prod_disc]
    have hmul : (∏ v ∈ J, b v) * r ≤ (∏ v ∈ J, b v) * (1 - M.ε) ^ (J ∩ M.B).card :=
      mul_le_mul_of_nonneg_left (hfac_bounds J hJ).1 (hw_nonneg J)
    have hmul' := mul_le_mul_of_nonneg_right hmul (hg (A ∪ J))
    dsimp only [f]
    linarith
  have hN_ub : N' ≤ N := by
    dsimp only [N, N']
    refine sum_le_sum fun J hJ => ?_
    rw [prod_disc]
    have hmul : (∏ v ∈ J, b v) * (1 - M.ε) ^ (J ∩ M.B).card ≤ ∏ v ∈ J, b v :=
      mul_le_of_le_one_right (hw_nonneg J) (hfac_bounds J hJ).2
    exact mul_le_mul_of_nonneg_right hmul (hg (A ∪ J))
  unfold hcE
  change r * (N / Zw M.G b T) ≤ N' / Zw M.G (disc b M.B M.ε) T ∧
    N' / Zw M.G (disc b M.B M.ε) T ≤ r⁻¹ * (N / Zw M.G b T)
  constructor
  · calc r * (N / Zw M.G b T)
        = (r * N) / Zw M.G b T := by ring
      _ ≤ N' / Zw M.G b T := div_le_div_of_nonneg_right hN_lb hZw_pos.le
      _ ≤ N' / Zw M.G (disc b M.B M.ε) T :=
          div_le_div_of_nonneg_left hN'_nonneg hZw'_pos hZw_ub
  · calc N' / Zw M.G (disc b M.B M.ε) T
        ≤ N / Zw M.G (disc b M.B M.ε) T := div_le_div_of_nonneg_right hN_ub hZw'_pos.le
      _ ≤ N / (r * Zw M.G b T) :=
          div_le_div_of_nonneg_left hN_nonneg (mul_pos hr_pos hZw_pos) hZw_lb
      _ = r⁻¹ * (N / Zw M.G b T) := by field_simp

end Clock

end CritFPTAS.SCN10
