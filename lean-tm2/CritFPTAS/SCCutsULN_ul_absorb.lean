import CritFPTAS.SCCutsULDefs
import CritFPTAS.SCProbDV

/-!
# CUTS-UL node `ul_absorb` (proved node, assumes `FlipCondIdStmt`)

Proves `ULAbsorbStmt` (`proof/cuts.md:149-156`): graph-free DV + Young + Cauchy–Schwarz +
absorption via `SCProb.dv_gibbs` and `SCProb.dv_min`.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset

namespace CritFPTAS.SCCutsUL.N

open CritFPTAS.SCCutsUL

/-- Graph-free §3.2 DV, Cauchy–Schwarz, and absorption (`proof/cuts.md:149-156`). -/
theorem ul_absorb_proof (hflip : FlipCondIdStmt) : ULAbsorbStmt := by
  intro cL CL cX CX C14 C15 hcL hCL hcX hCX hC14 hC15
  set Kkl : ℝ := 1 / cL + 1 / (4 * cX) with hKkl
  set KB : ℝ := CL / cL + CX / (4 * cX) + C15 with hKB
  have hKkl_pos : 0 < Kkl := by positivity
  have hKB_nn : 0 ≤ KB := by positivity
  set t : ℝ := min (1 / (2 * Real.sqrt (C15 * C14 + 1))) (1 / (8 * Kkl)) with htdef
  have ht_pos : 0 < t := lt_min (by positivity) (by positivity)
  have ht_sq : C15 * C14 * t ^ 2 ≤ 1 / 4 := by
    have h1 : t ≤ 1 / (2 * Real.sqrt (C15 * C14 + 1)) := min_le_left _ _
    have hsq : t ^ 2 ≤ 1 / (4 * (C15 * C14 + 1)) := by
      have h2 := pow_le_pow_left₀ ht_pos.le h1 2
      rw [div_pow, one_pow, mul_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ C15 * C14 + 1)] at h2
      norm_num at h2 ⊢
      exact h2
    calc C15 * C14 * t ^ 2 ≤ (C15 * C14 + 1) * (1 / (4 * (C15 * C14 + 1))) := by
          refine mul_le_mul (by linarith) hsq (sq_nonneg t) (by positivity)
      _ = 1 / 4 := by field_simp
  have ht_kl : 4 * t * Kkl ≤ 1 / 2 := by
    have h1 : t ≤ 1 / (8 * Kkl) := min_le_right _ _
    have h2 : 4 * t * Kkl ≤ 4 * (1 / (8 * Kkl)) * Kkl := by
      have := mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 4)
      exact mul_le_mul_of_nonneg_right this hKkl_pos.le
    have h3 : 4 * (1 / (8 * Kkl)) * Kkl = 1 / 2 := by field_simp; ring
    linarith
  refine ⟨t, 4 * t * KB, ht_pos, by positivity, ?_⟩
  intro Z _ _ μ hμ hμ1 ι _ _ M L Cf rbar X B hrbar hB0 hrep homit hXdom hL_mgf hX_mgf hP14 hP15
  set F : (Z → Bool) → ℝ := fun σ => ∑ i, M i σ ^ 2 with hFdef
  set g : (Z → Bool) → ℝ := fun σ => t * F σ with hgdef
  set ν : (Z → Bool) → ℝ := SCProb.tilt μ g with hνdef
  have hZpos : 0 < ∑ σ, μ σ * Real.exp (g σ) := by
    obtain ⟨σ₀, hσ₀⟩ : ∃ σ₀, 0 < μ σ₀ := by
      by_contra hcon
      push Not at hcon
      have : ∑ σ, μ σ = 0 := Finset.sum_eq_zero fun σ _ => le_antisymm (hcon σ) (hμ σ)
      linarith
    exact lt_of_lt_of_le (mul_pos hσ₀ (Real.exp_pos _))
      (Finset.single_le_sum (fun σ _ => mul_nonneg (hμ σ) (Real.exp_pos _).le) (Finset.mem_univ σ₀))
  have hν_nn : ∀ σ, 0 ≤ ν σ := fun σ =>
    div_nonneg (mul_nonneg (hμ σ) (Real.exp_pos _).le) hZpos.le
  have hν1 : ∑ σ, ν σ = 1 := by
    simp only [hνdef, SCProb.tilt]
    rw [← Finset.sum_div, div_self hZpos.ne']
  have hac : ∀ σ, μ σ = 0 → ν σ = 0 := fun σ h0 => by simp [hνdef, SCProb.tilt, h0]
  have hν_pos_imp : ∀ σ, 0 < ν σ → 0 < μ σ := fun σ hpos => by
    rcases (hμ σ).eq_or_lt with h0 | hlt
    · exfalso; have := hac σ h0.symm; linarith
    · exact hlt
  set Dstar : ℝ := ∑ σ, ν σ * F σ with hDdef
  have hD_nn : 0 ≤ Dstar := Finset.sum_nonneg fun σ _ =>
    mul_nonneg (hν_nn σ) (Finset.sum_nonneg fun i _ => sq_nonneg _)
  -- Step 1: Decompose `Dstar = E_ν[Σ M L] + Σ_{i,z} E_ν[Cf hbRes M]`
  have hdecomp : Dstar =
      (∑ σ, ν σ * ∑ i, M i σ * L i σ) +
      ∑ i, ∑ z, ∑ σ, ν σ * (Cf i z σ * SCProb.hbRes μ z σ * M i σ) := by
    have hswap : ∑ i, ∑ z, ∑ σ, ν σ * (Cf i z σ * SCProb.hbRes μ z σ * M i σ) =
        ∑ σ, ν σ * ∑ i, M i σ * ∑ z, Cf i z σ * SCProb.hbRes μ z σ := by
      rw [Finset.sum_comm (s := univ) (t := univ)]
      calc ∑ z, ∑ i, ∑ σ, ν σ * (Cf i z σ * SCProb.hbRes μ z σ * M i σ)
          = ∑ z, ∑ σ, ∑ i, ν σ * (Cf i z σ * SCProb.hbRes μ z σ * M i σ) :=
            Finset.sum_congr rfl fun z _ => Finset.sum_comm
        _ = ∑ σ, ∑ z, ∑ i, ν σ * (Cf i z σ * SCProb.hbRes μ z σ * M i σ) := Finset.sum_comm
        _ = ∑ σ, ν σ * ∑ i, M i σ * ∑ z, Cf i z σ * SCProb.hbRes μ z σ := by
            refine Finset.sum_congr rfl fun σ _ => ?_
            rw [Finset.sum_comm, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum]
            exact Finset.sum_congr rfl fun z _ => by ring
    rw [hswap, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rcases (hν_nn σ).eq_or_lt with h0 | hpos
    · rw [← h0]; simp
    · have hμpos := hν_pos_imp σ hpos
      rw [← mul_add, ← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      have hr := hrep i σ hμpos
      calc M i σ ^ 2 = M i σ * M i σ := sq _
        _ = M i σ * (L i σ + ∑ z, Cf i z σ * SCProb.hbRes μ z σ) := by rw [← hr]
        _ = M i σ * L i σ + M i σ * ∑ z, Cf i z σ * SCProb.hbRes μ z σ := mul_add _ _ _
  -- Step 2: Bound `E_ν[Σ M L] ≤ (1/4) Dstar + E_ν[Σ L^2]` and DV for `Σ L^2`
  have hML : ∑ σ, ν σ * ∑ i, M i σ * L i σ ≤ (1 / 4 : ℝ) * Dstar + ∑ σ, ν σ * ∑ i, L i σ ^ 2 := by
    have hpt : ∀ σ, ∑ i, M i σ * L i σ ≤ (1 / 4 : ℝ) * F σ + ∑ i, L i σ ^ 2 := fun σ => by
      rw [hFdef, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      nlinarith [sq_nonneg (M i σ / 2 - L i σ)]
    calc ∑ σ, ν σ * ∑ i, M i σ * L i σ
        ≤ ∑ σ, ν σ * ((1 / 4 : ℝ) * F σ + ∑ i, L i σ ^ 2) :=
          Finset.sum_le_sum fun σ _ => mul_le_mul_of_nonneg_left (hpt σ) (hν_nn σ)
      _ = (1 / 4 : ℝ) * Dstar + ∑ σ, ν σ * ∑ i, L i σ ^ 2 := by
          simp only [mul_add, Finset.sum_add_distrib, hDdef, Finset.mul_sum]
          congr 1; exact Finset.sum_congr rfl fun σ _ => by ring
  have hEL : ∑ σ, ν σ * ∑ i, L i σ ^ 2 ≤ (1 / cL) * SCProb.kl ν μ + (CL / cL) * B := by
    have hdv := SCProb.dv_gibbs ν μ (fun σ => cL * ∑ i, L i σ ^ 2) hν_nn hν1 hμ hac
    have hlhs : ∑ σ, ν σ * (cL * ∑ i, L i σ ^ 2) = cL * ∑ σ, ν σ * ∑ i, L i σ ^ 2 := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun σ _ => by ring
    rw [hlhs] at hdv
    unfold SCPositive.logMGF at hL_mgf
    have h1 : cL * ∑ σ, ν σ * ∑ i, L i σ ^ 2 ≤ SCProb.kl ν μ + CL * B := by linarith
    have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 hcL.le)
    rw [← mul_assoc, inv_mul_cancel₀ hcL.ne', one_mul] at h2
    have heq : cL⁻¹ * (SCProb.kl ν μ + CL * B) = (1 / cL) * SCProb.kl ν μ + (CL / cL) * B := by
      field_simp
    linarith
  -- Step 3: Bound `Σ_{i,z} E_ν[Cf hbRes M]` via `hflip`
  have hCsum : ∑ i, ∑ z, ∑ σ, ν σ * (Cf i z σ * SCProb.hbRes μ z σ * M i σ) ≤
      (∑ σ, ν σ * ∑ i, |M i σ| * ∑ z, |Cf i z σ| * min 1 |SCCutsPre.flipDiff μ g z σ|) +
      (1 / 4 : ℝ) * ∑ σ, ν σ * X σ := by
    have hstep1 : ∑ i, ∑ z, ∑ σ, ν σ * (Cf i z σ * SCProb.hbRes μ z σ * M i σ) ≤
        ∑ i, ∑ z, ∑ σ, ν σ * (|Cf i z σ| * min 1 |SCCutsPre.flipDiff μ g z σ| * |M i σ| +
          (1 / 4 : ℝ) * |Cf i z σ| * |SCCutsPre.flipDiff μ (M i) z σ|) := by
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun z _ => ?_
      exact (le_abs_self _).trans (hflip Z μ hμ hμ1 g (M i) (Cf i z) z (homit i z))
    refine hstep1.trans ?_
    have hre : ∑ i, ∑ z, ∑ σ, ν σ * (|Cf i z σ| * min 1 |SCCutsPre.flipDiff μ g z σ| * |M i σ| +
          (1 / 4 : ℝ) * |Cf i z σ| * |SCCutsPre.flipDiff μ (M i) z σ|) =
        (∑ σ, ν σ * ∑ i, |M i σ| * ∑ z, |Cf i z σ| * min 1 |SCCutsPre.flipDiff μ g z σ|) +
        (1 / 4 : ℝ) * ∑ σ, ν σ * ∑ i, ∑ z, |Cf i z σ| * |SCCutsPre.flipDiff μ (M i) z σ| := by
      simp_rw [mul_add, Finset.sum_add_distrib]
      congr 1
      · rw [Finset.sum_comm]
        calc ∑ z, ∑ i, ∑ σ, ν σ * (|Cf i z σ| * min 1 |SCCutsPre.flipDiff μ g z σ| * |M i σ|)
            = ∑ z, ∑ σ, ∑ i, ν σ * (|Cf i z σ| * min 1 |SCCutsPre.flipDiff μ g z σ| * |M i σ|) :=
              Finset.sum_congr rfl fun z _ => Finset.sum_comm
          _ = ∑ σ, ∑ z, ∑ i, ν σ * (|Cf i z σ| * min 1 |SCCutsPre.flipDiff μ g z σ| * |M i σ|) :=
              Finset.sum_comm
          _ = ∑ σ, ν σ * ∑ i, |M i σ| * ∑ z, |Cf i z σ| * min 1 |SCCutsPre.flipDiff μ g z σ| := by
              refine Finset.sum_congr rfl fun σ _ => ?_
              rw [Finset.sum_comm, Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.mul_sum, Finset.mul_sum]
              exact Finset.sum_congr rfl fun z _ => by ring
      · rw [Finset.sum_comm]
        calc ∑ z, ∑ i, ∑ σ, ν σ * ((1 / 4 : ℝ) * |Cf i z σ| * |SCCutsPre.flipDiff μ (M i) z σ|)
            = ∑ z, ∑ σ, ∑ i, ν σ * ((1 / 4 : ℝ) * |Cf i z σ| * |SCCutsPre.flipDiff μ (M i) z σ|) :=
              Finset.sum_congr rfl fun z _ => Finset.sum_comm
          _ = ∑ σ, ∑ z, ∑ i, ν σ * ((1 / 4 : ℝ) * |Cf i z σ| * |SCCutsPre.flipDiff μ (M i) z σ|) :=
              Finset.sum_comm
          _ = (1 / 4 : ℝ) * ∑ σ, ν σ * ∑ i, ∑ z, |Cf i z σ| * |SCCutsPre.flipDiff μ (M i) z σ| := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun σ _ => ?_
              rw [Finset.sum_comm, Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.mul_sum, Finset.mul_sum]
              exact Finset.sum_congr rfl fun z _ => by ring
    rw [hre]
    refine add_le_add le_rfl (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun σ _ => ?_) (by norm_num))
    rcases (hν_nn σ).eq_or_lt with h0 | hpos
    · rw [← h0]; simp
    · exact mul_le_mul_of_nonneg_left (hXdom σ (hν_pos_imp σ hpos)) hpos.le
  -- Step 4: DV for `X`
  have hEX : (1 / 4 : ℝ) * ∑ σ, ν σ * X σ ≤ (1 / (4 * cX)) * SCProb.kl ν μ + (CX / (4 * cX)) * B := by
    have hdv := SCProb.dv_gibbs ν μ (fun σ => cX * X σ) hν_nn hν1 hμ hac
    have hlhs : ∑ σ, ν σ * (cX * X σ) = cX * ∑ σ, ν σ * X σ := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun σ _ => by ring
    rw [hlhs] at hdv
    unfold SCPositive.logMGF at hX_mgf
    have h1 : cX * ∑ σ, ν σ * X σ ≤ SCProb.kl ν μ + CX * B := by linarith
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ (4 * cX)⁻¹)
    have hL_eq : (4 * cX)⁻¹ * (cX * ∑ σ, ν σ * X σ) = (1 / 4 : ℝ) * ∑ σ, ν σ * X σ := by
      field_simp
    have hR_eq : (4 * cX)⁻¹ * (SCProb.kl ν μ + CX * B) =
        (1 / (4 * cX)) * SCProb.kl ν μ + (CX / (4 * cX)) * B := by
      field_simp
    linarith
  -- Step 5: Bound the gradient term via Young + (P15) + (P14)
  have hgrad : ∑ σ, ν σ * ∑ i, |M i σ| * ∑ z, |Cf i z σ| * min 1 |SCCutsPre.flipDiff μ g z σ| ≤
      (1 / 4 : ℝ) * Dstar + C15 * B + C15 * C14 * t ^ 2 * Dstar := by
    have hpt : ∀ σ, 0 < μ σ →
        ∑ i, |M i σ| * ∑ z, |Cf i z σ| * min 1 |SCCutsPre.flipDiff μ g z σ| ≤
          (1 / 4 : ℝ) * F σ + C15 * B +
            C15 * ∑ z, rbar z * SCCutsPre.flipDiff μ g z σ ^ 2 := by
      intro σ hσ
      let f : Z → ℝ := fun z => min 1 |SCCutsPre.flipDiff μ g z σ|
      have hf : ∀ z, 0 ≤ f z ∧ f z ≤ 1 := fun z =>
        ⟨le_min zero_le_one (abs_nonneg _), min_le_left _ _⟩
      have hYoung : ∑ i, |M i σ| * ∑ z, |Cf i z σ| * f z ≤
          (1 / 4 : ℝ) * F σ + ∑ i, (∑ z, |Cf i z σ| * f z) ^ 2 := by
        rw [hFdef, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun i _ => ?_
        have hsq : |M i σ| ^ 2 = M i σ ^ 2 := sq_abs _
        nlinarith [sq_nonneg (|M i σ| / 2 - ∑ z, |Cf i z σ| * f z)]
      have h15 := hP15 σ hσ f hf
      have hf2 : ∑ z, rbar z * f z ^ 2 ≤ ∑ z, rbar z * SCCutsPre.flipDiff μ g z σ ^ 2 := by
        refine Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left ?_ (hrbar z)
        have h1 : f z ≤ |SCCutsPre.flipDiff μ g z σ| := min_le_right _ _
        have h2 := pow_le_pow_left₀ (hf z).1 h1 2
        rwa [sq_abs] at h2
      have hmul := mul_le_mul_of_nonneg_left hf2 hC15
      linarith
    have hsum1 : ∑ σ, ν σ * ∑ i, |M i σ| * ∑ z, |Cf i z σ| * min 1 |SCCutsPre.flipDiff μ g z σ| ≤
        ∑ σ, ν σ * ((1 / 4 : ℝ) * F σ + C15 * B +
          C15 * ∑ z, rbar z * SCCutsPre.flipDiff μ g z σ ^ 2) := by
      refine Finset.sum_le_sum fun σ _ => ?_
      rcases (hν_nn σ).eq_or_lt with h0 | hpos
      · rw [← h0]; simp
      · exact mul_le_mul_of_nonneg_left (hpt σ (hν_pos_imp σ hpos)) hpos.le
    have hexp : ∑ σ, ν σ * ((1 / 4 : ℝ) * F σ + C15 * B +
          C15 * ∑ z, rbar z * SCCutsPre.flipDiff μ g z σ ^ 2) =
        (1 / 4 : ℝ) * Dstar + C15 * B +
          C15 * ∑ σ, ν σ * ∑ z, rbar z * SCCutsPre.flipDiff μ g z σ ^ 2 := by
      simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hν1, one_mul, hDdef,
        Finset.mul_sum]
      congr 1
      · congr 1; exact Finset.sum_congr rfl fun σ _ => by ring
      · exact Finset.sum_congr rfl fun σ _ => by ring
    have h14 := hP14 t ht_pos.le
    have h14' : C15 * ∑ σ, ν σ * ∑ z, rbar z * SCCutsPre.flipDiff μ g z σ ^ 2 ≤
        C15 * C14 * t ^ 2 * Dstar := by
      have := mul_le_mul_of_nonneg_left h14 hC15
      linarith
    linarith
  -- Step 6: Absorb `(1/2 + C15 * C14 * t^2) * Dstar ≤ (3/4) * Dstar`, then apply `SCProb.dv_min`
  have hD_le : Dstar ≤ 4 * Kkl * SCProb.kl ν μ + 4 * KB * B := by
    have hmain : Dstar ≤ (1 / 2 : ℝ) * Dstar + C15 * C14 * t ^ 2 * Dstar +
        Kkl * SCProb.kl ν μ + KB * B := by
      simp only [hKkl, hKB]; linarith
    have h34 : C15 * C14 * t ^ 2 * Dstar ≤ (1 / 4 : ℝ) * Dstar :=
      mul_le_mul_of_nonneg_right ht_sq hD_nn
    linarith
  have hkl0 : 0 ≤ SCProb.kl ν μ :=
    SCProb.kl_nonneg_of_le ν μ hν_nn hμ hac (by rw [hμ1, hν1])
  have htD : ∑ σ, ν σ * g σ ≤ (1 / 2 : ℝ) * (8 * t * KB * B + SCProb.kl ν μ) := by
    have heq : ∑ σ, ν σ * g σ = t * Dstar := by
      simp only [hgdef, hDdef, Finset.mul_sum]
      exact Finset.sum_congr rfl fun σ _ => by ring
    rw [heq]
    have h1 := mul_le_mul_of_nonneg_left hD_le ht_pos.le
    have h2 : t * (4 * Kkl * SCProb.kl ν μ) ≤ (1 / 2 : ℝ) * SCProb.kl ν μ := by
      have : t * (4 * Kkl * SCProb.kl ν μ) = (4 * t * Kkl) * SCProb.kl ν μ := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_right ht_kl hkl0
    linarith
  have hdv_min := SCProb.dv_min μ g hμ hμ1 (show (1 / 2 : ℝ) < 1 by norm_num) htD
  unfold SCPositive.logMGF
  linarith

end CritFPTAS.SCCutsUL.N
