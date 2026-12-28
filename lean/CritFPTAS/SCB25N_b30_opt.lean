import CritFPTAS.SCB25Defs

/-!
# SC-B25 node `b30_opt` (`proof/combination.md:97`)
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.SCB25

open Finset CritFPTAS.SCCube

/-- Proof of node `b30_opt` (`proof/combination.md:97`). -/
theorem b30_opt_proof {d : ℕ} (g Ddeg : ℕ) (Cpi Cmk : ℝ) (hCpi : 0 ≤ Cpi) (hCmk : 0 ≤ Cmk)
    {χ : ℝ} (hχ : 0 < χ) :
    ∃ (η α ξ ξL : ℝ), 0 < η ∧ 0 < α ∧ 0 < ξ ∧ 0 < ξL ∧
      ∀ (M : OptModel d), M.Ddeg ≤ Ddeg → M.B21Hyps η α →
        ∀ (X : Finset M.Site) (Del : Finset M.Item)
          (linRe E : ℝ) (nReq enlSum : ℕ),
          0 ≤ E →
          (∀ C ∈ Del, (M.sys.supp C ∩ X).Nonempty) →
          ((X.card : ℝ) ≤ ((g + 1 : ℕ) : ℝ) * (Cpi * E) + (enlSum : ℝ)) →
          M.sys.Qsum η M.wEnv Finset.univ ≤ ξ * E →
          (∑ C, MvPolynomial.eval 0 (M.aPol C)).re ≤ linRe + 3 * ξL * (E + (nReq : ℝ)) →
          (∑ i, M.markScale i ^ 2) ≤ Cmk * E →
          ‖M.Zopt α Del‖ ≤
            Real.exp (linRe + χ * (E + (nReq : ℝ)) + η * (enlSum : ℝ)) := by
  have hg_nn : (0 : ℝ) ≤ ((g + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hD_nn : (0 : ℝ) ≤ 1 + (Ddeg : ℝ) := by positivity
  have hdenη : 0 < 4 * (((g + 1 : ℕ) : ℝ) * Cpi + 1) := by positivity
  set η := χ / (4 * (((g + 1 : ℕ) : ℝ) * Cpi + 1)) with hηdef
  have hη : 0 < η := div_pos hχ hdenη
  have hdenα : 0 < 4 * ((1 + (Ddeg : ℝ)) * Cmk + 1) := by positivity
  set α := Real.sqrt (χ / (4 * ((1 + (Ddeg : ℝ)) * Cmk + 1))) with hαdef
  have hα : 0 < α := Real.sqrt_pos.mpr (div_pos hχ hdenα)
  have hb20_pos : 0 < b20C η := by
    unfold b20C
    have hmin : 0 < min (1 / 8 : ℝ) (η / 4) := lt_min (by norm_num) (by positivity)
    have : 0 < 2 / min (1 / 8 : ℝ) (η / 4) := div_pos (by norm_num) hmin
    linarith
  have hdenξ : 0 < 4 * (b20C η + 1) := by linarith
  set ξ := χ / (4 * (b20C η + 1)) with hξdef
  have hξ : 0 < ξ := div_pos hχ hdenξ
  set ξL := χ / 12 with hξLdef
  have hξL : 0 < ξL := by positivity
  refine ⟨η, α, ξ, ξL, hη, hα, hξ, hξL, ?_⟩
  intro M hD hB21 X Del linRe E nReq enlSum hE hDel hX hQ hlin hmk
  obtain ⟨_, _, hw, hdiff, hdeg⟩ := hB21
  have hb21 := M.sys.b21 M.aPol M.wEnv η α hη hα M.markScale M.markScale_nonneg M.Ddeg
    hw hdiff hdeg X Del hDel
  refine hb21.trans (Real.exp_le_exp.mpr ?_)
  have hterm1 : (b20C η + 1) * M.sys.Qsum η M.wEnv Finset.univ ≤ (χ / 4) * E := by
    have h1 : (b20C η + 1) * M.sys.Qsum η M.wEnv Finset.univ ≤ (b20C η + 1) * (ξ * E) :=
      mul_le_mul_of_nonneg_left hQ (by linarith)
    have h2 : (b20C η + 1) * ξ = χ / 4 := by
      rw [hξdef]; field_simp
    nlinarith
  have hterm2 : η * (X.card : ℝ) ≤ (χ / 4) * E + η * (enlSum : ℝ) := by
    have h1 : η * (X.card : ℝ) ≤ η * (((g + 1 : ℕ) : ℝ) * (Cpi * E) + (enlSum : ℝ)) :=
      mul_le_mul_of_nonneg_left hX hη.le
    have h2 : η * (((g + 1 : ℕ) : ℝ) * Cpi) ≤ χ / 4 := by
      rw [hηdef]
      calc χ / (4 * (((g + 1 : ℕ) : ℝ) * Cpi + 1)) * (((g + 1 : ℕ) : ℝ) * Cpi)
          ≤ χ / (4 * (((g + 1 : ℕ) : ℝ) * Cpi + 1)) * (((g + 1 : ℕ) : ℝ) * Cpi + 1) :=
            mul_le_mul_of_nonneg_left (by linarith) (div_nonneg hχ.le hdenη.le)
        _ = χ / 4 := by field_simp
    have h3 : η * (((g + 1 : ℕ) : ℝ) * (Cpi * E) + (enlSum : ℝ)) =
        (η * (((g + 1 : ℕ) : ℝ) * Cpi)) * E + η * (enlSum : ℝ) := by ring
    rw [h3] at h1
    nlinarith
  have hterm3 : (1 + (M.Ddeg : ℝ)) * α ^ 2 * ∑ i, M.markScale i ^ 2 ≤ (χ / 4) * E := by
    have hMD : (1 + (M.Ddeg : ℝ)) ≤ 1 + (Ddeg : ℝ) := by
      have : (M.Ddeg : ℝ) ≤ (Ddeg : ℝ) := by exact_mod_cast hD
      linarith
    have hsum_nn : 0 ≤ ∑ i, M.markScale i ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
    have hαsq : α ^ 2 = χ / (4 * ((1 + (Ddeg : ℝ)) * Cmk + 1)) :=
      Real.sq_sqrt (div_nonneg hχ.le hdenα.le)
    have h1 : (1 + (M.Ddeg : ℝ)) * α ^ 2 * ∑ i, M.markScale i ^ 2 ≤
        (1 + (Ddeg : ℝ)) * α ^ 2 * (Cmk * E) := by
      have h1a : (1 + (M.Ddeg : ℝ)) * α ^ 2 ≤ (1 + (Ddeg : ℝ)) * α ^ 2 :=
        mul_le_mul_of_nonneg_right hMD (sq_nonneg α)
      calc (1 + (M.Ddeg : ℝ)) * α ^ 2 * ∑ i, M.markScale i ^ 2
          ≤ (1 + (Ddeg : ℝ)) * α ^ 2 * ∑ i, M.markScale i ^ 2 :=
            mul_le_mul_of_nonneg_right h1a hsum_nn
        _ ≤ (1 + (Ddeg : ℝ)) * α ^ 2 * (Cmk * E) :=
            mul_le_mul_of_nonneg_left hmk (mul_nonneg hD_nn (sq_nonneg α))
    have h2 : (1 + (Ddeg : ℝ)) * α ^ 2 * Cmk ≤ χ / 4 := by
      rw [hαsq]
      calc (1 + (Ddeg : ℝ)) * (χ / (4 * ((1 + (Ddeg : ℝ)) * Cmk + 1))) * Cmk
          = χ / (4 * ((1 + (Ddeg : ℝ)) * Cmk + 1)) * ((1 + (Ddeg : ℝ)) * Cmk) := by ring
        _ ≤ χ / (4 * ((1 + (Ddeg : ℝ)) * Cmk + 1)) * ((1 + (Ddeg : ℝ)) * Cmk + 1) :=
            mul_le_mul_of_nonneg_left (by linarith) (div_nonneg hχ.le hdenα.le)
        _ = χ / 4 := by field_simp
    have h3 : (1 + (Ddeg : ℝ)) * α ^ 2 * (Cmk * E) = ((1 + (Ddeg : ℝ)) * α ^ 2 * Cmk) * E := by ring
    rw [h3] at h1
    nlinarith
  have hnReq : (0 : ℝ) ≤ (nReq : ℝ) := Nat.cast_nonneg _
  have hlin' : (∑ C, MvPolynomial.eval 0 (M.aPol C)).re ≤ linRe + (χ / 4) * (E + (nReq : ℝ)) := by
    have : 3 * ξL = χ / 4 := by rw [hξLdef]; ring
    rw [this] at hlin
    exact hlin
  nlinarith

end CritFPTAS.SCB25
