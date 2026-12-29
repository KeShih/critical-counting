import CritFPTAS.SCV6Defs

/-!
# SC-V6 node `basis_expand_1d`: `{1, ℓ_{ε₀}}` expansion and tensor-product coefficient bounds (`proof/pivots.md:78–80`)
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace CritFPTAS
namespace SCV6
namespace N

open Finset

private lemma basis_expand_single {d : ℕ} (hd : 2 ≤ d) (ε0 : ℝ) (hε0 : 0 < ε0) (hε0' : ε0 ≤ 1 / 2)
    (g : Bool → ℂ) (M : ℝ) (hM : 0 ≤ M) (hf : ‖g false‖ ≤ M) (ht : ‖g true‖ ≤ M) :
    (∀ σ : Bool, g σ = basisC0 d ε0 g * SCSparse.ellC d 0 σ +
      basisC1 d ε0 g * SCSparse.ellC d (ε0 : ℂ) σ) ∧
    ‖basisC0 d ε0 g‖ ≤ (1 + 2 / ε0) * M ∧ ‖basisC1 d ε0 g‖ ≤ (1 + 2 / ε0) * M := by
  have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hd1 : (d : ℝ) - 1 ≠ 0 := by linarith
  have hd0 : (d : ℝ) ≠ 0 := by linarith
  have hε0ne : (ε0 : ℂ) ≠ 0 := by exact_mod_cast hε0.ne'
  have hq0 : 0 < qd d := qd_pos hd
  have hq1 : qd d ≤ 1 := by
    unfold qd
    rw [div_le_one (by linarith)]
    linarith
  have hdiff : SCSparse.ellC d (ε0 : ℂ) false - SCSparse.ellC d (ε0 : ℂ) true =
      ((ε0 / qd d : ℝ) : ℂ) := by
    simp only [SCSparse.ellC, SCSparse.xSpin, Bool.false_eq_true, ↓reduceIte]
    have hreal : (1 + ε0 * (1 / ((d : ℝ) - 1))) - (1 + ε0 * (-1)) = ε0 / qd d := by
      unfold qd
      field_simp
      ring
    exact_mod_cast hreal
  have hC1_norm : ‖basisC1 d ε0 g‖ ≤ (2 / ε0) * M := by
    unfold basisC1
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hq0.le hε0.le)]
    have hsub : ‖g false - g true‖ ≤ 2 * M := by
      calc ‖g false - g true‖ ≤ ‖g false‖ + ‖g true‖ := norm_sub_le _ _
        _ ≤ M + M := add_le_add hf ht
        _ = 2 * M := by ring
    have hq_div : qd d / ε0 ≤ 1 / ε0 := div_le_div_of_nonneg_right hq1 hε0.le
    calc qd d / ε0 * ‖g false - g true‖ ≤ (1 / ε0) * (2 * M) :=
          mul_le_mul hq_div hsub (norm_nonneg _) (by positivity)
      _ = (2 / ε0) * M := by ring
  have hC0_norm : ‖basisC0 d ε0 g‖ ≤ (1 + 2 / ε0) * M := by
    unfold basisC0
    have h1 : ‖((1 - ε0 : ℝ) : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
      linarith
    calc ‖g true - ((1 - ε0 : ℝ) : ℂ) * basisC1 d ε0 g‖
        ≤ ‖g true‖ + ‖((1 - ε0 : ℝ) : ℂ) * basisC1 d ε0 g‖ := norm_sub_le _ _
      _ = ‖g true‖ + ‖((1 - ε0 : ℝ) : ℂ)‖ * ‖basisC1 d ε0 g‖ := by rw [norm_mul]
      _ ≤ M + 1 * ((2 / ε0) * M) :=
          add_le_add ht (mul_le_mul h1 hC1_norm (norm_nonneg _) zero_le_one)
      _ = (1 + 2 / ε0) * M := by ring
  refine ⟨fun σ => ?_, hC0_norm, hC1_norm.trans (by nlinarith)⟩
  have hell0 : SCSparse.ellC d 0 σ = 1 := by simp [SCSparse.ellC]
  rw [hell0, mul_one]
  cases σ
  · -- σ = false
    have htrue : SCSparse.ellC d (ε0 : ℂ) true = ((1 - ε0 : ℝ) : ℂ) := by
      simp [SCSparse.ellC, SCSparse.xSpin]; ring
    have hfalse : SCSparse.ellC d (ε0 : ℂ) false =
        ((1 - ε0 : ℝ) : ℂ) + ((ε0 / qd d : ℝ) : ℂ) := by
      rw [← htrue, ← hdiff]; ring
    rw [hfalse]
    unfold basisC0 basisC1
    have hcancel : ((qd d / ε0 : ℝ) : ℂ) * ((ε0 / qd d : ℝ) : ℂ) = 1 := by
      have hreal : (qd d / ε0) * (ε0 / qd d) = 1 := by
        have hqne : qd d ≠ 0 := hq0.ne'
        have hεne : ε0 ≠ 0 := hε0.ne'
        field_simp
      exact_mod_cast hreal
    calc g false = g true + 1 * (g false - g true) := by ring
      _ = g true + (((qd d / ε0 : ℝ) : ℂ) * ((ε0 / qd d : ℝ) : ℂ)) * (g false - g true) := by
          rw [hcancel]
      _ = g true - ((1 - ε0 : ℝ) : ℂ) * (((qd d / ε0 : ℝ) : ℂ) * (g false - g true)) +
          ((qd d / ε0 : ℝ) : ℂ) * (g false - g true) *
            (((1 - ε0 : ℝ) : ℂ) + ((ε0 / qd d : ℝ) : ℂ)) := by ring
  · -- σ = true
    have htrue : SCSparse.ellC d (ε0 : ℂ) true = ((1 - ε0 : ℝ) : ℂ) := by
      simp [SCSparse.ellC, SCSparse.xSpin]; ring
    rw [htrue]
    unfold basisC0
    ring

/-- One-site and tensor-product expansion in `{1, ℓ_{ε₀}}` with uniform coefficient bounds (`proof/pivots.md:78–80`). -/
theorem basis_expand_1d_proof {d : ℕ} (hd : 2 ≤ d) : BasisExpand1dStmt d := by
  refine ⟨fun ε0 hε0 hε0' g M hM hf ht => basis_expand_single hd ε0 hε0 hε0' g M hM hf ht, ?_⟩
  intro V _ E ε0 hε0 hε0' g M hM hg
  have h1 : ∀ v ∈ E,
      (∀ σ : Bool, g v σ = basisC0 d ε0 (g v) * SCSparse.ellC d 0 σ +
        basisC1 d ε0 (g v) * SCSparse.ellC d (ε0 : ℂ) σ) ∧
      ‖basisC0 d ε0 (g v)‖ ≤ (1 + 2 / ε0) * M ∧ ‖basisC1 d ε0 (g v)‖ ≤ (1 + 2 / ε0) * M :=
    fun v hv => basis_expand_single hd ε0 hε0 hε0' (g v) M hM (hg v hv false) (hg v hv true)
  refine ⟨fun J => ?_, fun S _ => ?_⟩
  · have hrew : ∏ v ∈ E, g v (decide (v ∈ J)) =
        ∏ v ∈ E, (basisC1 d ε0 (g v) * SCSparse.ellC d (ε0 : ℂ) (decide (v ∈ J)) +
          basisC0 d ε0 (g v) * SCSparse.ellC d 0 (decide (v ∈ J))) := by
      refine Finset.prod_congr rfl fun v hv => ?_
      rw [(h1 v hv).1 (decide (v ∈ J)), add_comm]
    rw [hrew, Finset.prod_add]
    refine Finset.sum_congr rfl fun S hS => ?_
    have hSsub : S ⊆ E := Finset.mem_powerset.1 hS
    unfold tensorCoeff
    rw [← Finset.prod_mul_distrib]
    have hite : ∏ v ∈ E, ((if v ∈ S then basisC1 d ε0 (g v) else basisC0 d ε0 (g v)) *
          SCSparse.ellC d (if v ∈ S then (ε0 : ℂ) else 0) (decide (v ∈ J))) =
        ∏ v ∈ E, (if v ∈ S then basisC1 d ε0 (g v) * SCSparse.ellC d (ε0 : ℂ) (decide (v ∈ J))
          else basisC0 d ε0 (g v) * SCSparse.ellC d 0 (decide (v ∈ J))) := by
      refine Finset.prod_congr rfl fun v _ => ?_
      split_ifs <;> rfl
    rw [hite, Finset.prod_ite, Finset.filter_mem_eq_inter, Finset.inter_eq_right.2 hSsub,
      Finset.filter_notMem_eq_sdiff]
  · unfold tensorCoeff
    rw [norm_prod]
    calc ∏ v ∈ E, ‖if v ∈ S then basisC1 d ε0 (g v) else basisC0 d ε0 (g v)‖
        ≤ ∏ _v ∈ E, ((1 + 2 / ε0) * M) := by
          refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun v hv => ?_
          split_ifs
          · exact (h1 v hv).2.2
          · exact (h1 v hv).2.1
      _ = ((1 + 2 / ε0) * M) ^ E.card := by simp

end N
end SCV6
end CritFPTAS
