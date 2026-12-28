import CritFPTAS.SCB26Defs

/-!
# SC-B26 node proof: `adm_finsum_bare`

Proves `SCB26.N.adm_finsum_bare` (`SCB26Nodes.lean:29`, `static.md:9`, `combination.md:23-28`).
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace CritFPTAS.SCB26.N

open Finset Real MeasureTheory
open CritFPTAS.SCB26

/-- Node proof for `adm_finsum_bare` (`static.md:9`, `combination.md:23-28`). -/
theorem adm_finsum_bare_proof {d : ℕ} (hd : 2 ≤ d) : AdmFinSumBareStmt d := by
  have hbare : ∀ (V : Type) [Fintype V] [DecidableEq V] (m : ℕ) (P : DirectedProblem V d)
      (Qd : AH.Quadrature d m) (n : ℕ) (T : ℝ) (t : ℕ) (Sp ι : Type) [Fintype Sp]
      (s : Finset ι), s.Nonempty →
      ∀ (μ : Sp → ℝ) (X : ι → Word d t → Sp → ℝ) (c N : ι → ℝ) (c₀ : ℝ),
        (∀ σ, 0 ≤ μ σ) →
        (∀ k ∈ s, ∀ w σ, (P.bareRun w).isSome → 0 ≤ X k w σ) →
        0 ≤ c₀ → (∀ k ∈ s, (s.card : ℝ) * c₀ ≤ c k) →
        (∀ k ∈ s, AH.bareE P Qd n T t (fun w _ => ∑ σ, μ σ * Real.exp (c k * X k w σ)) ≤ N k) →
        AH.bareE P Qd n T t (fun w _ => ∑ σ, μ σ * Real.exp (c₀ * ∑ k ∈ s, X k w σ)) ≤
          (∑ k ∈ s, N k) / s.card := by
    intro V _ _ m P Qd n T t Sp ι _ s hs μ X c N c₀ hμ hX0 hc₀ hck hk
    let X' : ι → Word d t → Sp → ℝ := fun k w σ => if (P.bareRun w).isSome then X k w σ else 0
    have hX'0 : ∀ k ∈ s, ∀ w σ, 0 ≤ X' k w σ := fun k hk' w σ => by
      dsimp only [X']; split_ifs with hw
      · exact hX0 k hk' w σ hw
      · exact le_rfl
    have hmain := Probe2A5.adm_finsum (Ω := Word d t) (Sp := Sp) s hs
      (fun w => if (P.bareRun w).isSome then mass d t else 0)
      (fun w => AH.maskBare P n T w) (fun _ => μ) X' c N (c₀ := c₀)
      (fun w => by split_ifs <;> simp [Probe2A5.mass_nonneg])
      (Probe2A5.maskBare_nonneg P n T) (fun _ => hμ) hX'0 hc₀ hck
      (fun k hk' => by
        have h1 := hk k hk'
        rw [Probe2A5.bareE_free hd] at h1
        refine le_trans (le_of_eq ?_) h1
        refine sum_congr rfl fun w _ => ?_
        split_ifs with hw
        · congr 1; refine sum_congr rfl fun σ _ => ?_; simp [X', hw]
        · simp)
    rw [Probe2A5.bareE_free hd]
    refine le_trans (le_of_eq ?_) hmain
    refine sum_congr rfl fun w _ => ?_
    split_ifs with hw
    · congr 1; refine sum_congr rfl fun σ _ => ?_; simp [X', hw]
    · simp
  refine ⟨hbare, ?_⟩
  intro V _ _ m P Qd n T t Ω ι _ μ s hs X c C c₀ hX0 hXm hc₀ hck hC0 hB26
  set Cmax := s.sup' hs C with hCmax_def
  have ⟨k₀, hk₀⟩ := hs
  have hCmax0 : 0 ≤ Cmax := (hC0 k₀ hk₀).trans (Finset.le_sup' C hk₀)
  have hR0 : 0 ≤ Cmax * (2 * (n : ℝ) + 2) ^ Cmax * Real.exp (Cmax * T) := by positivity
  rcases lt_or_ge T 0 with hT | hT
  · have hzero : (fun η : Ω => AH.bareE P Qd n T t
        (fun w _ => Real.exp (c₀ * ∑ k ∈ s, X k w η))) = fun _ => 0 := by
      funext η; exact AH.bareE_eq_zero_of_neg' P Qd n hT t _
    unfold B26ScoreInt
    rw [hzero]
    exact ⟨integrable_zero _ _ _, by rw [integral_zero]; exact hR0⟩
  · have hKpos : (0 : ℝ) < s.card := by exact_mod_cast hs.card_pos
    set G : Ω → ℝ := fun η => AH.bareE P Qd n T t
      (fun w _ => Real.exp (c₀ * ∑ k ∈ s, X k w η))
    set Gk : ι → Ω → ℝ := fun k η => AH.bareE P Qd n T t
      (fun w _ => Real.exp (c k * X k w η))
    have hpt : ∀ η : Ω, G η ≤ (s.card : ℝ)⁻¹ * ∑ k ∈ s, Gk k η := by
      intro η
      have h1 := hbare V m P Qd n T t Unit ι s hs (fun _ => 1)
        (fun k w _ => X k w η) c (fun k => Gk k η) c₀
        (fun _ => zero_le_one) (fun k hk' w _ _ => hX0 k hk' w η) hc₀ hck
        (fun k _ => by simp [Gk])
      simp only [Fintype.sum_unique, one_mul, div_eq_inv_mul] at h1
      exact h1
    have hGm : Measurable G := by
      unfold G AH.bareE
      refine Finset.measurable_sum _ fun w _ => ?_
      split_ifs
      · refine measurable_const.mul (Finset.measurable_sum _ fun ρ _ => measurable_const.mul ?_)
        exact Measurable.exp (measurable_const.mul (Finset.measurable_sum s fun k hk' => hXm k hk' w))
      · exact measurable_const
    have hG0 : ∀ η, 0 ≤ G η := fun η =>
      AH.bareE_nonneg' P Qd n T t _ fun _ _ => (Real.exp_pos _).le
    have hRint : Integrable (fun η => (s.card : ℝ)⁻¹ * ∑ k ∈ s, Gk k η) μ :=
      (integrable_finsetSum s fun k hk' => (hB26 k hk').1).const_mul _
    have hGint : Integrable G μ :=
      hRint.mono' hGm.aestronglyMeasurable (Filter.Eventually.of_forall fun η => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hG0 η)]; exact hpt η)
    refine ⟨hGint, ?_⟩
    have hterm : ∀ k ∈ s, ∫ η, Gk k η ∂μ ≤
        Cmax * (2 * (n : ℝ) + 2) ^ Cmax * Real.exp (Cmax * T) := by
      intro k hk'
      have hle : C k ≤ Cmax := Finset.le_sup' C hk'
      have hbase : (1 : ℝ) ≤ 2 * (n : ℝ) + 2 := by
        have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith
      have hrp : (2 * (n : ℝ) + 2) ^ C k ≤ (2 * (n : ℝ) + 2) ^ Cmax :=
        Real.rpow_le_rpow_of_exponent_le hbase hle
      have hexp : Real.exp (C k * T) ≤ Real.exp (Cmax * T) :=
        Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hle hT)
      refine (hB26 k hk').2.trans ?_
      refine mul_le_mul (mul_le_mul hle hrp (Real.rpow_nonneg (by linarith) _) hCmax0)
        hexp (Real.exp_pos _).le (mul_nonneg hCmax0 (Real.rpow_nonneg (by linarith) _))
    calc ∫ η, G η ∂μ
        ≤ ∫ η, (s.card : ℝ)⁻¹ * ∑ k ∈ s, Gk k η ∂μ := integral_mono hGint hRint hpt
      _ = (s.card : ℝ)⁻¹ * ∫ η, ∑ k ∈ s, Gk k η ∂μ := integral_const_mul _ _
      _ = (s.card : ℝ)⁻¹ * ∑ k ∈ s, ∫ η, Gk k η ∂μ := by
          rw [integral_finsetSum s fun k hk' => (hB26 k hk').1]
      _ ≤ (s.card : ℝ)⁻¹ * ∑ _k ∈ s,
            (Cmax * (2 * (n : ℝ) + 2) ^ Cmax * Real.exp (Cmax * T)) :=
          mul_le_mul_of_nonneg_left (sum_le_sum hterm) (by positivity)
      _ = Cmax * (2 * (n : ℝ) + 2) ^ Cmax * Real.exp (Cmax * T) := by
          rw [sum_const, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hKpos.ne', one_mul]

end CritFPTAS.SCB26.N
