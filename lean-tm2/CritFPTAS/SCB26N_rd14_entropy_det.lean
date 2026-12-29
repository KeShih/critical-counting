import CritFPTAS.SCB26Defs

/-!
# SC-B26 node proof: `rd14_entropy_det`

Proves `SCB26.N.rd14_entropy_det` (`SCB26Nodes.lean:45`, `packets.md` (R10), `levels.md:255`).
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace CritFPTAS.SCB26.N

open Finset Real MeasureTheory
open CritFPTAS.SCB26
open CritFPTAS.Probe2A5 (admRate b26K zWord biasBare ProbAC)

private lemma cond_of_ent_half {Sp : Type*} [Fintype Sp] (μ F : Sp → ℝ) (hμ : ∀ σ, 0 ≤ μ σ)
    (hμ1 : ∑ σ, μ σ = 1) {C₁ A : ℝ} (hC₁ : 0 ≤ C₁) (hA : 0 ≤ A)
    (h : ∀ ν, ProbAC ν μ → ∑ σ, ν σ * F σ ≤ C₁ * (SCProb.kl ν μ + A)) :
    ∑ σ, μ σ * Real.exp ((1 / (2 * (C₁ + 1))) * F σ) ≤ Real.exp ((1 / 2) * A) := by
  have hc1 : (0 : ℝ) < 1 / (2 * (C₁ + 1)) := by positivity
  have hlt1 : 1 / (2 * (C₁ + 1)) * C₁ < 1 := by
    have hden : (0 : ℝ) < 2 * (C₁ + 1) := by linarith
    rw [div_mul_eq_mul_div, one_mul, div_lt_one hden]
    linarith
  have hle_half : 1 / (2 * (C₁ + 1)) * C₁ ≤ 1 / 2 := by
    have hden : (0 : ℝ) < 2 * (C₁ + 1) := by linarith
    rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ hden (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hcm := Probe2A5.condMoment_of_entropy μ F hμ hμ1 hc1 hlt1 h
  refine hcm.trans (Real.exp_le_exp.2 ?_)
  exact mul_le_mul_of_nonneg_right hle_half hA

private lemma spinLaw_prob {d : ℕ} (hd : 2 ≤ d) {V : Type} [Fintype V] [DecidableEq V]
    (P : DirectedProblem V d) :
    (∀ σ, 0 ≤ SC.Phi.Hid2.spinLaw P σ) ∧ ∑ σ, SC.Phi.Hid2.spinLaw P σ = 1 := by
  refine ⟨fun σ => by
    unfold SC.Phi.Hid2.spinLaw; split_ifs
    · exact (SC.Phi.N2.gibbsW_pos P hd σ).le
    · exact le_rfl, ?_⟩
  unfold SC.Phi.Hid2.spinLaw
  rw [Finset.sum_ite_mem, Finset.univ_inter]
  exact AH.sum_gibbsW P hd

/-- Node proof for `rd14_entropy_det` (`packets.md` (R10), `levels.md:255`). -/
theorem rd14_entropy_det_proof {d : ℕ} (hd : 2 ≤ d) (hD : MuPhi2DisintStmt d) :
    RD14EntropyDetStmt d := by
  obtain ⟨hD_red, -, -⟩ := hD
  constructor
  · -- Part 1: entropy duality
    intro Zfam hZ C₁ A B hC₁ hA hB
    obtain ⟨cQ, CQ, hcQ, hAt⟩ := (Probe2A5.isPathCost_iff_at Zfam).1 hZ
    set c₁ : ℝ := 1 / (2 * (C₁ + 1))
    have hc₁ : 0 < c₁ := by positivity
    set c : ℝ := entRate C₁ A B cQ
    have hc_pos : 0 < c :=
      Probe2A5.admRate_pos hc₁ (by norm_num : (0 : ℝ) ≤ 1 / 2) hA hB hcQ
        (Or.inl (by norm_num : (0 : ℝ) < 1 / 2))
    set K : ℝ := b26K 2 CQ cQ
    have hK0 : 0 ≤ K := le_trans hcQ.le (le_max_right _ _)
    refine ⟨c, K, hc_pos, hK0, fun V _ _ m P Qd n T t hn => ?_⟩
    have hQ1 := Probe2A5.q1Word_of_isPathCostAt_le hd P t hAt hn
    have hZw0 : ∀ w : Word d t, 0 ≤ zWord P Zfam w := Probe2A5.zWord_nonneg P hAt
    have hbare_ent : ∀ (Sp St : Type) [Fintype Sp] (μ : St → Sp → ℝ)
        (F X : Word d t → Sp → St → ℝ),
        (∀ τ σ, 0 ≤ μ τ σ) → (∀ τ, ∑ σ, μ τ σ = 1) →
        (∀ w, (P.bareRun w).isSome → ∀ τ ν, ProbAC ν (μ τ) →
          ∑ σ, ν σ * F w σ τ ≤ C₁ * (SCProb.kl ν (μ τ) + (zWord P Zfam w + biasBare P w))) →
        (∀ w, (P.bareRun w).isSome → ∀ σ τ, X w σ τ ≤ A * F w σ τ + B * zWord P Zfam w) →
        ∀ τ : St,
          AH.bareE P Qd n T t (fun w _ => ∑ σ, μ τ σ * Real.exp (c * X w σ τ)) ≤
            K * (2 * (n : ℝ) + 2) ^ K * Real.exp (K * T) := by
      intro Sp St _ μ F X hμ0 hμ1 hEnt hDom τ
      have hR0 : 0 ≤ K * (2 * (n : ℝ) + 2) ^ K * Real.exp (K * T) := by positivity
      rcases lt_or_ge T 0 with hT | hT
      · rw [AH.bareE_eq_zero_of_neg' P Qd n hT]; exact hR0
      · refine le_trans ?_ (Probe2A5.shape_le (by norm_num : (0 : ℝ) ≤ 2) hT)
        exact Probe2A5.adm_bare hd P Qd n T t (μ τ) (hμ0 τ) (hμ1 τ).le (zWord P Zfam) hZw0
          (fun w σ => F w σ τ) (fun w σ => X w σ τ) hc₁ (by norm_num : (0 : ℝ) ≤ 1 / 2) hA hB hcQ
          (fun w hw => cond_of_ent_half (μ τ) (fun σ => F w σ τ) (hμ0 τ) (hμ1 τ) hC₁
            (add_nonneg (hZw0 w) (Probe2A5.biasBare_nonneg P w)) (hEnt w hw τ))
          (fun w hw σ => hDom w hw σ τ) hQ1
    refine ⟨hbare_ent, ?_⟩
    intro Kphi hKphi Xidx hℓ F X hEnt hDom hm
    obtain ⟨hsp0, hsp1⟩ := spinLaw_prob hd P
    set g : Finset V → PhiEnv Kphi Xidx → ℝ := fun σ' τ =>
      AH.bareE P Qd n T t (fun w _ => Real.exp (c * X w σ' τ))
    have hg_meas : Measurable (fun η : SC.Phi.Hid2.Hid Kphi Xidx =>
        g (SC.Phi.Hid2.spinRedraw Kphi Xidx η) (phiEnv Kphi Xidx η)) := by
      unfold g AH.bareE
      refine Finset.measurable_sum _ fun w _ => ?_
      split_ifs
      · refine measurable_const.mul (Finset.measurable_sum _ fun ρ _ => measurable_const.mul ?_)
        exact Measurable.exp (measurable_const.mul (hm w))
      · exact measurable_const
    refine hD_red V Kphi hKphi P Xidx hℓ g (K * (2 * (n : ℝ) + 2) ^ K * Real.exp (K * T))
      (by positivity) (fun _ _ => AH.bareE_nonneg' P Qd n T t _ fun _ _ => (Real.exp_pos _).le)
      hg_meas fun τ => ?_
    unfold g
    rw [Probe2A5.sum_mul_bareE]
    exact hbare_ent (Finset V) (PhiEnv Kphi Xidx) (fun _ => SC.Phi.Hid2.spinLaw P) F X
      (fun _ => hsp0) (fun _ => hsp1) hEnt hDom τ
  · -- Part 2: deterministic geometric count
    intro Zfam hZ A hA
    obtain ⟨cQ, CQ, hcQ, hAt⟩ := (Probe2A5.isPathCost_iff_at Zfam).1 hZ
    set c : ℝ := cQ / A
    have hc_pos : 0 < c := div_pos hcQ hA
    set K : ℝ := b26K 2 CQ cQ
    have hK0 : 0 ≤ K := le_trans hcQ.le (le_max_right _ _)
    refine ⟨c, K, hc_pos, hK0, fun V _ _ m P Qd n T t hn X hX => ?_⟩
    have hQ1 := Probe2A5.q1Word_of_isPathCostAt_le hd P t hAt hn
    have hbare_det : AH.bareE P Qd n T t (fun w _ => Real.exp (c * X w)) ≤
        K * (2 * (n : ℝ) + 2) ^ K * Real.exp (K * T) := by
      have hR0 : 0 ≤ K * (2 * (n : ℝ) + 2) ^ K * Real.exp (K * T) := by positivity
      rcases lt_or_ge T 0 with hT | hT
      · rw [AH.bareE_eq_zero_of_neg' P Qd n hT]; exact hR0
      · have h1 : AH.bareE P Qd n T t (fun w _ => Real.exp (c * X w)) ≤
            2 * (2 * (n : ℝ) + 2) ^ CQ := by
          rw [Probe2A5.bareE_free hd]
          refine le_trans ?_ hQ1
          refine Finset.sum_le_sum fun w _ => ?_
          split_ifs with hw
          · have hexp : Real.exp (c * X w) ≤ Real.exp (cQ * zWord P Zfam w) := by
              refine Real.exp_le_exp.2 ?_
              have e : c * (A * zWord P Zfam w) = cQ * zWord P Zfam w := by
                dsimp only [c]; field_simp
              rw [← e]
              exact mul_le_mul_of_nonneg_left (hX w hw) hc_pos.le
            calc mass d t * AH.maskBare P n T w * Real.exp (c * X w)
                ≤ mass d t * 1 * Real.exp (cQ * zWord P Zfam w) := by
                  refine mul_le_mul (mul_le_mul_of_nonneg_left (Probe2A5.maskBare_le_one P n T w)
                    (Probe2A5.mass_nonneg d t)) hexp (Real.exp_pos _).le
                    (by simpa using Probe2A5.mass_nonneg d t)
              _ = mass d t * Real.exp (cQ * zWord P Zfam w) := by ring
          · simp
        have he1 : (1 : ℝ) ≤ Real.exp (cQ * T) := Real.one_le_exp (mul_nonneg hcQ.le hT)
        have h2 : 2 * (2 * (n : ℝ) + 2) ^ CQ ≤
            2 * (2 * (n : ℝ) + 2) ^ CQ * Real.exp (cQ * T) := by
          have : 0 ≤ 2 * (2 * (n : ℝ) + 2) ^ CQ := by positivity
          nlinarith
        exact (h1.trans h2).trans (Probe2A5.shape_le (by norm_num : (0 : ℝ) ≤ 2) hT)
    refine ⟨hbare_det, fun Ω _ μ _ => ?_⟩
    refine ⟨integrable_const _, ?_⟩
    rw [integral_const]
    simp only [probReal_univ, one_smul]
    exact hbare_det

end CritFPTAS.SCB26.N
