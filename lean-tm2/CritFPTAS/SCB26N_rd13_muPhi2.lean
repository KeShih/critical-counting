import CritFPTAS.SCB26Defs

/-!
# SC-B26 node proof: `rd13_muPhi2`

Proves `SCB26.N.rd13_muPhi2` (`SCB26Nodes.lean:42`, `readout.md:45-50, 72`, `PROBE3-SYNTHESIS.md` §2.9).
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace CritFPTAS.SCB26.N

open Finset Real MeasureTheory
open CritFPTAS.SCB26
open CritFPTAS.Probe2A5 (admRate b26K zWord biasBare N17R3 R19Dom c19Of jointLaw)

private lemma n17R3_bump {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}
    (P : DirectedProblem V d) (t : ℕ) {Sp St : Type*} [Fintype Sp] (μ : St → Sp → ℝ)
    (Zw : Word d t → ℝ) (hZw : ∀ w, 0 ≤ Zw w) (F : ℝ → Word d t → Sp → St → ℝ)
    (c17 C17 : ℝ → ℝ) (h : N17R3 P t μ Zw F c17 C17) :
    N17R3 P t μ Zw F c17 (fun b₀ => C17 b₀ + 1) := by
  intro b₀ hb₀ w hw τ
  refine (h b₀ hb₀ w hw τ).trans (Real.exp_le_exp.2 ?_)
  have : 0 ≤ Zw w + biasBare P w := add_nonneg (hZw w) (Probe2A5.biasBare_nonneg P w)
  nlinarith

private lemma spinLaw_subprob {d : ℕ} (hd : 2 ≤ d) {V : Type} [Fintype V] [DecidableEq V]
    (P : DirectedProblem V d) :
    (∀ σ, 0 ≤ SC.Phi.Hid2.spinLaw P σ) ∧ ∑ σ, SC.Phi.Hid2.spinLaw P σ ≤ 1 := by
  refine ⟨fun σ => by
    unfold SC.Phi.Hid2.spinLaw; split_ifs
    · exact (SC.Phi.N2.gibbsW_pos P hd σ).le
    · exact le_rfl, ?_⟩
  have h1 : ∑ σ : Finset V, SC.Phi.Hid2.spinLaw P σ = 1 := by
    unfold SC.Phi.Hid2.spinLaw
    rw [Finset.sum_ite_mem, Finset.univ_inter]
    exact AH.sum_gibbsW P hd
  exact h1.le

set_option maxHeartbeats 650000 in
/-- Node proof for `rd13_muPhi2` (`readout.md:45-50, 72`, `PROBE3-SYNTHESIS.md` §2.9). -/
theorem rd13_muPhi2_proof {d : ℕ} (hd : 2 ≤ d) (hD : MuPhi2DisintStmt d) :
    RD13MuPhi2Stmt d := by
  obtain ⟨hD_red, -, -⟩ := hD
  constructor
  · -- Part 1: `AH.R19Int`
    intro Zfam hZ c17 C17 Aro Bro hc17 hC17 hAro hBro
    obtain ⟨cQ, CQ, hcQ, hAt⟩ := (Probe2A5.isPathCost_iff_at Zfam).1 hZ
    set C17p : ℝ → ℝ := fun b₀ => C17 b₀ + 1
    set c19 : ℝ → ℝ := c19Of c17 C17p Aro Bro cQ
    set K19 : ℝ := b26K 2 CQ cQ
    have hK19_0 : 0 ≤ K19 := le_trans hcQ.le (le_max_right _ _)
    have hc19_pos : ∀ b₀, 0 < b₀ → 0 < c19 b₀ := fun b₀ hb₀ =>
      Probe2A5.c19Of_pos hcQ hb₀ hc17 (fun b hb => by linarith [hC17 b hb]) hAro hBro
    refine ⟨c19, fun _ => K19, fun b₀ hb₀ => ⟨hc19_pos b₀ hb₀, hK19_0⟩,
      fun V _ _ m P Qd n T t hn => ?_⟩
    have hQ1 := Probe2A5.q1Word_of_isPathCostAt_le hd P t hAt hn
    have hZw0 : ∀ w : Word d t, 0 ≤ zWord P Zfam w := Probe2A5.zWord_nonneg P hAt
    constructor
    · -- `jointLaw`
      intro Sp St _ _ _ μ ν _ F Wenv hμ0 hμ1 hN17 hdom hm
      have hN17' := n17R3_bump P t (fun _ => μ) (zWord P Zfam) hZw0 F c17 C17 hN17
      have hRep := Probe2A5.r19rep_of_n17 hd P Qd n T t (fun _ => μ) (fun _ => hμ0) (fun _ => hμ1)
        (zWord P Zfam) hZw0 F Wenv c17 C17p Aro Bro hcQ (by norm_num : (0 : ℝ) ≤ 2)
        hc17 (fun b hb => by linarith [hC17 b hb]) hAro hBro hN17' hdom hQ1
      exact Probe2A5.r19repInt_of_rep P Qd n T t μ hμ0 Wenv c19 (fun _ => K19)
        (fun _ _ => hK19_0) hRep hm ν
    · -- D6 `muPhi2`
      intro K hK X hℓ F Wenv hN17 hdom hm b₀ hb₀
      obtain ⟨hsp0, hsp1⟩ := spinLaw_subprob hd P
      have hN17' := n17R3_bump P t (fun _ => SC.Phi.Hid2.spinLaw P) (zWord P Zfam) hZw0 F c17 C17 hN17
      have hRep := Probe2A5.r19rep_of_n17 hd P Qd n T t (fun _ => SC.Phi.Hid2.spinLaw P)
        (fun _ => hsp0) (fun _ => hsp1) (zWord P Zfam) hZw0 F Wenv c17 C17p Aro Bro hcQ
        (by norm_num : (0 : ℝ) ≤ 2) hc17 (fun b hb => by linarith [hC17 b hb]) hAro hBro
        hN17' hdom hQ1
      set g : Finset V → PhiEnv K X → ℝ := fun σ' τ =>
        AH.bareE P Qd n T t (fun w _ => Real.exp (c19 b₀ * AH.winSumW t b₀ (Wenv w σ' τ)))
      have hg_meas : Measurable (fun η : SC.Phi.Hid2.Hid K X =>
          g (SC.Phi.Hid2.spinRedraw K X η) (phiEnv K X η)) := by
        unfold g AH.bareE AH.winSumW
        refine Finset.measurable_sum _ fun w _ => ?_
        split_ifs
        · refine measurable_const.mul (Finset.measurable_sum _ fun ρ _ => measurable_const.mul ?_)
          refine Measurable.exp (measurable_const.mul ?_)
          refine Finset.measurable_sum (f := fun s' η => ∑ m' ∈ Icc 1 (t+1),
            Real.exp (-(b₀ * m')) * Wenv w (SC.Phi.Hid2.spinRedraw K X η) (phiEnv K X η) s' m' ^ 2) (range (t+1)) fun s' _ => ?_
          refine Finset.measurable_sum (f := fun (m' : ℕ) η => Real.exp (-(b₀ * m')) * Wenv w (SC.Phi.Hid2.spinRedraw K X η) (phiEnv K X η) s' m' ^ 2)
            (Icc 1 (t+1)) fun m' _ => ?_
          exact measurable_const.mul ((hm w s' m').pow_const 2)
        · exact measurable_const
      refine hD_red V K hK P X hℓ g (K19 * (2 * (n : ℝ) + 2) ^ K19 * Real.exp (K19 * T))
        (by positivity) (fun _ _ => AH.bareE_nonneg' P Qd n T t _ fun _ _ => (Real.exp_pos _).le)
        hg_meas fun τ => ?_
      unfold g
      rw [Probe2A5.sum_mul_bareE]
      exact hRep b₀ hb₀ τ
  · -- Part 2: `AH.B26Int`
    intro Zfam hZ c17 C17 b₁ A B hb₁ hc17 hC17 hA hB
    obtain ⟨cQ, CQ, hcQ, hAt⟩ := (Probe2A5.isPathCost_iff_at Zfam).1 hZ
    set C17p : ℝ → ℝ := fun b₀ => C17 b₀ + 1
    set c26 : ℝ := admRate (c17 b₁) (C17p b₁) A B cQ
    set K26 : ℝ := b26K 2 CQ cQ
    have hK26_0 : 0 ≤ K26 := le_trans hcQ.le (le_max_right _ _)
    have hc26_pos : 0 < c26 :=
      Probe2A5.admRate_pos hc17 (by linarith) hA hB hcQ (Or.inl (by linarith))
    refine ⟨c26, K26, hc26_pos, hK26_0, fun V _ _ m P Qd n T t hn => ?_⟩
    have hQ1 := Probe2A5.q1Word_of_isPathCostAt_le hd P t hAt hn
    have hZw0 : ∀ w : Word d t, 0 ≤ zWord P Zfam w := Probe2A5.zWord_nonneg P hAt
    constructor
    · -- `jointLaw`
      intro Sp St _ _ _ μ ν _ F Bsl hμ0 hμ1 hN17 hdom hm
      have hN17' := n17R3_bump P t (fun _ => μ) (zWord P Zfam) hZw0 F c17 C17 hN17
      have hRep := Probe2A5.b26rep_of_n17 hd P Qd n T t (fun _ => μ) (fun _ => hμ0) (fun _ => hμ1)
        (zWord P Zfam) hZw0 F Bsl c17 C17p hb₁ hcQ (by norm_num : (0 : ℝ) ≤ 2)
        hc17 (by linarith) hA hB hN17' hdom hQ1
      have hB0 : 0 ≤ K26 * (2 * (n : ℝ) + 2) ^ K26 * Real.exp (K26 * T) := by positivity
      have hsl : ∀ τ, ∑ σ, μ σ * AH.bareE P Qd n T t
          (fun w _ => Real.exp (c26 * AH.bslSumW t (Bsl w σ τ))) ≤
          K26 * (2 * (n : ℝ) + 2) ^ K26 * Real.exp (K26 * T) := fun τ => by
        rw [Probe2A5.sum_mul_bareE]
        exact hRep τ
      have hGm : Measurable (fun η : Sp × St => AH.bareE P Qd n T t
          (fun w _ => Real.exp (c26 * AH.bslSumW t (Bsl w η.1 η.2)))) := by
        unfold AH.bareE AH.bslSumW
        refine Finset.measurable_sum _ fun w _ => ?_
        split_ifs
        · refine measurable_const.mul (Finset.measurable_sum _ fun ρ _ => measurable_const.mul ?_)
          refine Measurable.exp (measurable_const.mul ?_)
          refine Finset.measurable_sum (f := fun j (η : Sp × St) => ∑ x : Fin d, ‖Bsl w η.1 η.2 j x‖ ^ 2)
            (range (t+1)) fun j _ => ?_
          refine Finset.measurable_sum (f := fun x (η : Sp × St) => ‖Bsl w η.1 η.2 j x‖ ^ 2) univ fun x _ => ?_
          exact ((hm w j x).norm).pow_const 2
        · exact measurable_const
      exact ⟨Probe2A5.integrable_jointLaw μ hμ0 ν _ hGm
          (fun _ => AH.bareE_nonneg' P Qd n T t _ fun _ _ => (Real.exp_pos _).le) hsl,
        Probe2A5.integral_jointLaw_le μ hμ0 ν _ hB0 hsl⟩
    · -- D6 `muPhi2`
      intro K hK X hℓ F Bsl hN17 hdom hm
      obtain ⟨hsp0, hsp1⟩ := spinLaw_subprob hd P
      have hN17' := n17R3_bump P t (fun _ => SC.Phi.Hid2.spinLaw P) (zWord P Zfam) hZw0 F c17 C17 hN17
      have hRep := Probe2A5.b26rep_of_n17 hd P Qd n T t (fun _ => SC.Phi.Hid2.spinLaw P)
        (fun _ => hsp0) (fun _ => hsp1) (zWord P Zfam) hZw0 F Bsl c17 C17p hb₁ hcQ
        (by norm_num : (0 : ℝ) ≤ 2) hc17 (by linarith) hA hB hN17' hdom hQ1
      set g : Finset V → PhiEnv K X → ℝ := fun σ' τ =>
        AH.bareE P Qd n T t (fun w _ => Real.exp (c26 * AH.bslSumW t (Bsl w σ' τ)))
      have hg_meas : Measurable (fun η : SC.Phi.Hid2.Hid K X =>
          g (SC.Phi.Hid2.spinRedraw K X η) (phiEnv K X η)) := by
        unfold g AH.bareE AH.bslSumW
        refine Finset.measurable_sum _ fun w _ => ?_
        split_ifs
        · refine measurable_const.mul (Finset.measurable_sum _ fun ρ _ => measurable_const.mul ?_)
          refine Measurable.exp (measurable_const.mul ?_)
          refine Finset.measurable_sum (f := fun j η => ∑ x : Fin d, ‖Bsl w (SC.Phi.Hid2.spinRedraw K X η) (phiEnv K X η) j x‖ ^ 2)
            (range (t+1)) fun j _ => ?_
          refine Finset.measurable_sum (f := fun x η => ‖Bsl w (SC.Phi.Hid2.spinRedraw K X η) (phiEnv K X η) j x‖ ^ 2) univ fun x _ => ?_
          exact ((hm w j x).norm).pow_const 2
        · exact measurable_const
      refine hD_red V K hK P X hℓ g (K26 * (2 * (n : ℝ) + 2) ^ K26 * Real.exp (K26 * T))
        (by positivity) (fun _ _ => AH.bareE_nonneg' P Qd n T t _ fun _ _ => (Real.exp_pos _).le)
        hg_meas fun τ => ?_
      unfold g
      rw [Probe2A5.sum_mul_bareE]
      exact hRep τ

end CritFPTAS.SCB26.N
