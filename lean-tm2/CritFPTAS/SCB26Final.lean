import CritFPTAS.SCB26N_rObs_q1Word
import CritFPTAS.SCB26N_frozenZ_isPathCost
import CritFPTAS.SCB26N_q1Word_finsum
import CritFPTAS.SCB26N_adm_finsum_bare
import CritFPTAS.SCB26N_b26_tot_bare
import CritFPTAS.SCB26N_b26_u7m3_bare
import CritFPTAS.SCB26N_muPhi2_disint
import CritFPTAS.SCB26N_rd13_muPhi2
import CritFPTAS.SCB26N_rd14_entropy_det
import CritFPTAS.SCB26N_bareE_kernel_bridge
import CritFPTAS.SCB26V1N_jointLaw2_facts
import CritFPTAS.SCB26V1N_muPhi2_disint_joint
import CritFPTAS.SCB26V1N_b26IntIface_of_atoms
import CritFPTAS.SCB26V1N_b26ScoreInt_mono
import CritFPTAS.SCB26V1N_score_EU_nonneg
import CritFPTAS.SCB26V2N_r3_finsum
import CritFPTAS.SCB26V2N_triv_bundle

/-!
# SC-B26 final assembly

Design report: `formalization/reports/SCB26-design.md`.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.SCB26.N

open CritFPTAS.SCB26

/-- Fixed-radius obstacle count `R^obs` exponential moment and `Q1Word` bounds (`scale.md:266`, `interpolation.md:5, 91`). -/
theorem rObs_q1Word {d : ℕ} (hd : 2 ≤ d) : RObsQ1Stmt d :=
  rObs_q1Word_proof hd

/-- Frozen cost list `zB26` is `IsPathCost`, dominates all spin-core costs, plus list-sum closure (`transport.md:3`, `A5-VERDICT.md` §5). -/
theorem frozenZ_isPathCost {d : ℕ} (hd : 2 ≤ d) : FrozenZStmt d :=
  frozenZ_isPathCost_proof hd

/-- Finite-sum closure of `Q1Word` and `zWord + R` combination under `admCard` (`transport.md:3`, `static.md:9`). -/
theorem q1Word_finsum {d : ℕ} (hd : 2 ≤ d) : Q1WordFinSumStmt d :=
  q1Word_finsum_proof hd

/-- Finite-sum closure (A5.5, G8 N3) on `bareE` and integrated `B26ScoreInt` (`static.md:9`, `combination.md:23-28`). -/
theorem adm_finsum_bare {d : ℕ} (hd : 2 ≤ d) : AdmFinSumBareStmt d :=
  adm_finsum_bare_proof hd

/-- Route-D and Route-E `ℰ_tot` bounds on `bareE` in M2 constant shape (`combination.md:23-28`, `PARAMS-SC.md` row 60). -/
theorem b26_tot_bare {d : ℕ} (hd : 2 ≤ d) (hR : RObsQ1Stmt d) : B26TotBareStmt d :=
  b26_tot_bare_proof hd hR

/-- Direct (B26) discharge for `EU` and `EU + C₀ (1 + R^obs)` from `U7M3Iface` (`stops.md:93`, `SCStopsV1.lean:94-119`). -/
theorem b26_u7m3_bare {d : ℕ} (hd : 2 ≤ d) (hTot : B26TotBareStmt d) :
    B26U7M3BareStmt d :=
  b26_u7m3_bare_proof hd hTot

/-- Disintegration and integrability bounds under D6 `muPhi2`, `muPhi3`, and `withA20` (`levels.md:3`, `d6phi3Final.lean:45-58`). -/
theorem muPhi2_disint {d : ℕ} (hd : 2 ≤ d) : MuPhi2DisintStmt d :=
  muPhi2_disint_proof hd

/-- Route-D `AH.R19Int` and `AH.B26Int` on `jointLaw` and D6 `muPhi2` (`readout.md:45-50, 72`, `PROBE3-SYNTHESIS.md` §2.9). -/
theorem rd13_muPhi2 {d : ℕ} (hd : 2 ≤ d) (hD : MuPhi2DisintStmt d) : RD13MuPhi2Stmt d :=
  rd13_muPhi2_proof hd hD

/-- `(R10)` discharge from entropy duality and deterministic counts on `bareE` and `muPhi2` (`packets.md` (R10), `levels.md:255`). -/
theorem rd14_entropy_det {d : ℕ} (hd : 2 ≤ d) (hD : MuPhi2DisintStmt d) :
    RD14EntropyDetStmt d :=
  rd14_entropy_det_proof hd hD

/-- Kernel bridge from `bareE` to `ex (unifK d)` and `(B29)` exponent check (`combination.md:23-28, 76-89`). -/
theorem bareE_kernel_bridge {d : ℕ} (hd : 2 ≤ d) : BareEKernelBridgeStmt d :=
  bareE_kernel_bridge_proof hd

/-- `jointLaw2` is a probability with marginals `μ` (`projection.md:175`, `d6phi3Defs.lean:122`). -/
theorem jointLaw2_facts {d : ℕ} (hd : 2 ≤ d) : JointLawFactsStmt d :=
  jointLaw2_facts_proof hd

/-- Joint `(σ, σ′)` disintegration bound under D6 `muPhi2` (`levels.md:3`, `SCPhi2Hid.lean:189`). -/
theorem muPhi2_disint_joint {d : ℕ} (hd : 2 ≤ d) : JointDisintStmt d :=
  muPhi2_disint_joint_proof hd

/-- Per-atom integrated (B26) gives the SC-B25 `B26IntIface` shape (`combination.md:23-26`). -/
theorem b26IntIface_of_atoms {d : ℕ} (hd : 2 ≤ d) : AtomIfaceStmt d :=
  b26IntIface_of_atoms_proof hd

/-- The M2 constant of `B26ScoreInt` may be raised (`combination.md:25`). -/
theorem b26ScoreInt_mono {d : ℕ} (hd : 2 ≤ d) : ScoreIntMonoStmt d :=
  b26ScoreInt_mono_proof hd

/-- The SC-STOPS score `ℰ_U` is nonnegative (`stops.md:93`, `SCStopsDefs.lean:262`). -/
theorem score_EU_nonneg : EUNonnegStmt :=
  score_EU_nonneg_proof

/-- Finite sums of (R3)-admissible scores are admissible at rate `c₀/|s|` (`combination.md:23`). -/
theorem r3_finsum : R3FinSumStmt :=
  r3_finsum_proof

/-- The trivial SC-STOPS system meets the input bundle at every probability law (`stops.md:93`). -/
theorem triv_bundle (d : ℕ) : TrivBundleStmt d :=
  triv_bundle_proof d

end CritFPTAS.SCB26.N

namespace CritFPTAS.SCB26

open Finset Real MeasureTheory
open CritFPTAS.Probe2A5 (admRate cstar b26K Q1Word IsPathCostAt zWord biasBare N17R3 R19Dom
  jointLaw CondMoment ProbAC)

/-! ## Target 1: Fixed-radius obstacle count `R^obs` (`interpolation.md:5, 91`) -/

/-- Canonical two-move `R^obs` has `Q1Word` bound `2` and `1 + R^obs` has `2 exp(aObs d)` at rate `aObs d = 1 / (4 d^2)` (`interpolation.md:5, 91`, `PARAMS-SC.md` row 51a). -/
theorem target_rObs {d : ℕ} (hd : 2 ≤ d) :
    0 < aObs d ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (t : ℕ),
      (∀ w : Word d t, 0 ≤ rObs P t w) ∧
      nomE (fun tt w => Real.exp (aObs d * rObs P tt w)) t ≤ 2 ∧
      Q1Word P t (rObs P t) (aObs d) 2 ∧
      Q1Word P t (fun w => 1 + rObs P t w) (aObs d) (2 * Real.exp (aObs d)) :=
  N.rObs_q1Word hd 2 (by omega)

/-! ## Target 2: Frozen cost list `Z` including `1 + R^obs` (`transport.md:3`, `A5-VERDICT.md` §5) -/

/-- Frozen cost list `zB26` is `IsPathCost`, dominates all spin-core path costs, and `zB26Word = zWord + (1 + R^obs)` obeys `Q1Word` with constants before the instance (`transport.md:3`, `A5-VERDICT.md` §5). -/
theorem target_frozenZ {d : ℕ} (hd : 2 ≤ d) :
    ∃ K₀ : ℝ, 1 ≤ K₀ ∧ ∀ (K c₀ : ℝ) (Cj : ℕ) (etas : List ℝ),
      K₀ ≤ K → 0 < c₀ → (∀ η ∈ etas, 0 < η) →
        SCTransport.IsPathCost d (zB26 d K c₀ Cj etas) ∧
        (∃ (cQ cW : ℝ) (CQ : ℕ), 0 < cQ ∧ 0 < cW ∧
          ∀ {V : Type} [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (n t : ℕ),
            AH.admCard (Fintype.card V) n →
            Q1Word P t (zWord P (zB26 d K c₀ Cj etas)) cQ (2 * (2 * (n : ℝ) + 2) ^ CQ) ∧
            Q1Word P t (zB26Word P K c₀ Cj etas t) cW
              ((2 * (2 * (n : ℝ) + 2) ^ CQ + 2 * Real.exp (aObs d)) / 2)) ∧
        (∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
          (∀ v, G.degree v ≤ d + 1) → ∀ P : List V,
            1 ≤ zB26 d K c₀ Cj etas V G P ∧
            1 + SCTransport.thetaDy G d K (SCTransport.setA G P) ≤ zB26 d K c₀ Cj etas V G P ∧
            1 + ∑ v ∈ SCTransport.setA G P, SCCutsPre.V0c G d v ≤ zB26 d K c₀ Cj etas V G P ∧
            SCPathCount.pcN1a d V G P ≤ zB26 d K c₀ Cj etas V G P ∧
            zN5Fam d V G P ≤ zB26 d K c₀ Cj etas V G P ∧
            SCLarge.zL G d K (SCCutsPre.cutCharge G d) P ≤ zB26 d K c₀ Cj etas V G P ∧
            SCTransportB.zTB1 G d K (SCCutsPre.cutCharge G d) P ≤ zB26 d K c₀ Cj etas V G P ∧
            SCTransportB.zTB2 G d K c₀ Cj (SCCutsPre.cutCharge G d) P ≤ zB26 d K c₀ Cj etas V G P ∧
            (∀ η ∈ etas, SCPathCount.pcN1b d η V G P ≤ zB26 d K c₀ Cj etas V G P)) := by
  obtain ⟨-, K₀, hK₀, hZ⟩ := N.frozenZ_isPathCost hd
  obtain ⟨ha, hR⟩ := target_rObs hd
  obtain ⟨-, hQ⟩ := N.q1Word_finsum hd
  refine ⟨K₀, hK₀, fun K c₀ Cj etas hK hc₀ hetas => ?_⟩
  obtain ⟨hPC, hdom⟩ := hZ K c₀ Cj etas hK hc₀ hetas
  obtain ⟨cQ, CQ, hcQ, hAt⟩ := (Probe2A5.isPathCost_iff_at (zB26 d K c₀ Cj etas)).1 hPC
  refine ⟨hPC, ⟨cQ, min cQ (aObs d) / 2, CQ, hcQ, by positivity, fun {V} _ _ P n t hn => ?_⟩, hdom⟩
  refine ⟨Probe2A5.q1Word_of_isPathCostAt_le hd P t hAt hn, ?_⟩
  obtain ⟨hR0, -, -, h1R⟩ := hR V P t
  exact hQ (zB26 d K c₀ Cj etas) cQ CQ (aObs d) (2 * Real.exp (aObs d)) hcQ ha hAt V P n t hn
    (fun w => 1 + rObs P t w) (fun w => by linarith [hR0 w]) h1R

/-! ## Target 3: Finite-sum closure (A5.5, G8 N3) (`static.md:9`, `combination.md:23-28`) -/

/-- Finite-sum closure exported at `Q1Word`, `bareE`, and integrated `B26ScoreInt` levels (`static.md:9`, A5.5). -/
theorem target_closure {d : ℕ} (hd : 2 ≤ d) :
    Q1WordFinSumStmt d ∧ AdmFinSumBareStmt d :=
  ⟨N.q1Word_finsum hd, N.adm_finsum_bare hd⟩

/-! ## Target 4: (B26) directly from `U7M3Iface` (`stops.md:93`, `SCStopsV1.lean:94-119`) -/

/-- Direct `(B26)` for `EU` and `EU + C₀ (1 + R^obs)` consuming frozen `SCStops.U7M3StmtV1` (`stops.md:93`, `combination.md:23-28`). -/
theorem target_b26_u7m3 {d : ℕ} (hd : 2 ≤ d) : B26U7M3BareStmt d :=
  N.b26_u7m3_bare hd (N.b26_tot_bare hd (N.rObs_q1Word hd))

/-! ## Target 5: General Route-D / Route-E `ℰ_tot` (bare and D6-integrated) (`combination.md:23-28`) -/

/-- General Route-D and Route-E `ℰ_tot` bounds on `bareE`, plus integrated `B26ScoreInt` on D6 `muPhi2`, `muPhi3`, and `withA20` (`combination.md:23-28`). -/
theorem target_b26_tot {d : ℕ} (hd : 2 ≤ d) :
    B26TotBareStmt d ∧
    (∀ {Zfam : SCTransport.PathFam}, SCTransport.IsPathCost d Zfam →
      ∀ {cU CU C₀ : ℝ}, 0 < cU → 0 < CU → 0 < C₀ →
        ∃ cTot KTot : ℝ, 0 < cTot ∧ 0 ≤ KTot ∧
          ∀ {V : Type} [Fintype V] [DecidableEq V] {m : ℕ} (P : DirectedProblem V d)
            (Qd : AH.Quadrature d m) (n : ℕ) (T : ℝ) (t : ℕ),
            AH.admCard (Fintype.card V) n →
            ∀ (K : SC.Phi.PhiConst2), K.Ok →
            ∀ (X : SC.Phi.Hid2.HidIdx V d), (∀ a, 1 ≤ SC.Phi.Hid2.ℓA X a) →
            ∀ (ℰU : Word d t → Finset V → PhiEnv K X → ℝ),
              (∀ w, (P.bareRun w).isSome → ∀ σ τ, 0 ≤ ℰU w σ τ) →
              (∀ w, (P.bareRun w).isSome → ∀ τ,
                ∑ σ, SC.Phi.Hid2.spinLaw P σ * Real.exp (cU * ℰU w σ τ) ≤
                  Real.exp (CU * (zWord P Zfam w + biasBare P w))) →
              (∀ w, Measurable (fun η : SC.Phi.Hid2.Hid K X =>
                ℰU w (SC.Phi.Hid2.spinRedraw K X η) (phiEnv K X η))) →
              B26ScoreInt P Qd n T t (SC.Phi.Hid2.muPhi2 K P X)
                (fun w η => ℰU w (SC.Phi.Hid2.spinRedraw K X η) (phiEnv K X η) +
                  C₀ * (1 + rObs P t w)) cTot KTot) := by
  have hTot := N.b26_tot_bare hd (N.rObs_q1Word hd)
  obtain ⟨hD, -, -⟩ := N.muPhi2_disint hd
  refine ⟨hTot, fun {Zfam} hZ {cU CU C₀} hcU hCU hC₀ => ?_⟩
  obtain ⟨cQ, CQ, hcQ, hAt⟩ := (Probe2A5.isPathCost_iff_at Zfam).1 hZ
  obtain ⟨hcTot, hD_bare⟩ := hTot.1 cU CU cQ 2 C₀ CQ hcU hCU hcQ (by norm_num : (0 : ℝ) ≤ 2) hC₀
  set KTot := b26K (max 2 (2 * Real.exp (aObs d))) CQ cQ
  have hKTot0 : 0 ≤ KTot := le_trans hcQ.le (le_max_right _ _)
  refine ⟨cTotRouteD d cU CU cQ C₀, KTot, hcTot, hKTot0,
    fun {V} _ _ {m} P Qd n T t hn K hK X hℓ ℰU hℰ0 hU7 hm => ?_⟩
  have hB0 : 0 ≤ KTot * (2 * (n : ℝ) + 2) ^ KTot * Real.exp (KTot * T) := by positivity
  have hsp0 : ∀ σ, 0 ≤ SC.Phi.Hid2.spinLaw P σ := fun σ => by
    unfold SC.Phi.Hid2.spinLaw; split_ifs
    · exact (SC.Phi.N2.gibbsW_pos P hd σ).le
    · exact le_rfl
  have hsp1 : ∑ σ, SC.Phi.Hid2.spinLaw P σ ≤ 1 := by
    have h1 : ∑ σ : Finset V, SC.Phi.Hid2.spinLaw P σ = 1 := by
      unfold SC.Phi.Hid2.spinLaw; rw [Finset.sum_ite_mem, Finset.univ_inter]
      exact AH.sum_gibbsW P hd
    exact h1.le
  set g : Finset V → PhiEnv K X → ℝ := fun σ' τ =>
    AH.bareE P Qd n T t (fun w _ => Real.exp (cTotRouteD d cU CU cQ C₀ *
      (ℰU w σ' τ + C₀ * (1 + rObs P t w))))
  have hg_meas : Measurable (fun η : SC.Phi.Hid2.Hid K X =>
      g (SC.Phi.Hid2.spinRedraw K X η) (phiEnv K X η)) := by
    unfold g AH.bareE
    refine Finset.measurable_sum _ fun w _ => ?_
    split_ifs
    · refine measurable_const.mul (Finset.measurable_sum _ fun ρ _ => measurable_const.mul ?_)
      exact Measurable.exp (measurable_const.mul ((hm w).add measurable_const))
    · exact measurable_const
  refine hD V K hK P X hℓ g (KTot * (2 * (n : ℝ) + 2) ^ KTot * Real.exp (KTot * T)) hB0
    (fun σ' τ => AH.bareE_nonneg' P Qd n T t _ fun _ _ => (Real.exp_pos _).le) hg_meas fun τ => ?_
  unfold g
  rw [Probe2A5.sum_mul_bareE]
  exact hD_bare V m P Qd n T t (Finset V) (PhiEnv K X) (fun _ => SC.Phi.Hid2.spinLaw P)
    (zWord P Zfam) ℰU (fun _ => hsp0) (fun _ => hsp1) (Probe2A5.zWord_nonneg P hAt) hℰ0 hU7
    (Probe2A5.q1Word_of_isPathCostAt_le hd P t hAt hn) τ

/-! ## Target 6: Kernel bridge to `SC-B25` (`ProbePRED.pred_B29`) (`combination.md:23-28, 76-89`) -/

/-- Complete kernel bridge from `bareE` to `SCProb.unifK` / `ex` and `(B29)` exponent inequality (`combination.md:23-28, 76-89`). -/
theorem target_b25_kernel {d : ℕ} (hd : 2 ≤ d) : BareEKernelBridgeStmt d :=
  N.bareE_kernel_bridge hd

/-! ## Target 7: `RD13` (`AH.R19Int` and `AH.B26Int`) on `jointLaw`, `muPhi2`, `muPhi3`, and `withA20` (`readout.md:45-50, 72`) -/

/-- Route-D `RD13` export (`AH.R19Int` and `AH.B26Int`) on `jointLaw`, `muPhi2`, `muPhi3`, and `withA20` (`readout.md:45-50, 72`, `PROBE3-SYNTHESIS.md` §2.9). -/
theorem target_rd13 {d : ℕ} (hd : 2 ≤ d) :
    RD13MuPhi2Stmt d ∧
    (∀ {H A : Type} [MeasurableSpace H] [MeasurableSpace A] [Fintype A] [MeasurableSingletonClass A]
        {V : Type} [Fintype V] [DecidableEq V] {m : ℕ} (P : DirectedProblem V d)
        (Qd : AH.Quadrature d m) (n : ℕ) (T : ℝ) (t : ℕ)
        (μ : Measure H) (wA : A → ℝ) (W : Word d t → H × A → ℕ → ℕ → ℝ) (c19 C19 : ℝ → ℝ),
        (∀ a, 0 ≤ wA a) → ∑ a, wA a ≤ 1 → (∀ b₀, 0 < b₀ → 0 ≤ C19 b₀) →
        (∀ a, AH.R19Int P Qd n T t μ (fun w η => W w (η, a)) c19 C19) →
        AH.R19Int P Qd n T t (SC.Phi.Hid2.withA20 μ wA) W c19 C19) ∧
    (∀ {H A : Type} [MeasurableSpace H] [MeasurableSpace A] [Fintype A] [MeasurableSingletonClass A]
        {V : Type} [Fintype V] [DecidableEq V] {m : ℕ} (P : DirectedProblem V d)
        (Qd : AH.Quadrature d m) (n : ℕ) (T : ℝ) (t : ℕ)
        (μ : Measure H) (wA : A → ℝ) (Bs : Word d t → H × A → ℕ → Fin d → ℂ) (c26 C26 : ℝ),
        (∀ a, 0 ≤ wA a) → ∑ a, wA a ≤ 1 → 0 ≤ C26 →
        (∀ a, AH.B26Int P Qd n T t μ (fun w η => Bs w (η, a)) c26 C26) →
        AH.B26Int P Qd n T t (SC.Phi.Hid2.withA20 μ wA) Bs c26 C26) := by
  have hD := N.muPhi2_disint hd
  refine ⟨N.rd13_muPhi2 hd hD, ?_, ?_⟩
  · intro H A _ _ _ _ V _ _ m P Qd n T t μ wA W c19 C19 hw0 hw1 hC hR b₀ hb₀
    have hC0 := hC b₀ hb₀
    exact hD.2.2 H A μ wA
      (fun p => AH.bareE P Qd n T t (fun w _ => Real.exp (c19 b₀ * AH.winSumW t b₀ (W w p))))
      (C19 b₀ * (2 * (n : ℝ) + 2) ^ C19 b₀ * Real.exp (C19 b₀ * T)) (by positivity) hw0 hw1
      (fun η a => AH.bareE_nonneg' P Qd n T t _ fun _ _ => (Real.exp_pos _).le)
      (fun a => hR a b₀ hb₀)
  · intro H A _ _ _ _ V _ _ m P Qd n T t μ wA Bs c26 C26 hw0 hw1 hC hB
    exact hD.2.2 H A μ wA
      (fun p => AH.bareE P Qd n T t (fun w _ => Real.exp (c26 * AH.bslSumW t (Bs w p))))
      (C26 * (2 * (n : ℝ) + 2) ^ C26 * Real.exp (C26 * T)) (by positivity) hw0 hw1
      (fun η a => AH.bareE_nonneg' P Qd n T t _ fun _ _ => (Real.exp_pos _).le)
      hB

/-! ## Target 8: `RD14` (`(R10)`) entropy-duality and deterministic-count helpers (`packets.md` (R10)) -/

/-- `(R10)` discharge from entropy duality and deterministic counts on `bareE`, `muPhi2`, and `withA20` (`packets.md` (R10), `levels.md:255`). -/
theorem target_rd14 {d : ℕ} (hd : 2 ≤ d) :
    RD14EntropyDetStmt d ∧
    (∀ {H A : Type} [MeasurableSpace H] [MeasurableSpace A] [Fintype A] [MeasurableSingletonClass A]
        {V : Type} [Fintype V] [DecidableEq V] {m : ℕ} (P : DirectedProblem V d)
        (Qd : AH.Quadrature d m) (n : ℕ) (T : ℝ) (t : ℕ)
        (μ : Measure H) (wA : A → ℝ) (X : Word d t → H × A → ℝ) (c C : ℝ),
        (∀ a, 0 ≤ wA a) → ∑ a, wA a ≤ 1 → 0 ≤ C →
        (∀ a, B26ScoreInt P Qd n T t μ (fun w η => X w (η, a)) c C) →
        B26ScoreInt P Qd n T t (SC.Phi.Hid2.withA20 μ wA) X c C) := by
  have hD := N.muPhi2_disint hd
  refine ⟨N.rd14_entropy_det hd hD, ?_⟩
  intro H A _ _ _ _ V _ _ m P Qd n T t μ wA X c C hw0 hw1 hC hX
  exact hD.2.2 H A μ wA
    (fun p => AH.bareE P Qd n T t (fun w _ => Real.exp (c * X w p)))
    (C * (2 * (n : ℝ) + 2) ^ C * Real.exp (C * T)) (by positivity) hw0 hw1
    (fun η a => AH.bareE_nonneg' P Qd n T t _ fun _ _ => (Real.exp_pos _).le)
    hX

/-! ## Target 9: Non-vacuity and sharpness controls (P16, P5, R3) (`A5-VERDICT.md` §3-4) -/

/-- Non-vacuity of (B26), strictness of R3 over pointwise bounds, and necessity of the `min` in `cstar` (`A5-VERDICT.md` §3-4). -/
theorem target_nonvac :
    (∀ t : ℕ, CondMoment (Probe2A5.toyμ t) (Probe2A5.toyF t) 1 (Real.log 2 * (1 + 0))) ∧
    (¬ ∃ c C : ℝ, 0 < c ∧ ∀ (t : ℕ) (b : Bool),
      Real.exp (c * Probe2A5.toyF t b) ≤ Real.exp (C * (1 + 0))) ∧
    (∀ t : ℕ, ∑ _ω : Unit, (1 : ℝ) * 1 * ∑ σ, Probe2A5.toyμ t σ *
      Real.exp (admRate 1 (Real.log 2) 1 0 1 * Probe2A5.toyF t σ) ≤
        Real.exp 1 * Real.exp (1 * 0)) ∧
    (let E := Real.exp 1
     let p := (E - 1) / E ^ 2
     let μ : Bool → ℝ := fun b => if b then p else 1 - p
     let ℰ : Bool → ℝ := fun b => if b then 2 else 0
     (∀ b, 0 ≤ μ b) ∧ ∑ b, μ b = 1 ∧
       ∑ b, μ b * Real.exp (1 * ℰ b) ≤ Real.exp (1 * (1 + 0)) ∧
       (1 : ℝ) * Real.exp (2 * 1) ≤ Real.exp 2 ∧
       Real.exp 2 * Real.exp (2 * 0) < ∑ b, μ b * Real.exp (1 * 2 / 1 * ℰ b)) :=
  ⟨Probe2A5.toy_r3, Probe2A5.toy_not_pointwise, Probe2A5.toy_adm, Probe2A5.p5_literal_fails⟩

end CritFPTAS.SCB26

namespace CritFPTAS.SCB26

open Finset Real MeasureTheory
open CritFPTAS.Probe2A5 (cstar b26K Q1Word IsPathCostAt zWord biasBare)

/-- (B26) in the SC-B25 `B26IntIface` shape at the explicit route-D rate, constants first (`combination.md:23-26`, `stops.md:93`, `transport.md:5`). -/
theorem target_b26_iface {d : ℕ} (hd : 2 ≤ d) {Zfam : SCTransport.PathFam}
    (hZ : SCTransport.IsPathCost d Zfam) {cU CU C₀ : ℝ} (hcU : 0 < cU) (hCU : 0 < CU)
    (hC₀ : 0 < C₀) :
    ∃ (cQ : ℝ) (CQ : ℕ) (C26 : ℝ), 0 < cQ ∧ IsPathCostAt d Zfam cQ CQ ∧ 1 ≤ C26 ∧
      0 < cTotRouteD d cU CU cQ C₀ ∧
      ∀ {V : Type} [Fintype V] [DecidableEq V] {m : ℕ} (P : DirectedProblem V d)
        (Qd : AH.Quadrature d m) (n : ℕ) (T : ℝ) (t : ℕ),
        AH.admCard (Fintype.card V) n →
        ∀ (K : SC.Phi.PhiConst2), K.Ok →
        ∀ (X : SC.Phi.Hid2.HidIdx V d), (∀ a, 1 ≤ SC.Phi.Hid2.ℓA X a) →
        ∀ {A20 : Type} [Fintype A20] (a20Law : A20 → ℝ),
          (∀ a, 0 ≤ a20Law a) → ∑ a, a20Law a ≤ 1 →
        ∀ (ℰU : Word d t → Finset V × Finset V → PhiEnv K X → A20 → ℝ),
          (∀ w, (P.bareRun w).isSome → ∀ p τ a, 0 ≤ ℰU w p τ a) →
          (∀ w, (P.bareRun w).isSome → ∀ τ a,
            ∑ p, jointLaw2 K P X τ p * Real.exp (cU * ℰU w p τ a) ≤
              Real.exp (CU * (zWord P Zfam w + biasBare P w))) →
          (∀ w a, Measurable (fun η : SC.Phi.Hid2.Hid K X =>
            ℰU w (spinPair K X η) (phiEnv K X η) a)) →
          B26IntIface P Qd n T (SC.Phi.Hid2.muPhi2 K P X) a20Law
            (fun w η a => ℰU w (spinPair K X η) (phiEnv K X η) a + C₀ * (1 + rObs P t w))
            (cTotRouteD d cU CU cQ C₀) C26 := by
  have hTot := N.b26_tot_bare hd (N.rObs_q1Word hd)
  have hJ := N.jointLaw2_facts hd
  have hD := N.muPhi2_disint_joint hd
  have hA := N.b26IntIface_of_atoms hd
  have hMono := N.b26ScoreInt_mono hd
  obtain ⟨cQ, CQ, hcQ, hAt⟩ := (Probe2A5.isPathCost_iff_at Zfam).1 hZ
  obtain ⟨hcTot, hRouteD⟩ := hTot.1 cU CU cQ 2 C₀ CQ hcU hCU hcQ (by norm_num) hC₀
  have hKT0 : 0 ≤ b26K (max 2 (2 * Real.exp (aObs d))) CQ cQ := le_trans hcQ.le (le_max_right _ _)
  refine ⟨cQ, CQ, max 1 (b26K (max 2 (2 * Real.exp (aObs d))) CQ cQ), hcQ, hAt, le_max_left _ _,
    hcTot, ?_⟩
  intro V _ _ m P Qd n T t hn K hK X hℓ A20 _ a20Law ha0 ha1 ℰU hℰ0 hR3 hm
  refine hA V m P Qd n T t (SC.Phi.Hid2.Hid K X) A20 (SC.Phi.Hid2.muPhi2 K P X) a20Law _ _ _
    ha0 ha1 (le_trans zero_le_one (le_max_left _ _)) fun a => ?_
  refine hMono V m P Qd n T t (SC.Phi.Hid2.Hid K X) (SC.Phi.Hid2.muPhi2 K P X) _ _
    (b26K (max 2 (2 * Real.exp (aObs d))) CQ cQ) _ hKT0 (le_max_right _ _) ?_
  have hg_meas : Measurable (fun η : SC.Phi.Hid2.Hid K X =>
      AH.bareE P Qd n T t (fun w _ => Real.exp (cTotRouteD d cU CU cQ C₀ *
        (ℰU w (spinPair K X η) (phiEnv K X η) a + C₀ * (1 + rObs P t w))))) := by
    unfold AH.bareE
    refine Finset.measurable_sum _ fun w _ => ?_
    split_ifs
    · refine measurable_const.mul (Finset.measurable_sum _ fun ρ _ => measurable_const.mul ?_)
      exact Measurable.exp (measurable_const.mul ((hm w a).add measurable_const))
    · exact measurable_const
  have hbound : ∀ τ : PhiEnv K X, ∑ p, jointLaw2 K P X τ p *
      AH.bareE P Qd n T t (fun w _ => Real.exp (cTotRouteD d cU CU cQ C₀ *
        (ℰU w p τ a + C₀ * (1 + rObs P t w)))) ≤
      b26K (max 2 (2 * Real.exp (aObs d))) CQ cQ * (2 * (n : ℝ) + 2) ^
        b26K (max 2 (2 * Real.exp (aObs d))) CQ cQ *
        Real.exp (b26K (max 2 (2 * Real.exp (aObs d))) CQ cQ * T) := by
    intro τ
    rw [Probe2A5.sum_mul_bareE]
    exact hRouteD V m P Qd n T t (Finset V × Finset V) (PhiEnv K X × A20)
      (fun q => jointLaw2 K P X q.1) (zWord P Zfam) (fun w p q => ℰU w p q.1 q.2)
      (fun q p => (hJ V K P X q.1).1.1 p) (fun q => (hJ V K P X q.1).1.2.le)
      (Probe2A5.zWord_nonneg P hAt) (fun w hw p q => hℰ0 w hw p q.1 q.2)
      (fun w hw q => hR3 w hw q.1 q.2) (Probe2A5.q1Word_of_isPathCostAt_le hd P t hAt hn) (τ, a)
  exact hD V K hK P X hℓ
    (fun p τ => AH.bareE P Qd n T t (fun w _ => Real.exp (cTotRouteD d cU CU cQ C₀ *
      (ℰU w p τ a + C₀ * (1 + rObs P t w)))))
    _ (by positivity)
    (fun p τ => AH.bareE_nonneg' P Qd n T t _ fun _ _ => (Real.exp_pos _).le) hg_meas hbound

/-- (B26) in the SC-B25 shape for `ℰ_U + C₀(1 + R^obs)` from frozen SC-STOPS `U7M3StmtV1` (`combination.md:23-26`, `stops.md:93`). -/
theorem target_b26_iface_u7m3 {d : ℕ} (hd : 2 ≤ d) : B26IfaceU7M3Stmt d := by
  intro hU7M3 Zfam hZ C₀ hC₀ CB M Nst A0 M1 Ce eps β κ κ₁ lo hi Cobs Cg bp C5 C15 κN
    CK α ω CJ b Crho C9 c1 c2 Kw Cb δW δ' ε' κ'' κ' c17 C17 CZ2 Cx ηx Kmult c0
    hM hβ hκ hκκ hκN hCg hMCg hCobs hbp hC5 hC15 hd' hA0 hA0M hM1 heps hCK hCKe hω hb hbA hbM
    hbc hc2 hεA hCrho hCJ hC9 hKw hCb hδW hδκ hκ'' hδ'0 hδ' hc17 hC17 hCZ2 hCx hηx hηδ
  obtain ⟨κ₀, hκ₀, hStep⟩ := hU7M3 CB M Nst A0 M1 Ce eps β κ κ₁ lo hi Cobs Cg bp C5 C15 κN
    CK α ω CJ b Crho C9 c1 c2 Kw Cb δW δ' ε' κ'' κ' c17 C17 CZ2 Cx ηx Kmult c0
    hM hβ hκ hκκ hκN hCg hMCg hCobs hbp hC5 hC15 hd' hA0 hA0M hM1 heps hCK hCKe hω hb hbA hbM
    hbc hc2 hεA hCrho hCJ hC9 hKw hCb hδW hδκ hκ'' hδ'0 hδ' hc17 hC17 hCZ2 hCx hηx hηδ
  refine ⟨κ₀, hκ₀, fun κU hκU hκUle => ?_⟩
  obtain ⟨cU, CU, CM3, CU7, hcU, hCU, hCM3, hCU7, hConcl⟩ := hStep κU hκU hκUle
  obtain ⟨cQ, CQ, C26, hcQ, hAt, hC26, hcTot, hGen⟩ := target_b26_iface hd hZ hcU hCU hC₀
  refine ⟨cTotRouteD d cU CU cQ C₀, C26, hcTot, hC26, ?_⟩
  intro V _ _ m P Qd n T t hn K hK X hℓ A20 _ a20Law ha0 ha1 ι Λ Y Ex P' K' _ _ _ _ _ _ _ _ _
    Sy hIn hm
  have hJ := N.jointLaw2_facts hd
  have hZw0 : ∀ w : Word d t, 0 ≤ zWord P Zfam w := Probe2A5.zWord_nonneg P hAt
  exact hGen P Qd n T t hn K hK X hℓ a20Law ha0 ha1
    (fun w p τ a => (Sy w τ a).EU d CB M Nst β κ κ₁ κU δ' ε' κ'' (zWord P Zfam w)
      (biasBare P w) p)
    (fun w _ p τ a => N.score_EU_nonneg (Sy w τ a) d CB M Nst β κ κ₁ κU δ' ε' κ''
      (zWord P Zfam w) (biasBare P w) (hZw0 w) (Probe2A5.biasBare_nonneg P w) p)
    (fun w hw τ a => by
      obtain ⟨hU6, hU3k, hU5k, hM3, hU7⟩ := hIn w hw τ a
      exact (hConcl (jointLaw2 K P X τ) (Sy w τ a) (zWord P Zfam w) (biasBare P w)
        (hJ V K P X τ).1 (hZw0 w) (Probe2A5.biasBare_nonneg P w) hU6 hU3k hU5k hM3 hU7).2.2.2)
    hm

/-- Non-vacuity (P16): the (R3) hypothesis of `target_b26_iface` holds for the nonconstant score `Z + 𝒴` whenever `c_U ≤ C_U` (`stops.md:93`). -/
theorem target_v1_nonvac {d : ℕ} (hd : 2 ≤ d) {cU CU : ℝ} (hcC : cU ≤ CU)
    {V : Type} [Fintype V] [DecidableEq V] {t : ℕ} (P : DirectedProblem V d)
    (K : SC.Phi.PhiConst2) (X : SC.Phi.Hid2.HidIdx V d) {Zfam : SCTransport.PathFam}
    {cZ : ℝ} {CZ : ℕ} (hAt : IsPathCostAt d Zfam cZ CZ) (w : Word d t) (τ : PhiEnv K X) :
    ∑ p, jointLaw2 K P X τ p * Real.exp (cU * (zWord P Zfam w + biasBare P w)) ≤
      Real.exp (CU * (zWord P Zfam w + biasBare P w)) := by
  have hJ := (N.jointLaw2_facts hd V K P X τ).1
  have h0 : 0 ≤ zWord P Zfam w + biasBare P w :=
    add_nonneg (Probe2A5.zWord_nonneg P hAt w) (Probe2A5.biasBare_nonneg P w)
  rw [← Finset.sum_mul, hJ.2, one_mul]
  exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hcC h0)

end CritFPTAS.SCB26

namespace CritFPTAS.SCB26

open Finset Real MeasureTheory
open CritFPTAS.Probe2A5 (IsPathCostAt zWord biasBare)

/-- `spinLaw P` is a probability (from `jointLaw2_facts`; `projection.md:175`). -/
theorem spinLaw_isProb {d : ℕ} (hd : 2 ≤ d) {V : Type} [Fintype V] [DecidableEq V]
    (K : SC.Phi.PhiConst2) (P : DirectedProblem V d) (X : SC.Phi.Hid2.HidIdx V d)
    (τ : PhiEnv K X) : SCStops.IsProb (SC.Phi.Hid2.spinLaw P) := by
  obtain ⟨⟨h0, h1⟩, -, hm1⟩ := N.jointLaw2_facts hd V K P X τ
  refine ⟨fun σ => ?_, ?_⟩
  · rw [← hm1 σ]; exact Finset.sum_nonneg fun σ' _ => h0 (σ, σ')
  · rw [← h1, Fintype.sum_prod_type]
    simp_rw [← hm1]

/-- A `σ′`-reading moment under `jointLaw2 τ` is the moment under `μ` (`projection.md:175`). -/
theorem jointLaw2_sum_snd {d : ℕ} (hd : 2 ≤ d) {V : Type} [Fintype V] [DecidableEq V]
    (K : SC.Phi.PhiConst2) (P : DirectedProblem V d) (X : SC.Phi.Hid2.HidIdx V d)
    (τ : PhiEnv K X) (f : Finset V → ℝ) :
    ∑ p, jointLaw2 K P X τ p * f p.2 = ∑ σ', SC.Phi.Hid2.spinLaw P σ' * f σ' := by
  obtain ⟨-, hm2, -⟩ := N.jointLaw2_facts hd V K P X τ
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ' _ => ?_
  simp only
  rw [← Finset.sum_mul, hm2 σ']

/-- (B26) in the SC-B25 shape from frozen SC-STOPS `U7M3StmtV1` at the single-spin law, score at `σ′` (`stops.md:3`, `combination.md:23-26`). -/
theorem target_b26_iface_u7m3_marg {d : ℕ} (hd : 2 ≤ d) : B26IfaceU7M3MargStmt d := by
  intro hU7M3 Zfam hZ C₀ hC₀ CB M Nst A0 M1 Ce eps β κ κ₁ lo hi Cobs Cg bp C5 C15 κN
    CK α ω CJ b Crho C9 c1 c2 Kw Cb δW δ' ε' κ'' κ' c17 C17 CZ2 Cx ηx Kmult c0
    hM hβ hκ hκκ hκN hCg hMCg hCobs hbp hC5 hC15 hd' hA0 hA0M hM1 heps hCK hCKe hω hb hbA hbM
    hbc hc2 hεA hCrho hCJ hC9 hKw hCb hδW hδκ hκ'' hδ'0 hδ' hc17 hC17 hCZ2 hCx hηx hηδ
  obtain ⟨κ₀, hκ₀, hStep⟩ := hU7M3 CB M Nst A0 M1 Ce eps β κ κ₁ lo hi Cobs Cg bp C5 C15 κN
    CK α ω CJ b Crho C9 c1 c2 Kw Cb δW δ' ε' κ'' κ' c17 C17 CZ2 Cx ηx Kmult c0
    hM hβ hκ hκκ hκN hCg hMCg hCobs hbp hC5 hC15 hd' hA0 hA0M hM1 heps hCK hCKe hω hb hbA hbM
    hbc hc2 hεA hCrho hCJ hC9 hKw hCb hδW hδκ hκ'' hδ'0 hδ' hc17 hC17 hCZ2 hCx hηx hηδ
  refine ⟨κ₀, hκ₀, fun κU hκU hκUle => ?_⟩
  obtain ⟨cU, CU, CM3, CU7, hcU, hCU, hCM3, hCU7, hConcl⟩ := hStep κU hκU hκUle
  obtain ⟨cQ, CQ, C26, hcQ, hAt, hC26, hcTot, hGen⟩ := target_b26_iface hd hZ hcU hCU hC₀
  refine ⟨cTotRouteD d cU CU cQ C₀, C26, hcTot, hC26, ?_⟩
  intro V _ _ m P Qd n T t hn K hK X hℓ A20 _ a20Law ha0 ha1 ι Λ Y Ex P' K' _ _ _ _ _ _ _ _ _
    Sy hIn hm
  have hZw0 : ∀ w : Word d t, 0 ≤ zWord P Zfam w := Probe2A5.zWord_nonneg P hAt
  exact hGen P Qd n T t hn K hK X hℓ a20Law ha0 ha1
    (fun w p τ a => (Sy w τ a).EU d CB M Nst β κ κ₁ κU δ' ε' κ'' (zWord P Zfam w)
      (biasBare P w) p.2)
    (fun w _ p τ a => N.score_EU_nonneg (Sy w τ a) d CB M Nst β κ κ₁ κU δ' ε' κ''
      (zWord P Zfam w) (biasBare P w) (hZw0 w) (Probe2A5.biasBare_nonneg P w) p.2)
    (fun w hw τ a => by
      obtain ⟨hU6, hU3k, hU5k, hM3, hU7⟩ := hIn w hw τ a
      rw [jointLaw2_sum_snd hd K P X τ (fun σ' => Real.exp (cU * (Sy w τ a).EU d CB M Nst β κ κ₁
        κU δ' ε' κ'' (zWord P Zfam w) (biasBare P w) σ'))]
      exact (hConcl (SC.Phi.Hid2.spinLaw P) (Sy w τ a) (zWord P Zfam w) (biasBare P w)
        (spinLaw_isProb hd K P X τ) (hZw0 w) (Probe2A5.biasBare_nonneg P w) hU6 hU3k hU5k hM3
        hU7).2.2.2)
    hm

/-- Finite sums of admissible scores meet the hypotheses of `target_b26_iface` at `(c₀/|s|, C₀)`, constants first (`combination.md:23`). -/
theorem target_r3_finsum {d : ℕ} (hd : 2 ≤ d) {Zfam : SCTransport.PathFam} {cZ : ℝ} {CZ : ℕ}
    (hAt : IsPathCostAt d Zfam cZ CZ) {κ : Type} (s : Finset κ) (hs : s.Nonempty)
    (c C : κ → ℝ) {c₀ C₀ : ℝ} (hc : ∀ k ∈ s, c₀ ≤ c k) (hC : ∀ k ∈ s, C k ≤ C₀)
    {V : Type} [Fintype V] [DecidableEq V] {t : ℕ} (P : DirectedProblem V d)
    (K : SC.Phi.PhiConst2) (X : SC.Phi.Hid2.HidIdx V d) {A20 : Type}
    (ℰ : κ → Word d t → Finset V × Finset V → PhiEnv K X → A20 → ℝ)
    (h0 : ∀ k ∈ s, ∀ w, (P.bareRun w).isSome → ∀ p τ a, 0 ≤ ℰ k w p τ a)
    (hR3 : ∀ k ∈ s, ∀ w, (P.bareRun w).isSome → ∀ τ a,
      ∑ p, jointLaw2 K P X τ p * Real.exp (c k * ℰ k w p τ a) ≤
        Real.exp (C k * (zWord P Zfam w + biasBare P w))) :
    (∀ w, (P.bareRun w).isSome → ∀ p τ a, 0 ≤ ∑ k ∈ s, ℰ k w p τ a) ∧
    (∀ w, (P.bareRun w).isSome → ∀ τ a,
      ∑ p, jointLaw2 K P X τ p * Real.exp (c₀ / s.card * ∑ k ∈ s, ℰ k w p τ a) ≤
        Real.exp (C₀ * (zWord P Zfam w + biasBare P w))) ∧
    ((∀ k ∈ s, ∀ w a, Measurable (fun η : SC.Phi.Hid2.Hid K X =>
        ℰ k w (spinPair K X η) (phiEnv K X η) a)) →
      ∀ w a, Measurable (fun η : SC.Phi.Hid2.Hid K X =>
        ∑ k ∈ s, ℰ k w (spinPair K X η) (phiEnv K X η) a)) := by
  refine ⟨fun w hw p τ a => Finset.sum_nonneg fun k hk => h0 k hk w hw p τ a,
    fun w hw τ a => ?_, fun hm w a => Finset.measurable_sum _ fun k hk => hm k hk w a⟩
  exact N.r3_finsum (Finset V × Finset V) κ (jointLaw2 K P X τ) s
    (fun k p => ℰ k w p τ a) c C c₀ C₀ (zWord P Zfam w + biasBare P w)
    (N.jointLaw2_facts hd V K P X τ).1.1 hs
    (add_nonneg (Probe2A5.zWord_nonneg P hAt w) (Probe2A5.biasBare_nonneg P w)) hc hC
    (fun k hk p => h0 k hk w hw p τ a) (fun k hk => hR3 k hk w hw τ a)

/-- Non-vacuity (P16): both composites, applied to the trivial SC-STOPS system, give (B26) for `Z + 𝒴 + C₀(1 + R^obs)` (`stops.md:93`, `combination.md:23-26`). -/
theorem target_v2_nonvac {d : ℕ} (hd : 2 ≤ d) :
    (B26IfaceU7M3MargStmt d → TrivConclStmt d) ∧ (B26IfaceU7M3Stmt d → TrivConclStmt d) := by
  have hTB := N.triv_bundle d
  constructor
  · intro hComp hU7M3 Zfam hZ C₀ hC₀ CB M Nst A0 M1 Ce eps β κ κ₁ lo hi Cobs Cg bp C5 C15 κN
      CK α ω CJ b Crho C9 c1 c2 Kw Cb δW δ' ε' κ'' κ' c17 C17 CZ2 Cx ηx Kmult c0
      hM hβ hκ hκκ hκN hCg hMCg hCobs hbp hC5 hC15 hd' hA0 hA0M hM1 heps hCK hCKe hω hb hbA hbM
      hbc hc2 hεA hCrho hCJ hC9 hKw hCb hδW hδκ hκ'' hδ'0 hδ' hc17 hC17 hCZ2 hCx hηx hηδ
    obtain ⟨κ₀, hκ₀, hStep⟩ := hComp hU7M3 Zfam hZ C₀ hC₀ CB M Nst A0 M1 Ce eps β κ κ₁ lo hi
      Cobs Cg bp C5 C15 κN CK α ω CJ b Crho C9 c1 c2 Kw Cb δW δ' ε' κ'' κ' c17 C17 CZ2 Cx ηx
      Kmult c0 hM hβ hκ hκκ hκN hCg hMCg hCobs hbp hC5 hC15 hd' hA0 hA0M hM1 heps hCK hCKe hω
      hb hbA hbM hbc hc2 hεA hCrho hCJ hC9 hKw hCb hδW hδκ hκ'' hδ'0 hδ' hc17 hC17 hCZ2 hCx
      hηx hηδ
    refine ⟨κ₀, hκ₀, fun κU hκU hκUle => ?_⟩
    obtain ⟨cStar, C26, hc, hC, hInst⟩ := hStep κU hκU hκUle
    refine ⟨cStar, C26, hc, hC, ?_⟩
    intro V _ _ m P Qd n T t hn K hK X hℓ A20 _ a20Law ha0 ha1
    obtain ⟨cQ, CQ, hcQ, hAt⟩ := (Probe2A5.isPathCost_iff_at Zfam).1 hZ
    have hT := fun (w : Word d t) (τ : PhiEnv K X) => hTB (Finset V) (SC.Phi.Hid2.spinLaw P)
      (spinLaw_isProb hd K P X τ) CB M Nst A0 M1 Ce eps β κ κ₁ lo hi Cobs Cg bp C5 C15 κN CK α ω
      CJ b Crho C9 c1 c2 Cb κU δ' ε' κ'' κ' c17 C17 CZ2 Cx ηx Kmult c0 (zWord P Zfam w)
      (biasBare P w) hC5 hC15 hCrho hC9 hC17 hCZ2 hCx (Probe2A5.zWord_nonneg P hAt w)
      (Probe2A5.biasBare_nonneg P w)
    have h := hInst P Qd n T t hn K hK X hℓ a20Law ha0 ha1 (fun _ _ _ => Empty)
      (fun _ _ _ => Empty) (fun _ _ _ => Unit) (fun _ _ _ => Unit) (fun _ _ _ => Empty)
      (fun _ _ _ => Unit) (fun _ _ _ => trivSys (Finset V)) (fun w _ τ _ => (hT w τ).1)
      (fun w a => by
        convert (measurable_const : Measurable fun _ : SC.Phi.Hid2.Hid K X =>
          zWord P Zfam w + biasBare P w) using 1
        funext η
        exact (hT w (phiEnv K X η)).2 _)
    convert h using 1
    funext w η a
    rw [(hT w (phiEnv K X η)).2]
  · intro hComp hU7M3 Zfam hZ C₀ hC₀ CB M Nst A0 M1 Ce eps β κ κ₁ lo hi Cobs Cg bp C5 C15 κN
      CK α ω CJ b Crho C9 c1 c2 Kw Cb δW δ' ε' κ'' κ' c17 C17 CZ2 Cx ηx Kmult c0
      hM hβ hκ hκκ hκN hCg hMCg hCobs hbp hC5 hC15 hd' hA0 hA0M hM1 heps hCK hCKe hω hb hbA hbM
      hbc hc2 hεA hCrho hCJ hC9 hKw hCb hδW hδκ hκ'' hδ'0 hδ' hc17 hC17 hCZ2 hCx hηx hηδ
    obtain ⟨κ₀, hκ₀, hStep⟩ := hComp hU7M3 Zfam hZ C₀ hC₀ CB M Nst A0 M1 Ce eps β κ κ₁ lo hi
      Cobs Cg bp C5 C15 κN CK α ω CJ b Crho C9 c1 c2 Kw Cb δW δ' ε' κ'' κ' c17 C17 CZ2 Cx ηx
      Kmult c0 hM hβ hκ hκκ hκN hCg hMCg hCobs hbp hC5 hC15 hd' hA0 hA0M hM1 heps hCK hCKe hω
      hb hbA hbM hbc hc2 hεA hCrho hCJ hC9 hKw hCb hδW hδκ hκ'' hδ'0 hδ' hc17 hC17 hCZ2 hCx
      hηx hηδ
    refine ⟨κ₀, hκ₀, fun κU hκU hκUle => ?_⟩
    obtain ⟨cStar, C26, hc, hC, hInst⟩ := hStep κU hκU hκUle
    refine ⟨cStar, C26, hc, hC, ?_⟩
    intro V _ _ m P Qd n T t hn K hK X hℓ A20 _ a20Law ha0 ha1
    obtain ⟨cQ, CQ, hcQ, hAt⟩ := (Probe2A5.isPathCost_iff_at Zfam).1 hZ
    have hT := fun (w : Word d t) (τ : PhiEnv K X) => hTB (Finset V × Finset V)
      (jointLaw2 K P X τ) (N.jointLaw2_facts hd V K P X τ).1 CB M Nst A0 M1 Ce eps β κ κ₁ lo hi
      Cobs Cg bp C5 C15 κN CK α ω CJ b Crho C9 c1 c2 Cb κU δ' ε' κ'' κ' c17 C17 CZ2 Cx ηx Kmult
      c0 (zWord P Zfam w) (biasBare P w) hC5 hC15 hCrho hC9 hC17 hCZ2 hCx
      (Probe2A5.zWord_nonneg P hAt w) (Probe2A5.biasBare_nonneg P w)
    have h := hInst P Qd n T t hn K hK X hℓ a20Law ha0 ha1 (fun _ _ _ => Empty)
      (fun _ _ _ => Empty) (fun _ _ _ => Unit) (fun _ _ _ => Unit) (fun _ _ _ => Empty)
      (fun _ _ _ => Unit) (fun _ _ _ => trivSys (Finset V × Finset V)) (fun w _ τ _ => (hT w τ).1)
      (fun w a => by
        convert (measurable_const : Measurable fun _ : SC.Phi.Hid2.Hid K X =>
          zWord P Zfam w + biasBare P w) using 1
        funext η
        exact (hT w (phiEnv K X η)).2 _)
    convert h using 1
    funext w η a
    rw [(hT w (phiEnv K X η)).2]

end CritFPTAS.SCB26
