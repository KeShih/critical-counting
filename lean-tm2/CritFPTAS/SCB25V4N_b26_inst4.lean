import CritFPTAS.SCB25V4Defs

/-!
# SC-B25 v4 node `b26_inst4` (`combination.md:23–26`; port of the root `SCB25KN_b26_inst` to the (A20)
law of Φ v4, which is that of Φ v3: only the universe of the bundle changes)
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.SCB25

open Finset Real MeasureTheory
open CritFPTAS.SC.Phi

/-- Proof of node `b26_inst4` (`combination.md:23–26`). -/
theorem b26_inst4_proof {d : ℕ} (hd : 2 ≤ d) (hB26 : B26IfaceStmt d) (Src : KBDSrc) (hSrc : Src.Ok d) :
    ∃ (cStar C26 : ℝ), 0 < cStar ∧ 1 ≤ C26 ∧
      ∀ {V : Type} [Fintype V] [DecidableEq V] {m t : ℕ} {Tag : Type} [Fintype Tag]
        [DecidableEq Tag] (K : PhiConst2), K.Ok → ∀ (P : DirectedProblem V d)
        (Qd : AH.Quadrature d m) (n : ℕ) (T : ℝ) (X : Hid3.HidIdx3 V d),
        (∀ a, 1 ≤ Hid2.ℓA X.toV2 a) → ∀ (Gn : UnivGen d)
        (Vl : Vals3.Vals d m t (Hid2.Hid0 X.toV2) Tag V),
        AH.admCard (Fintype.card V) n →
        ∀ (EU : Word d t → Finset V × Finset V → SCB26.PhiEnv K X.toV2 →
          (mkIn4Pi K P X Gn Vl (piBare P)).toIn2.A20H K → ℝ),
          (∀ w p τ a, 0 ≤ EU w p τ a) →
          (∀ w, (P.bareRun w).isSome → ∀ τ a,
            ∑ p, SCB26.jointLaw2 K P X.toV2 τ p * Real.exp (Src.cU * EU w p τ a) ≤
              Real.exp (Src.CU * (Probe2A5.zWord P Src.Zfam w + Probe2A5.biasBare P w))) →
          (∀ w a, Measurable (fun η : Hid2.Hid K X.toV2 =>
            EU w (SCB26.spinPair K X.toV2 η) (SCB26.phiEnv K X.toV2 η) a)) →
          B26IntIface P Qd n T (X.muPhi3 K P) ((mkIn4Pi K P X Gn Vl (piBare P)).toIn2.a20Law K)
            (scoreB26 K P X EU Src.C₀) cStar C26 := by
  obtain ⟨hZ, hcU, hCU, hC₀, -⟩ := hSrc
  obtain ⟨cQ, CQ, C26, hcQ, hAt, hC26, hcTot, hGen⟩ := hB26 hd hZ hcU hCU (by linarith)
  refine ⟨SCB26.cTotRouteD d Src.cU Src.CU cQ Src.C₀, C26, hcTot, hC26, ?_⟩
  intro V _ _ m t Tag _ _ K hK P Qd n T X hℓ Gn Vl hn EU hEU0 hR3 hmeas
  have ha := a20Law_prob K hK (mkIn4Pi K P X Gn Vl (piBare P)).toIn2
  exact hGen P Qd n T t hn K hK X.toV2 hℓ _ ha.1 ha.2.le EU (fun w _ p τ a => hEU0 w p τ a)
    hR3 hmeas

end CritFPTAS.SCB25
