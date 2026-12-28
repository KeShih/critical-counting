import CritFPTAS.ConcreteDDefs
import CritFPTAS.d6phi2N_muPhi2_isProb

/-! # ConcreteD node proof: `meas_sys` (D20; `stops.md:3`, root `SC.Phi.N2.act_measurable`) -/

noncomputable section

namespace CritFPTAS.ConcreteD.N

open MeasureTheory CritFPTAS.ConcreteD CritFPTAS.AH CritFPTAS.SC.Phi

/-- `ℰ_U` of the concrete family is measurable (`stops.md:3`). -/
theorem meas_sys_proof {d : ℕ} : MeasSysStmt d := by
  intro c κU Cm Cp V _ _ P t K hK X Zfam A20 src w a
  have hhm : Measurable K.hProm := (hK.2.2.2.2.2.2.1 0).continuous.measurable
  have hΦ : Measurable fun η : Hid2.Hid K X =>
      (datOf P K X (SCB26.phiEnv K X η), SCB26.spinPair K X η) := by
    refine Measurable.prodMk ?_ ?_
    · refine Measurable.prodMk ?_ (Measurable.prodMk ?_ ?_)
      · exact measurable_fst.comp (measurable_snd.comp measurable_snd)
      · exact measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))
      · exact (N2.act_measurable P hhm).comp
          (measurable_fst.comp
            (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))))
    · exact measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  exact (measurable_of_finite fun p : StopsDat K X × (Finset V × Finset V) =>
    (sysOf P.GS (bbOf P w) t Cm Cp c.M c.Nst (src w p.1 a)).EU
      d c.CB c.M c.Nst c.β c.κ c.κ₁ κU c.δ' c.ε' c.κ''
      (Probe2A5.zWord P Zfam w) (Probe2A5.biasBare P w) p.2).comp hΦ

end CritFPTAS.ConcreteD.N
