import CritFPTAS.ConcreteEU4Defs

/-! # ConcreteEU4 node proof: `eu_finite_eta` (R4 finite-valuedness and boundedness in `η`) -/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.ConcreteEU4.N

open Finset
open CritFPTAS.ConcreteEU4
open CritFPTAS.ConcreteD (StopsDat datOf sysOf bbOf SyOf)
open CritFPTAS.SC.Phi

/-- **Node 3 (`eu_finite_eta`)**: `SyOf.EU` factors through the finite space `StopsDat × (Finset V × Finset V)`,
hence takes finitely many values and is uniformly bounded in `η` (R4, `CONCRETEC4-design.md` §8). -/
theorem eu_finite_eta_proof {d : ℕ} : EUFiniteEtaStmt d := by
  intro c κU Cm Cp V _ _ P t K X Zfam A20 src w a
  let g : StopsDat K X × (Finset V × Finset V) → ℝ := fun q =>
    (sysOf P.GS (bbOf P w) t Cm Cp c.M c.Nst (src w q.1 a)).EU d c.CB c.M c.Nst c.β c.κ c.κ₁ κU
      c.δ' c.ε' c.κ'' (Probe2A5.zWord P Zfam w) (Probe2A5.biasBare P w) q.2
  let f : Hid2.Hid K X → StopsDat K X × (Finset V × Finset V) := fun η =>
    (datOf P K X (SCB26.phiEnv K X η), SCB26.spinPair K X η)
  have hfac : (fun η : Hid2.Hid K X =>
      (SyOf P K X Cm Cp c.M c.Nst src w (SCB26.phiEnv K X η) a).EU d c.CB c.M c.Nst c.β c.κ c.κ₁
        κU c.δ' c.ε' c.κ'' (Probe2A5.zWord P Zfam w) (Probe2A5.biasBare P w)
        (SCB26.spinPair K X η)) = g ∘ f := rfl
  rw [hfac]
  refine ⟨(Set.finite_range g).subset (Set.range_comp_subset_range f g),
    ∑ q : StopsDat K X × (Finset V × Finset V), |g q|, fun η => ?_⟩
  exact Finset.single_le_sum (fun q _ => abs_nonneg (g q)) (Finset.mem_univ (f η))

end CritFPTAS.ConcreteEU4.N
