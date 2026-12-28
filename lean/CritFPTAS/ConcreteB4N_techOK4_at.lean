import CritFPTAS.ConcreteB4Defs

/-!
# ConcreteB v4, node TECH4 (`techOK4_at`): proof

Frozen statement `ConcreteB4Nodes.lean` (`N.techOK4_at`).  `TechOK4` = [A15] ∧ `SplitAt4` ∧ [A16] at
`z = v = 1`; the per-instance constants `withHc F.K2 Hc` and `F.K2` give the same v4 objects by definition
(Φ v4 does not read `Hc`, `ReadoutAsm4.phiB25V4_withHc`), and live paths are bare (root `bare_path_simple`).
-/

noncomputable section

set_option linter.unusedVariables false

namespace CritFPTAS.ConcreteB4.N

open Finset MeasureTheory CritFPTAS.SC.Phi CritFPTAS.AH CritFPTAS.ReadoutAsm CritFPTAS.ReadoutAsm4

theorem techOK4_at_proof {d m : ℕ} {Qd : Quadrature d m} (F : Fam4 d Qd) (tS : ℕ)
    (hA : ConcreteA4 F tS) (hS : SplitAt4 F tS) (p : Par) (x : Instc d) (hx : InstOK4 F tS p x)
    (ht : 1 ≤ x.t) (w : Word d x.t) (ρ : Fin x.t → Fin m) (hw : x.P.live w) :
    SC.KID.TechOK4 (F.inst p x).K x.P (F.inst p x).X (F.inst p x).Gn (F.inst p x).Vl
      (SCB25.piBare x.P) w ρ := by
  obtain ⟨-, -, -, -, hI⟩ := hA
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, h15, h16, -⟩ := hI p x hx
  have hbare : (x.P.bareRun w).isSome = true := (SC.KID.bare_path_simple x.P w).1 hw
  exact ⟨h15 w ρ hbare, hS p x hx ht w ρ hw, fun u => h16 w ρ u 1 1⟩

end CritFPTAS.ConcreteB4.N
