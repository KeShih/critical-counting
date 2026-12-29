import CritFPTAS.ConcreteD4Defs

/-! # ConcreteD v4 node proof: `oth_inst4` (`AHRDv2Model.lean:311`; v3 `ConcreteDN_oth_inst.lean`) -/

namespace CritFPTAS.ConcreteD4.N

/-- The register law `1` on `Unit` is a probability law, at the v4 model. -/
theorem oth_inst4_proof {d m : ℕ} (Qd : AH.Quadrature d m) : OthInst4Stmt d Qd := by
  intro V _ _ K2 P t A rHol p Dp n s T o
  exact ⟨fun _ => zero_le_one, by simp [modelA4, RD4V4.model4, RD4V4.base4, R7Of4]; rfl⟩

end CritFPTAS.ConcreteD4.N
