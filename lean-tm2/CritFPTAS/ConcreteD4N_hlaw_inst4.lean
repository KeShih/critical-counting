import CritFPTAS.ConcreteD4Defs
import CritFPTAS.RD4LN_w_law
import CritFPTAS.ahm2bN_rd8_S

/-! # ConcreteD v4 node proof: `hlaw_inst4` (root `AH.N.RD8S.hLaw_nonneg`, `hLaw_sum`, `RD4L.w_law_proof`;
v3 `ConcreteDN_hlaw_inst.lean`) -/

namespace CritFPTAS.ConcreteD4.N

open CritFPTAS.AH

/-- The readout hidden law is a sub-probability for `0 ≤ ξ ≤ 1`, at the v4 model (`packets.md:15`). -/
theorem hlaw_inst4_proof {d m : ℕ} (Qd : Quadrature d m) : HlawInst4Stmt d Qd := by
  intro V _ _ K2 P t A rHol p Dp n s T o hξ0 hξ1
  obtain ⟨hWp0, hWp1, -, -⟩ := RD4L.w_law_proof (RD4V4.N4 A.K P A.X A.Gn A.Vl)
  refine ⟨fun h => AH.N.RD8S.hLaw_nonneg _ hξ0 hξ1 hWp0 (fun _ => zero_le_one) h, ?_⟩
  exact (AH.N.RD8S.hLaw_sum _ p.ξ hWp1 (Nat.succ_ne_zero 1)
    (by simp [modelA4, RD4V4.model4, RD4V4.base4, R7Of4]; rfl)).le

end CritFPTAS.ConcreteD4.N
