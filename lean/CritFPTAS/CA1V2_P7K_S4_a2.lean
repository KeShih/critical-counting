import CritFPTAS.CA1V2_P7K_S4_a

/-!
# CA-1 v2, P7K, Step 4 (piece 4a at Revision 6). Support of an uncovered physical demand

Revision 6 passes the problem restricted to `G[S]` (`D7.PS x`) to the sample law, so the active
set of the redraw kernel is `Hid2.act (D7.PS x)`, which tests the darts of `G[S]` only
(`D7.mem_act_PS`). It coincides with `P7.altAgy.actGS` (`act_PS_eq_actGS`), and 4a is
`physSupportGS` (CA1V2_P7K_S4_a.lean).
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P7K.S4
open Finset AH ReadoutAsm CA2 SC.Phi

variable {d m : ℕ}

/-- The active set of the restricted problem is the GS active set. -/
theorem act_PS_eq_actGS (x : Instc d) (K : PhiConst2) (u : D8.Dart x → ℝ) :
    Hid2.act (D7.PS x) K.hProm u = P7.altAgy.actGS x K u := by
  ext y
  rw [D7.mem_act_PS]
  unfold P7.altAgy.actGS
  rw [mem_filter]
  exact ⟨fun hy => ⟨mem_univ _, hy⟩, fun hy => hy.2⟩

section Piece
variable (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par) (x : Instc d)

/-- **4a (proved, Revision 6).** -/
theorem uncoveredPhysSupport_proof : UncoveredPhysSupport hd Q ε h p x := by
  intro _ w _ e he I q y hU η hy
  refine physSupportGS hd Q ε h p x w he hU η ?_
  rw [← act_PS_eq_actGS]
  exact hy

end Piece

end CritFPTAS.CA1V2J.P7K.S4
end
