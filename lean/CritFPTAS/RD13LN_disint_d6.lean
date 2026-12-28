import CritFPTAS.RD13LDefs

/-!
# RD13 node proof: `disint_d6` (from the frozen `SCB26.MuPhi2DisintStmt`, clauses 1 and 3)
-/

noncomputable section

namespace CritFPTAS.RD13L.N

open Finset MeasureTheory CritFPTAS.RD13L

/-- `RedrawDisint` for `muPhi2` and `withA20 muPhi2` from the frozen `SCB26.MuPhi2DisintStmt` (`d6phi3Final.lean` `redraw_law_given_status`). -/
theorem disint_d6_proof (d : ℕ) (hD : SCB26.MuPhi2DisintStmt d) : DisintD6Stmt d := by
  intro V _ _ K hK P X hℓ
  obtain ⟨h1, -, h3⟩ := hD
  refine ⟨fun g B hB hg hm hs => h1 V K hK P X hℓ g B hB hg hm hs, ?_⟩
  intro A _ _ _ wA hw0 hw1 g B hB hg hm hs
  exact h3 (SC.Phi.Hid2.Hid K X) A (SC.Phi.Hid2.muPhi2 K P X) wA
    (fun p => g (SC.Phi.Hid2.spinRedraw K X p.1) (SCB26.phiEnv K X p.1)) B hB hw0 hw1
    (fun η a => hg _ _)
    (fun a => h1 V K hK P X hℓ g B hB hg
      (hm.comp (measurable_prodMk_right : Measurable fun η : SC.Phi.Hid2.Hid K X => (η, a))) hs)

end CritFPTAS.RD13L.N
