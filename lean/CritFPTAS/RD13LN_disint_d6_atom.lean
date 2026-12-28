import CritFPTAS.RD13LDefs

/-!
# RD13 node proof: `disint_d6_atom` (from the frozen `SCB26.MuPhi2DisintStmt`, clauses 1 and 3)
-/

noncomputable section

namespace CritFPTAS.RD13L.N

open Finset MeasureTheory CritFPTAS.RD13L

/-- `RedrawDisint` at `withA20 muPhi2` with the (A20) atom in the environment, from the frozen `SCB26.MuPhi2DisintStmt` (`d6phi3Final.lean` `redraw_law_given_status`). -/
theorem disint_d6_atom_proof (d : ℕ) (hD : SCB26.MuPhi2DisintStmt d) : DisintD6AtomStmt d := by
  intro V _ _ K hK P X hℓ A _ _ _ wA hw0 hw1 g B hB hg hm hs
  obtain ⟨h1, -, h3⟩ := hD
  refine h3 (SC.Phi.Hid2.Hid K X) A (SC.Phi.Hid2.muPhi2 K P X) wA
    (fun p => g (SC.Phi.Hid2.spinRedraw K X p.1) (SCB26.phiEnv K X p.1, p.2)) B hB hw0 hw1
    (fun η a => hg _ _) (fun a => ?_)
  exact h1 V K hK P X hℓ (fun σ τ => g σ (τ, a)) B hB (fun σ τ => hg _ _)
    (hm.comp (measurable_prodMk_right : Measurable fun η : SC.Phi.Hid2.Hid K X => (η, a)))
    (fun τ => hs (τ, a))

end CritFPTAS.RD13L.N
