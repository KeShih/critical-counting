import CritFPTAS.RD4LDefs

/-!
# Proof of node `nperm_le` (`RD4LN_nperm_le`, sorry-free)

Source: `packets.md:94`; PI-COUNT (`SCB25.lean:52`, frozen); `d6phi3Defs.lean:101`.
-/

namespace CritFPTAS.RD4L

open Finset CritFPTAS.SC.Phi CritFPTAS.AH

/-- G1: `|obs| ≤ (g+1)(2 + C_d R^obs)` (`packets.md:94`; `d6phi3Defs.lean:101`). -/
theorem nperm_le_proof (hpi : PiCountIface) {V : Type} [Fintype V] [DecidableEq V] {d t : ℕ}
    (hd : 1 ≤ d) (g : ℕ) (P : DirectedProblem V d) (w : Word d t)
    (hw : (P.bareRun w).isSome = true) :
    (obsOf g (SCB25.permBare P w)).card ≤ (g + 1) * (2 + piC d * SCB25.Robs P w) :=
  (card_obsOf_le g _).trans (Nat.mul_le_mul_left _ (hpi hd P w hw).2.2.2)

end CritFPTAS.RD4L
