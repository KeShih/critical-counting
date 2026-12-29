import CritFPTAS.ConcreteD4N_refute

/-!
# ConcreteD v4: the `1 ≤ Qlen` bridge (root patch V41-7)

Before V41-7 this file proved `bridgeQ_vacuous` (review round 2026-12-25, finding P3): the side condition
`∀ admissible, 1 ≤ cutL CQ n s` held only at families with no admissible instance, because `CQ := 0` stayed
admissible.  V41-7 (`reports/V41ROOT-design.md`) puts the floor `1 ≤ CH`, `1 ≤ CQ` into `ParAdm4`; the side condition
now holds at **every** family (`bridgeQ_holds`), `bridgeQ_vacuous` is false and is removed, and the bridge it
blocked is `ConcreteD4.concreteD4_of_concreteD4R` (`ConcreteD4Defs.lean`).
-/

noncomputable section

namespace CritFPTAS.ConcreteD4

open CritFPTAS.AH
open CritFPTAS.ReadoutAsm (Par Instc)
open CritFPTAS.ReadoutAsm4 (Fam4 InstOK4)

/-- **The side condition `1 ≤ Qlen` holds at every admissible instance of every family** (**proved**; V41-7). -/
theorem bridgeQ_holds {d m : ℕ} {Qd : Quadrature d m} (F : Fam4 d Qd) (tS : ℕ) :
    ∀ p x, InstOK4 F tS p x → 1 ≤ cutL p.CQ x.n x.s :=
  fun _ _ hok => (ReadoutAsm4.qlen_one_le_of_instOK4 F hok).1

end CritFPTAS.ConcreteD4
