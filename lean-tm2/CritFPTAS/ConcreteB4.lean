import CritFPTAS.ConcreteB4N_techOK4_at
import CritFPTAS.ConcreteB4N_kidHyps4_of_b25i
import CritFPTAS.ConcreteB4N_b25i_of_route

/-!
# ConcreteB v4: the target `ConcreteB4` for the family (`ConcreteB4`, sorry-free)

Key `concreteb4`; design report `reports/CONCRETEB4-design.md`.  The targets conclude READOUT-ASM v4's owner Prop
`ReadoutAsm4.ConcreteB4 F tS` (`ReadoutAsm4Defs.lean:352`) verbatim, the binder `hB` of
`Comp2.live_of_concrete4` (`Comp2VSideRead.lean`) at `tS = 0`.  They are assembled from the proofs of the three
frozen nodes of `ConcreteB4Nodes.lean` (TECH4, HYPS4, ROUTE4), so they are sorry-free.

## Remaining hypotheses (LOCAL_WORKFLOW §2.6), all named in `ConcreteB4Defs`
* `2 ≤ d` (constant), `ConcreteA4 F tS` (frozen `readoutasm4` v1, owner ConcreteA; the binder `hA` of the same
  capstone);
* `SplitAt4 F tS` (owner ConcreteA, CA-1 normal form; ConcreteA4's `NSplitUniv4` at the normal form);
* **either** `CoverAt4 F tS` and `B25iAt4 F tS` (`concreteB4`; `B25iAt4` is (B25)(i) = K-ID-EXPAND proper,
  OPEN), **or** the stage-2 work list `RouteAt4 F tS` (`concreteB4_of_route`).

**This is a reduction, not a delivery of K-ID-EXPAND.**  `concreteB4` is `kid4Hyps_iff` at the family with
`TechOK4` discharged; the content of `ConcreteB4` is `B25iAt4` (resp. `RouteAt4`), blocked on CA-1's true data.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.ConcreteB4

open Finset MeasureTheory CritFPTAS.SC.Phi CritFPTAS.AH CritFPTAS.ReadoutAsm CritFPTAS.ReadoutAsm4

variable {d m : ℕ} {Qd : Quadrature d m}

/-- **Target (`concreteB4`)**: `ConcreteA4`, `SplitAt4`, a cover pin and `(B25)(i)` at every admissible live path
with `1 ≤ t` give READOUT-ASM v4's `ConcreteB4 F tS` (`combination.md:9–21`; `cover.md:30–52`). -/
theorem concreteB4 (hd : 2 ≤ d) (F : Fam4 d Qd) (tS : ℕ) (hA : ConcreteA4 F tS)
    (hS : SplitAt4 F tS) (hC : CoverAt4 F tS) (hE : B25iAt4 F tS) : ConcreteB4 F tS := by
  intro p x hx ht w ρ hw
  have hK : (F.inst p x).K.Ok := inst_K_ok F hA.1 p x
  have hℓ : ∀ a, 1 ≤ Hid2.ℓA (F.inst p x).X.toV2 a := (hA.2.2.2.2 p x hx).1
  exact N.kidHyps4_of_b25i_proof hd Qd p.R (F.inst p x).K hK x.P w hw ρ (F.inst p x).X hℓ
    (F.inst p x).Gn (F.inst p x).Vl (SCB25.piBare x.P)
    (N.techOK4_at_proof F tS hA hS p x hx ht w ρ hw) (hC p x hx ht w ρ hw) (hE p x hx ht w ρ hw)

/-- The work list gives the cover pin (**proved**, projection). -/
theorem coverAt4_of_route (F : Fam4 d Qd) (tS : ℕ) (hR : RouteAt4 F tS) : CoverAt4 F tS := by
  intro p x hx ht w ρ hw
  obtain ⟨pn, -, hC, -, -⟩ := hR p x hx ht w ρ hw
  exact ⟨pn, hC⟩

/-- **The K-ID-EXPAND DAG at the family**: `ConcreteA4`, `SplitAt4` and the route work list give `(B25)(i)`
(node ROUTE4 at every admissible live path; `combination.md:3–21`). -/
theorem b25iAt4_of_route (hd : 2 ≤ d) (F : Fam4 d Qd) (tS : ℕ) (hA : ConcreteA4 F tS)
    (hS : SplitAt4 F tS) (hR : RouteAt4 F tS) : B25iAt4 F tS := by
  intro p x hx ht w ρ hw u
  have hK : (F.inst p x).K.Ok := inst_K_ok F hA.1 p x
  have hℓ : ∀ a, 1 ≤ Hid2.ℓA (F.inst p x).X.toV2 a := (hA.2.2.2.2 p x hx).1
  obtain ⟨pn, L, hC, hU, hL⟩ := hR p x hx ht w ρ hw
  exact N.b25i_of_route_proof hd Qd p.R (F.inst p x).K hK x.P ht w hw ρ (F.inst p x).X hℓ
    (F.inst p x).Gn (F.inst p x).Vl (SCB25.piBare x.P)
    (N.techOK4_at_proof F tS hA hS p x hx ht w ρ hw) pn hC hU L hL u

/-- **Target (`concreteB4_of_route`)**: `ConcreteA4`, `SplitAt4` and the stage-2 work list `RouteAt4` give
`ConcreteB4 F tS`. -/
theorem concreteB4_of_route (hd : 2 ≤ d) (F : Fam4 d Qd) (tS : ℕ) (hA : ConcreteA4 F tS)
    (hS : SplitAt4 F tS) (hR : RouteAt4 F tS) : ConcreteB4 F tS :=
  concreteB4 hd F tS hA hS (coverAt4_of_route F tS hR) (b25iAt4_of_route hd F tS hA hS hR)

/-- **Converse** (**proved**): `ConcreteB4` gives the cover pin and `(B25)(i)` back, so `CoverAt4 ∧ B25iAt4` is
exactly the content of `ConcreteB4` beyond `TechOK4` (no hypothesis of `concreteB4` is stronger than needed;
`kid4Hyps_iff` `⇒`). -/
theorem cover_b25i_of_concreteB4 (hd : 2 ≤ d) (F : Fam4 d Qd) (tS : ℕ) (hA : ConcreteA4 F tS)
    (hB : ConcreteB4 F tS) : CoverAt4 F tS ∧ B25iAt4 F tS := by
  constructor
  · intro p x hx ht w ρ hw
    obtain ⟨pn, -, hC, -⟩ := hB p x hx ht w ρ hw
    exact ⟨pn, hC⟩
  · intro p x hx ht w ρ hw u
    have hK : (F.inst p x).K.Ok := inst_K_ok F hA.1 p x
    have hℓ : ∀ a, 1 ≤ Hid2.ℓA (F.inst p x).X.toV2 a := (hA.2.2.2.2 p x hx).1
    exact ((SC.KID.kid4Hyps_iff hd Qd p.R (F.inst p x).K hK SC.Cover.N.proj_vanish_proof x.P w
      ((SC.KID.bare_path_simple x.P w).1 hw) ρ (F.inst p x).X hℓ (F.inst p x).Gn (F.inst p x).Vl
      (SCB25.piBare x.P)).1 (hB p x hx ht w ρ hw)).2.2 u

end CritFPTAS.ConcreteB4
