import CritFPTAS.ReadoutAsm4Defs
import CritFPTAS.ShortShared4AH

/-!
# READOUT-ASM v4.1, the `t = 0` question: definitions (`ShortShared4Defs`; sorry-free)

Design log `reports/COMP2-V41-design.md` §2 and Review round 1 (task v41).  New file; no existing file is edited.
Since review round 1 the AH-level definitions (`ReadoutHyp2OnPos`, `CoefReadOnPos`, `V6ReadoutHyp2OnqPos`,
`HReadPosStmt`, the node shapes, `readoutHyp2OnPos_of`) live in `ShortShared4AH.lean` (same names, same
namespace); this file keeps the READOUT-ASM v4 glue.

## The decision recorded here
`ReadoutAsm4.ShortShared4 F 1` (the shared-constant short half of variant Z1) has **no producer**:
* **Lean fact:** it is false at every family meeting the constant side conditions of `ConcreteA4 ∧ ConcreteD4R`
  (`ShortShared4N_refute.lean`, `not_shortShared4_one`; proved);
* **believed, not Lean** (report §3.3 analysis): no `AH.RDHyps2` model exists at `t = 0` once the retained cutoff
  `H = cutL CH n s` is large, for any constants — `realQ` has no transfer matrix at `t = 0`, so `reqexp` forces
  the request product to be constant; the `W`-moment and phase laws then cancel every auxiliary-degree-0 record
  coefficient; `phidef` makes the low-order data of `Φ` exactly `c_*·δ`, while `kid` asks
  `Φ(z = 1, v = 1) = 1 = c_* c_*⁻¹`; the interpolation estimate behind `kbd` excludes this for large `H`.  If so,
  `AH.ReadoutHyp2On` is false for every `R`, and so are `ReadoutAsm.HReadStmt`, `AH.V6ReadoutHyp2Onq` and
  `MSA.LiveIn`; the repaired chain below does not depend on whether this is true.

So the empty path is not served through `RDHyps2`, and the short half is not restated.  Instead the source's
"The empty path uses the scalar one" (`pivots.md:111`) is used **below** the readout interface: `CoefReadOn` at
`t = 0` is met by the constant table reading.

## Contents
* `hReadPos_of_hRead` — `HReadStmt → HReadPosStmt` (pure weakening, **proved**);
* `hReadPos_of_longHalf4` — the long half at `tS = 1` is all that is needed (**proved**).
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.ShortShared4

open Finset MeasureTheory CritFPTAS.AH CritFPTAS.ReadoutAsm CritFPTAS.ReadoutAsm4

/-- `HReadPosStmt` is implied by the old readout export `HReadStmt` (**proved**; no hidden content). -/
theorem hReadPos_of_hRead {d : ℕ} {hd : 2 ≤ d} {m : ℕ} {Qd : Quadrature d m} (h : HReadStmt d hd Qd) :
    HReadPosStmt d hd Qd := by
  obtain ⟨R_rd, h⟩ := h
  exact ⟨R_rd, fun R hR => readoutHyp2OnPos_of (h R hR)⟩

/-- **The long half at `tS = 1` is the whole readout export on the nonempty paths** (**proved**): no short half
is needed. -/
theorem hReadPos_of_longHalf4 (d : ℕ) (hd : 2 ≤ d) {m : ℕ} (Qd : Quadrature d m) (F : Fam4 d Qd)
    (hL : LongHalf4 d hd Qd F 1) : HReadPosStmt d hd Qd := by
  obtain ⟨CB, ρu, ν, rv, c19, C19, c26, C26, B10, C10, hOk, hL⟩ := hL
  refine ⟨F.R₀, fun R hR => ⟨F.rb₀, fun rb hrb => ⟨F.bexp₀ rb, fun bexp hbexp ε hε => ?_⟩⟩⟩
  exact ⟨Klong4 F CB ρu ν rv c19 C19 c26 C26 B10 C10 ε, hOk ε hε,
    fun ξ κ c B CH CQ Ccap r₁ hadm hCH hCQ V _ _ P Dp n t s T hs hs2 hn hcard hD hT ht =>
      hL R hR rb hrb bexp hbexp ε hε ξ κ c B CH CQ Ccap r₁ hadm hCH hCQ V P Dp n t s T hs hs2 hn hcard hD hT ht⟩

end CritFPTAS.ShortShared4
