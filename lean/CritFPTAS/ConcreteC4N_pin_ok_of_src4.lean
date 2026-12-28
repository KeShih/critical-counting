import CritFPTAS.ConcreteC4N_pt_ok_of_src4

/-! Proof of node `pin_ok_of_src4` (`ConcreteC4Nodes.lean`); the v3 proof `ConcreteBN_pin_ok_of_src.lean` on Φ v4. -/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.ConcreteC4.N

open Finset Real MeasureTheory
open CritFPTAS.SC.Phi
open CritFPTAS.SCB25
open CritFPTAS.SCCube
open CritFPTAS.SCProb (pathSum)
open CritFPTAS.ConcreteB (SrcConst ActGood EUOk)

/-- PIN v4: `EUOk` and the source-level v4 pin at an admissible activity give `KBDPin4.Ok` (`combination.md:14–17, 23`). -/
theorem pin_ok_of_src4_proof (hM4 : SCTies.M4CountStmt) (k : SrcConst) (hk : k.Ok) (τ : KBDTol) {ρa : ℝ}
    (hρ : ActGood k τ ρa) {V : Type} [Fintype V] [DecidableEq V] {d m t : ℕ} {Tag : Type}
    [Fintype Tag] [DecidableEq Tag] {K : PhiConst2} {P : DirectedProblem V d} {X : Hid3.HidIdx3 V d}
    {Gn : UnivGen d} {Vl : Vals3.Vals d m t (Hid2.Hid0 X.toV2) Tag V} (pin : KBDPin4 K P X Gn Vl)
    (Qd : AH.Quadrature d m) (n : ℕ) (T : ℝ) (Src : KBDSrc) (hB0 : 0 ≤ Src.B0) (ρu ν rv : ℝ)
    (hEU : EUOk K P X Gn Vl Src pin.EU) (h : pinOkSrc4 pin Qd n T Src τ k ρa ρu ν rv) :
    pin.Ok Qd n T Src τ ρu ν rv := by
  obtain ⟨hE0, hR3, hmeas⟩ := hEU
  obtain ⟨hZ, hb29, hpt⟩ := h
  exact ⟨hE0, hR3, hmeas, hZ, hb29, fun u hu z hz v hv w η a hbare hmask =>
    pt_ok_of_src4_proof hM4 k hk τ hρ (pin.pt w η a u z v) K P X Gn Vl Qd Src hB0 w η a u z v
      (pin.lpred η a u z v) _ (hpt u hu z hz v hv w η a hbare hmask)⟩

end CritFPTAS.ConcreteC4.N
