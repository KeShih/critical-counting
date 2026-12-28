import CritFPTAS.ConcreteC4Defs
import CritFPTAS.ConcreteBN_act_exists
import CritFPTAS.ConcreteC4N_pt_ok_of_src4
import CritFPTAS.ConcreteC4N_pin_ok_of_src4
import CritFPTAS.ConcreteC4N_consts_witness
import CritFPTAS.SCTiesFinal

/-!
# ConcreteC v4 (K-BD-VALS v4): final assembly (`ConcreteC4Final`, sorry-free)

Line `concretec4` (`reports/CONCRETEC4-design.md`). Restates all 4 frozen nodes of `ConcreteC4Nodes.lean`
verbatim in `CritFPTAS.ConcreteC4.N` (proved from `ConcreteBN_act_exists` and `ConcreteC4N_*`) and all 3
targets of `ConcreteC4.lean` verbatim in `CritFPTAS.ConcreteC4` with their frozen proofs. Never imports
`ConcreteC4Nodes` or `ConcreteC4`.
-/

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

/-- ACT (v3 node `ConcreteB.act_exists`, verbatim): every positive tolerance package has an admissible activity,
"activity last" (`combination.md:101, 118`). -/
theorem act_exists (k : SrcConst) (hk : k.Ok) (τ : KBDTol) (hτ : τ.Pos) : ∃ ρa : ℝ, ActGood k τ ρa :=
  ConcreteB.act_exists_proof k hk τ hτ

/-- PT v4: source-level point data at an admissible activity give `KBDPt.Ok4` (`combination.md:102–114`;
v3 `ConcreteB.pt_ok_of_src` on Φ v4). -/
theorem pt_ok_of_src4 (hM4 : SCTies.M4CountStmt) (k : SrcConst) (hk : k.Ok) (τ : KBDTol) {ρa : ℝ}
    (hρ : ActGood k τ ρa) {V : Type} [Fintype V] [DecidableEq V] {d m t : ℕ} {Tag : Type}
    [Fintype Tag] [DecidableEq Tag] (pd : KBDPt d m t) (K : PhiConst2) (P : DirectedProblem V d)
    (X : Hid3.HidIdx3 V d) (Gn : UnivGen d) (Vl : Vals3.Vals d m t (Hid2.Hid0 X.toV2) Tag V)
    (Qd : AH.Quadrature d m) (Src : KBDSrc) (hB0 : 0 ≤ Src.B0) (w : Word d t) (η : Hid2.Hid K X.toV2)
    (a : (mkIn4Pi K P X Gn Vl (piBare P)).toIn2.A20H K) (u : Fin 3 → ℂ) (z v : ℂ)
    (lp : List (Letter d) → Fin d → ℂ) (E : ℝ)
    (h : ptOkSrc4 pd K P X Gn Vl Qd Src τ w η a u z v lp E k ρa) :
    pd.Ok4 K P X Gn Vl Qd Src τ w η a u z v lp E :=
  pt_ok_of_src4_proof hM4 k hk τ hρ pd K P X Gn Vl Qd Src hB0 w η a u z v lp E h

/-- PIN v4: `EUOk` and the source-level v4 pin at an admissible activity give `KBDPin4.Ok`
(`combination.md:14–17, 23`; v3 `ConcreteB.pin_ok_of_src` on Φ v4). -/
theorem pin_ok_of_src4 (hM4 : SCTies.M4CountStmt) (k : SrcConst) (hk : k.Ok) (τ : KBDTol) {ρa : ℝ}
    (hρ : ActGood k τ ρa) {V : Type} [Fintype V] [DecidableEq V] {d m t : ℕ} {Tag : Type}
    [Fintype Tag] [DecidableEq Tag] {K : PhiConst2} {P : DirectedProblem V d} {X : Hid3.HidIdx3 V d}
    {Gn : UnivGen d} {Vl : Vals3.Vals d m t (Hid2.Hid0 X.toV2) Tag V} (pin : KBDPin4 K P X Gn Vl)
    (Qd : AH.Quadrature d m) (n : ℕ) (T : ℝ) (Src : KBDSrc) (hB0 : 0 ≤ Src.B0) (ρu ν rv : ℝ)
    (hEU : EUOk K P X Gn Vl Src pin.EU) (h : pinOkSrc4 pin Qd n T Src τ k ρa ρu ν rv) :
    pin.Ok Qd n T Src τ ρu ν rv :=
  pin_ok_of_src4_proof hM4 k hk τ hρ pin Qd n T Src hB0 ρu ν rv hEU h

/-- CONSTS (non-vacuity, LOCAL_WORKFLOW §2.5): the constant hypotheses of the targets are satisfiable — K-BD source
constants with `Src.Ok d` (the path cost is root `SCPathCount.n1_cost_L`), stage-1 constants with `SrcConst.Ok`,
and a positive radii map. -/
theorem consts_witness {d : ℕ} (hd : 2 ≤ d) :
    (∃ Src : KBDSrc, Src.Ok d) ∧
      ∃ (k : KBDTol → SrcConst) (r : KBDTol → ℝ → ℝ × ℝ × ℝ), (∀ τ : KBDTol, τ.Pos → (k τ).Ok) ∧
        ∀ τ : KBDTol, τ.Pos → ∀ ρa : ℝ, 0 < ρa → 0 < (r τ ρa).1 ∧ 0 < (r τ ρa).2.1 ∧ 0 < (r τ ρa).2.2 :=
  consts_witness_proof hd

end CritFPTAS.ConcreteC4.N

namespace CritFPTAS.ConcreteC4

open Finset Real MeasureTheory
open CritFPTAS.SC.Phi
open CritFPTAS.SCB25
open CritFPTAS.ConcreteB (SrcConst ActGood EUOk)

/-- The activity `ρaOf k τ` is admissible at every positive tolerance (from node `act_exists`). -/
theorem ρaOf_good (k : KBDTol → SrcConst) (hk : ∀ τ : KBDTol, τ.Pos → (k τ).Ok) (τ : KBDTol) (hτ : τ.Pos) :
    ActGood (k τ) τ (ρaOf k τ) := by
  classical
  have h : ∃ ρa : ℝ, ActGood (k τ) τ ρa := N.act_exists (k τ) (hk τ hτ) τ hτ
  unfold ρaOf
  rw [dif_pos h]
  exact Classical.choose_spec h

/-- **Target (stage 1 of K-BD-VALS v4)**: from the tolerance-dependent constants `k` and a positive radii map `r`, the
radii `radC k r` are positive and every instance with `EUOk` and `KBDSrcAt4` carries SC-B25 v4's pin `KBDValsAt4`
(`combination.md:97, 101, 118`; consumer `SCB25.target_kbd_phi4`, READOUT-ASM v4 `ConcreteC4`). -/
theorem kbdVals4_of_src (k : KBDTol → SrcConst) (hk : ∀ τ : KBDTol, τ.Pos → (k τ).Ok)
    (r : KBDTol → ℝ → ℝ × ℝ × ℝ)
    (hr : ∀ τ : KBDTol, τ.Pos → ∀ ρa : ℝ, 0 < ρa →
      0 < (r τ ρa).1 ∧ 0 < (r τ ρa).2.1 ∧ 0 < (r τ ρa).2.2) :
    KBDValsTargetStmt4 k r := by
  refine ⟨fun τ hτ => hr τ hτ _ (ρaOf_good k hk τ hτ).1, ?_⟩
  intro d K Src hSrc V _ _ m t P Qd n T Tag _ _ X Gn Vl EU hEU hS τ hτ
  have hρ := ρaOf_good k hk τ hτ
  have hB0 : 0 ≤ Src.B0 := le_trans zero_le_one hSrc.2.2.2.2.1
  obtain ⟨pin, hpinEU, hpin⟩ := hS τ hτ (ρaOf k τ) hρ.1 hρ.2.1
  refine ⟨pin, ?_⟩
  have hEU' : EUOk K P X Gn Vl Src pin.EU := by rw [hpinEU]; exact hEU τ hτ
  exact N.pin_ok_of_src4 SCTies.m4_count (k τ) (hk τ hτ) τ hρ pin Qd n T Src hB0 _ _ _ hEU' hpin

section Fam

open CritFPTAS.AH CritFPTAS.ReadoutAsm CritFPTAS.ReadoutAsm4

/-- **Target: the owner Prop `ReadoutAsm4.ConcreteC4 F tS`** (K-BD-VALS v4, `ReadoutAsm4Defs.lean:361`).  Constants
first: `k`, `r` are fixed before the family; the family's K-BD fields are ConcreteC's (`F.Src.Ok d`,
`F.rad = radC k r`); per instance, ConcreteD's `ℰ_U` clauses and the stage-2 source-level pin. -/
theorem concreteC4 (k : KBDTol → SrcConst) (hk : ∀ τ : KBDTol, τ.Pos → (k τ).Ok)
    (r : KBDTol → ℝ → ℝ × ℝ × ℝ)
    (hr : ∀ τ : KBDTol, τ.Pos → ∀ ρa : ℝ, 0 < ρa →
      0 < (r τ ρa).1 ∧ 0 < (r τ ρa).2.1 ∧ 0 < (r τ ρa).2.2)
    {d m : ℕ} {Qd : Quadrature d m} (F : Fam4 d Qd) (hSrc : F.Src.Ok d) (hrad : F.rad = radC k r)
    (tS : ℕ) (EU : EUFamF F) (hEU : EUOkFam F tS EU) (hS : KBDSrcFam F tS k r EU) :
    ConcreteC4 F tS := by
  obtain ⟨hpos, hmain⟩ := kbdVals4_of_src k hk r hr
  refine ⟨hSrc, ?_, fun p x hx => ?_⟩
  · rw [hrad]; exact hpos
  · rw [hrad]
    exact hmain F.K2 F.Src hSrc x.P Qd x.n x.T (F.inst p x).X (F.inst p x).Gn (F.inst p x).Vl (EU p x)
      (hEU p x hx) (hS p x hx)

end Fam

end CritFPTAS.ConcreteC4
