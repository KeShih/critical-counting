import CritFPTAS.ConcreteC4Defs
import CritFPTAS.ConcreteBN_m4_of_env
import CritFPTAS.ConcreteBN_copy_hyps_of_src
import CritFPTAS.ConcreteBN_b28_ok_of_src

/-! Proof of node `pt_ok_of_src4` (`ConcreteC4Nodes.lean`); the v3 proof `ConcreteBN_pt_ok_of_src.lean` on Φ v4. -/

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

/-- PT v4: source-level point data at an admissible activity give `KBDPt.Ok4` (`combination.md:102–114`). -/
theorem pt_ok_of_src4_proof (hM4 : SCTies.M4CountStmt) (k : SrcConst) (hk : k.Ok) (τ : KBDTol) {ρa : ℝ}
    (hρ : ActGood k τ ρa) {V : Type} [Fintype V] [DecidableEq V] {d m t : ℕ} {Tag : Type}
    [Fintype Tag] [DecidableEq Tag] (pd : KBDPt d m t) (K : PhiConst2) (P : DirectedProblem V d)
    (X : Hid3.HidIdx3 V d) (Gn : UnivGen d) (Vl : Vals3.Vals d m t (Hid2.Hid0 X.toV2) Tag V)
    (Qd : AH.Quadrature d m) (Src : KBDSrc) (hB0 : 0 ≤ Src.B0) (w : Word d t) (η : Hid2.Hid K X.toV2)
    (a : (mkIn4Pi K P X Gn Vl (piBare P)).toIn2.A20H K) (u : Fin 3 → ℂ) (z v : ℂ)
    (lp : List (Letter d) → Fin d → ℂ) (E : ℝ)
    (h : ptOkSrc4 pd K P X Gn Vl Qd Src τ w η a u z v lp E k ρa) :
    pd.Ok4 K P X Gn Vl Qd Src τ w η a u z v lp E := by
  have hρ' := hρ
  obtain ⟨hpos, -, hρτ, -⟩ := hρ'
  obtain ⟨hW1, hW2, hW3, hW4, hDEC, hCE, hM4e, hcen, hmod, hcL, hcopy, hXfXt, hTP, hB28⟩ := h
  refine ⟨fun D => ⟨(hW1 D).1, (hW1 D).2.trans ?_⟩, hW2, hW3, hW4, hDEC, hCE,
    fun D => ConcreteB.m4_of_env_proof hM4 k hk (pd.MD D) (hM4e D), hcen, hmod, hcL,
    fun D L s => ⟨ConcreteB.copy_hyps_of_src_proof k τ hρ (pd.copy D L s) K.g Src.Ddeg (cPiB25 d) Src.Cmk E
      (hcopy D L s).1, (hcopy D L s).2.1, (hcopy D L s).2.2⟩,
    hXfXt, hTP, ConcreteB.b28_ok_of_src_proof k τ hρ pd.b28 w lp E hB28⟩
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hpos.le hρτ _) (pow_nonneg hB0 _)

end CritFPTAS.ConcreteC4.N
