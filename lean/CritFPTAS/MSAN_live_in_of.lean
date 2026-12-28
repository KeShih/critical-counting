import CritFPTAS.MSADefs
import CritFPTAS.Comp2VSide
import CritFPTAS.ShortShared4

/-!
# MS-A: adapter for node N0 `live_in` (sorry-free; not a node proof)

Frozen node: `MSANodes.lean` (N0, EXTERNAL). This file reduces `LiveIn d hd` to its true external
inputs with the root producers (`Comp2VSideSib.lean:42,49`, `Comp2VSideCore.lean:96,105`,
`Comp2VSide.lean:42`); reviewer's scratch proof, `scratch/review-msa/Review.lean`.

Remaining hypotheses (named, EXTERNAL):
* `H_rest : SCClkSib.SibRestNodeStmt d` (CLOCKS-SIB);
* `H_read : ShortShared4.HReadPosStmt d hd Qd` (`∃ R_rd, ∀ R ≥ R_rd, ReadoutHyp2OnPos d hd Qd R admCard`, the
  readout on the nonempty paths; root patch V41-6, `reports/V41ROOT-design.md`): produced by the long half at
  `tS = 1` (`ShortShared4.hReadPos_of_longHalf4`) from the four v4.1 owner Props
  (`ShortShared4.liveInPos_of_concrete41`), no short half;
* the quadrature `Qd` (`AH.exists_quadrature`, `AHHidden.lean:302`).
-/

namespace CritFPTAS.MSA.N

/-- **N0 from its external inputs**: SIB-REST and the readout hypothesis at some quadrature. -/
theorem liveIn_of_sibRest_read {d : ℕ} (hd : 2 ≤ d) {m : ℕ} (Qd : AH.Quadrature d m)
    (H_rest : SCClkSib.SibRestNodeStmt d)
    (H_read : ShortShared4.HReadPosStmt d hd Qd) :
    LiveIn d hd :=
  ⟨m, Qd, Comp2.i2Hypq_of_c3 hd Qd (Comp2.c3_of_sibRest hd H_rest),
    Comp2.v9Hypq_of_c40 hd (Comp2.c40cost_of_sibRest hd H_rest),
    ShortShared4.v6RPos_of_chain hd Qd (Comp2.chainR4R5_of_c3 hd Qd (Comp2.c3_of_sibRest hd H_rest)) H_read⟩

end CritFPTAS.MSA.N
