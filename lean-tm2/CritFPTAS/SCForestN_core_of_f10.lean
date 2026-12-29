import CritFPTAS.SCForestCoreBase

/-!
# SC-FOREST node [F11-CORE] `core_of_f10` (obligation `scforest`; round 2: reduced, sorry-free)

Frozen statement: `lean/CritFPTAS/SCForestNodes.lean` (v2, sha256
`6005caab99ed8b21fa952415ff9160879c7a110907d3e8b8242833a15d51fcdb`), theorem
`core_of_f10 {d : ℕ} (hd : 2 ≤ d) (hF10 : F10Stmt d) : CoreStmt d`. Plan signature
(`PlanSigs.lean` l. 98): the four `may_assume` hypotheses `H_cond_path_mass`, `H_ear_traj`,
`H_core_parent`, `H_alt_mart`, plus, since round 2, the three sub-statements of the round-1 reduction
as `may_assume` hypotheses: `H_qbound : core_of_f10_aux.QBoundStmt d`, `H_mbound :
core_of_f10_aux.MBoundStmt d`, `H_samebound : core_of_f10_aux.SameBoundStmt d` (round-2 nodes
[QBOUND] `N.qbound`, [MBOUND] `N.mbound`, [SAME] `N.samebound`; report `SCFOREST-design.md` §15).

Round 1 left this file partial (2556 lines, sha256
`a70d73d200598be42eb2af238ca02622c0aa91682e8e3ef1c258ae93283ca7bb`, three typed `sorry` holes in the
node theorem). The round-2 planner moved everything except the node theorem, verbatim, into the
sorry-free module `SCForestCoreBase.lean` and turned the three holes into the hypotheses above. The
body is the proved reduction `core_of_f10_aux.assembly`; this file contains no `sorry`.

At assembly the new hypotheses are discharged as `(H_qbound := N.qbound hd) (H_mbound := N.mbound hd)
(H_samebound := N.samebound hd (H_ear_traj := ear_traj hd))` (report §15.5).
-/

set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace CritFPTAS
namespace SCForest
namespace N

open core_of_f10_aux

set_option linter.unusedVariables false in
/-- **[F11-CORE] The full chord sum** (forest.md §4, Proof of Proposition 4 up to "This proves the
assertion for the full chord sum"): `|S_t|` is charged. Plan signature (`PlanSigs.lean` l. 98) with
the round-2 `may_assume` hypotheses `H_qbound`, `H_mbound`, `H_samebound`. Proved from the reduction
`core_of_f10_aux.assembly` and the proved sub-lemmas [SSTEP] `sstep`, [BPART] `bpart`, [HBOUND]
`hbound`, [OBSMULT] `obsmult`, [S0] `s0` (`SCForestCoreBase.lean`). -/
theorem core_of_f10 {d : ℕ} (hd : 2 ≤ d) (hF10 : F10Stmt d) (H_cond_path_mass : RouteMassStmt d)
    (H_ear_traj : EarTrajStmt d) (H_core_parent : CoreParentStmt d)
    (H_alt_mart : AltMartStmt d) (H_qbound : QBoundStmt d) (H_mbound : MBoundStmt d)
    (H_samebound : SameBoundStmt d) : CoreStmt d :=
  assembly hd hF10 H_alt_mart (sstep hd) H_qbound H_mbound bpart (hbound hd H_ear_traj)
    H_samebound (obsmult hd) (s0 hd)

end N

/-- The frozen statement of `core_of_f10` with the `may_assume` hypotheses, under the name
requested by the workflow. -/
theorem core_of_f10_proof {d : ℕ} (hd : 2 ≤ d) (hF10 : F10Stmt d)
    (H_cond_path_mass : RouteMassStmt d) (H_ear_traj : EarTrajStmt d)
    (H_core_parent : CoreParentStmt d) (H_alt_mart : AltMartStmt d)
    (H_qbound : N.core_of_f10_aux.QBoundStmt d) (H_mbound : N.core_of_f10_aux.MBoundStmt d)
    (H_samebound : N.core_of_f10_aux.SameBoundStmt d) : CoreStmt d :=
  N.core_of_f10 hd hF10 H_cond_path_mass H_ear_traj H_core_parent H_alt_mart H_qbound H_mbound
    H_samebound

end SCForest
end CritFPTAS
