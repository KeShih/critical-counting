import CritFPTAS.SCInterpN_exc_bound
import CritFPTAS.SCInterpN_exc_count
import CritFPTAS.SCInterpN_gen_regroup
import CritFPTAS.SCInterpN_disk_id
import CritFPTAS.SCInterpN_i4_soft
import CritFPTAS.SCInterpN_i6_rect
import CritFPTAS.SCInterpN_i6_marks
import CritFPTAS.SCInterpN_disk_hard
import CritFPTAS.SCInterpN_wdisk_glue
import CritFPTAS.SCInterpN_i7_glue
import CritFPTAS.SCInterpN_i8_quad
import CritFPTAS.SCInterpN_i9_log
import CritFPTAS.SCInterpN_seg_bound
import CritFPTAS.SCInterpN_xtube_glue
import CritFPTAS.RQ1Defs

/-!
# SC-INTERP (obligation `scinterp`): final assembly

Design report: `formalization/reports/SCINTERP-design.md` (section "agy assembly"). Restates the 14
frozen nodes of `SCInterpNodes.lean` verbatim (namespace `CritFPTAS.SCInterp.N`), each proved by its
node lemma `<node>_proof` (file `SCInterpN_<node>.lean`); the nodes keep their inputs as explicit
hypotheses, so the composition is done by the frozen target proofs of `SCInterp.lean`, copied
verbatim (namespace `CritFPTAS.SCInterp`). Imports the 14 node proof modules and `RQ1Defs` only; never
imports `SCInterpNodes` or `SCInterp`. The remaining hypotheses of the targets are the INTERFACE
hypotheses of `SCInterp.lean` (`H_C3`, `H_hard`, `H_scores`, `H_score`, `H_core`, `H_S6`, `H_short`,
`H_fwc`, `H_P3`), discharged at integration (report §5).
-/

set_option linter.unusedSectionVars false

noncomputable section

namespace CritFPTAS
namespace SCInterp
namespace N

open Finset AH

variable {d : ℕ} (hd : 2 ≤ d)
include hd

/-- Frozen node `exc_bound` (`SCInterpNodes.lean:42`), by `exc_bound_proof` (`SCInterpN_exc_bound.lean`). -/
theorem exc_bound : ExcStmt d :=
  exc_bound_proof hd

/-- Frozen node `exc_count` (`SCInterpNodes.lean:51`), by `exc_count_proof` (`SCInterpN_exc_count.lean`). -/
theorem exc_count : ExcCountStmt d :=
  exc_count_proof hd

/-- Frozen node `gen_regroup` (`SCInterpNodes.lean:60`), by `gen_regroup_proof` (`SCInterpN_gen_regroup.lean`). -/
theorem gen_regroup {m : ℕ} (Qd : Quadrature d m) : GenStmt d Qd :=
  gen_regroup_proof hd Qd

/-- Frozen node `disk_id` (`SCInterpNodes.lean:69`), by `disk_id_proof` (`SCInterpN_disk_id.lean`). -/
theorem disk_id : DiskIdStmt :=
  disk_id_proof hd

/-- Frozen node `i4_soft` (`SCInterpNodes.lean:81`), by `i4_soft_proof` (`SCInterpN_i4_soft.lean`). -/
theorem i4_soft {m : ℕ} (Qd : Quadrature d m) (H_C3 : SCClkSib.C3Stmt d) : I4Stmt d Qd :=
  i4_soft_proof hd Qd H_C3

/-- Frozen node `i6_rect` (`SCInterpNodes.lean:91`), by `i6_rect_proof` (`SCInterpN_i6_rect.lean`). -/
theorem i6_rect {m : ℕ} (Qd : Quadrature d m) (H_i4 : I4Stmt d Qd) (H_exc : ExcStmt d)
    (H_gen : GenStmt d Qd) (H_score : SCScores.LabScoreStmt d) : I6RStmt d Qd :=
  i6_rect_proof hd Qd H_i4 H_exc H_gen H_score

/-- Frozen node `i6_marks` (`SCInterpNodes.lean:104`), by `i6_marks_proof` (`SCInterpN_i6_marks.lean`). -/
theorem i6_marks {m : ℕ} (Qd : Quadrature d m) (H_scores : SCScores.ScoresStmt d)
    (H_hypm : HYPM d hd) (H_exc : ExcStmt d) (H_gen : GenStmt d Qd)
    (H_score : SCScores.LabScoreStmt d) : I6MStmt d Qd :=
  i6_marks_proof hd Qd H_scores H_hypm H_exc H_gen H_score

/-- Frozen node `disk_hard` (`SCInterpNodes.lean:117`), by `disk_hard_proof` (`SCInterpN_disk_hard.lean`). -/
theorem disk_hard {m : ℕ} (Qd : Quadrature d m) (H_hard : SCClkHard.HardStmt d) (H_exc : ExcStmt d)
    (H_gen : GenStmt d Qd) (H_did : DiskIdStmt) : DiskStmt d Qd :=
  disk_hard_proof hd Qd H_hard H_exc H_gen H_did

/-- Frozen node `wdisk_glue` (`SCInterpNodes.lean:126`), by `wdisk_glue_proof` (`SCInterpN_wdisk_glue.lean`). -/
theorem wdisk_glue {m : ℕ} (Qd : Quadrature d m) (H_disk : DiskStmt d Qd) (H_i6m : I6MStmt d Qd)
    (H_cnt : ExcCountStmt d) : WDiskStmt d Qd :=
  wdisk_glue_proof hd Qd H_disk H_i6m H_cnt

/-- Frozen node `i7_glue` (`SCInterpNodes.lean:135`), by `i7_glue_proof` (`SCInterpN_i7_glue.lean`). -/
theorem i7_glue (H_core : SCSparse.SparseCoreStmt d) (H_P3 : P3Stmt d) : I7Stmt d :=
  i7_glue_proof hd H_core H_P3

/-- Frozen node `i8_quad` (`SCInterpNodes.lean:147`), by `i8_quad_proof` (`SCInterpN_i8_quad.lean`). -/
theorem i8_quad {m : ℕ} (Qd : Quadrature d m) (H_S6 : SCSparse.SparseS6Stmt d) (H_gen : GenStmt d Qd) :
    I8Stmt d Qd :=
  i8_quad_proof hd Qd H_S6 H_gen

/-- Frozen node `i9_log` (`SCInterpNodes.lean:156`), by `i9_log_proof` (`SCInterpN_i9_log.lean`). -/
theorem i9_log {m : ℕ} (Qd : Quadrature d m) (H_i7 : I7Stmt d) (H_i8 : I8CStmt d Qd) :
    I9Stmt d Qd :=
  i9_log_proof hd Qd H_i7 H_i8

/-- Frozen node `seg_bound` (`SCInterpNodes.lean:164`), by `seg_bound_proof` (`SCInterpN_seg_bound.lean`). -/
theorem seg_bound {m : ℕ} (Qd : Quadrature d m) (H_i9 : I9Stmt d Qd) (H_fwc : SCSparse.FwCondStmt d) :
    SegStmt d Qd :=
  seg_bound_proof hd Qd H_i9 H_fwc

/-- Frozen node `xtube_glue` (`SCInterpNodes.lean:174`), by `xtube_glue_proof` (`SCInterpN_xtube_glue.lean`). -/
theorem xtube_glue {m : ℕ} (Qd : Quadrature d m) (H_seg : SegStmt d Qd) (H_i6r : I6RStmt d Qd)
    (H_i4 : I4Stmt d Qd) (H_exc : ExcStmt d) (H_cnt : ExcCountStmt d) (H_short : SCSparse.ShortStmt d) :
    XTubeStmt d Qd :=
  xtube_glue_proof hd Qd H_seg H_i6r H_i4 H_exc H_cnt H_short

end N

open AH

variable {d : ℕ} (hd : 2 ≤ d)
include hd

/-- Frozen target `scinterp_I7` (`SCInterp.lean:46`), with its frozen proof. -/
theorem scinterp_I7 (H_core : SCSparse.SparseCoreStmt d) (H_P3 : P3Stmt d) : I7Stmt d :=
  N.i7_glue hd H_core H_P3

/-- Frozen target `scinterp_I8` (`SCInterp.lean:50`), with its frozen proof. -/
theorem scinterp_I8 {m : ℕ} (Qd : Quadrature d m) (H_S6 : SCSparse.SparseS6Stmt d) : I8Stmt d Qd :=
  N.i8_quad hd Qd H_S6 (N.gen_regroup hd Qd)

/-- Frozen target `scinterp_I8C` (`SCInterp.lean:54`), with its frozen proof. -/
theorem scinterp_I8C {m : ℕ} (Qd : Quadrature d m) (H_S6 : SCSparse.SparseS6Stmt d) :
    I8CStmt d Qd :=
  i8c_of_i8 (scinterp_I8 hd Qd H_S6)

/-- Frozen target `scinterp_I9` (`SCInterp.lean:59`), with its frozen proof. -/
theorem scinterp_I9 {m : ℕ} (Qd : Quadrature d m) (H_core : SCSparse.SparseCoreStmt d)
    (H_P3 : P3Stmt d) (H_S6 : SCSparse.SparseS6Stmt d) : I9Stmt d Qd :=
  N.i9_log hd Qd (scinterp_I7 hd H_core H_P3) (scinterp_I8C hd Qd H_S6)

/-- Frozen target `scinterp_xtube` (`SCInterp.lean:64`), with its frozen proof. -/
theorem scinterp_xtube {m : ℕ} (Qd : Quadrature d m) (H_C3 : SCClkSib.C3Stmt d)
    (H_score : SCScores.LabScoreStmt d) (H_core : SCSparse.SparseCoreStmt d)
    (H_S6 : SCSparse.SparseS6Stmt d) (H_short : SCSparse.ShortStmt d)
    (H_fwc : SCSparse.FwCondStmt d) (H_P3 : P3Stmt d) : XTubeStmt d Qd :=
  N.xtube_glue hd Qd (N.seg_bound hd Qd (scinterp_I9 hd Qd H_core H_P3 H_S6) H_fwc)
    (N.i6_rect hd Qd (N.i4_soft hd Qd H_C3) (N.exc_bound hd) (N.gen_regroup hd Qd) H_score)
    (N.i4_soft hd Qd H_C3) (N.exc_bound hd) (N.exc_count hd) H_short

/-- Frozen target `scinterp_wdisk` (`SCInterp.lean:73`), with its frozen proof. -/
theorem scinterp_wdisk {m : ℕ} (Qd : Quadrature d m) (H_hard : SCClkHard.HardStmt d)
    (H_scores : SCScores.ScoresStmt d) (H_score : SCScores.LabScoreStmt d) : WDiskStmt d Qd :=
  N.wdisk_glue hd Qd (N.disk_hard hd Qd H_hard (N.exc_bound hd) (N.gen_regroup hd Qd) (N.disk_id hd))
    (N.i6_marks hd Qd H_scores (hypm hd) (N.exc_bound hd) (N.gen_regroup hd Qd) H_score)
    (N.exc_count hd)

/-- Frozen target `scinterp_I2Hyp` (`SCInterp.lean:80`), with its frozen proof. -/
theorem scinterp_I2Hyp {m : ℕ} (Qd : Quadrature d m) (H_C3 : SCClkSib.C3Stmt d)
    (H_hard : SCClkHard.HardStmt d) (H_scores : SCScores.ScoresStmt d)
    (H_score : SCScores.LabScoreStmt d) (H_core : SCSparse.SparseCoreStmt d)
    (H_S6 : SCSparse.SparseS6Stmt d) (H_short : SCSparse.ShortStmt d)
    (H_fwc : SCSparse.FwCondStmt d) (H_P3 : P3Stmt d) : AH.I2Hyp d Qd :=
  i2Hyp_of_parts (scinterp_xtube hd Qd H_C3 H_score H_core H_S6 H_short H_fwc H_P3)
    (scinterp_wdisk hd Qd H_hard H_scores H_score)

/-- Frozen target `scinterp_I2Hypq` (`SCInterp.lean:90`), with its frozen proof. -/
theorem scinterp_I2Hypq {m : ℕ} (Qd : Quadrature d m) (H_C3 : SCClkSib.C3Stmt d)
    (H_hard : SCClkHard.HardStmt d) (H_scores : SCScores.ScoresStmt d)
    (H_score : SCScores.LabScoreStmt d) (H_core : SCSparse.SparseCoreStmt d)
    (H_S6 : SCSparse.SparseS6Stmt d) (H_short : SCSparse.ShortStmt d)
    (H_fwc : SCSparse.FwCondStmt d) (H_P3 : P3Stmt d) : AH.I2Hypq d Qd :=
  AH.i2Hypq_of_i2Hyp d Qd
    (scinterp_I2Hyp hd Qd H_C3 H_hard H_scores H_score H_core H_S6 H_short H_fwc H_P3)

end SCInterp
end CritFPTAS
