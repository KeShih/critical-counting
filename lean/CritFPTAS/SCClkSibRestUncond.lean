import CritFPTAS.scclksibFinal

/-!
# [SIB-REST] unconditionally (2026-12-25, coordinator)

`SibRestNodeStmt d` for every `d ≥ 2`, with no hypotheses: `N.sib_rest` (`scclksibFinal.lean`,
proved through SIB-MAJ) applied to the five helper nodes proved in the same file.
-/

namespace CritFPTAS
namespace SCClkSib

theorem sibRest_uncond {d : ℕ} (hd : 2 ≤ d) : SibRestNodeStmt d :=
  N.sib_rest hd (N.root_fail_pot hd) (N.root_contact_pot hd (N.sib_cycle hd)) (N.sib_splice hd)
    (N.sib_cycle hd) (N.arm_far hd)

end SCClkSib
end CritFPTAS
