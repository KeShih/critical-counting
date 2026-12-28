import CritFPTAS.SCLevelsK3Stmts
import CritFPTAS.CompT11

/-!
# SC-LEVELS, node `k3_bridge` (proved)

Frozen node `N.k3_bridge : K3BridgeStmt d` (`SCLevelsNodes.lean:143`, statement
`SCLevelsK3Stmts.lean`).  The proof is COMP-T11's target `CompT11.k3Iface_of_projB` (`CompT11.lean`),
reused unchanged: `K3GraphProp`, `K3COmitProp`, `K6FirstBalProp` are definitionally COMP-T11's
`K3GraphCopy`, `K3COmitCopy`, `K6FirstBalIface` (`SCLevelsK3Stmts.lean:29`).

No `sorry`, `admit`, `native_decide`, `axiom`, `opaque`, `implemented_by`, `extern`, `unsafe`.
-/

namespace CritFPTAS.SCLevels.N

open CritFPTAS.SCLevels

/-- **[K3-BRIDGE]** (`SCLevelsNodes.lean:143`): by `CompT11.k3Iface_of_projB` (`CompT11.lean`). -/
theorem k3_bridge_proof {d : ℕ} (hd : 2 ≤ d) : K3BridgeStmt d :=
  fun hG hO hK6 => CompT11.k3Iface_of_projB hd hG hO hK6

end CritFPTAS.SCLevels.N
