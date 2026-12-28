import CritFPTAS.SCTransportStmts

/-!
# SC-TRANSPORT-A node [WK5] `wk_step5`: proof from its sub-nodes [WK5T], [WK5H]

`wk_step5_proof hd h_wk_step5_trunc h_wk_step5_horizon : WK5Stmt d`, where `WK5Stmt d` is the Prop
form of the frozen node `SCTransport.wk_step5` (`SCTransportStmts`; identity checked by `rfl` in
`StmtCheck.lean`). The two `may_assume` statements of report §14 are explicit hypotheses:
`WK5TStmt.{0} d` (the lifetime tail, `killTail ≤ e^{-2} + Σ_{t ≤ 8r} mthVisit`) and `WK5HStmt d`
(the bounded-horizon bound `Σ_{t ≤ 8r} mthVisit ≤ C₁/m + C₂ W_{i,r}`). Source: `reports/WK-theta.md`
§3.1, Step 5: "So `P_v(N_A ≥ m) ≤ e^{-2} + C₁/m + (d+1)² W_{i,r}`." Imports only the sorry-free
`SCTransportStmts`. AI work, not human-reviewed.
-/

namespace CritFPTAS
namespace SCTransport

/-- **[WK5]** from [WK5T] and [WK5H] (W-K Step 5: add the two bounds). -/
theorem wk_step5_proof {d : ℕ} (hd : 2 ≤ d) (h_wk_step5_trunc : WK5TStmt.{0} d)
    (h_wk_step5_horizon : WK5HStmt d) : WK5Stmt d := by
  obtain ⟨C₁, C₂, h1, h2, H⟩ := h_wk_step5_horizon
  refine ⟨C₁, C₂, h1, h2, fun V _ _ G _ hdeg P hP k m hm v hv i hi => ?_⟩
  have hT := h_wk_step5_trunc G hdeg (setA G P) k m v
  have hH := H V G hdeg P hP k m hm v hv i hi
  linarith

end SCTransport
end CritFPTAS
