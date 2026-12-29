import CritFPTAS.engaDefsEng

/-!
# enga node `engAM_val` (Node E-VAL: the value of the engine mirror)

Frozen statement: `lean/CritFPTAS/EngANodes.lean`, theorem `CritFPTAS.EngA.engAM_val` (v1); its
type is `P_engAM_val` (`engaDefsEng.lean`; the skeleton checks `example : P_engAM_val :=
@engAM_val`). Proved here as `N.engAM_val : P_engAM_vals → P_engAM_val`, assuming the node
`engAM_vals` (E-VALS), as the plan allows (`reports/ENGA-design.md` §12.5). Proved by the planner
in round 1, to validate the node-file convention.

Source (LOCAL_WORKFLOW §1 cost standard): "a value theorem `fptasAlgM.val = fptasAlg`"; here for
the engine, given honest callbacks.

## Proof

`engAM` casts `I.L` and `M` (`castQ`), runs `runFromM` from cut `0` for `I.s` cuts (its value is
`runFrom I M 0 I.s start` by the last clause of `engAM_vals`), and sums `m · w · fin(u)` with
`sumL`, `mulQ` and the honest `finM`.

## Reuse

`sumL_val`, `val_bind`, `val_charge` (previous project, `Ising/Cost/TimeM.lean`); `InstM.Honest`.
-/

namespace CritFPTAS.EngA.N

open CriticalCounting.Ising.Cost CriticalCounting.Ising.Cost.TimeM
open CritFPTAS.EngA

/-- **Node E-VAL**, from E-VALS. -/
theorem engAM_val (H_engAM_vals : P_engAM_vals) : P_engAM_val := by
  intro U X _ _ I IM cI hIM M start
  obtain ⟨-, -, -, -, -, -, hrun⟩ := H_engAM_vals I IM cI hIM
  simp only [engAM, val_bind, castQ, val_charge]
  rw [hrun]
  simp only [sumL_val, val_bind, mulQ, val_charge, hIM.fin_val, engA]

end CritFPTAS.EngA.N
