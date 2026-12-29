import CritFPTAS.PartitionFunction
import CriticalCounting.Ising.Cost.TimeM
import CriticalCounting.Walks.SolveCost
import CriticalCounting.HardCore.Recursion

/-!
# Bridge to the previous critical-counting project (`REUSE_AUDIT.md`)

The previous project (pinned lake dependency `CriticalCounting`, commit `257069d9`) is imported
read-only. This file records the definitional link between the two hard-core partition functions.
It also makes the reused cost infrastructure available downstream: the TimeM cost model
`CriticalCounting.Ising.Cost.TimeM` and exact rational elimination with cost,
`CriticalCounting.Walks.Solve.solveM_time_le`.
-/

namespace CritFPTAS

/-- Our partition function is the previous project's `hcZ`. -/
theorem Z_eq_hcZ {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (lam : ℝ) (S : Finset V) : Z G lam S = CriticalCounting.hcZ G lam S := by
  unfold Z indepSets CriticalCounting.hcZ
  congr 1
  ext I; simp [IsIndep, CriticalCounting.IsIndep]

/-- Our `lamc` is the previous project's `lamC`. -/
theorem lamc_eq_lamC (d : ℕ) : lamc d = CriticalCounting.lamC d := rfl

end CritFPTAS
