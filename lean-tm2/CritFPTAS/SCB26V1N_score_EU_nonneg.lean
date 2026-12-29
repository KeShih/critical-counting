import CritFPTAS.SCB26V1Defs

/-!
# SC-B26 v1 node proof: `score_EU_nonneg`

Proves `SCB26.N.score_EU_nonneg` (`SCB26V1Nodes.lean:32`; `stops.md:93`, `SCStopsDefs.lean:262`).
Same argument as the private `EU_nonneg` of `SCB26N_b26_u7m3_bare.lean:28`, exported here.
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace CritFPTAS.SCB26.N

open Finset Real
open CritFPTAS.SCB26

/-- Node proof for `score_EU_nonneg` (`stops.md:93`, `SCStopsDefs.lean:262`). -/
theorem score_EU_nonneg_proof : EUNonnegStmt := by
  intro Ω ι Λ Y Ex P K _ _ _ _ _ X d CB M Nst β κ κ₁ κU δ' ε' κ'' Z Yb hZ hY σ
  have hsup : ∀ (i : ι) (g r : ℕ), 0 ≤ X.supE i g r σ := by
    intro i g r
    unfold SCStops.Sys.supE
    have hbdd : BddAbove (Set.range fun e : Ex => X.Esucc i g r σ e ^ 2) :=
      Set.Finite.bddAbove (Set.finite_range _)
    exact le_trans (sq_nonneg _) (le_ciSup hbdd (Classical.arbitrary Ex))
  unfold SCStops.Sys.EU SCStops.Sys.n17score SCStops.Sys.Tsq
  refine add_nonneg (add_nonneg (add_nonneg hZ hY) ?_) ?_
  · refine sum_nonneg fun i _ => mul_nonneg (Real.exp_pos _).le ?_
    refine add_nonneg (add_nonneg (add_nonneg (sq_nonneg _) ?_) (sq_nonneg _)) (sq_nonneg _)
    refine sum_nonneg fun g _ => sum_nonneg fun r _ =>
      mul_nonneg (Real.exp_pos _).le (hsup i g r)
  · refine sum_nonneg fun i _ => mul_nonneg (Real.exp_pos _).le ?_
    refine add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) ?_
    exact sum_nonneg fun r _ =>
      mul_nonneg (Real.exp_pos _).le (add_nonneg (sq_nonneg _) (abs_nonneg _))

end CritFPTAS.SCB26.N
