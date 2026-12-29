import CritFPTAS.SCStopsLib

/-!
# scstops node `u1_diff` (proved)

Frozen statement: `SCStopsNodes.lean`, `CritFPTAS.SCStops.Sys.u1_diff`; proved here as
`CritFPTAS.SCStops.N.u1_diff` with the verbatim type. Source `stops.md:12, 17`. Proof: REP at `r`,
`r+1`, then `lip_tele` on the box.
-/

set_option linter.unusedSectionVars false

namespace CritFPTAS.SCStops.N

open Finset

variable {Ω ι Λ Y Ex P K : Type} [Fintype Ω]

theorem u1_diff [DecidableEq Y] (X : Sys Ω ι Λ Y Ex P K) (d CB M Nst : ℕ) (Ce eps lo hi : ℝ)
    (hrep : X.RepU1 CB M Nst) (hloc : X.LocU1 CB) (hbox : X.BoxU1 CB M Nst lo hi)
    (hlip : X.LipU1 d CB Ce eps lo hi) : X.U1Diff d CB M Nst Ce eps := by
  intro Γ r σ hN hr
  rw [hrep Γ r σ hN hr.le, hrep Γ (r + 1) σ (Nat.le_succ_of_le hN) (Nat.succ_le_of_lt hr)]
  have h := lip_tele (X.Φ Γ σ) (X.obs (X.slot Γ) (gOf CB (X.m Γ))) lo hi (Bm d Ce eps (X.m Γ))
    (hloc Γ σ) (fun x y a b hx ha hb ha' hb' => hlip Γ σ x y a b hx ha hb ha' hb')
    (fun y => X.t y r σ) (fun y => X.t y (r + 1) σ)
    (hbox Γ r σ hN hr.le) (hbox Γ (r + 1) σ (Nat.le_succ_of_le hN) (Nat.succ_le_of_lt hr))
  simpa [Sys.dt] using h

end CritFPTAS.SCStops.N
