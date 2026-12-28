import CritFPTAS.SCStopsLib

/-!
# scstops node `u6_diff` (proved)

Frozen statement: `SCStopsNodes.lean`, `CritFPTAS.SCStops.Sys.u6_diff`; proved here as
`CritFPTAS.SCStops.N.u6_diff` with the verbatim type. Source `stops.md:65, 73` ("Telescope … as for
(U1)"). Proof: REP at `r`, `r+1`, then `lip_tele` on the box.
-/

set_option linter.unusedSectionVars false

namespace CritFPTAS.SCStops.N

open Finset

variable {Ω ι Λ Y Ex P K : Type} [Fintype Ω]

theorem u6_diff [DecidableEq Y] (X : Sys Ω ι Λ Y Ex P K) (d A0 : ℕ) (Ce eps lo hi : ℝ)
    (hrep : X.RepU6 A0) (hloc : X.LocU6) (hbox : X.BoxU6 A0 lo hi)
    (hlip : X.LipU6 d Ce eps lo hi) : X.U6Diff d A0 Ce eps := by
  intro i g hg r σ e hA hr
  rw [hrep i g hg r σ e hA hr.le,
    hrep i g hg (r + 1) σ e (Nat.le_succ_of_le hA) (Nat.succ_le_of_lt hr)]
  have h := lip_tele (X.Ψ i g σ e) (X.J i g) lo hi (Bm d Ce eps g) (hloc i g hg σ e)
    (fun x y a b hx ha hb ha' hb' => hlip i g hg σ e x y a b hx ha hb ha' hb')
    (fun y => X.t y r σ) (fun y => X.t y (r + 1) σ)
    (hbox i g hg r σ hA hr.le) (hbox i g hg (r + 1) σ (Nat.le_succ_of_le hA) (Nat.succ_le_of_lt hr))
  simpa [Sys.dt] using h

end CritFPTAS.SCStops.N
