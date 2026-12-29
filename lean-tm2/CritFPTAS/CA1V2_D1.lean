import CritFPTAS.CA1V2I
import CritFPTAS.CA1V2_D0

/-!
# CA-1 v2, D1. Instance grid and arrivals

Use `plan hd Q ε h` for `L`. The grid order stays symbolic until D5 counts
the declarations across the pre-grid splits (CA1V2-design.md:122).
-/

namespace CritFPTAS.CA1V2J
open CA2 ReadoutAsm SC.Phi

variable {d : ℕ}

/-- Install the cutoff and D5's grid order, preserving the tag loss (CA1V2I_Selected.lean:72). -/
noncomputable def tune (L : Plan d) (p : Par) (x : Instc d) (M20 : ℕ) : PhiConst2 :=
  { L.block with Hc := H p x, M20 := M20 }

/-- Run just the first `j` moves so a later failure preserves this arrival (CA1V2A-design.md:46). -/
def trace (x : Instc d) : Word d x.t → ℕ → Option x.V :=
  fun w j =>
    if hj : j ≤ x.t then
      (x.P.bareRun (SCB25.wordPref w j hj)).map BareState.cur
    else none

end CritFPTAS.CA1V2J
