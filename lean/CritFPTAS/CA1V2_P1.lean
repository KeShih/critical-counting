import CritFPTAS.CA1V2I
import CritFPTAS.CA1V2_D1

/-!
# CA-1 v2, P1. Prefix locality and arrival

The first two fields of `Each` (CA1V2JSelected.lean:175–176) use D1's trace.
Only the arrival identity needs success of the full bare run.
-/

namespace CritFPTAS.CA1V2J
open AH CA2 ReadoutAsm

variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d)

/-- Slots strictly before arrival determine the trace even on failure (CA1V2JA.lean:562–564). -/
theorem pref_proof : OK (plan hd Q ε h).K ε p x →
    ∀ w w' : Word d x.t, ∀ j ≤ x.t, (∀ i < j, slotChron w i = slotChron w' i) →
      trace x w j = trace x w' j := by
  intro _ w w' j hj hslots
  simp only [trace, dif_pos hj]
  apply congrArg (Option.map BareState.cur)
  apply AH.N.RD8S.bareRun_slots
  intro k
  -- Raw index k in the prefix corresponds to raw index i in the full word.
  let i : Fin x.t := ⟨k.val + (x.t - j), by omega⟩
  have hi : (Fin.rev i).val < j := by
    dsimp only [Fin.rev, i]
    omega
  have heq := hslots (Fin.rev i).val hi
  simp only [slotChron, dif_pos (Fin.rev i).isLt, Option.some.injEq, letterAt,
    Fin.eta, Fin.rev_rev] at heq
  exact heq

/-- Every successful word reaches its bare vertices through the terminal (CA1V2JA.lean:825–827). -/
theorem arrival_proof : OK (plan hd Q ε h).K ε p x →
    ∀ w : Word d x.t, (x.P.bareRun w).isSome → ∀ j ≤ x.t,
      trace x w j = some (SCB25.bareVtx x.P w j) := by
  intro _ w hw j hj
  have hp : (x.P.bareRun (SCB25.wordPref w j hj)).isSome :=
    SCStatic.Tr.bareRun_wpre_isSome x.P w hw j hj
  obtain ⟨bs, hbs⟩ := Option.isSome_iff_exists.mp hp
  simp only [trace, SCB25.bareVtx, dif_pos hj, hbs, Option.map_some]

end CritFPTAS.CA1V2J
