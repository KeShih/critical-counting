import CritFPTAS.SCProbKernel
import CritFPTAS.ScaleDefs

/-!
# SCPROB v1 definitions (sorry-free): the main-line bridge `condE ↔ ex`

Design: `formalization/reports/SCPROB-design.md` §2 ("Bridge to the main line") and §12 (node
`condE_eq_ex`, frozen in `SCProbNodes.lean`).

Main-line histories are `Word d t = Fin t → Letter d`, newest letter first (`ext w ℓ = Fin.cons ℓ w`,
`Histories.lean`); the nominal conditional expectation is `CritFPTAS.condE` (`ScaleDefs.lean`,
uniform letters of mass `(d!·d)⁻¹`).  The kernel model `ex` uses oldest-first lists.  The map
`w ↦ (List.ofFn w).reverse` sends `ext w ℓ` to `(List.ofFn w).reverse ++ [ℓ]`; its inverse on lists
is `wordOfList`, and a main-line functional `F : Fn d` becomes `liftFn F` on lists.

Reused: `CritFPTAS.Letter`, `CritFPTAS.Word`, `CritFPTAS.Fn` (`Histories.lean`), `CritFPTAS.condE`
(`ScaleDefs.lean`).
-/

noncomputable section

namespace CritFPTAS.SCProb

/-- The main-line (newest-first) word of an oldest-first list: `wordOfList l i = l.reverse[i]`. -/
def wordOfList {d : ℕ} (l : List (Letter d)) : Word d l.length :=
  fun i => l.reverse[(i : ℕ)]'(by rw [List.length_reverse]; exact i.2)

/-- A main-line functional `F : Fn d` read on oldest-first lists: `liftFn F l = F |l| (wordOfList l)`. -/
def liftFn {d : ℕ} (F : Fn d) (l : List (Letter d)) : ℝ := F l.length (wordOfList l)

/-- The uniform letter kernel of the nominal law: every letter has mass `(d!·d)⁻¹`
(as in `DeletionTree.avgL` and `CritFPTAS.mass`). -/
def unifK (d : ℕ) (_ : List (Letter d)) (_ : Letter d) : ℝ := (((d.factorial * d : ℕ) : ℝ))⁻¹

end CritFPTAS.SCProb
