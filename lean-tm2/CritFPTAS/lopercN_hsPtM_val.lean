import CritFPTAS.LOPercLemmas

/-!
# loperc node M1c `hsPtM_val` (value of the strict-point mirror)

Frozen statement: `LOPercNodes.lean:503` (`CritFPTAS.LOPerc.hsPtM_val`, v1 sub-node of M1;
skeleton sha256 `d8536ef442a378380abcddab6b7e60ac46d85bd814727564318dcc2c0d69f3d9`, equal to the
frozen copy in `frozen/loperc/`); design report
`formalization/reports/LOPERC-design.md` §4, §8.  `may_assume`: none.

Source: COMPUTABLE-SIMPLIFIED §3 Step 4 ("`lmoPercM_val`"); the strict point `H^s = (ε/2) I` of
learner.md Lemma 6 (`hsPt`, `LOPercDefs.lean`) and its mirror `hsPtM` (`LOPercMirror.lean`).

## Proof

`hsPtM` is `divQ ε 2` followed by three nested `tabM` tables whose innermost cell is
`eqN a b` and a `Bool` `if`.  Unfold, strip the bind (`val_bind`), rewrite the three tables by
`tabM_val` (by `erw`, since the inner tables are elaborated at the type
`Matrix (Fin (nH o)) (Fin (nH o)) ℚ`, as in `vsM_val` / `facsM_val`), and compare cell by cell:
`eqN_val` gives `decide (a = b)` and `divQ`, `charge` give `ε / 2`.

Reused: `CriticalCounting.Walks.Solve.tabM_val` (previous project, `Walks/SolveCost.lean`),
`CriticalCounting.Ising.Cost.TimeM.val_bind`, `val_pure`, `val_charge`, `eqN_val`, `divQ`
(`Ising/Cost/TimeM.lean`); the proof pattern of `vsM_val`, `facsM_val`, `uvecM_val`
(`LOPercLemmas.lean`).

No hypothesis beyond the frozen statement; no source input.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.LOPerc.N

open Matrix
open CritFPTAS.KLA
open CriticalCounting.Ising.Cost
open CriticalCounting.Ising.Cost.TimeM
open CriticalCounting.Walks.Solve (readM readV tabM readM_val readV_val tabM_val)

section Obj

variable {V : Type} [DecidableEq V] {d : ℕ}

/-- **[PROVED] M1c. Value of the strict-point mirror** (frozen statement `hsPtM_val`,
`LOPercNodes.lean:503`; COMPUTABLE-SIMPLIFIED §3 Step 4: "`lmoPercM_val`"). -/
theorem hsPtM_val_proof (o : ObjRepT V d) (t : ℕ) (ε : ℚ) : (hsPtM o t ε).val = hsPt o t ε := by
  unfold hsPtM
  simp only [val_bind, divQ, val_charge]
  erw [tabM_val]
  funext j a b
  erw [tabM_val]
  dsimp only
  erw [tabM_val]
  simp only [val_bind, eqN_val]
  by_cases h : (a : ℕ) = b <;> simp [hsPt, h]

end Obj

end CritFPTAS.LOPerc.N
