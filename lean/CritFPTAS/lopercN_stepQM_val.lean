import CritFPTAS.LOPercLemmas

/-!
# loperc node M1e `stepQM_val` (value of the step mirror)

Frozen statement: `LOPercNodes.lean:521` (`CritFPTAS.LOPerc.stepQM_val`, v1 sub-node of M1f);
design report `formalization/reports/LOPERC-design.md` §4, §8.  `may_assume`: none.

Source: COMPUTABLE-SIMPLIFIED §3 Step 4 ("`lmoPercM_val`"); the relaxation step
`x ← Rnd(x + (ρ/s) a)` of learner.md Lemma 7 (`stepQ`, `LOPercDefs.lean`) and its mirror `stepQM`
(`LOPercMirror.lean`).

## Proof

`stepQM` is `nrm2M`, `sqrtLoRelM`, `divQ` followed by an outer `tabM` over the `t` slots, whose
body reads the two slots, builds the `nH o × nH o` table `H j x y + κ * a j x y` and applies
`shrinkRoundM 0 Ng`.  Strip the binds (`val_bind`) and rewrite the scalar prefix by `nrm2M_val`,
`sqrtLoRelM_val`, `divQ`/`val_charge` (all by `rw`), the outer table by `tabM_val` (by `erw`, the
table is elaborated at the type `Pt o t`), the round by `shrinkRoundM_val` and the inner
`Matrix`-typed table by the helper `stepQM_innerTab_val` (both by `erw`); the two sides then agree
by unfolding `stepQ` (`rfl`).

Reused: `CritFPTAS.LOPerc.nrm2M_val` (`LOPercLemmas.lean`), `CritFPTAS.KLA.sqrtLoRelM_val`,
`CritFPTAS.KLA.shrinkRoundM_val` (`KLAMirror.lean`), `CriticalCounting.Walks.Solve.tabM_val`,
`readM_val`, `readV_val` (previous project, `Walks/SolveCost.lean`),
`CriticalCounting.Ising.Cost.TimeM.val_bind`, `val_charge`, `addQ`, `mulQ`, `divQ`
(`Ising/Cost/TimeM.lean`); the proof pattern of `hsPtM_val`, `vsM_val`, `facsM_val`.

No hypothesis beyond the frozen statement; no source input.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.LOPerc.N

open Matrix
open CritFPTAS.KLA
open CritFPTAS.LOPerc
open CriticalCounting.Ising.Cost
open CriticalCounting.Ising.Cost.TimeM
open CriticalCounting.Walks.Solve (readM readV tabM readM_val readV_val tabM_val)

section Obj

variable {V : Type} [DecidableEq V] {d : ℕ}

/-- The inner `nH o × nH o` table of `stepQM`: its value is the affine update
`H_j + κ a_j`, entry by entry (`tabM_val` twice, then `readM_val`, `mulQ`, `addQ`). -/
theorem stepQM_innerTab_val (n : ℕ) (Hj aj : Matrix (Fin n) (Fin n) ℚ) (κ : ℚ) :
    (tabM n (fun x => tabM n (fun y => do
      let h ← readM Hj x y
      let b ← readM aj x y
      let kb ← mulQ κ b
      addQ h kb) 0) (fun _ => 0)).val = fun x y => Hj x y + κ * aj x y := by
  rw [tabM_val]
  funext x
  rw [tabM_val]
  funext y
  simp only [val_bind, readM_val, mulQ, addQ, val_charge]

/-- **[PROVED] M1e. Value of the step mirror** (frozen statement `stepQM_val`,
`LOPercNodes.lean:521`; COMPUTABLE-SIMPLIFIED §3 Step 4: "`lmoPercM_val`"; `nrm2M_val`,
`sqrtLoRelM_val`, `shrinkRoundM_val`).

The scalar prefix is rewritten with `rw`, not `simp only`: a `simp only [val_bind, nrm2M_val]` over
the whole mirror produces a proof term on which the kernel times out (checked in scratch). -/
theorem stepQM_val_proof (o : ObjRepT V d) (t : ℕ) (ρ : ℚ) (Ng : ℕ) (H a : Pt o t) :
    (stepQM o t ρ Ng H a).val = stepQ o t ρ Ng H a := by
  rw [stepQM, val_bind, val_bind, val_bind, nrm2M_val, sqrtLoRelM_val, divQ, val_charge]
  erw [tabM_val]
  funext j
  rw [val_bind, readV_val, val_bind, readV_val, val_bind]
  erw [shrinkRoundM_val, stepQM_innerTab_val]
  rfl

end Obj

end CritFPTAS.LOPerc.N
