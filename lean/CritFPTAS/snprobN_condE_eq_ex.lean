import CritFPTAS.SCProbKernel
import CritFPTAS.SCProbBridgeDefs

/-!
# SCPROB node `condE_eq_ex` (CONDE-BRIDGE)

Frozen statement: `SCProbNodes.lean:129` (`CritFPTAS.SCProb.condE_eq_ex`); design report
`formalization/reports/SCPROB-design.md` §2 and §12.  `may_assume`: none.

The main-line nominal conditional expectation `CritFPTAS.condE` (newest-letter-first words,
`ext w ℓ = Fin.cons ℓ w`, uniform letters through `DeletionTree.avgL`) equals the kernel-model
expectation `ex (unifK d)` read on oldest-first lists `(List.ofFn w).reverse`.

Proof: induction on `k` generalizing `t w`.  Base: `liftFn F (List.ofFn w).reverse = F t w`
(`condE_eq_ex_liftFn_ofFn`).  Step: `(List.ofFn (ext w ℓ)).reverse = (List.ofFn w).reverse ++ [ℓ]`
(`condE_eq_ex_ofFn_ext`), `ex_succ'` (`SCProbKernel`), `Finset.mul_sum`.

Reused: `CritFPTAS.condE` (`ScaleDefs`), `DeletionTree.avgL` (`AngularMax`), `CritFPTAS.ext`,
`Word`, `Fn` (`Histories`), `wordOfList`, `liftFn`, `unifK` (`SCProbBridgeDefs`),
`CritFPTAS.SCProb.ex_succ'` (`SCProbKernel`), Mathlib `Fin.heq_fun_iff`, `List.ofFn_succ`,
`Fin.cons_zero`, `Fin.cons_succ`, `List.reverse_cons`, `List.reverse_reverse`,
`List.getElem_ofFn`, `Finset.mul_sum`.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.SCProb.N

open Finset Real
open CriticalCounting.HardCore.Walk.Entropy (IsKernel ex)

/-- Base case of CONDE-BRIDGE: a main-line functional read on the oldest-first list of a word is
the functional at the word. -/
theorem condE_eq_ex_liftFn_ofFn {d : ℕ} (F : Fn d) {t : ℕ} (w : Word d t) :
    liftFn F (List.ofFn w).reverse = F t w := by
  unfold liftFn
  have hlen : ((List.ofFn w).reverse).length = t := by simp
  have key : ∀ (t' : ℕ) (w' : Word d t'), t' = t → HEq w' w → F t' w' = F t w := by
    intro t' w' h1 h2
    subst h1
    cases h2
    rfl
  apply key _ _ hlen
  apply (Fin.heq_fun_iff hlen).2
  intro i
  simp [wordOfList]

/-- Extension of a main-line word (`ext w ℓ = Fin.cons ℓ w`, newest first) appends the letter at the
end of the oldest-first list. -/
theorem condE_eq_ex_ofFn_ext {d t : ℕ} (w : Word d t) (ℓ : Letter d) :
    (List.ofFn (ext w ℓ)).reverse = (List.ofFn w).reverse ++ [ℓ] := by
  simp [ext, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ, List.reverse_cons]

/-- **CONDE-BRIDGE** (frozen statement `SCProbNodes.lean:129`, verbatim). -/
theorem condE_eq_ex {d : ℕ} (F : Fn d) (k t : ℕ) (w : Word d t) :
    condE F k t w = ex (unifK d) k (List.ofFn w).reverse (liftFn F) := by
  induction k generalizing t w with
  | zero =>
    rw [ex_zero', condE_eq_ex_liftFn_ofFn]
    rfl
  | succ k ih =>
    rw [ex_succ']
    simp only [condE, DeletionTree.avgL, ih, condE_eq_ex_ofFn_ext, unifK, Finset.mul_sum]

/-- The node theorem under the name requested by the proving workflow (same type, verbatim). -/
theorem condE_eq_ex_proof {d : ℕ} (F : Fn d) (k t : ℕ) (w : Word d t) :
    condE F k t w = ex (unifK d) k (List.ofFn w).reverse (liftFn F) :=
  condE_eq_ex F k t w

end CritFPTAS.SCProb.N
