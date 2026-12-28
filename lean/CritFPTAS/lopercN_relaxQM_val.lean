import CritFPTAS.LOPercLemmas

/-!
# loperc node M1f `relaxQM_val` (value of the relaxation mirror)

Frozen statement: `LOPercNodes.lean:527` (`CritFPTAS.LOPerc.relaxQM_val`, v1 sub-node of M1g;
skeleton sha256 `d8536ef442a378380abcddab6b7e60ac46d85bd814727564318dcc2c0d69f3d9`, equal to the
frozen copy in `frozen/loperc/`); design report
`formalization/reports/LOPERC-design.md` §4, §8.  `may_assume`: M1d `sepQM_val`, M1e `stepQM_val`,
taken below as explicit hypotheses `H_sepQM_val`, `H_stepQM_val` whose types are verbatim the frozen
statements (`LOPercNodes.lean:509, 521`), i.e. the types of the frozen constants (section variables
`{V : Type} [DecidableEq V] {d : ℕ}` made explicit as implicit binders).

Source: COMPUTABLE-SIMPLIFIED §3 Step 4 ("`lmoPercM_val`"); the relaxation loop of learner.md
Lemma 7 (`relaxQ`, `LOPercDefs.lean`) and its mirror `relaxQM` (`LOPercMirror.lean`).

## Proof

Induction on the budget `k`, generalizing the iterate `H`.  In both cases unfold one step of
`relaxQM` and `relaxQ` (their equation lemmas), peel the bind of the separation call by `val_bind`
(by `rw`, not `simp`, see report §13 M1b "R2, refined"), rewrite its value by the fourth conjunct of
`sepQM_val`, and split on `sepQ o t ε θ' H`.  On `none` both sides are `some H`; on `some a` at
budget `0` both are `none`; on `some a` at budget `k + 1` peel `nrm2M` (`nrm2M_val`, proved) and
`ltQ` (`ltQ_val`, `decide`), split on `0 < nrm2 o t a`, and in the positive branch rewrite the step
by `stepQM_val` and close by the induction hypothesis at the new iterate.

Reused: `CritFPTAS.LOPerc.nrm2M_val` (`LOPercLemmas.lean`), `CriticalCounting.Ising.Cost.TimeM.
val_bind`, `val_pure`, `ltQ_val` (`Ising/Cost/TimeM.lean`).

No hypothesis beyond the two `may_assume` frozen statements; no source input.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.LOPerc.N

open Matrix
open CritFPTAS.KLA
open CritFPTAS.LOPerc
open CriticalCounting.Ising.Cost
open CriticalCounting.Ising.Cost.TimeM

section Obj

variable {V : Type} [DecidableEq V] {d : ℕ}

/-- **[PROVED from M1d, M1e] M1f. Value of the relaxation mirror** (COMPUTABLE-SIMPLIFIED §3
Step 4: "`lmoPercM_val`"; induction on the budget, from M1d, M1e and `nrm2M_val`).  The conclusion
is verbatim the frozen statement `LOPercNodes.lean:527`; `H_sepQM_val`, `H_stepQM_val` are verbatim
the frozen statements M1d, M1e (`LOPercNodes.lean:509, 521`). -/
theorem relaxQM_val_proof
    (H_sepQM_val : ∀ {V : Type} [DecidableEq V] {d : ℕ} (o : ObjRepT V d) (t : ℕ) (ε θ' : ℚ)
      (H : Pt o t),
      (∀ j : ℕ, j ≤ t → ((gListM o t (fun j => vmat o j) H).val).getD j 0 = gq o t H j) ∧
        (∀ (Gj : Matrix (Fin o.r) (Fin o.r) ℚ) (Hj : Matrix (Fin (nH o)) (Fin (nH o)) ℚ)
          (i : Fin o.ent.length), (sqM o ε Gj Hj i).val =
            fun q q' => Gj q q' + (if (q : ℕ) = q' then ε else 0) - blk o Hj i q q') ∧
        (∀ Gt : Matrix (Fin o.r) (Fin o.r) ℚ,
          (valqM o Gt).val = ∑ p, o.e p * ∑ p', Gt p p' * o.e p') ∧
        (sepQM o t ε θ' (fun j => vmat o j) H).val = sepQ o t ε θ' H)
    (H_stepQM_val : ∀ {V : Type} [DecidableEq V] {d : ℕ} (o : ObjRepT V d) (t : ℕ) (ρ : ℚ)
      (Ng : ℕ) (H a : Pt o t),
      (stepQM o t ρ Ng H a).val = stepQ o t ρ Ng H a)
    (o : ObjRepT V d) (t : ℕ) (ε θ' ρ : ℚ) (Ng : ℕ) :
    ∀ (k : ℕ) (H : Pt o t),
      (relaxQM o t ε θ' ρ Ng (fun j => vmat o j) k H).val = relaxQ o t ε θ' ρ Ng k H := by
  intro k
  induction k with
  | zero =>
    intro H
    rw [relaxQM, relaxQ, val_bind, (H_sepQM_val o t ε θ' H).2.2.2]
    cases sepQ o t ε θ' H with
    | none => rfl
    | some a => rfl
  | succ k ih =>
    intro H
    rw [relaxQM, relaxQ, val_bind, (H_sepQM_val o t ε θ' H).2.2.2]
    cases sepQ o t ε θ' H with
    | none => rfl
    | some a =>
      dsimp only
      rw [val_bind, nrm2M_val, val_bind, ltQ_val]
      by_cases hp : 0 < nrm2 o t a
      · rw [if_pos hp, decide_eq_true hp, if_pos rfl, val_bind, H_stepQM_val]
        exact ih _
      · rw [if_neg hp, decide_eq_false hp]
        rfl

end Obj

end CritFPTAS.LOPerc.N
