import CritFPTAS.MSARunDefs

/-!
# RUN-M node V2 `schedM_val` (proof, assuming V1 `decKeyM_val`)

Frozen statement: `MSARunNodes.lean` (V2). Case split on `j < s₀`, `j = s₀`; `KLA.matM_val`;
the charged `take`/`drop`.
-/

set_option linter.unusedSectionVars false

namespace CritFPTAS.MSARun

open CriticalCounting.Ising.Cost
open CriticalCounting.Ising.Cost.TimeM
open CriticalCounting.Walks.Solve (readM readV tabM tabM_val readM_val)

variable {d : ℕ} {V : Type} [Fintype V] [DecidableEq V]

theorem takeM_val {α : Type} : ∀ (k : ℕ) (l : List α), (takeM k l).val = l.take k
  | 0, _ => rfl
  | _ + 1, [] => rfl
  | k + 1, a :: l => by
    simp only [takeM, val_bind, val_pure, takeM_val k l, List.take_succ_cons]

theorem dropM_val {α : Type} : ∀ (k : ℕ) (l : List α), (dropM k l).val = l.drop k
  | 0, _ => rfl
  | _ + 1, [] => rfl
  | k + 1, a :: l => by
    simp only [dropM, val_bind, dropM_val k l, List.drop_succ_cons]

theorem oneMatM_val (r : ℕ) : (oneMatM r).val = 1 := by
  funext i j
  simp only [oneMatM, tabM_val, val_bind, eqN, val_charge, Matrix.one_apply]
  by_cases h : i = j
  · simp [h]
  · have h' : i.val ≠ j.val := fun e => h (Fin.ext e)
    simp [h, h']

theorem smulMatM_val {r : ℕ} (σ : ℚ) (B : Matrix (Fin r) (Fin r) ℚ) :
    (smulMatM σ B).val = σ • B := by
  funext i j
  simp only [smulMatM, tabM_val, val_bind, readM_val, mulQ, val_charge, Matrix.smul_apply,
    smul_eq_mul]

theorem schedM_val_proof
    (H1 : ∀ (P : DirectedProblem V d) (rt : ℕ) (p : Option V) (cur : V) (o : TrialReport V d),
      keyOfL rt (decKeyM P rt p cur o).val = I4.decKey P rt p cur o)
    (ce : ℕ) (P : DirectedProblem V d) (rt kK : ℕ) (c : CPRepT V d) (s₀ : ℕ)
    (ℓs : Letter d) (useStep : Bool) (spec : BallView d rt × (Letter d → Bool) → Letter d → ℚ)
    (j : ℕ) (p : Option V) (cur : V) (ℓ : Letter d) (rest : List (TrialReport V d)) :
    (schedM ce P rt kK c s₀ ℓs useStep (fun k ℓ' => spec (keyOfL rt k) ℓ') j p cur ℓ rest).val =
      I4.sched P rt kK c s₀ ℓs useStep spec j p cur ℓ rest := by
  unfold schedM I4.sched
  by_cases h1 : j < s₀
  · simp only [ltN, val_bind, val_charge, decide_eq_true_eq, h1, ↓reduceIte, takeM_val,
      KLA.matM_val]
  · by_cases h2 : j = s₀
    · subst h2
      have hd : (rest.drop kK).getD 0 [] = (rest.drop kK).headD [] := by
        cases rest.drop kK <;> rfl
      cases useStep
      · simp only [ltN, eqN, val_bind, val_charge, decide_eq_true_eq, lt_self_iff_false,
          ↓reduceIte, dropM_val, getL, H1, hd, oneMatM_val, smulMatM_val, cond_false,
          Bool.false_eq_true, decide_true]
      · simp only [ltN, eqN, val_bind, val_charge, decide_eq_true_eq, lt_self_iff_false,
          ↓reduceIte, dropM_val, getL, H1, hd, takeM_val, KLA.matM_val, smulMatM_val, cond_true,
          decide_true]
    · simp only [ltN, eqN, val_bind, val_charge, decide_eq_true_eq, h1, h2, ↓reduceIte,
        oneMatM_val]

end CritFPTAS.MSARun
