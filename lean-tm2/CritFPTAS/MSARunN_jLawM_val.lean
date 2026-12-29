import CritFPTAS.MSARunDefs

/-!
# RUN-M node V3 `jLawM_val` (proof)

Frozen statement: `MSARunNodes.lean` (V3). Trial dispatch of `PublicTable.append` /
`I4.substTab` / `ContactAsm.ballReadQ`. The ball-law helpers are copies (renamed, `msarun_`) of
the private lemmas of `MSATabN_tabLawM_val.lean` (TM-LAW's proof).
-/

set_option linter.unusedSectionVars false

namespace CritFPTAS.MSARun

open CriticalCounting.Ising.Cost
open CriticalCounting.Ising.Cost.TimeM
open CriticalCounting.Walks.Cost (flatMapL flatMapL_val dedupL dedupL_val eqC eqC_val
  anyL anyL_val anyL_eqC_val)
open CritFPTAS.EngA (slotM_val memSM_val adjGM_val)
open CritFPTAS.MSATab (ballLM ballLawM listEqM ballStepM ballIterM dartRevM)

variable {d : ℕ} {V : Type} [Fintype V] [DecidableEq V]

private theorem msarun_listEqM_val (a T : List V) : (listEqM d a T).val = decide (a = T) := by
  induction a generalizing T with
  | nil => cases T <;> rfl
  | cons a as ih =>
    cases T with
    | nil => rfl
    | cons b bs =>
      simp only [listEqM, val_bind, val_pure, anyL_eqC_val, ih, List.mem_singleton]
      by_cases h1 : a = b <;> by_cases h2 : as = bs <;> simp [h1, h2]

private theorem msarun_dartRevM_val (P : DirectedProblem V d) (x : Option V × V) :
    (dartRevM P x).val = ContactAsm.dartRev P x := by
  rcases x with ⟨p, c⟩
  cases p with
  | none => rfl
  | some y =>
    simp only [dartRevM, ContactAsm.dartRev, val_bind, memSM_val, adjGM_val]
    by_cases hy : y ∈ P.S <;> by_cases ha : P.G.Adj c y <;> simp [hy, ha]

private theorem msarun_ballStepM_val (P : DirectedProblem V d) (L : List (Option V × V)) :
    (ballStepM P L).val = ContactAsm.ballStep P L := by
  simp only [ballStepM, ContactAsm.ballStep, val_bind, flatMapL_val, KEnum2.dartSuccM_val,
    msarun_dartRevM_val, val_pure, dedupL_val]
  congr 1; congr 1; funext x
  simp

private theorem msarun_ballIterM_val (P : DirectedProblem V d) :
    ∀ (k : ℕ) (L : List (Option V × V)), (ballIterM P k L).val = ContactAsm.ballIter P k L
  | 0, _ => rfl
  | k + 1, L => by
    simp only [ballIterM, ContactAsm.ballIter, val_bind, msarun_ballStepM_val]
    exact msarun_ballIterM_val P k _

private theorem msarun_ballLM_val (P : DirectedProblem V d) (r : ℕ) (p : Option V) (c : V) :
    (ballLM P r p c).val = ContactAsm.ballL P r p c := by
  simp only [ballLM, ContactAsm.ballL, val_bind, memSM_val]
  by_cases hc : c ∈ P.S
  · simp [hc, msarun_ballIterM_val]
  · simp [hc]

private theorem msarun_ballLawM_val (P : DirectedProblem V d) (r : ℕ)
    (i : Fin (ContactAsm.ballReadQ P r).k) (t : ℕ) (p : Option V) (c : V) (ℓ : Letter d)
    (T : List V) :
    (ballLawM P r p c T).val = (ContactAsm.ballReadQ P r).law i t p c ℓ T := by
  simp only [ballLawM, ContactAsm.ballReadQ, val_bind, msarun_ballLM_val, msarun_listEqM_val]
  by_cases h : T = ContactAsm.ballL P r p c
  · simp [h]
  · have h' : ¬ (ContactAsm.ballL P r p c = T) := fun e => h e.symm
    simp [h, h']

theorem jLawM_val_proof (P : DirectedProblem V d) (tabs : ℕ → PublicTable V d)
    (lawT : ℕ → Option V → V → Letter d → List V → TimeM ℚ)
    (hT : ∀ t' (i : Fin (tabs t').k) j q c ℓ T, (lawT i.val q c ℓ T).val = (tabs t').law i j q c ℓ T)
    (hk : ∀ t' t'', (tabs t').k = (tabs t'').k) (t tK Rb s₀ : ℕ) (ℓs : Letter d)
    (i : Fin ((tabs t).append ((I4.substTab (tabs tK) s₀ ℓs).append
      (ContactAsm.ballReadQ P Rb))).k) (j : ℕ) (q : Option V) (c : V) (ℓ : Letter d) (T : List V) :
    (jLawM P lawT (tabs t).k Rb s₀ ℓs i.val j q c ℓ T).val =
      ((tabs t).append ((I4.substTab (tabs tK) s₀ ℓs).append (ContactAsm.ballReadQ P Rb))).law
        i j q c ℓ T := by
  have hkk : (tabs tK).k = (tabs t).k := hk tK t
  refine Fin.addCases (fun i₁ => ?_) (fun i₂ => ?_) i
  · -- the unknown's trials
    show (jLawM P lawT (tabs t).k Rb s₀ ℓs i₁.val j q c ℓ T).val = _
    rw [PublicTable.append_law_castAdd]
    simp only [jLawM, ltN, val_bind, val_charge, decide_eq_true_eq, i₁.isLt, ↓reduceIte]
    exact hT t i₁ j q c ℓ T
  · rw [PublicTable.append_law_natAdd]
    refine Fin.addCases (fun i₃ => ?_) (fun i₄ => ?_) i₂
    · -- the known product's trials (letter substituted at `s₀`)
      have hlt : i₃.val < (tabs t).k := hkk ▸ i₃.isLt
      have hnlt : ¬ ((tabs t).k + i₃.val < (tabs t).k) := by omega
      show (jLawM P lawT (tabs t).k Rb s₀ ℓs ((tabs t).k + i₃.val) j q c ℓ T).val = _
      rw [PublicTable.append_law_castAdd]
      show _ = (tabs tK).law i₃ j q c (if j = s₀ then ℓs else ℓ) T
      by_cases hj : j = s₀
      · simp only [jLawM, ltN, subN, eqC, val_bind, val_charge, decide_eq_true_eq, hnlt, hlt,
          Nat.add_sub_cancel_left, hj, ↓reduceIte]
        exact hT tK i₃ s₀ q c ℓs T
      · simp only [jLawM, ltN, subN, eqC, val_bind, val_charge, decide_eq_true_eq, hnlt, hlt,
          Nat.add_sub_cancel_left, hj, ↓reduceIte]
        exact hT tK i₃ j q c ℓ T
    · -- the ball read
      have hnlt : ¬ ((tabs t).k + ((I4.substTab (tabs tK) s₀ ℓs).k + i₄.val) < (tabs t).k) := by
        omega
      have hnlt2 : ¬ ((I4.substTab (tabs tK) s₀ ℓs).k + i₄.val < (tabs t).k) := by
        show ¬ ((tabs tK).k + i₄.val < (tabs t).k)
        omega
      show (jLawM P lawT (tabs t).k Rb s₀ ℓs ((tabs t).k + ((I4.substTab (tabs tK) s₀ ℓs).k +
        i₄.val)) j q c ℓ T).val = _
      rw [PublicTable.append_law_natAdd]
      simp only [jLawM, ltN, subN, val_bind, val_charge, decide_eq_true_eq, hnlt, hnlt2,
        Nat.add_sub_cancel_left, ↓reduceIte]
      exact msarun_ballLawM_val P Rb i₄ j q c ℓ T

end CritFPTAS.MSARun
