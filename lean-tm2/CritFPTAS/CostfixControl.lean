import CriticalCounting.Ising.Cost.TimeM

/-! Charged dependent control, MILESTONE-A-STATEMENT §4.3 C3. -/

namespace CritFPTAS.Costfix
open CriticalCounting.Ising.Cost CriticalCounting.Ising.Cost.TimeM

/-- Branch only on the tested bit. The continuations keep both alternatives lazy. -/
def checkedM {α : Type} (p : Prop) (test : TimeM Bool) (ok : test.val = true ↔ p)
    (yes : p → TimeM α) (no : Unit → TimeM α) : TimeM α := do
  let b ← certify test (P := fun b => b = true ↔ p) ok
  if h : b.val = true then yes (b.property.mp h) else no ()

/-- Proof-side elimination rule. No decision procedure for p occurs in checkedM. -/
theorem checkedM_eq {α : Type} (p : Prop) [Decidable p] (test : TimeM Bool)
    (ok : test.val = true ↔ p) (yes : p → TimeM α) (no : Unit → TimeM α) :
    checkedM p test ok yes no = (test >>= fun _ => dite p yes (fun _ => no ())) := by
  apply TimeM.ext <;> simp only [checkedM, val_bind, time_bind, time_certify, val_certify] <;>
    by_cases hp : p
  all_goals first | erw [dif_pos (ok.mpr hp), dif_pos hp] | erw [dif_neg (mt ok.mp hp), dif_neg hp]

end CritFPTAS.Costfix
