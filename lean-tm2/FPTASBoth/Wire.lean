import Mathlib.Computability.Encoding
import Mathlib.Computability.TuringMachine.Computable

/-! Three bits per external symbol and a Boolean subroutine on disjoint stacks. -/
open Computability Turing

namespace FPTASBoth

def bits : Γ' → Bool × Bool × Bool
  | .blank => (false, false, false)
  | .bit b => (false, true, b)
  | .bra => (true, false, false)
  | .ket => (true, false, true)
  | .comma => (true, true, false)

def symbol : Bool → Bool → Bool → Γ'
  | false, false, _ => .blank
  | false, true, b => .bit b
  | true, false, false => .bra
  | true, false, true => .ket
  | true, true, _ => .comma

def pack (l : List Γ') := l.flatMap fun a => [(bits a).1, (bits a).2.1, (bits a).2.2]

def unpack : List Bool → List Γ'
  | a :: b :: c :: l => symbol a b c :: unpack l
  | _ => []

@[simp] theorem symbol_bits (a : Γ') :
    symbol (bits a).1 (bits a).2.1 (bits a).2.2 = a := by cases a <;> rfl

@[simp] theorem pack_cons (a : Γ') (l : List Γ') :
    pack (a :: l) = (bits a).1 :: (bits a).2.1 :: (bits a).2.2 :: pack l := by
  rfl

@[simp] theorem pack_nil : pack [] = [] := rfl

theorem unpack_pack (l : List Γ') : unpack (pack l) = l := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [pack_cons, unpack, symbol_bits, ih]

theorem length_pack (l : List Γ') : (pack l).length = 3 * l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [pack_cons, List.length_cons, ih]; omega

def packed {α : Type} (e : α → List Γ') (he : Function.Injective e) : α ↪ List Bool :=
  ⟨pack ∘ e, (Function.LeftInverse.injective unpack_pack).comp he⟩

namespace Wire

abbrev K (T : FinTM2) := Bool ⊕ T.K
abbrev Γ (T : FinTM2) : K T → Type := Sum.rec (motive := fun _ => Type) (fun _ => Γ') T.Γ
abbrev L (T : FinTM2) := (Bool × Bool) ⊕ T.Λ
abbrev V (T : FinTM2) := T.σ × Option Γ' × Bool × Bool
abbrev Cells (T : FinTM2) := (k : K T) → List (Γ T k)
abbrev S (T : FinTM2) := TM2.Stmt (Γ T) (L T) (V T)
abbrev Conf (T : FinTM2) := TM2.Cfg (Γ T) (L T) (V T)

variable {T : FinTM2}
abbrev extPort (T : FinTM2) : K T := .inl false
abbrev tmpPort (T : FinTM2) : K T := .inl true
abbrev reading (T : FinTM2) : L T := .inl (false,false)
abbrev sending (T : FinTM2) : L T := .inl (false,true)
abbrev decoding (T : FinTM2) : L T := .inl (true,false)
abbrev writing (T : FinTM2) : L T := .inl (true,true)

def reset (T : FinTM2) (v : T.σ) : V T := (v, none, false, false)
def cells (T : FinTM2) (l r : List Γ') (u : ∀ i, List (T.Γ i)) : Cells T
  | .inl false => l
  | .inl true => r
  | .inr i => u i

def liftCode (T : FinTM2) : TM2.Stmt T.Γ T.Λ T.σ → S T
  | .push k f q => .push (.inr k) (fun v => f v.1) (liftCode T q)
  | .pop k f q => .pop (.inr k) (fun v a => reset T (f v.1 a)) (liftCode T q)
  | .peek k f q => .peek (.inr k) (fun v a => reset T (f v.1 a)) (liftCode T q)
  | .load f q => .load (fun v => reset T (f v.1)) (liftCode T q)
  | .branch f p q => .branch (fun v => f v.1) (liftCode T p) (liftCode T q)
  | .goto f => .goto (fun v => .inr (f v.1))
  | .halt => .goto (fun _ => decoding T)

def liftCfg (T : FinTM2) (c : TM2.Cfg T.Γ T.Λ T.σ) : Conf T :=
  ⟨some (c.l.elim (decoding T) Sum.inr), reset T c.var, cells T [] [] c.stk⟩

open Function

theorem update_work (T : FinTM2) (x y : List Γ') (u : ∀ i, List (T.Γ i))
    (k : T.K) (a : List (T.Γ k)) :
    update (cells T x y u) (.inr k) a = cells T x y (update u k a) := by
  funext i
  cases i with
  | inl b => rw [update_of_ne (by simp)]; cases b <;> rfl
  | inr j =>
    by_cases h : j = k
    · subst j; rw [update_self, cells, update_self]
    · rw [update_of_ne (by simpa using h), cells, cells, update_of_ne h]

theorem lift_stepAux (T : FinTM2) (p : TM2.Stmt T.Γ T.Λ T.σ)
    (v : T.σ) (u : ∀ i, List (T.Γ i)) :
    TM2.stepAux (liftCode T p) (reset T v) (cells T [] [] u) =
      liftCfg T (TM2.stepAux p v u) := by
  induction p generalizing v u with
  | push k f q ih =>
    erw [liftCode, TM2.stepAux, TM2.stepAux, update_work]; exact ih _ _
  | pop k f q ih =>
    erw [liftCode, TM2.stepAux, TM2.stepAux, update_work]; exact ih _ _
  | peek k f q ih =>
    rw [liftCode, TM2.stepAux, TM2.stepAux]; exact ih _ _
  | load f q ih =>
    rw [liftCode, TM2.stepAux, TM2.stepAux]; exact ih _ _
  | branch f p q hp hq =>
    rw [liftCode, TM2.stepAux, TM2.stepAux, hp, hq]
    change cond (f v) _ _ = _
    cases f v <;> rfl
  | goto => rfl
  | halt => rfl

end Wire
end FPTASBoth

