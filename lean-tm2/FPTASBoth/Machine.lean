import FPTASBoth.Wire
import Mathlib.Data.Fintype.Sum

/-! The external stack and a reverse buffer surround an arbitrary Boolean TM2 routine. -/

open Computability Turing
namespace FPTASBoth.Wire

abbrev B := TM2ComputableAux Bool Bool
variable (b : B)

def readSym (T : FinTM2) (v : V T) (a : Option Γ') : V T := (v.1, a, false, false)
def hasSym (T : FinTM2) (v : V T) := v.2.1.isSome
def first (T : FinTM2) (v : V T) := (bits (v.2.1.getD .blank)).1
def second (T : FinTM2) (v : V T) := (bits (v.2.1.getD .blank)).2.1
def third (T : FinTM2) (v : V T) := (bits (v.2.1.getD .blank)).2.2
def back (T : FinTM2) (l : L T) : S T :=
  .load (fun v => reset T v.1) (.goto (fun _ => l))

def readInput (T : FinTM2) : S T :=
  .pop (extPort T) (readSym T)
    (.branch (hasSym T)
      (.push (tmpPort T) (fun v => Γ'.bit (first T v))
        (.push (tmpPort T) (fun v => Γ'.bit (second T v))
          (.push (tmpPort T) (fun v => Γ'.bit (third T v))
            (back T (reading T)))))
      (back T (sending T)))

def sendInput : S b.tm :=
  .pop (tmpPort b.tm) (readSym b.tm)
    (.branch (hasSym b.tm)
      (.push (.inr b.tm.k₀)
        (fun v => b.inputAlphabet.symm (sectionΓ'Bool (v.2.1.getD .blank)))
        (back b.tm (sending b.tm)))
      (back b.tm (.inr b.tm.main)))

def readBit (v : V b.tm) (a : Option (b.tm.Γ b.tm.k₁)) : V b.tm :=
  (v.1, a.map (fun z => Γ'.bit (b.outputAlphabet z)), false, false)

def nextBit (v : V b.tm) (a : Option (b.tm.Γ b.tm.k₁)) : V b.tm :=
  (v.1, v.2.1, v.2.2.2, (a.map b.outputAlphabet).getD false)

def decodeOutput : S b.tm :=
  .pop (.inr b.tm.k₁) (readBit b)
    (.branch (hasSym b.tm)
      (.pop (.inr b.tm.k₁) (nextBit b)
        (.pop (.inr b.tm.k₁) (nextBit b)
          (.push (tmpPort b.tm)
            (fun v => symbol (sectionΓ'Bool (v.2.1.getD .blank)) v.2.2.1 v.2.2.2)
            (back b.tm (decoding b.tm)))))
      (back b.tm (writing b.tm)))

def writeOutput (T : FinTM2) : S T :=
  .pop (tmpPort T) (readSym T)
    (.branch (hasSym T)
      (.push (extPort T) (fun v => v.2.1.getD .blank) (back T (writing T)))
      (.load (fun v => reset T v.1) .halt))

def code : L b.tm → S b.tm
  | .inl (false,false) => readInput b.tm
  | .inl (false,true) => sendInput b
  | .inl (true,false) => decodeOutput b
  | .inl (true,true) => writeOutput b.tm
  | .inr i => liftCode b.tm (b.tm.m i)

def machine : FinTM2 :=
  letI := b.tm.kFin
  letI := b.tm.ΛFin
  letI := b.tm.σFin
  { K := K b.tm
    k₀ := extPort b.tm
    k₁ := extPort b.tm
    Γ := Γ b.tm
    Λ := L b.tm
    main := reading b.tm
    σ := V b.tm
    initialState := reset b.tm b.tm.initialState
    m := code b }

theorem finite (h : ∀ k, Finite (b.tm.Γ k)) : ∀ j, Finite ((machine b).Γ j) := by
  change ∀ j : K b.tm, Finite (Γ b.tm j)
  rintro (j|k)
  · exact inferInstanceAs (Finite Γ')
  · exact h k

def run {T : FinTM2} (p : T.Λ → TM2.Stmt T.Γ T.Λ T.σ)
    (n : ℕ) (c : TM2.Cfg T.Γ T.Λ T.σ) :=
  (flip bind (TM2.step p))^[n] (some c)

def go (n : ℕ) (c : Conf b.tm) :=
  (flip bind (TM2.step (code b)))^[n] (some c)

theorem more {n m : ℕ} {c d e : Conf b.tm}
    (h : go b n c = some d) (g : go b m d = some e) :
    go b (m+n) c = some e := by
  unfold go at *
  rw [Function.iterate_add_apply, h, g]

theorem tick {n : ℕ} {c d e : Conf b.tm}
    (h : TM2.step (code b) c = some d) (g : go b n d = some e) :
    go b (n+1) c = some e := by
  unfold go at *
  rw [Function.iterate_succ_apply]
  change (flip bind (TM2.step (code b)))^[n] (TM2.step (code b) c) = _
  rw [h, g]

theorem simulate (n : ℕ) (c d : TM2.Cfg b.tm.Γ b.tm.Λ b.tm.σ)
    (h : run (T := b.tm) b.tm.m n c = some d) :
    go b n (liftCfg b.tm c) = some (liftCfg b.tm d) := by
  induction n generalizing c with
  | zero =>
    have he : c = d := Option.some.inj h
    subst d
    rfl
  | succ n ih =>
    rcases c with ⟨_|l,v,u⟩
    · unfold run at h
      rw [Function.iterate_succ_apply] at h
      change (flip bind (TM2.step b.tm.m))^[n] none = some d at h
      rw [Function.iterate_fixed (show flip bind (TM2.step b.tm.m) none = none from rfl)] at h
      contradiction
    · unfold run at h
      rw [Function.iterate_succ_apply] at h
      refine tick b (d := liftCfg b.tm (TM2.stepAux (b.tm.m l) v u)) ?_ (ih _ h)
      exact congrArg some (lift_stepAux b.tm (b.tm.m l) v u)

end FPTASBoth.Wire

