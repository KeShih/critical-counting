import FPTASBoth.Wire
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List

/-! Framing a three-bit stream for a right-to-left scanner. Each completed triple
contributes exactly seven bits to the framed symbol list. -/

open Computability Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

namespace FPTASBoth.Chunks

def encSym : Γ' ↪ List Bool :=
  packed (fun c => [c]) List.singleton_injective

theorem length_sym (c : Γ') : (encSym c).length = 3 := by
  exact length_pack [c]

/-- First and second flags mean one and two bits have been consumed, respectively.
Only control states reached from `empty` must implement the three-bit protocol. -/
abbrev Shift := (Bool × Bool) × Bool × Bool
abbrev State := Shift × List Γ'

abbrev encShift : Shift ↪ List Bool :=
  encProd (encProd encBool encBool) (encProd encBool encBool)
abbrev encState : State ↪ List Bool := encProd encShift (encList encSym)

def empty : Shift := ((false,false), false,false)

def advance (p : Shift × Bool) : Shift :=
  if p.1.1.2 then empty
  else if p.1.1.1 then ((false,true),p.1.2.1,p.2)
  else ((true,false),p.2,false)

def emit (p : Shift × Bool) : Γ' := symbol p.1.2.1 p.1.2.2 p.2

def push (s : State) (b : Bool) : State :=
  (advance (s.1,b), if s.1.1.2 then emit (s.1,b) :: s.2 else s.2)

theorem push_three (a : Γ') (w : List Γ') :
    push (push (push (empty,w) (bits a).1) (bits a).2.1) (bits a).2.2 =
      (empty, a :: w) := by
  change (empty, symbol (bits a).1 (bits a).2.1 (bits a).2.2 :: w) = _
  rw [symbol_bits]

theorem push_pack (l w : List Γ') :
    (pack l).foldl push (empty,w) = (empty, l.reverse ++ w) := by
  induction l generalizing w with
  | nil => rfl
  | cons a l ih =>
    rw [pack_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, push_three, ih,
      List.reverse_cons, List.append_assoc]
    rfl

theorem length_shift (q : Shift) : (encShift q).length = 13 := by
  simp only [encShift, length_encProd, encBool_apply, List.length_singleton]

theorem push_growth (s : State) (b : Bool) :
    (encState (push s b)).length ≤ (encState s).length + 7 := by
  simp only [encState, length_encProd, push, encBool_apply, List.length_singleton]
  split
  · rw [encList_cons, List.length_append, length_delimit, length_sym]
    omega
  · omega

theorem push_poly :
    ComputableInPolyTime (fun p : State × Bool => push p.1 p.2)
      (encProd encState encBool) encState := by
  have hs := ComputableInPolyTime.fst encState encBool
  have hb := ComputableInPolyTime.snd encState encBool
  have hp := hs.fst'.prod hb
  have ha : ComputableInPolyTime advance (encProd encShift encBool) encShift := of_finite _
  have he : ComputableInPolyTime emit (encProd encShift encBool) encSym := of_finite _
  have hw := (ComputableInPolyTime.cons encSym).comp ((he.comp hp).prod hs.snd')
  exact (ha.comp hp).prod (ComputableInPolyTime.ite hs.fst'.fst'.snd' hw hs.snd')

theorem reverse_poly {α : Type} (e : α → List Γ') (he : Function.Injective e) :
    ComputableInPolyTime (fun x => (e x).reverse) (packed e he) (encList encSym) := by
  have hin : ComputableInPolyTime (fun x => pack (e x)) (packed e he) encBits :=
    of_eq (fun _ => rfl)
  have hf := foldl_of_bounded_growth (encA := encBool) (init := fun _ => (empty, []))
    (step := push) hin (const (empty, [])) push_poly push_growth
  refine hf.snd'.of_enc_eq ?_
  intro x
  rw [push_pack, List.append_nil]

#print axioms push_growth
#print axioms reverse_poly
end FPTASBoth.Chunks

