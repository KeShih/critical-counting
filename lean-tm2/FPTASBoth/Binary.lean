import FPTASBoth.Poly
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.TM2.Reverse.Transfer

open Computability Turing Turing.MultiTapeTM

namespace FPTASBoth

/-- The machine uses finite alphabets even on its internal stacks. -/
theorem machine_of_packed {α β : Type} {ea : α → List Γ'} {eb : β → List Γ'}
    {ha : Function.Injective ea} {hb : Function.Injective eb} {f : α → β}
    (h : ComputableInPolyTime f (packed ea ha) (packed eb hb)) :
    ∃ T : TM2ComputableInPolyTime ea eb f, ∀ k, Finite (T.tm.Γ k) := by
  obtain ⟨M, hm⟩ := h.exists_tm2ComputableInPolyTime
  obtain ⟨p, hp⟩ := h.polyBounded_length.exists_polynomial
  change TM2ComputableInPolyTime (pack ∘ ea) (pack ∘ eb) f at M
  exact ⟨Wire.transfer M p hp, Wire.transfer_finite M p hp hm⟩

#print axioms machine_of_packed
end FPTASBoth
