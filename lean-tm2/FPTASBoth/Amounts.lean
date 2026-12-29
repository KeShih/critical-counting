import FPTASBoth.Realize
import FPTASBoth.BitLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary

/-! Bounds for a polynomial computation on the image of an environment. -/
open Turing.MultiTapeTM CriticalCounting.Ising.Cost
namespace FPTASBoth.Realize
variable {E A B : Type} {e : A ↪ List Bool} {b : B ↪ List Bool} {r : E → A}

theorem amount {f : E → B} (h : Realize e r b f) :
    PolyBounded (fun x => (e (r x)).length) (fun x => (b (f x)).length) := by
  obtain ⟨p,hp,he⟩ := h
  obtain ⟨c,d,hc⟩ := hp.polyBounded_length.exists_le
  apply PolyBounded.of_forall_le c d
  intro x
  simpa only [he] using hc (r x)

theorem unaryAmount {f : E → ℕ} (h : Realize e r encUnary f) :
    PolyBounded (fun x => (e (r x)).length) f := by
  simpa only [encUnary_apply,List.length_replicate] using h.amount

theorem binaryAmount {f : E → ℕ} (h : Realize e r encNat f) :
    PolyBounded (fun x => (e (r x)).length) (fun x => Nat.size (f x)) := by
  simpa only [BitLength.binary,sizeN] using h.amount

theorem ratAmount {f : E → ℚ} (h : Realize e r encRat f) :
    PolyBounded (fun x => (e (r x)).length) (fun x => sizeQ (f x)) :=
  h.amount.mono fun x => (Nat.le_add_right _ 3).trans (BitLength.bounds _).1

theorem extend {C D : Type} {c : C ↪ List Bool} {f : E → B}
    (h : Realize e r b f) (π : D → E) (s : D → C) :
    Realize (encProd e c) (fun z => (r (π z),s z)) b (fun z => f (π z)) := by
  obtain ⟨p,hp,he⟩ := h
  exact ⟨_,hp.comp (ComputableInPolyTime.fst e c),fun z => he (π z)⟩

end FPTASBoth.Realize
