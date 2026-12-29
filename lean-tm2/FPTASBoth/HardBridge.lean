import FPTASBoth.Binary
import FPTASBoth.HardGraph
import FPTASBoth.Output
import FPTASBoth.Realize

/-! Input and output for an algorithm on the explicit edge list. The internal polynomial
time program must run on every raw tuple. Correctness of the expensive branch need only
hold on the inputs which pass the computable degree and precision check. -/

open CritFPTAS Turing Turing.MultiTapeTM
namespace FPTASBoth.HardInput

theorem toMachine {f : FPTASInput → ℚ}
    (h : Realize encData data encRat f) :
    ∃ M : TM2ComputableInPolyTime inputEnc outputEnc f, ∀ k, Finite (M.tm.Γ k) := by
  obtain ⟨p,hp,he⟩ := h
  have hf : ComputableInPolyTime f (packed inputEnc inputEnc_injective) encRat := by
    exact (hp.comp parsePoly).of_enc_eq fun x => congrArg encRat (he x).symm
  exact machine_of_packed (f := f) (Output.packed_output.comp hf)

theorem checked {d : ℕ} {f : FPTASInput → ℚ}
    (h : Realize encData (fun x : {x : FPTASInput // good d (data x) = true} => data x.val)
      encRat (fun x => f x.val))
    (hzero : ∀ x, good d (data x) ≠ true → f x = 0) :
    Realize encData data encRat f := by
  obtain ⟨p,hp,he⟩ := h
  refine ⟨_,ComputableInPolyTime.ite (goodPoly d) hp (ComputableInPolyTime.const 0),?_⟩
  intro x
  by_cases hx : good d (data x) = true
  · rw [if_pos hx]
    exact he ⟨x,hx⟩
  · rw [if_neg hx]
    exact (hzero x hx).symm

#print axioms toMachine
end FPTASBoth.HardInput
