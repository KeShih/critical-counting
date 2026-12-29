import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat.Sum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryLog
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Sqrt
import CriticalCounting.Walks.HardCore.Arith
import Mathlib.Data.Rat.Floor

/-! Binary rational brackets. Only the logarithm of the denominator
needed for the grid is expanded into unary. All formulas are total. -/
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
open CriticalCounting.Walks.HardCore.Arith

namespace FPTASBoth.Arithmetic

theorem floorNat : ComputableInPolyTime (fun q : ℚ => ⌊q⌋₊) encRat encNat := by
  refine (intBin_toNat.comp rat_floor).of_enc_eq ?_
  exact fun q => congrArg encNat (Int.floor_toNat q).symm

theorem ceilNat : ComputableInPolyTime (fun q : ℚ => ⌈q⌉₊) encRat encNat := by
  refine (intBin_toNat.comp (intBin_neg.comp (rat_floor.comp rat_neg))).of_enc_eq ?_
  intro q
  change encNat ⌈q⌉₊ = encNat (-⌊-q⌋).toNat
  rw [Int.floor_neg,neg_neg,Int.ceil_toNat]

theorem exponent : ComputableInPolyTime gridExp encRat encUnary :=
  binary_clog_two.comp (ceilNat.comp rat_inv)

theorem denominator :
    ComputableInPolyTime (fun q : ℚ => (2 : ℚ) ^ gridExp q) encRat encRat :=
  rat_pow' (ComputableInPolyTime.const 2) exponent

variable {X : Type} {e : X ↪ List Bool} {f t : X → ℚ}

theorem lower (hf : ComputableInPolyTime f e encRat)
    (ht : ComputableInPolyTime t e encRat) :
    ComputableInPolyTime (fun x => lowerSqrt (f x) (t x)) e encRat := by
  have hb := denominator.comp ht
  have hm := rat_mul' hf (rat_pow' hb (ComputableInPolyTime.const 2))
  exact rat_div' (rat_natCast.comp (binary_sqrt.comp (floorNat.comp hm))) hb

theorem round (hf : ComputableInPolyTime f e encRat)
    (ht : ComputableInPolyTime t e encRat) :
    ComputableInPolyTime (fun x => roundDown (f x) (t x)) e encRat := by
  have hb := denominator.comp ht
  exact rat_div' (rat_intCast.comp (rat_floor.comp (rat_mul' hf hb))) hb

theorem relativeTolerance (hf : ComputableInPolyTime f e encRat)
    (ht : ComputableInPolyTime t e encRat) :
    ComputableInPolyTime (fun x => t x / 2 * f x / (f x + 1)) e encRat :=
  rat_div' (rat_mul' (rat_div' ht (ComputableInPolyTime.const 2)) hf)
    (rat_add' hf (ComputableInPolyTime.const 1))

theorem lowerRelative (hf : ComputableInPolyTime f e encRat)
    (ht : ComputableInPolyTime t e encRat) :
    ComputableInPolyTime (fun x => lowerSqrt (f x) (t x / 2 * f x / (f x + 1))) e encRat :=
  lower hf (relativeTolerance hf ht)

#print axioms lower
#print axioms lowerRelative
end FPTASBoth.Arithmetic
