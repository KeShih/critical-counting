import CritFPTAS.Spec
import Mathlib.Data.Nat.Bits

open Computability
namespace FPTASBoth

private theorem positiveDigits (n : PosNum) : encodePosNum n = (n : ℕ).bits := by
  induction n with
  | one => rfl
  | bit0 k ih =>
    have hk : (k : ℕ) ≠ 0 := (PosNum.cast_pos k).ne'
    rw [encodePosNum, PosNum.cast_bit0, ← two_mul, Nat.bit0_bits _ hk, ih]
  | bit1 k ih =>
    rw [encodePosNum, PosNum.cast_bit1, ← two_mul, Nat.bit1_bits, ih]

theorem binary_digits (n : ℕ) : CritFPTAS.encNat n = n.bits.map Γ'.bit := by
  have hg (k : Num) : encodeNum k = (k : ℕ).bits := by
    cases k with
    | zero => rfl
    | pos m => exact positiveDigits m
  have h : encodeNat n = n.bits :=
    (hg (n : Num)).trans (congrArg Nat.bits (Num.to_of_nat n))
  change (encodeNat n).map Γ'.bit = _
  rw [h]

end FPTASBoth
