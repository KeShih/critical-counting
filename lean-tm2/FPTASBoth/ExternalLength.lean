import FPTASBoth.BitLength
import FPTASBoth.NatBits
import FPTASBoth.Wire

/-! The external hard-core output uses a sign and a comma. The internal
Boolean encoding used by the conversion machine has three bits per symbol. -/

open CriticalCounting.Ising.Cost Turing.MultiTapeTM

namespace FPTASBoth.BitLength

theorem external_nat (n : ℕ) : (CritFPTAS.encNat n).length = sizeN n := by
  rw [binary_digits, List.length_map, Nat.size_eq_bits_len, sizeN]

theorem external (q : ℚ) : (CritFPTAS.outputEnc q).length = sizeQ q + 2 := by
  simp only [CritFPTAS.outputEnc, List.length_append, List.length_singleton,
    external_nat, sizeN, sizeQ]
  omega

theorem packed_external (q : ℚ) :
    (pack (CritFPTAS.outputEnc q)).length = 3 * (sizeQ q + 2) := by
  rw [length_pack, external]

theorem output_conversion (q : ℚ) :
    (encRat q).length ≤ 2 * (CritFPTAS.outputEnc q).length ∧
    (pack (CritFPTAS.outputEnc q)).length + 3 ≤ 3 * (encRat q).length := by
  rw [packed_external, external]
  have := bounds q
  omega

theorem external_poly {E : Type*} {L : E → ℕ} {q : E → ℚ}
    (h : PolyBounded L (fun x => sizeQ (q x))) :
    PolyBounded L (fun x => (CritFPTAS.outputEnc (q x)).length) ∧
    PolyBounded L (fun x => (pack (CritFPTAS.outputEnc (q x))).length) := by
  simp only [packed_external, external]
  exact ⟨h.add (.const 2), (PolyBounded.const 3).mul (h.add (.const 2))⟩

end FPTASBoth.BitLength

