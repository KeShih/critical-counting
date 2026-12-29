import FPTASBoth.NatBits
import FPTASBoth.Wire
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat

open Turing Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
namespace FPTASBoth.Output

def digitBlock (b : Bool) : List Bool := [false,true,b]
def outputBits (q : ℚ) : List Bool :=
  digitBlock (decide (q < 0)) ++ q.num.natAbs.bits.flatMap digitBlock ++
  [true,true,false] ++ q.den.bits.flatMap digitBlock

theorem format (q : ℚ) : pack (CritFPTAS.outputEnc q) = outputBits q := by
  simp only [outputBits, CritFPTAS.outputEnc, binary_digits, pack, List.flatMap_append,
    List.flatMap_cons, List.flatMap_nil, List.flatMap_map, List.append_nil]
  rfl

theorem digitPoly : ComputableInPolyTime digitBlock encBool encBits := by
  exact bitsCons (const false) (bitsCons (const true) (of_eq (f := fun b => [b]) fun _ => rfl))

theorem digitsPoly :
    ComputableInPolyTime (fun n : ℕ => n.bits.flatMap digitBlock) encNat encBits := by
  obtain ⟨hf, hg⟩ := bits_encList_polyTime encBool
  have h₁ := hf.comp ComputableInPolyTime.natBits
  have h₂ := (hf.comp digitPoly).comp (ComputableInPolyTime.snd encNat encBool)
  exact hg.comp (flatMapWithInput (f := fun (_ : ℕ) => digitBlock) h₁ h₂)

/-- Write a normalized rational using the project's sign, binary magnitude,
    comma, and denominator, with each symbol encoded by three bits. -/
theorem outputPoly : ComputableInPolyTime (fun q : ℚ => pack (CritFPTAS.outputEnc q))
    encRat encBits := by
  have hs : ComputableInPolyTime (fun q : ℚ => decide (q < 0)) encRat encBool :=
    rat_lt' ComputableInPolyTime.id' (const 0)
  have hn := digitsPoly.comp (intBin_natAbs.comp rat_num)
  have hd := digitsPoly.comp rat_den
  have h : ComputableInPolyTime outputBits encRat encBits :=
    bitsAppend (bitsAppend (bitsAppend (digitPoly.comp hs) hn) (const [true,true,false])) hd
  simpa only [show (fun q : ℚ => pack (CritFPTAS.outputEnc q)) = outputBits from
    funext format] using h


theorem packed_output : ComputableInPolyTime (fun q : ℚ => q) encRat
    (packed CritFPTAS.outputEnc CritFPTAS.outputEnc_injective) :=
  outputPoly.of_enc_eq (fun _ => rfl)

#print axioms packed_output
end FPTASBoth.Output
