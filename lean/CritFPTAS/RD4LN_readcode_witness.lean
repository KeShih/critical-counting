import CritFPTAS.RD4LDefs

/-!
# Proof of node `readcode_witness` (`RD4LN_readcode_witness`, sorry-free)

Source: `shortening.md:145`; `SCPhi3Hid.lean:61`.
-/

namespace CritFPTAS.RD4L

open Finset CritFPTAS.SC.Phi

/-- H2: one read with one label at the issuer (`shortening.md:145`). -/
theorem readcode_witness_proof : NReadCodeWitness := by
  intro V _ _ G v d
  refine ⟨⟨0, ∅, fun _ _ => 0, {0}, fun _ => {0}, fun _ => 1, fun _ => v, fun _ => v⟩,
    ⟨0, mem_singleton_self 0⟩, ?_, ?_, ?_, ?_⟩
  · intro a _; exact le_rfl
  · intro a _ j _; simp
  · intro a _ z
    exact (card_filter_le _ _).trans (by simp)
  · intro z l
    refine (card_filter_le _ _).trans ?_
    simp
