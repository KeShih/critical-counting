import CritFPTAS.CA1V2_P22K_A2_2b1_cx

/-!
# CA-1 v2, P22K-A2_2b1. Entry point for the forward injection

Target: `P22.K.A22.A2_2b1` (CA1V2_P22K_A2_2_Split.lean:75, frozen, sha256 `58a0e555…1388b`).

The proof is `a2_2b1_proof_cx` (CA1V2_P22K_A2_2b1_cx.lean:1472), built by the parallel Codex
track: `multi_forward` (standalone twins of the components, injective through
`W2.placed_canon_toFinset_injective`) from the value-level wall deletion `CX.WallOnly`, which is
`wallPath_of_script CX.wallMoves CX.wallGroup` (CA1V2_P22K_A2_2b1_cx_Moves.lean, `_cx_Group.lean`).
This module only fixes the name requested for integration; it adds no mathematics.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P22.K.A22

/-- **A2_2b1** (CA1V2_P22K_A2_2_Split.lean:75). -/
theorem a2_2b1_proof : A2_2b1 := a2_2b1_proof_cx

#print axioms a2_2b1_proof

end CritFPTAS.CA1V2J.P22.K.A22
end
