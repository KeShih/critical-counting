import CritFPTAS.CA1V2_P22K_FacReplay_cx

/-!
# CA-1 v2, P22K-A1_2. `FacReplay`, proved (p22k-FacReplay)

Status report: `scratch/p7k-status/P22-FacReplay.md`.
Target: `FacReplay` (CA1V2_P22K_A1_2_Factors.lean:49, frozen, sha256 bea76b5d…c3f6 unchanged).

The proof is the parallel agent's closed theorem `facReplay_proof_cx`
(CA1V2_P22K_FacReplay_cx.lean, audited at sha256 335a751d…c10a): a lock-step of the two genuine
local replays with the tables pulled back by `P3.Cut.pull k`, rotation of the side-permutation
average, and locality of the part tables through P7/P21. Audit: the type is exactly the frozen
`FacReplay` (no hypothesis), `#print axioms` gives the three standard axioms, the source rebuilds
from scratch, and it contains no `sorry`, `admit`, `native_decide`, `axiom`, `opaque`,
`implemented_by` or `unsafe`.

An independent partial route, not needed for the piece, is in
`CA1V2_P22K_FacReplay_{Defs,Outer,Step,Lock}.lean` (all proved, standard axioms):
`facReplay_of_core : ReplayCore → SidesCore → FacReplay` and the lock-step `lockStep`.
-/

namespace CritFPTAS.CA1V2J.P22.K.A1.P2

/-- **FacReplay**, proved (the replay factor of the twin split). -/
theorem facReplay_proof : FacReplay := facReplay_proof_cx

#print axioms facReplay_proof

end CritFPTAS.CA1V2J.P22.K.A1.P2
