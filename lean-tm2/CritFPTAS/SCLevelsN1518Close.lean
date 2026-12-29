import CritFPTAS.SCLevelsN1518
import CritFPTAS.SCLevelsN1518N_n11_herbst_sep
import CritFPTAS.SCLevelsN1518N_n11_piece_tour
import CritFPTAS.SCLevelsN1518N_n11_tree_norm
import CritFPTAS.SCLevelsN1518N_n11_piece_tail
import CritFPTAS.SCLevelsN1518N_n14_prob

/-!
# SC-LEVELS F3a/F3b: the five open nodes discharged (2026-12-25, coordinator)

`OpenNodes d` (`SCLevelsN1518Defs.lean:1015`) from the five node proofs of agy run20 (checked against the
re-frozen statements of the review round, coordinator check `scratch/coord/LvnClose.lean`). Every target of
`SCLevelsN1518.lean` that takes `hO : OpenNodes d` is thereby unconditional in `hO`.
-/

namespace CritFPTAS.SCLevelsN1518

theorem openNodes_proof {d : ℕ} (hd : 2 ≤ d) : OpenNodes d :=
  ⟨N.n11_herbst_sep_proof hd, N.n11_piece_tour_proof, N.n11_tree_norm_proof hd,
    N.n11_piece_tail_proof hd, N.n14_prob_proof hd⟩

end CritFPTAS.SCLevelsN1518
