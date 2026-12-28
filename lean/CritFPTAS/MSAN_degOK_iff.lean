import CritFPTAS.MSADefs

/-!
# MS-A node N6 `degOK_iff` (proof)

Frozen statement: `MSANodes.lean` (N6). The neighbour list `nblOf x v` is the duplicate-free
list of the neighbours of `v`, so its length is the degree `|{u : x.graph.Adj v u}|`.
-/

set_option linter.unusedSectionVars false

namespace CritFPTAS.MSA.N

open Finset
open CritFPTAS.MSA CritFPTAS.MSA.FPTASInputQ

theorem nblOf_length (x : FPTASInput) (v : Fin x.n) :
    (nblOf x v).length = (Finset.univ.filter (x.graph.Adj v)).card := by
  rw [← List.toFinset_card_of_nodup (nblOf_nodup x v)]
  congr 1
  ext u
  simp [List.mem_toFinset, nblOf_mem]

theorem degOK_iff (d : ℕ) (x : FPTASInput) : x.Admissible (d + 1) ↔ DegOK d x := by
  unfold FPTASInput.Admissible DegOK
  simp only [nblOf_length]

end CritFPTAS.MSA.N
