import CritFPTAS.MSARunDefs
import CritFPTAS.MSAN_coreM_val
import CritFPTAS.engaN_engAM_vals

namespace CritFPTAS.MSARun

open CriticalCounting.Ising.Cost CriticalCounting.Ising.Cost.TimeM
open CriticalCounting.Walks.Cost (countL_val)
open CriticalCounting.Walks.Solve (readV_val)
open MSA.FPTASInputQ
open MSA.N (memLM_val adjXM_val degOKM_val filter_mem_length)

variable {d : ℕ}

/-- The charged root test accepts the true neighbour lists (MSARunNodes.lean:241). -/
theorem nbOKM_facts_proof (x : FPTASInput) (hdeg : DegOK d x) (Tl : List (Fin x.n)) (u : Fin x.n)
    (hu : u ∈ Tl.toFinset) (hdir : (Tl.toFinset.filter (x.graph.Adj u)).card ≤ d) (hnd : Tl.Nodup) :
    (nbOKM d x (MSA.graphSpec x) Tl u).val = true ∧ NbFacts d x Tl u := by
  have h : NbFacts d x Tl u := ⟨hnd, hdeg, hu, hdir⟩
  exact ⟨(nbOKM_iff d x _ Tl u).mpr h, h⟩

end CritFPTAS.MSARun
