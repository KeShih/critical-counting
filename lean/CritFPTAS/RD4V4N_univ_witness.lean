import CritFPTAS.RD4V4Lib
import CritFPTAS.d6phi2N_ok_satisfiable

/-!
# Proof of node `univ_witness`, v4 (`RD4V4N_univ_witness`, sorry-free)

Source: ConvP.2 `cover.md:8`; `words.md:15–17` (end sentinels).  New proof (the v3 witness `RD4LN_univ_witness`
used a D record that v3 already holds): the run generator `GnRun` of `d6phi4Defs.lean:485`, whose v4
universe is the single end-sentinel run wall `[0, t]` (`univ4_GnRun`), which v3 cannot record
(`not_wf2_wallRun`).  `K` is `K0` of `d6phi2N_ok_satisfiable`, `d = 2`, `t = g`.  `UnivLocal`: the
wall's only mark is `0 ∈ [first − ℓ₀, last] = [0, t]`; it has no rows, so no incidence ids.
-/

namespace CritFPTAS.RD4V4

open Finset CritFPTAS.SC.Phi

/-- H4 (`cover.md:8`), on `univ4`, with a record v3 cannot record. -/
theorem univ_witness_proof : NUnivWitness := by
  obtain ⟨K, hK⟩ := SC.Phi.N2.ok_satisfiable
  have h6 : 6 ≤ K.g := hK.1.1
  have hg : 1 ≤ K.g := by omega
  have hd : (0 : ℕ) < 2 := by norm_num
  refine ⟨2, K.g, K, GnRun hd K.g (0, 0, 0), hK, le_rfl, ⟨?_, ?_⟩,
    ⟨wallRun hd K.g (0, 0, 0), mem_univ4_GnRun hg⟩,
    ⟨wallRun hd K.g (0, 0, 0), mem_univ4_GnRun hg, not_wf2_wallRun⟩⟩
  · intro I hI x hx
    rw [univ4_GnRun hg, mem_singleton] at hI
    subst hI
    simp [IRec.marks, wallRun] at hx
    subst hx
    simp [ell0]
  · intro I hI J _ _
    rw [univ4_GnRun hg, mem_singleton] at hI
    subst hI
    simp [IRec2.rids, wallRun]

end CritFPTAS.RD4V4
