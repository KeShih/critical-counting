import CritFPTAS.RD4LDefs

/-!
# Proof of node `req_witness` (`RD4LN_req_witness`, sorry-free)

Source: `packets.md:15`.
-/

namespace CritFPTAS.RD4L

open Finset CritFPTAS.AH

/-- H1: one-cluster request datum encoded by a nonempty string (`packets.md:15`). -/
theorem req_witness_proof : NReqWitness := by
  intro Cl _ c₀ t Qlen d j hQ cap auxOf
  let s₀ : ReqLab Qlen d := ⟨⟨1, Nat.lt_succ_of_le hQ⟩, fun _ => 0⟩
  refine ⟨⟨fun _ => some (j, 0),
    fun j' i' S => if j' = j ∧ i' = 0 ∧ S = {c₀} then some s₀ else none⟩,
    ⟨?_, ?_, ?_⟩, rfl, by simp⟩
  · intro c _
    rfl
  · intro j' i' S s hs
    dsimp only at hs
    split_ifs at hs
    cases hs
    exact le_rfl
  · intro j' i' S hS hne hnone
    rcases hne with ⟨c, hc⟩
    have hmem := hS hc
    simp only [ReqDatum.at, mem_filter, mem_singleton, Option.some.injEq, Prod.mk.injEq] at hmem
    have hEq : S = {c₀} := by
      refine subset_antisymm (fun x hx => ?_) (singleton_subset_iff.mpr (hmem.1 ▸ hc))
      have hmx := hS hx
      simp only [ReqDatum.at, mem_filter, mem_singleton] at hmx
      exact mem_singleton.mpr hmx.1
    dsimp only at hnone
    simp [hmem.2.1.symm, hmem.2.2.symm, hEq] at hnone

end CritFPTAS.RD4L
