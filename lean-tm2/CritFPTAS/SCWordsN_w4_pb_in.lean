import CritFPTAS.SCWordsCat

/-!
# SC-WORDS node proof: W4-PB-IN (`w4_pb_in`)

Frozen statement: `CritFPTAS/SCWordsNodes.lean:246`; source: `proof/words.md:43`.
Reused: `CritFPTAS.SCAn.Poisson.{condExp_apply, mem_cls}`, `CritFPTAS.SC.Words.Cat.{catPB, blkAgree}`.
-/

namespace CritFPTAS.SC.Words

open Finset

/-- **W4-PB-IN** (`CritFPTAS/SCWordsNodes.lean:246`, `proof/words.md:43`). -/
theorem w4_pb_in_proof {d m : ℕ} {D : Finset (ℕ × ℕ)} (L a : ℕ) (f : Cat.CatΩ d m D → ℝ)
    (I J : Cat.CatΩ d m D) (z : ℕ × ℕ) (hIJ : I.1 \ J.1 ∪ J.1 \ I.1 = {z})
    (hz : z ∈ Cat.blkSites d m L a) :
    Cat.catPB d m D L a f I = Cat.catPB d m D L a f J := by
  have hagree : I.1 \ Cat.blkSites d m L a = J.1 \ Cat.blkSites d m L a := by
    ext x
    simp only [mem_sdiff]
    constructor
    · rintro ⟨hxI, hxB⟩
      refine ⟨?_, hxB⟩
      by_contra hxJ
      have hmem : x ∈ I.1 \ J.1 ∪ J.1 \ I.1 :=
        mem_union_left _ (mem_sdiff.mpr ⟨hxI, hxJ⟩)
      rw [hIJ, mem_singleton] at hmem
      exact hxB (hmem ▸ hz)
    · rintro ⟨hxJ, hxB⟩
      refine ⟨?_, hxB⟩
      by_contra hxI
      have hmem : x ∈ I.1 \ J.1 ∪ J.1 \ I.1 :=
        mem_union_right _ (mem_sdiff.mpr ⟨hxJ, hxI⟩)
      rw [hIJ, mem_singleton] at hmem
      exact hxB (hmem ▸ hz)
  have hcls :
      SCAn.Poisson.cls (Cat.blkAgree d m D L) a I = SCAn.Poisson.cls (Cat.blkAgree d m D L) a J := by
    ext K
    simp only [SCAn.Poisson.mem_cls, Cat.blkAgree, hagree]
  unfold Cat.catPB
  rw [SCAn.Poisson.condExp_apply, SCAn.Poisson.condExp_apply, hcls]

end CritFPTAS.SC.Words
