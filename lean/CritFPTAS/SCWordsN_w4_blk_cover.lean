import CritFPTAS.SCWordsCat

/-!
# SC-WORDS node proof: W4-BLK-COVER (`w4_blk_cover`)

Frozen statement: `CritFPTAS/SCWordsNodes.lean:290`; source: `proof/words.md:43,45`.
Reused: `CritFPTAS.SC.Words.Cat.{catSites, catRel, catGraph, blkIdx, blkSites}`,
Mathlib `Finset.card_le_two`, `Nat.card_Ico`.
-/

namespace CritFPTAS.SC.Words

open Finset

/-- Every site of `catSites d m` has pivot coordinate `< m`. -/
private theorem catSites_fst_lt {d m : ℕ} {z : ℕ × ℕ} (hz : z ∈ Cat.catSites d m) : z.1 < m := by
  unfold Cat.catSites at hz
  rw [mem_union] at hz
  rcases hz with h | h
  · exact mem_range.mp (mem_product.mp h).1
  · split_ifs at h with hm
    · simp only [mem_insert, mem_singleton] at h
      rcases h with rfl | rfl <;> dsimp <;> omega
    · simp at h

/-- A directed edge of `catRel` keeps the pivot coordinate equal or increases it by `1`. -/
private theorem catRel_fst {d m : ℕ} {u v : ℕ × ℕ} (h : Cat.catRel d m u v) :
    v.1 = u.1 ∨ v.1 = u.1 + 1 := by
  rcases h with ⟨-, -, h1 | h2 | h3 | h4⟩
  · exact Or.inr h1.2.1
  · exact Or.inl h2.1
  · rcases h3 with ⟨hu1, rfl⟩
    exact Or.inl hu1.symm
  · rcases h4 with ⟨-, rfl⟩
    exact Or.inl rfl

/-- **W4-BLK-COVER** (`CritFPTAS/SCWordsNodes.lean:290`, `proof/words.md:43,45`). -/
theorem w4_blk_cover_proof {d m L : ℕ} (hL : 1 ≤ L) {z : ℕ × ℕ} (hz : z ∈ Cat.catSites d m) :
    ((Cat.blkIdx m L).filter (fun a => z ∈ Cat.blkSites d m L a)).card = L ∧
      ((Cat.blkIdx m L).filter (fun a => z ∉ Cat.blkSites d m L a ∧
        ∃ b ∈ Cat.blkSites d m L a, (Cat.catGraph d m).Adj z b)).card ≤ 2 := by
  have hz1 : z.1 < m := catSites_fst_lt hz
  constructor
  · have heq : (Cat.blkIdx m L).filter (fun a => z ∈ Cat.blkSites d m L a) = Ico z.1 (z.1 + L) := by
      ext a
      simp only [mem_filter, Cat.blkIdx, mem_range, Cat.blkSites, mem_Ico]
      constructor
      · rintro ⟨-, -, h1, h2⟩
        exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩
        exact ⟨by omega, hz, h1, h2⟩
    rw [heq, Nat.card_Ico]
    omega
  · have hsub : (Cat.blkIdx m L).filter (fun a => z ∉ Cat.blkSites d m L a ∧
        ∃ b ∈ Cat.blkSites d m L a, (Cat.catGraph d m).Adj z b) ⊆ {z.1 - 1, z.1 + L} := by
      intro a ha
      rw [mem_filter] at ha
      obtain ⟨-, hznot, b, hb, hadj⟩ := ha
      rw [Cat.blkSites, mem_filter] at hznot hb
      have hnot : ¬ (z.1 ≤ a ∧ a < z.1 + L) := fun h => hznot ⟨hz, h⟩
      obtain ⟨-, hb1, hb2⟩ := hb
      rw [Cat.catGraph, SimpleGraph.fromRel_adj] at hadj
      simp only [mem_insert, mem_singleton]
      rcases hadj.2 with hrel | hrel
      · rcases catRel_fst hrel with hfst | hfst <;> omega
      · rcases catRel_fst hrel with hfst | hfst <;> omega
    exact le_trans (card_le_card hsub) card_le_two

end CritFPTAS.SC.Words
