import CritFPTAS.SCWordsCat
import CritFPTAS.SCWordsLocal

/-!
# SC-WORDS node proof: CAT-P-LEAF (`catP_leaf`)

Frozen statement: `CritFPTAS/SCWordsNodes.lean:195`; source: `proof/words.md:36,47`.
Reused: `SCAn.Poisson.hc_flip`, `Cat.catLam_pos` (`SCWordsCat`), `yInc` (`SCWordsLocal`).
-/

namespace CritFPTAS.SC.Words

open Finset

/-- On `catGraph d m`, the unique neighbour of any leaf `x ∈ catSites d m` is its parent `(x.1, 0)`. -/
private theorem catGraph_adj_leaf {d m : ℕ} {x : ℕ × ℕ}
    (hx : x ∈ Cat.catSites d m) (hleaf : x.2 ≠ 0) (w : ℕ × ℕ) :
    (Cat.catGraph d m).Adj x w ↔ w = (x.1, 0) := by
  simp only [Cat.catGraph, SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨-, hrel | hrel⟩
    · exact absurd hrel.1 hleaf
    · rcases hrel with ⟨hw2, -, h1 | h2 | h3 | h4⟩
      · exact absurd h1.1 hleaf
      · exact Prod.ext h2.1.symm hw2
      · rcases h3 with ⟨hw1, rfl⟩
        exact Prod.ext hw1 hw2
      · rcases h4 with ⟨-, rfl⟩
        exact Prod.ext rfl hw2
  · rintro rfl
    refine ⟨fun heq => hleaf (congrArg Prod.snd heq), Or.inr ?_⟩
    simp only [Cat.catSites, mem_union, mem_product, mem_range] at hx
    rcases hx with ⟨hx1, hx2⟩ | hx
    · exact ⟨rfl, hx1, Or.inr (Or.inl ⟨rfl, Nat.pos_of_ne_zero hleaf, hx2⟩)⟩
    · split_ifs at hx with hm
      · simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact ⟨rfl, hm, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
        · exact ⟨rfl, by omega, Or.inr (Or.inr (Or.inr ⟨by omega, rfl⟩))⟩
      · simp at hx

/-- **CAT-P-LEAF** (`CritFPTAS/SCWordsNodes.lean:195`, `proof/words.md:36,47`). -/
theorem catP_leaf_proof {d m : ℕ} (hd : 2 ≤ d) {D : Finset (ℕ × ℕ)} {x : ℕ × ℕ}
    (hx : x ∈ Cat.catFree d m D) (hleaf : x.2 ≠ 0) (h : Cat.CatΩ d m D → ℝ) (I : Cat.CatΩ d m D) :
    h I - Cat.catP d m D x h I =
      yInc d (if (x.1, 0) ∈ I.1 then 1 else 0) (if x ∈ I.1 then 1 else 0) *
        (SCAn.Poisson.gExt (Cat.catGraph d m) h (I.1.erase x) -
          SCAn.Poisson.gExt (Cat.catGraph d m) h (insert x I.1)) := by
  have hflip := SCAn.Poisson.hc_flip (Cat.catGraph d m)
    (fun v _ => Cat.catLam_pos hd v) hx h I
  have hIns : insert x (I.1.erase x) = insert x I.1 := by
    ext y
    by_cases hy : y = x <;> simp [hy]
  have hxS : x ∈ Cat.catSites d m := (Finset.mem_sdiff.mp hx).1
  have hnbr : (∀ w ∈ I.1, ¬ (Cat.catGraph d m).Adj x w) ↔ (x.1, 0) ∉ I.1 := by
    simp only [catGraph_adj_leaf hxS hleaf]
    exact ⟨fun hn hmem => hn _ hmem rfl, fun hn w hw heq => hn (heq ▸ hw)⟩
  have hlam : Cat.catLam d x / (1 + Cat.catLam d x) = 1 / (d : ℝ) := by
    have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
    have hdm1 : (d : ℝ) - 1 ≠ 0 := by linarith
    have hd0 : (d : ℝ) ≠ 0 := by linarith
    simp only [Cat.catLam, if_neg hleaf]
    field_simp
    rw [sub_add_cancel, div_self hd0]
  have hD : SCAn.Poisson.hcD (Cat.catGraph d m) (Cat.catLam d) x I.1 =
      - yInc d (if (x.1, 0) ∈ I.1 then 1 else 0) (if x ∈ I.1 then 1 else 0) := by
    unfold SCAn.Poisson.hcD yInc
    rw [hlam]
    simp only [hnbr]
    by_cases hp : (x.1, 0) ∈ I.1 <;> by_cases hxI : x ∈ I.1 <;> simp [hp, hxI]
  change h I - SCAn.Poisson.condExp (SCAn.Poisson.hcWt (Cat.catGraph d m) (Cat.catFree d m D)
      (Cat.catLam d)) (SCAn.Poisson.hcAgree (Cat.catGraph d m) (Cat.catFree d m D)) x h I = _
  rw [hflip, hIns, hD]
  simp only [RCLike.ofReal_real_eq_id, id]
  ring

end CritFPTAS.SC.Words
