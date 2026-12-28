import CritFPTAS.SCGreenDefs

/-!
# SC-GREEN node [IM-COUNT] `inter_desc_count` (leaf; node file of `sngreen`, report §11.5 row 7)

`(|l₁ ∩ l₂|)_k` equals the number of ordered `k`-tuples of distinct common vertices; the frozen
statement (`SCGreenNodes.lean`, v2) asks for `≤`, proved here from the equality
`inter_desc_count_eq`.

Proof: the tuples counted are exactly the embeddings `Fin k ↪ S` with
`S = l₁.toFinset ∩ l₂.toFinset` (the explicit equivalence `inter_desc_count_equiv`), and
`interCard l₁ l₂ = #S` by definition. Reuse (Mathlib): `Fintype.card_embedding_eq`
(`Data/Fintype/CardEmbedding`), `Fintype.card_subtype`, `Fintype.card_congr`, `Finset.sum_boole`.

`inter_desc_count_proof` is the same theorem under the name requested by the workflow task.
-/

set_option linter.unusedSectionVars false

namespace CritFPTAS
namespace SCGreen

open Finset Walks SimpleGraph DeletionTree

section

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}

/-- Injective `k`-tuples with values in `S` are the embeddings `Fin k ↪ S`. -/
def inter_desc_count_equiv (S : Finset V) (k : ℕ) :
    {ys : Fin k → V // Function.Injective ys ∧ ∀ i, ys i ∈ S} ≃ (Fin k ↪ S) where
  toFun ys := ⟨fun i => ⟨ys.1 i, ys.2.2 i⟩, fun _ _ h => ys.2.1 (congrArg Subtype.val h)⟩
  invFun f := ⟨fun i => (f i).1, fun _ _ h => f.injective (Subtype.ext h), fun i => (f i).2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The number of injective `k`-tuples with values in `S` is `(#S)_k`. -/
theorem inter_desc_count_card (S : Finset V) (k : ℕ) :
    (Finset.univ.filter (fun ys : Fin k → V => Function.Injective ys ∧ ∀ i, ys i ∈ S)).card =
      S.card.descFactorial k := by
  classical
  rw [← Fintype.card_subtype, Fintype.card_congr (inter_desc_count_equiv S k),
    Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_coe]

open Classical in
/-- **[IM-COUNT], equality form.** -/
theorem inter_desc_count_eq (l₁ l₂ : List V) (k : ℕ) :
    ((interCard l₁ l₂).descFactorial k : ℝ) =
      ∑ ys : Fin k → V,
        (if Function.Injective ys ∧ ∀ i, ys i ∈ l₁ ∧ ys i ∈ l₂ then (1 : ℝ) else 0) := by
  rw [Finset.sum_boole]
  congr 1
  rw [interCard, ← inter_desc_count_card (l₁.toFinset ∩ l₂.toFinset) k]
  congr 1
  refine Finset.filter_congr fun ys _ => ?_
  simp only [Finset.mem_inter, List.mem_toFinset]

open Classical in
/-- **[IM-COUNT]** `(|l₁ ∩ l₂|)_k` is the number of ordered `k`-tuples of distinct common vertices
(clocks.md line 12: "For the `k`-th factorial moment sum over ordered `k`-tuples of distinct visited
vertices"). -/
theorem inter_desc_count (l₁ l₂ : List V) (k : ℕ) :
    ((interCard l₁ l₂).descFactorial k : ℝ) ≤
      ∑ ys : Fin k → V,
        (if Function.Injective ys ∧ ∀ i, ys i ∈ l₁ ∧ ys i ∈ l₂ then (1 : ℝ) else 0) :=
  (inter_desc_count_eq l₁ l₂ k).le

open Classical in
/-- `inter_desc_count` under the name requested by the workflow task (same frozen type). -/
theorem inter_desc_count_proof (l₁ l₂ : List V) (k : ℕ) :
    ((interCard l₁ l₂).descFactorial k : ℝ) ≤
      ∑ ys : Fin k → V,
        (if Function.Injective ys ∧ ∀ i, ys i ∈ l₁ ∧ ys i ∈ l₂ then (1 : ℝ) else 0) :=
  inter_desc_count l₁ l₂ k

end

end SCGreen
end CritFPTAS
