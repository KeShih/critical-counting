import CritFPTAS.LOPercLemmas

/-!
# loperc node S0 `size_merge_le` (merging costs polynomially)

Frozen statement: `LOPercNodes.lean:322` (`CritFPTAS.LOPerc.size_merge_le`, v1); design report
`formalization/reports/LOPERC-design.md` §3–§4, §13.  `may_assume`: none.

Source: LOPercNodes S0 docstring, "**Merging costs polynomially** (`merge` sums cores of equal
keys)"; COMPUTABLE-SIMPLIFIED §1.2 step 1 (`merge`), used by the size clause S4.

## Proof

Write `S = size o`.  `merge` keeps `r`, `f`, `e` (so their contributions to the size are those of
`o`, `≤ S`), has at most as many entries as `o` (`LOT.ObjMerge.merge_length_le`, `≤ S`), and its
keys are deduplicated keys of `o` (`List.mem_dedup`), so each key size is `≤ S`.  Entry `(p, q)` of
a merged core is the list sum of the `(p, q)` entries of the cores of one key
(`smg_matrix_list_sum_apply`); these are `≤ S` rationals of bit size `≤ S` each, so by clearing
denominators (`CriticalCounting.Walks.Cost.sizeQ_list_sum_le`, never iterated `sizeQ_add_le`) it has
bit size `≤ sumSz S S = 2S² + S + size S + 4`.  Hence each merged entry contributes
`≤ S + S·(S·sumSz S S)` and

  `size (merge o) ≤ 3S + S·(S + S·(S·sumSz S S)) ≤ (S + 2)^8`.

## Reuse

`CriticalCounting.Walks.Cost.sizeQ_list_sum_le` and `sumSz` (previous project, `HCLevelBase`,
reached through `klakitDefsLA`), `CriticalCounting.Ising.Cost.size_le_self`,
`LOT.ObjMerge.merge_length_le` (its proof term, for the deduplicated key list), `List.le_sum_of_mem`,
`Finset.single_le_sum`, `Finset.sum_le_card_nsmul`, `List.sum_le_card_nsmul`, `List.mem_dedup`,
`List.mem_of_mem_filter`, `List.length_filter_le`.  `smg_entry_le_size` and
`smg_core_entry_le_size` are adapted copies of the root lemmas `CritFPTAS.ObjRepT.entry_le_size` /
`ObjRepT.sizeQ_entry_le` (`IntegT4Contract.lean`), which are outside the import closure of
`CritFPTAS.LOPercLemmas` (the only import allowed for node files, report §13), as are
`LOT.r_le_size` / `LOT.length_le_size` (`LinOracleT.lean`).  All helpers carry the prefix `smg_`
(size of merge) to avoid clashes with the parallel node files in `CritFPTAS.LOPerc.N`.
-/

namespace CritFPTAS.LOPerc.N

open CriticalCounting.Ising.Cost
open CriticalCounting.Walks.Cost (sumSz sizeQ_list_sum_le)

variable {V : Type} [DecidableEq V] {d : ℕ}

/-- Entries of a list sum of matrices are the list sums of the entries. -/
theorem smg_matrix_list_sum_apply {r : ℕ} (l : List (Matrix (Fin r) (Fin r) ℚ)) (i j : Fin r) :
    l.sum i j = (l.map fun M => M i j).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.sum_cons, List.map_cons, Matrix.add_apply, ih]

omit [DecidableEq V] in
/-- One entry's contribution to the size is at most the size. -/
theorem smg_entry_le_size (o : ObjRepT V d) {e : TKey V d × Matrix (Fin o.r) (Fin o.r) ℚ}
    (he : e ∈ o.ent) : e.1.size + ∑ i, ∑ j, sizeQ (e.2 i j) ≤ o.size := by
  have h1 : e.1.size + ∑ i, ∑ j, sizeQ (e.2 i j) ≤
      (o.ent.map fun e => e.1.size + ∑ i, ∑ j, sizeQ (e.2 i j)).sum :=
    List.le_sum_of_mem (List.mem_map.2 ⟨e, he, rfl⟩)
  unfold ObjRepT.size
  omega

omit [DecidableEq V] in
/-- Every core entry of `o` has bit size at most the size. -/
theorem smg_core_entry_le_size (o : ObjRepT V d) {e : TKey V d × Matrix (Fin o.r) (Fin o.r) ℚ}
    (he : e ∈ o.ent) (i j : Fin o.r) : sizeQ (e.2 i j) ≤ o.size := by
  have h := smg_entry_le_size o he
  have h2 : sizeQ (e.2 i j) ≤ ∑ j', sizeQ (e.2 i j') :=
    Finset.single_le_sum (f := fun j' => sizeQ (e.2 i j')) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ j)
  have h3 : ∑ j', sizeQ (e.2 i j') ≤ ∑ i', ∑ j', sizeQ (e.2 i' j') :=
    Finset.single_le_sum (f := fun i' => ∑ j', sizeQ (e.2 i' j')) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i)
  omega

/-- A deduplicated key of `o` has size at most the size of `o`. -/
theorem smg_key_size_le (o : ObjRepT V d) {κ : TKey V d} (hκ : κ ∈ (o.ent.map Prod.fst).dedup) :
    κ.size ≤ o.size := by
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 (List.mem_dedup.1 hκ)
  have := smg_entry_le_size o he
  omega

/-- **A merged core entry has polynomial bit size** (clearing denominators). -/
theorem smg_core_le (o : ObjRepT V d) (κ : TKey V d) (i j : Fin o.r) :
    sizeQ (((o.ent.filter fun e => decide (e.1 = κ)).map Prod.snd).sum i j) ≤
      sumSz o.size o.size := by
  rw [smg_matrix_list_sum_apply]
  refine sizeQ_list_sum_le _ ?_ ?_
  · intro x hx
    obtain ⟨M, hM, rfl⟩ := List.mem_map.1 hx
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hM
    exact smg_core_entry_le_size o (List.mem_of_mem_filter he) i j
  · rw [List.length_map, List.length_map]
    have h1 : (o.ent.filter fun e => decide (e.1 = κ)).length ≤ o.ent.length :=
      List.length_filter_le _ _
    have h2 : o.ent.length ≤ o.size := by unfold ObjRepT.size; omega
    omega

/-- A double sum over `Fin r × Fin r` of terms `≤ B` is `≤ r·(r·B)`. -/
theorem smg_double_sum_le {r : ℕ} (g : Fin r → Fin r → ℕ) (B : ℕ) (h : ∀ i j, g i j ≤ B) :
    ∑ i, ∑ j, g i j ≤ r * (r * B) := by
  have h1 : ∀ i, ∑ j, g i j ≤ r * B := by
    intro i
    have := Finset.sum_le_card_nsmul (Finset.univ : Finset (Fin r)) (g i) B (fun j _ => h i j)
    rwa [Finset.card_univ, Fintype.card_fin, smul_eq_mul] at this
  have := Finset.sum_le_card_nsmul (Finset.univ : Finset (Fin r)) (fun i => ∑ j, g i j) (r * B)
    (fun i _ => h1 i)
  rwa [Finset.card_univ, Fintype.card_fin, smul_eq_mul] at this

/-- The explicit bound on the size of the merged objective. -/
theorem size_merge_le_bound (o : ObjRepT V d) :
    (LOT.ObjMerge.merge o).size ≤
      3 * o.size + o.size * (o.size + o.size * (o.size * sumSz o.size o.size)) := by
  have hr : o.r ≤ o.size := by unfold ObjRepT.size; omega
  have hm : o.ent.length ≤ o.size := by unfold ObjRepT.size; omega
  have hfe : ∑ i, (sizeQ (o.f i) + sizeQ (o.e i)) ≤ o.size := by unfold ObjRepT.size; omega
  have hl : ((o.ent.map Prod.fst).dedup).length ≤ o.size :=
    ((List.dedup_sublist _).length_le.trans (List.length_map _).le).trans hm
  -- each merged entry contributes at most `S + S·(S·sumSz S S)`
  have hent : ∀ κ ∈ (o.ent.map Prod.fst).dedup,
      κ.size + ∑ i : Fin o.r, ∑ j : Fin o.r,
          sizeQ (((o.ent.filter fun e => decide (e.1 = κ)).map Prod.snd).sum i j) ≤
        o.size + o.size * (o.size * sumSz o.size o.size) := by
    intro κ hκ
    have hk := smg_key_size_le o hκ
    have hc : ∑ i : Fin o.r, ∑ j : Fin o.r,
          sizeQ (((o.ent.filter fun e => decide (e.1 = κ)).map Prod.snd).sum i j) ≤
        o.r * (o.r * sumSz o.size o.size) :=
      smg_double_sum_le _ _ (smg_core_le o κ)
    have h1 : o.r * (o.r * sumSz o.size o.size) ≤ o.size * (o.size * sumSz o.size o.size) :=
      Nat.mul_le_mul hr (Nat.mul_le_mul_right _ hr)
    omega
  have hsum : (((o.ent.map Prod.fst).dedup).map fun κ => κ.size + ∑ i : Fin o.r, ∑ j : Fin o.r,
        sizeQ (((o.ent.filter fun e => decide (e.1 = κ)).map Prod.snd).sum i j)).sum ≤
      o.size * (o.size + o.size * (o.size * sumSz o.size o.size)) := by
    have h := List.sum_le_card_nsmul
      (((o.ent.map Prod.fst).dedup).map fun κ => κ.size + ∑ i : Fin o.r, ∑ j : Fin o.r,
        sizeQ (((o.ent.filter fun e => decide (e.1 = κ)).map Prod.snd).sum i j))
      (o.size + o.size * (o.size * sumSz o.size o.size)) (by
        intro x hx
        obtain ⟨κ, hκ, rfl⟩ := List.mem_map.1 hx
        exact hent κ hκ)
    rw [List.length_map, smul_eq_mul] at h
    exact h.trans (Nat.mul_le_mul_right _ hl)
  have heq : (LOT.ObjMerge.merge o).size = o.r + ((o.ent.map Prod.fst).dedup).length +
      (((o.ent.map Prod.fst).dedup).map fun κ => κ.size + ∑ i : Fin o.r, ∑ j : Fin o.r,
        sizeQ (((o.ent.filter fun e => decide (e.1 = κ)).map Prod.snd).sum i j)).sum +
      ∑ i, (sizeQ (o.f i) + sizeQ (o.e i)) := by
    show o.r + ((o.ent.map Prod.fst).dedup.map fun κ =>
        ((κ, ((o.ent.filter fun e => decide (e.1 = κ)).map Prod.snd).sum) :
          TKey V d × Matrix (Fin o.r) (Fin o.r) ℚ)).length +
      (((o.ent.map Prod.fst).dedup.map fun κ =>
        ((κ, ((o.ent.filter fun e => decide (e.1 = κ)).map Prod.snd).sum) :
          TKey V d × Matrix (Fin o.r) (Fin o.r) ℚ)).map
        fun e => e.1.size + ∑ i, ∑ j, sizeQ (e.2 i j)).sum +
      ∑ i, (sizeQ (o.f i) + sizeQ (o.e i)) = _
    rw [List.length_map, List.map_map]
    rfl
  rw [heq]
  omega

/-- The polynomial `3S + S(S + S(S·sumSz S S))` is at most `(S + 2)^8`. -/
theorem smg_poly_le (S : ℕ) :
    3 * S + S * (S + S * (S * sumSz S S)) ≤ (S + 2) ^ 8 := by
  have hs : Nat.size S ≤ S := size_le_self S
  have h1 : sumSz S S ≤ 2 * (S * S) + 2 * S + 4 := by unfold sumSz; omega
  have h2 : S * (S * sumSz S S) ≤ S * (S * (2 * (S * S) + 2 * S + 4)) :=
    Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h1)
  have h3 : S * (S + S * (S * sumSz S S)) ≤ S * (S + S * (S * (2 * (S * S) + 2 * S + 4))) :=
    Nat.mul_le_mul_left _ (Nat.add_le_add_left h2 _)
  have e1 : 3 * S + S * (S + S * (S * (2 * (S * S) + 2 * S + 4))) =
      2 * S ^ 5 + 2 * S ^ 4 + 4 * S ^ 3 + S ^ 2 + 3 * S := by ring
  have e2 : (S + 2) ^ 8 = S ^ 8 + 16 * S ^ 7 + 112 * S ^ 6 + 448 * S ^ 5 + 1120 * S ^ 4 +
      1792 * S ^ 3 + 1792 * S ^ 2 + 1024 * S + 256 := by ring
  omega

/-- **[PROVED] S0. Merging costs polynomially** (`merge` sums cores of equal keys).  (Statement
verbatim from `LOPercNodes.lean:322`, `CritFPTAS.LOPerc.size_merge_le`.) -/
theorem size_merge_le_proof :
    ∃ C : ℕ, ∀ (V : Type) [DecidableEq V] (o : ObjRepT V d),
      (LOT.ObjMerge.merge o).size ≤ (o.size + 2) ^ C := by
  refine ⟨8, fun V _ o => ?_⟩
  exact (size_merge_le_bound o).trans (smg_poly_le o.size)

/-- The node under its frozen name (§13 convention: same name in namespace `CritFPTAS.LOPerc.N`). -/
theorem size_merge_le :
    ∃ C : ℕ, ∀ (V : Type) [DecidableEq V] (o : ObjRepT V d),
      (LOT.ObjMerge.merge o).size ≤ (o.size + 2) ^ C :=
  size_merge_le_proof

end CritFPTAS.LOPerc.N
