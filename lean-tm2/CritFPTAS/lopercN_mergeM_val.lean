import CritFPTAS.LOPercLemmas

/-!
# loperc node M1a `mergeM_val` (value of the merge mirror)

Frozen statement: `LOPercNodes.lean:491` (`CritFPTAS.LOPerc.mergeM_val`, v1 sub-node of M1);
design report `formalization/reports/LOPERC-design.md` §12.2, §13.  `may_assume`: none.

Source: LOPercNodes M1a docstring, "**Value of the merge mirror** (COMPUTABLE-SIMPLIFIED §3 Step 4:
"`lmoPercM_val`"; `mergeM` follows `LOT.ObjMerge.merge` operation by operation)".

## Proof

`mergeM ce o` returns `⟨o.r, es, o.f, o.e⟩`, so `r`, `f`, `e` agree with `LOT.ObjMerge.merge o`
definitionally.  For `ent`: the key list is `mapL (pure ∘ Prod.fst)`, whose value is
`o.ent.map Prod.fst` (`mapL_val`); `dedupL ce` has value `List.dedup` (`dedupL_val`); the outer
`mapL` has value `List.map` of the body values; in the body, `filterL (eqC ce · κ)` has value
`List.filter (decide (· = κ))` (`filterL_val`, `eqC_val`), and `sumCoresM` has value the list sum
of the cores (`mgv_sumCoresM_val`: two `tabM_val`, `sumL_val`, `readM_val`, then the entrywise
form of a list sum of matrices, `mgv_list_sum_snd_apply`).  After these rewrites both sides are
syntactically equal up to `fun a => a.1 = Prod.fst` (η), closed by `rfl` on the `ent` list (a
list of pairs, not the parameter record of report §9 R2).

## Reuse

`CriticalCounting.Ising.Cost.TimeM.{val_bind, val_pure, mapL_val, filterL_val, sumL_val}`
(`Ising/Cost/TimeM.lean`), `CriticalCounting.Walks.Cost.{dedupL_val, eqC_val}`
(`Walks/Cost/HCBase.lean`), `CriticalCounting.Walks.Solve.{tabM_val, readM_val}`
(`Walks/SolveCost.lean`), Mathlib `Pi.list_sum_apply`, `List.map_map`.  Helpers carry the prefix
`mgv_` (merge value) to avoid clashes with the parallel node files in `CritFPTAS.LOPerc.N`.
-/

namespace CritFPTAS.LOPerc.N

open CriticalCounting.Ising.Cost
open CriticalCounting.Ising.Cost.TimeM
open CriticalCounting.Walks.Solve (readM tabM readM_val tabM_val)
open CriticalCounting.Walks.Cost (eqC eqC_val dedupL dedupL_val)

variable {V : Type} [DecidableEq V] {d : ℕ}

/-- Entries of a list sum of matrix cores are the list sums of the entries (Mathlib's
`Pi.list_sum_apply`, twice; `erw` because `Matrix` carries its own additive instance, which is
defeq to the `Pi` one). -/
theorem mgv_list_sum_snd_apply {α : Type} {r : ℕ} (l : List (α × Matrix (Fin r) (Fin r) ℚ))
    (p q : Fin r) : (l.map Prod.snd).sum p q = (l.map fun e => e.2 p q).sum := by
  erw [Pi.list_sum_apply, Pi.list_sum_apply, List.map_map, List.map_map]
  rfl

omit [DecidableEq V] in
/-- **Value of `sumCoresM`**: the entrywise sum of the cores of a list of entries is the list sum
of the cores (the docstring of `sumCoresM`: "mirror of `List.sum ∘ map Prod.snd`"). -/
theorem mgv_sumCoresM_val {r : ℕ} (l : List (TKey V d × Matrix (Fin r) (Fin r) ℚ)) :
    (sumCoresM l).val = (l.map Prod.snd).sum := by
  unfold sumCoresM
  erw [tabM_val]
  funext p q
  erw [tabM_val]
  simp only [sumL_val, readM_val]
  exact (mgv_list_sum_snd_apply l p q).symm

/-- **[PROVED] (v1, sub-node of M1) M1a. Value of the merge mirror** (COMPUTABLE-SIMPLIFIED §3
Step 4: "`lmoPercM_val`"; `mergeM` follows `LOT.ObjMerge.merge` operation by operation).  Plan:
`mapL_val`, `dedupL_val`, `filterL_val` (`eqC` is `decide`), `sumL_val`, `tabM_val`. -/
theorem mergeM_val_proof (ce : ℕ) (o : ObjRepT V d) : (mergeM ce o).val = LOT.ObjMerge.merge o := by
  simp only [mergeM, val_bind, val_pure, mapL_val, dedupL_val, filterL_val, eqC_val,
    mgv_sumCoresM_val]
  rfl

/-- Alias under the frozen name (for the assembly file `lopercFinal.lean`:
`exact CritFPTAS.LOPerc.N.mergeM_val ce o`). -/
theorem mergeM_val (ce : ℕ) (o : ObjRepT V d) : (mergeM ce o).val = LOT.ObjMerge.merge o :=
  mergeM_val_proof ce o

end CritFPTAS.LOPerc.N
