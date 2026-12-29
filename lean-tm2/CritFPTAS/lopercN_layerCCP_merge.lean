import CritFPTAS.LOPercLemmas

/-!
# loperc node A1 `layerCCP_merge` (CCP is invariant under `merge`)

Frozen statement: `LOPercNodes.lean:61` (`CritFPTAS.LOPerc.layerCCP_merge`, v1); design report
`formalization/reports/LOPERC-design.md` §3–§4, §13.  `may_assume`: none.

Source: learner.md Lemma 2(e), "**`merge`** (equal keys: cores add) leaves every `Λ_j(M)`
unchanged"; COMPUTABLE-SIMPLIFIED §1.2 step 1, "CCP is invariant under `merge`, since duplicate
keys meet the same `M_κ`".

## Proof

`layerApply_merge`: for every `j`, `M` and every vector `z`, the layer map of `merge o` equals that
of `o`.  This is the layer step `hstep`/`hagg` of `LOT.ObjMerge.valT_merge`
(`LinOracleTBasic.lean`) with the arbitrary vector `z` in place of `agg j`: the step at row `p` is
a list sum over the entries of `g(κ, C) = Σ_q [time κ = j] C_{pq} • M_κ (z_q)`, additive in `C`
for fixed `κ` (`LOT.sum_fin_get`); regroup by the deduplicated keys (`LOT.list_sum_fiberwise`,
`List.sum_toFinset`) and use additivity (`LOT.map_list_sum_snd`).  Since `merge_r` is `rfl`, the
CCP bound `(1 + 1/(t+1))²` and the norm `Σ_p ‖z_p‖²` are unchanged.
-/

namespace CritFPTAS.LOPerc.N

open scoped RealInnerProductSpace

variable {V : Type} [DecidableEq V] {d : ℕ}

omit [DecidableEq V] in
/-- The layer map as a list sum over the entries (the `hstep` of `LOT.ObjMerge.valT_merge`, for an
arbitrary vector). -/
theorem layerApply_eq_list_sum (o : ObjRepT V d) (j : ℕ) {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (M : TKey V d → E →L[ℝ] E) (z : Fin o.r → E) (p : Fin o.r) :
    o.layerApply j M z p =
      (o.ent.map fun e => ∑ q, (if e.1.1 = j then ((e.2 p q : ℚ) : ℝ) else 0) •
        M e.1 (z q)).sum := by
  rw [← LOT.sum_fin_get o.ent (fun e => ∑ q, (if e.1.1 = j then ((e.2 p q : ℚ) : ℝ) else 0) •
        M e.1 (z q))]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun q _ => ?_
  simp only [ObjRepT.cores]
  split_ifs <;> simp

/-- **Merging leaves every layer map unchanged** (learner.md Lemma 2(e): "**`merge`** (equal keys:
cores add) leaves every `Λ_j(M)` unchanged"). -/
theorem layerApply_merge (o : ObjRepT V d) (j : ℕ) {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (M : TKey V d → E →L[ℝ] E) (z : Fin o.r → E) :
    (LOT.ObjMerge.merge o).layerApply j M z = o.layerApply j M z := by
  refine funext fun (p : Fin o.r) => ?_
  -- the layer step at row `p` as a function of one entry, additive in the core
  let step : TKey V d → Matrix (Fin o.r) (Fin o.r) ℚ →+ E :=
    fun κ =>
      { toFun := fun C => ∑ q, (if κ.1 = j then ((C p q : ℚ) : ℝ) else 0) • M κ (z q)
        map_zero' := by simp
        map_add' := fun C C' => by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun q _ => ?_
          split_ifs <;> simp [add_smul] }
  refine (layerApply_eq_list_sum (LOT.ObjMerge.merge o) j M z p).trans
    (Eq.trans ?_ (layerApply_eq_list_sum o j M z p).symm)
  let g : TKey V d × Matrix (Fin o.r) (Fin o.r) ℚ → E := fun e => step e.1 e.2
  show (((o.ent.map Prod.fst).dedup.map fun κ =>
      ((κ, ((o.ent.filter fun e => decide (e.1 = κ)).map Prod.snd).sum) :
        TKey V d × Matrix (Fin o.r) (Fin o.r) ℚ)).map g).sum = (o.ent.map g).sum
  have hd : ((o.ent.map Prod.fst).dedup).toFinset = (o.ent.map Prod.fst).toFinset := by
    ext x; simp [List.mem_dedup]
  rw [List.map_map, LOT.list_sum_fiberwise Prod.fst g o.ent,
    ← List.sum_toFinset _ (List.nodup_dedup _), hd]
  refine Finset.sum_congr rfl fun κ _ => ?_
  show step κ ((o.ent.filter fun e => decide (e.1 = κ)).map Prod.snd).sum = _
  rw [LOT.map_list_sum_snd (step κ)]
  congr 1
  refine List.map_congr_left fun e he => ?_
  have := (List.mem_filter.1 he).2
  simp only [decide_eq_true_eq] at this
  simp only [g, this]

/-- **[PROVED] A1. CCP is invariant under `merge`** (learner.md Lemma 2(e): "**`merge`** (equal
keys: cores add) leaves every `Λ_j(M)` unchanged"; COMPUTABLE-SIMPLIFIED §1.2 step 1: "CCP is
invariant under `merge`, since duplicate keys meet the same `M_κ`").  (Statement verbatim from
`LOPercNodes.lean:61`, `CritFPTAS.LOPerc.layerCCP_merge`.) -/
theorem layerCCP_merge_proof (o : ObjRepT V d) (t : ℕ) (h : o.LayerCCP t) :
    (LOT.ObjMerge.merge o).LayerCCP t := by
  intro j hj E _ _ M hM z
  rw [layerApply_merge o j M z]
  exact h j hj E M hM z

/-- The node under its frozen name (§13 convention: same name in namespace `CritFPTAS.LOPerc.N`). -/
theorem layerCCP_merge (o : ObjRepT V d) (t : ℕ) (h : o.LayerCCP t) :
    (LOT.ObjMerge.merge o).LayerCCP t :=
  layerCCP_merge_proof o t h

end CritFPTAS.LOPerc.N
