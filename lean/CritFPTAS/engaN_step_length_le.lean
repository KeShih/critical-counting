import CritFPTAS.engaDefsEng

/-!
# enga node `step_length_le` (Node E-LEN: records per cut)

Frozen statement: `lean/CritFPTAS/EngANodes.lean`, theorem `CritFPTAS.EngA.step_length_le` (v1);
its type is `P_step_length_le` (`engaDefsEng.lean`). Proved here as `N.step_length_le`, with no
assumed node. Proved by the planner in round 1.

Source (contact.md §5.9): "Engine A: at most `s` cuts × `|darts|·|Ξ|` states × …".

## Proof

`step` is a `flatMap` of `herdPool` over `groupK` of the candidates. `groupK` has one group per
distinct key (`(l.map Prod.fst).dedup`), so at most `|U|` groups (`List.Nodup.length_le_card`). A
pool keeps the indices of `finRange N` that occur in the herded list `idx`, a duplicate-free sublist
of `idx` up to permutation (`List.Nodup.subperm`), and `idx` has length `≤ M` (`herd_length_le`).

## Reuse

`CriticalCounting.Walks.herd_length_le`; Mathlib `List.Nodup.subperm`, `List.Subperm.length_le`,
`List.Nodup.length_le_card`, `List.nodup_dedup`, `List.Nodup.filter`, `List.nodup_finRange`.
-/

namespace CritFPTAS.EngA.N

open CritFPTAS.EngA

private theorem step_length_le_pool {U X : Type} [DecidableEq U] [DecidableEq X]
    (I : Inst U X) (M r : ℕ) (u : U) (cs : List (Cand X)) :
    (herdPool I M r u cs).length ≤ M := by
  cases cs with
  | nil => simp [herdPool]
  | cons c0 cs =>
    simp only [herdPool, List.length_map]
    set idx := CriticalCounting.Walks.herd M _ _
    have hsub : ((List.finRange (c0 :: cs).length).filter fun i => decide (i ∈ idx)) ⊆ idx := by
      intro i hi
      simpa using (List.mem_filter.1 hi).2
    have hnd : ((List.finRange (c0 :: cs).length).filter fun i => decide (i ∈ idx)).Nodup :=
      (List.nodup_finRange _).filter _
    exact ((hnd.subperm hsub).length_le).trans (CriticalCounting.Walks.herd_length_le _ _ _)

/-- **Node E-LEN.** -/
theorem step_length_le : P_step_length_le := by
  intro U X _ _ _ I M j r recs
  unfold step
  rw [List.length_flatMap]
  set G := CriticalCounting.Walks.HardCore.Sample.groupK (recs.flatMap (extend I j))
  have h1 : ∀ g ∈ G, (herdPool I M r g.1 g.2).length ≤ M := fun g _ =>
    step_length_le_pool I M r g.1 g.2
  have h2 : (G.map fun g => (herdPool I M r g.1 g.2).length).sum ≤ G.length * M := by
    have := List.sum_le_card_nsmul (G.map fun g => (herdPool I M r g.1 g.2).length) M
      (by intro x hx; obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hx; exact h1 g hg)
    simpa using this
  have h3 : G.length ≤ Fintype.card U := by
    have hG : G.length = ((recs.flatMap (extend I j)).map Prod.fst).dedup.length := by
      simp [G, CriticalCounting.Walks.HardCore.Sample.groupK]
    rw [hG]
    exact (List.nodup_dedup _).length_le_card
  exact h2.trans (Nat.mul_le_mul_right _ h3)

end CritFPTAS.EngA.N
