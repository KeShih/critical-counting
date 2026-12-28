import CritFPTAS.klakitDefsEnum

/-!
# K-ENUM node `length_pastTypesL_le` (obligation `klakit`, round 1)

Frozen statement: `lean/CritFPTAS/KEnumNodes.lean:45` (`CritFPTAS.KEnum.length_pastTypesL_le`,
v1 shared helper, `section Darts`), docstring there:

> Past types per vertex (cf. `qEff d = 1 + (d + 2)·|Letter d|`, AlgTSpec): the listed darts into
> `a` are at most `d + 2` (`dartsQ_nodup`, `dartsQ_subset`, `LOT.mem_darts`, `GS_degree_le`), so at
> most `qEff d` effective past types are listed.

Design log: `formalization/reports/KLA-design.md` §12.6 (row 26) and §12.10 (prover log).
No `may_assume`.  This file defines no computation (proof-only node).

Proof: `|pastTypesL Ls Ds a| = 1 + |Ls|·|Ds.filter (·.2 = a)|` (induction on `Ds`); the filtered
canonical dart list is duplicate-free (`dartsQ_nodup`) and lies, by `dartsQ_subset` and
`LOT.mem_darts`, inside the image of `insert none ((G[S]-neighbours of a).image some)` under
`p ↦ (p, a)`, of size `≤ 1 + (d + 1)` (`DirectedProblem.GS_degree_le`,
`SimpleGraph.card_neighborFinset_eq_degree`; the counting step of `LOT.card_darts_le`);
`|lettersQ d| = d!·d = Fintype.card (Letter d)` (`length_lettersQ`, `Fintype.card_prod`,
`Fintype.card_perm`, `Fintype.card_fin`); unfold `qEff`.

Status labels: **[PROVED]** sorry-free.
-/
namespace CritFPTAS.KEnum.N

open Finset

section Darts

variable {V : Type} [DecidableEq V] {d : ℕ}

/-- **[PROVED]** `Fintype.card (Letter d) = d!·d`. -/
theorem length_pastTypesL_le_cardLetter (d : ℕ) : Fintype.card (Letter d) = d.factorial * d := by
  simp only [Letter, Fintype.card_prod, Fintype.card_perm, Fintype.card_fin]

/-- **[PROVED]** The length of the listed past types: `1 + |Ls|·#{x ∈ Ds | x.2 = a}`. -/
theorem length_pastTypesL_le_length (Ls : List (Letter d)) (Ds : List (Option V × V)) (a : V) :
    (pastTypesL Ls Ds a).length = 1 + Ls.length * (Ds.filter fun x => x.2 = a).length := by
  have key : ∀ Ds : List (Option V × V),
      (Ds.flatMap fun x => if x.2 = a then Ls.map fun ℓ => some (x.1, ℓ) else []).length =
        Ls.length * (Ds.filter fun x => x.2 = a).length := by
    intro Ds
    induction Ds with
    | nil => simp
    | cons x Ds ih =>
      by_cases h : x.2 = a
      · simp only [List.flatMap_cons, List.length_append, ih, h, if_true, List.length_map,
          List.filter_cons, decide_true, List.length_cons]
        ring
      · simp only [List.flatMap_cons, List.length_append, ih, h, if_false, List.length_nil,
          List.filter_cons, decide_false, zero_add]
        simp
  rw [pastTypesL, List.length_cons, key]
  ring

/-- **[PROVED]** At most `d + 2` canonical darts end at `a`. -/
theorem length_pastTypesL_le_filter [Fintype V] (P : DirectedProblem V d) (n : ℕ) (a : V) :
    ((dartsQ P n).filter fun x => x.2 = a).length ≤ d + 2 := by
  have hnd : ((dartsQ P n).filter fun x => x.2 = a).Nodup := (dartsQ_nodup P n).filter _
  rw [← List.toFinset_card_of_nodup hnd]
  refine (Finset.card_le_card (t := (insert none ((P.GS.neighborFinset a).image some)).image
    fun p => (p, a)) ?_).trans ?_
  · intro x hx
    rw [List.mem_toFinset, List.mem_filter] at hx
    obtain ⟨hx, hxa⟩ := hx
    obtain ⟨p, c⟩ := x
    simp only [decide_eq_true_eq] at hxa
    subst hxa
    have hd := LOT.mem_darts.1 (dartsQ_subset P n hx)
    simp only [Finset.mem_image, Finset.mem_insert, SimpleGraph.mem_neighborFinset,
      Prod.mk.injEq, and_true]
    refine ⟨p, ?_, rfl⟩
    rcases hd.2 with rfl | ⟨y, rfl, hy⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨y, hy, rfl⟩
  · refine Finset.card_image_le.trans ((Finset.card_insert_le _ _).trans ?_)
    have h1 := Finset.card_image_le (s := P.GS.neighborFinset a) (f := some)
    have h2 : (P.GS.neighborFinset a).card ≤ d + 1 := by
      rw [SimpleGraph.card_neighborFinset_eq_degree]; exact P.GS_degree_le a
    omega

/-- **[PROVED] (v1 helper node, shared by `length_effKeysAtList_le` and `effKeysAtLM_time_le`)
Past types per vertex** (cf. `qEff d = 1 + (d + 2)·|Letter d|`, AlgTSpec): the listed darts into
`a` are at most `d + 2` (`dartsQ_nodup`, `dartsQ_subset`, `LOT.mem_darts`, `GS_degree_le`), so at
most `qEff d` effective past types are listed. -/
theorem length_pastTypesL_le [Fintype V] (P : DirectedProblem V d) (n : ℕ) (a : V) :
    (pastTypesL (lettersQ d) (dartsQ P n) a).length ≤ qEff d := by
  rw [length_pastTypesL_le_length, length_lettersQ, qEff, length_pastTypesL_le_cardLetter]
  have h := Nat.mul_le_mul_left (d.factorial * d) (length_pastTypesL_le_filter P n a)
  rw [Nat.mul_comm (d + 2)]
  omega

/-- **[PROVED]** Alias of `N.length_pastTypesL_le` under the name requested by the round-1 task;
the type is the frozen statement verbatim. -/
theorem length_pastTypesL_le_proof [Fintype V] (P : DirectedProblem V d) (n : ℕ) (a : V) :
    (pastTypesL (lettersQ d) (dartsQ P n) a).length ≤ qEff d :=
  length_pastTypesL_le P n a

end Darts

end CritFPTAS.KEnum.N
