import CritFPTAS.CITNMDefs

/-!
# CN-M1c `citKsM_val`: the mirror of `CITN.citKs`'s deduplicated key list

Obligation `contactasm`, node CN-M1c (new sub-statement; mirrors `CITNDefs.lean:497` `citKs`
against `CITNMDefs.lean:497` `citKsM`). Design log `formalization/reports/CONTACTASM-design.md`
§8, "Proposed split for round 2": "a `citCutsM_val`/`widthOfM_val`/`citKsM_val` sub-lemma
(table/width bookkeeping, reusing `KEnum2.effKeysAtListM` value lemmas already in the root
`klakit*` nodes)". No prior `citKsM_val` is frozen anywhere (`CITNMNodes.lean` only states
`citNM_val`, `citNM_time_le`); this file states and proves it as a standalone sub-lemma for the
still-open `CN-M1 citNM_val` chain (`CITNMN_citNM_val.lean`'s handoff note: "Neither is proved;
`citNPM_val` needs `.val` lemmas for `citCutsM`, `widthOfM`, `citKsM`, `coreM`").

**Negative search**: no `citKsM_val`/`citKs_val` anywhere in `CritFPTAS` or `CriticalCounting`
(checked by `grep -rn "citKsM_val\|citKs_val"` over `lean/CritFPTAS/*.lean`, only this file's own
name, before this file existed, and the mention above in `CONTACTASM-design.md`). The hint's
"sibling of the time lemma `effKeysAtListM_time_le`" (`KEnumNodes.lean:89`/`klakitFinal.lean:391`)
is a `sorry`-template / assembled-from-nodes theorem about list **length**, not a `.val` lemma, so
it is not reusable here; the actually reusable sibling is the value theorem
`KEnum2.effKeysAtListM_val` (`KEnum2Mirror.lean:220`,
`(effKeysAtListM P n sE j).val = KEnum.effKeysAtList P n sE j`), found by grepping
`KEnum2Mirror.lean`/`KEnum2Defs.lean` for `effKeysAtListM` together with `.val`.

**Reuse (exact names).** `CritFPTAS.KEnum2.effKeysAtListM_val` (`KEnum2Mirror.lean:220`): the
value of the re-priced per-layer key list is the pure `KEnum.effKeysAtList`, which is exactly the
`effKeysAtList` that `CITNDefs.lean`'s `citKs` calls (`CITNDefs.lean` opens `CritFPTAS.KEnum`).
`CriticalCounting.Walks.Cost.dedupL_val` (`HCBase.lean:470`,
`(dedupL ce l).val = l.dedup`): the value of the priced dedup is `List.dedup`. Together with the
kernel's `TimeM.val_bind` (`TimeM.lean:83`) these give `citKsM_val` by one `simp only` unfolding
`citKsM`/`citKs`, no new arithmetic.
-/

set_option linter.unusedSectionVars false

namespace CritFPTAS.CITNM

open CriticalCounting.Ising.Cost CriticalCounting.Ising.Cost.TimeM CriticalCounting.Walks.Cost
open CritFPTAS.KEnum CritFPTAS.CITN

variable {d : ℕ}

/-- **CN-M1c `citKsM_val`**: with the vertex count read from the input matching `Fintype.card V`,
the mirror `citKsM` of `CITN.citKs` (`CITNDefs.lean:497`, "The deduplicated effective keys of
layer `t`") computes the same list: `KEnum2.effKeysAtListM`'s value is `KEnum.effKeysAtList`
(`KEnum2.effKeysAtListM_val`) and `dedupL`'s value is `List.dedup` (`dedupL_val`), matching
`citKs`'s own `(effKeysAtList P (Fintype.card V) sE t).dedup` exactly. -/
theorem citKsM_val (ceK : ℕ) {V : Type} [Fintype V] [DecidableEq V] (P : DirectedProblem V d)
    {𝔗 : PublicTable V d} (sE : SuppEnum 𝔗) (t : ℕ) :
    (citKsM (Fintype.card V) ceK P sE t).val = citKs P sE t := by
  simp only [citKsM, citKs, val_bind, KEnum2.effKeysAtListM_val, dedupL_val]

end CritFPTAS.CITNM
