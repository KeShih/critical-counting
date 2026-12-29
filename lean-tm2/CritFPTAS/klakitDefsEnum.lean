import CritFPTAS.KEnumMirror
import CritFPTAS.KLAPrimTime
import Mathlib.Data.List.Sections

/-!
# K-ENUM (obligation `klakit`): the shared sorry-free definitions and proved nodes (v1)

Design: `formalization/reports/KLA-design.md` §12.  This module holds every **proved** node of the
v0 file `KEnumNodes.lean` (verbatim; the only text change is the status label of
`effKeysList_subset`, `[STATED]` → `[PROVED]`, review P7), so that the node proof files
`lean/CritFPTAS/klakitN_<node>.lean` and the (A3) targets `KEnum.lean` import a **sorry-free**
module.  Source: COMPUTABLE-SIMPLIFIED §2 row K-ENUM ("slot-BFS from `P.root` with letter order
`Fin d` (`slot_inj`, `slot_cover`) … dedup by `DecidableEq`"), §1.3 fix P6 ("a computable `keysAt`
mirror; a dart enumeration over `Option V × V` without `toList`"), §1.5 fix P3 ("a canonical order
over an abstract `V`").

New in v1 (§5 below, all proved): the per-layer decomposition of the key list
(`effKeysL_eq_flatMap`, `effKeysList_eq_flatMap`, `effKeysLM_eq_flatMapL`), per-layer coverage
and subset (`fst_of_mem_effKeysAtList`, `mem_effKeysList_iff`, `key_mem_effKeysAtList`,
`effKeysAtList_subset`; review P6), the exact time of the letter list (`lettersQM_time`; review
P5) and the bridge to Batteries' `List.sections` (`mem_listProd_iff_mem_sections`; review P8).

Status labels: **[PROVED]** sorry-free.  The skeleton template of the open node statements is
`KEnumNodes.lean` (never imported by a node proof file).
-/
namespace CritFPTAS.KEnum

open Finset

section Darts

variable {V : Type} [DecidableEq V] {d : ℕ}

/-! ## 1. The breadth-first dart list -/

theorem mem_dartSucc {P : DirectedProblem V d} {x y : Option V × V} :
    y ∈ dartSucc P x ↔ ∃ j u, P.slots x.2 x.1 j = some u ∧ u ∈ P.S ∧ y = (some x.2, u) := by
  simp only [dartSucc, List.mem_flatMap, List.mem_finRange, true_and]
  constructor
  · rintro ⟨j, hj⟩
    revert hj
    cases h : P.slots x.2 x.1 j with
    | none => simp
    | some u =>
      by_cases hu : u ∈ P.S
      · simp only [hu, if_true, List.mem_singleton]
        intro hy; exact ⟨j, u, h, hu, hy⟩
      · simp [hu]
  · rintro ⟨j, u, h, hu, rfl⟩
    exact ⟨j, by simp [h, hu]⟩

theorem mem_dartStep {P : DirectedProblem V d} {L : List (Option V × V)} {y : Option V × V} :
    y ∈ dartStep P L ↔ y ∈ L ∨ ∃ x ∈ L, y ∈ dartSucc P x := by
  simp only [dartStep, List.mem_dedup, List.mem_flatMap, List.mem_cons]
  constructor
  · rintro ⟨x, hx, rfl | hy⟩
    · exact Or.inl hx
    · exact Or.inr ⟨x, hx, hy⟩
  · rintro (hy | ⟨x, hx, hy⟩)
    · exact ⟨y, hy, Or.inl rfl⟩
    · exact ⟨x, hx, Or.inr hy⟩

/-- **[PROVED]** The rounds grow. -/
theorem dartsIter_mono {P : DirectedProblem V d} {k k' : ℕ} (h : k ≤ k') {x : Option V × V}
    (hx : x ∈ dartsIter P k) : x ∈ dartsIter P k' := by
  induction h with
  | refl => exact hx
  | step _ ih => exact mem_dartStep.2 (Or.inl ih)

/-- **[PROVED]** No repetitions. -/
theorem dartsIter_nodup (P : DirectedProblem V d) : ∀ k, (dartsIter P k).Nodup
  | 0 => List.nodup_singleton _
  | _ + 1 => List.nodup_dedup _

/-- **[PROVED]** Every listed dart is a dart of the problem (`LOT.darts`). -/
theorem dartsIter_subset [Fintype V] (P : DirectedProblem V d) :
    ∀ k {x : Option V × V}, x ∈ dartsIter P k → x ∈ LOT.darts P
  | 0, x, hx => by
    rw [dartsIter, List.mem_singleton] at hx
    subst hx
    exact LOT.mem_darts.2 ⟨P.root_mem, Or.inl rfl⟩
  | k + 1, y, hy => by
    rcases mem_dartStep.1 hy with hy | ⟨x, hx, hy⟩
    · exact dartsIter_subset P k hy
    · obtain ⟨j, u, hu, huS, rfl⟩ := mem_dartSucc.1 hy
      have hx' := LOT.mem_darts.1 (dartsIter_subset P k hx)
      have hadj := (P.slot_adj _ _ _ _ hu).1
      exact LOT.mem_darts.2 ⟨huS, Or.inr ⟨x.2, rfl, hadj.symm, huS, hx'.1⟩⟩

/-- **[PROVED]** The dart of a run of length `t` is found after `t` rounds. -/
theorem run_mem_dartsIter (P : DirectedProblem V d) :
    ∀ {t : ℕ} (w : Word d t) (st : WalkState V), P.run w = some st →
      (st.pred, st.cur) ∈ dartsIter P t
  | 0, w, st, h => by
    simp only [DirectedProblem.run, Option.some.injEq] at h
    subst h
    exact List.mem_singleton.2 rfl
  | t + 1, w, st, h => by
    have hw : w = ext (Fin.tail w) (w 0) := (Fin.cons_self_tail w).symm
    rw [hw, P.run_ext] at h
    obtain ⟨st0, h0, hs⟩ := Option.bind_eq_some_iff.1 h
    have ih := run_mem_dartsIter P (Fin.tail w) st0 h0
    have I := P.run_inv (Fin.tail w) st0 h0
    obtain ⟨u, hu, huR, rfl⟩ := P.step_eq_some hs
    refine mem_dartStep.2 (Or.inr ⟨_, ih, mem_dartSucc.2 ⟨_, u, hu, I.sub huR, rfl⟩⟩)

/-- **[PROVED] Coverage**: with `P.S.card ≤ n`, the dart of every run is in `dartsQ P n`. -/
theorem mem_dartsQ_of_run (P : DirectedProblem V d) {n : ℕ} (hn : P.S.card ≤ n) {t : ℕ}
    (w : Word d t) {st : WalkState V} (h : P.run w = some st) : (st.pred, st.cur) ∈ dartsQ P n := by
  have I := P.run_inv w st h
  exact dartsIter_mono (by have := I.card; omega) (run_mem_dartsIter P w st h)

/-- **[PROVED]** No repetitions in `dartsQ`. -/
theorem dartsQ_nodup (P : DirectedProblem V d) (n : ℕ) : (dartsQ P n).Nodup :=
  dartsIter_nodup P n

/-- **[PROVED]** `dartsQ P n ⊆ LOT.darts P`. -/
theorem dartsQ_subset [Fintype V] (P : DirectedProblem V d) (n : ℕ) {x : Option V × V}
    (hx : x ∈ dartsQ P n) : x ∈ LOT.darts P :=
  dartsIter_subset P n hx

/-- **[PROVED]** At most `|S|·(d+2)` darts. -/
theorem length_dartsQ_le [Fintype V] (P : DirectedProblem V d) (n : ℕ) :
    (dartsQ P n).length ≤ P.S.card * (d + 2) := by
  rw [← List.toFinset_card_of_nodup (dartsQ_nodup P n)]
  refine (Finset.card_le_card fun x hx => ?_).trans (LOT.card_darts_le P)
  exact dartsQ_subset P n (List.mem_toFinset.1 hx)

/-! ## 2. Letters and products -/

/-- **[PROVED]** Every letter is listed. -/
theorem mem_lettersQ (d : ℕ) (ℓ : Letter d) : ℓ ∈ lettersQ d := by
  simp only [lettersQ, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and]
  exact ⟨ℓ.1, mem_permsOfList_of_mem fun x _ => List.mem_finRange x, ℓ.2, rfl⟩

/-- **[PROVED]** `|lettersQ d| = d!·d`. -/
theorem length_lettersQ (d : ℕ) : (lettersQ d).length = d.factorial * d := by
  simp [lettersQ, List.length_flatMap, length_permsOfList, List.sum_replicate]

/-- **[PROVED]** Membership in a product of lists. -/
theorem mem_listProd {α : Type*} : ∀ (Ls : List (List α)) (r : List α),
    r ∈ listProd Ls ↔ List.Forall₂ (fun a xs => a ∈ xs) r Ls
  | [], r => by
    simp only [listProd, List.mem_singleton]
    constructor
    · rintro rfl; exact List.Forall₂.nil
    · intro h; cases h; rfl
  | xs :: rest, r => by
    simp only [listProd, List.mem_flatMap, List.mem_map]
    constructor
    · rintro ⟨a, ha, r', hr', rfl⟩
      exact List.Forall₂.cons ha ((mem_listProd rest r').1 hr')
    · intro h
      cases h with
      | cons ha hr => exact ⟨_, ha, _, (mem_listProd rest _).2 hr, rfl⟩

/-! ## 3. Past types, reports and keys -/

/-- **[PROVED]** Every past type of a history is enumerated. -/
theorem pastType_mem_pastTypesL (P : DirectedProblem V d) {n : ℕ} (hn : P.S.card ≤ n) :
    ∀ {t : ℕ} (w : Word d t) (a : V),
      P.pastType w a ∈ pastTypesL (lettersQ d) (dartsQ P n) a
  | 0, w, a => List.mem_cons_self
  | t + 1, w, a => by
    unfold DirectedProblem.pastType
    cases h : P.run (Fin.tail w) with
    | none => exact pastType_mem_pastTypesL P hn (Fin.tail w) a
    | some st =>
      simp only
      by_cases hc : st.cur = a
      · simp only [hc, if_true]
        refine List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨(st.pred, st.cur),
          mem_dartsQ_of_run P hn (Fin.tail w) h, ?_⟩)
        simp only [hc, if_true, List.mem_map]
        exact ⟨w 0, mem_lettersQ d _, rfl⟩
      · simp only [hc, if_false]
        exact pastType_mem_pastTypesL P hn (Fin.tail w) a

/-- **[PROVED]** Every actual report of a tuple is enumerated. -/
theorem report_mem_reportsL (P : DirectedProblem V d) {n : ℕ} (hn : P.S.card ≤ n) {t : ℕ}
    (w : Word d t) : ∀ T : List V,
      T.map (fun a => (a, P.pastType w a)) ∈ reportsL (lettersQ d) (dartsQ P n) T
  | [] => List.mem_singleton.2 rfl
  | a :: T => by
    simp only [List.map_cons, reportsL, List.mem_flatMap, List.mem_map]
    exact ⟨P.pastType w a, pastType_mem_pastTypesL P hn w a, _, report_mem_reportsL P hn w T, rfl⟩

/-- **[PROVED] Coverage of keys** (the list form of `LOT.key_mem_effKeys`): with `P.S.card ≤ n`,
the key queried by a live step at a history of length `j < t` is in `effKeysList P n sE t`. -/
theorem key_mem_effKeysList (P : DirectedProblem V d) {n : ℕ} (hn : P.S.card ≤ n)
    {𝔗 : PublicTable V d} (sE : SuppEnum 𝔗) {t j : ℕ} (hj : j < t) (w : Word d j)
    {st : WalkState V} (hst : P.run w = some st) (ℓ : Letter d) {T : Fin 𝔗.k → List V}
    (hT : ∀ i, T i ∈ 𝔗.supp i j st.pred st.cur ℓ) :
    ((j, st.pred, st.cur, ℓ, List.ofFn (P.report w T)) : TKey V d) ∈ effKeysList P n sE t := by
  simp only [effKeysList, effKeysL, List.mem_flatMap, List.mem_range, List.mem_map]
  refine ⟨j, hj, (st.pred, st.cur), mem_dartsQ_of_run P hn w hst, ℓ, mem_lettersQ d ℓ, _, ?_, rfl⟩
  rw [outcomesL, mem_listProd]
  rw [List.forall₂_iff_get]
  refine ⟨by simp, fun i h1 h2 => ?_⟩
  simp only [List.get_eq_getElem, List.getElem_ofFn, List.getElem_map, List.getElem_finRange]
  refine List.mem_flatMap.2 ⟨T ⟨i, by simpa using h1⟩, (sE.mem_iff _ _ _ _ _ _).2 (hT _), ?_⟩
  exact report_mem_reportsL P hn w _

/-- **[PROVED]** Every enumerated key is an effective key (`LOT.effKeys`).  Plan: `dartsQ_subset`,
`pastTypesL ⊆ pastTypesAt` (an arrival tail of a listed dart into `a` is `none` or a `G[S]`-neighbour
of `a`), `reportsL ⊆ reportsOf`, and `outcomesL` against `effOutcomes` by `mem_listProd`. -/
theorem effKeysList_subset [Fintype V] (P : DirectedProblem V d) (n : ℕ) {𝔗 : PublicTable V d}
    (sE : SuppEnum 𝔗) (t : ℕ) {κ : TKey V d} (hκ : κ ∈ effKeysList P n sE t) :
    κ ∈ LOT.effKeys P 𝔗 t := by
  have hpt : ∀ (a : V) (h : Option (MoveType V d)),
      h ∈ pastTypesL (lettersQ d) (dartsQ P n) a → h ∈ P.pastTypesAt a := by
    intro a h hh
    simp only [pastTypesL, List.mem_cons, List.mem_flatMap] at hh
    rcases hh with rfl | ⟨x, hx, hh⟩
    · simp [DirectedProblem.pastTypesAt]
    · by_cases hxa : x.2 = a
      · simp only [hxa, if_true, List.mem_map] at hh
        obtain ⟨ℓ, -, rfl⟩ := hh
        have hd := LOT.mem_darts.1 (dartsQ_subset P n hx)
        simp only [DirectedProblem.pastTypesAt, Finset.mem_insert, Finset.mem_image,
          Finset.mem_product, Finset.mem_univ, and_true, reduceCtorEq, false_or]
        refine ⟨(x.1, ℓ), ?_, rfl⟩
        rcases hd.2 with h0 | ⟨y, hy, hadj⟩
        · exact Or.inl h0
        · refine Or.inr ⟨y, ?_, hy.symm⟩
          rw [SimpleGraph.mem_neighborFinset, ← hxa]
          exact hadj
      · simp [hxa] at hh
  have hrep : ∀ (T : List V) (r : TrialReport V d),
      r ∈ reportsL (lettersQ d) (dartsQ P n) T → r ∈ P.reportsOf T := by
    intro T
    induction T with
    | nil => intro r hr; simpa [reportsL, DirectedProblem.reportsOf] using hr
    | cons a T ih =>
      intro r hr
      simp only [reportsL, List.mem_flatMap, List.mem_map] at hr
      obtain ⟨h, hh, r', hr', rfl⟩ := hr
      simp only [DirectedProblem.reportsOf, Finset.mem_image, Finset.mem_product]
      exact ⟨(h, r'), ⟨hpt a h hh, ih r' hr'⟩, rfl⟩
  simp only [effKeysList, effKeysL, List.mem_flatMap, List.mem_range, List.mem_map] at hκ
  obtain ⟨j, hj, x, hx, ℓ, -, o, ho, rfl⟩ := hκ
  rw [outcomesL, mem_listProd, List.forall₂_iff_get] at ho
  obtain ⟨hlen, hget⟩ := ho
  simp only [List.length_map, List.length_finRange] at hlen
  have hT : ∀ i : Fin 𝔗.k, ∃ T, T ∈ 𝔗.supp i j x.1 x.2 ℓ ∧
      o.get ⟨i, by omega⟩ ∈ reportsL (lettersQ d) (dartsQ P n) T := by
    intro i
    have := hget i (by omega) (by simp)
    simp only [List.get_eq_getElem, List.getElem_map, List.getElem_finRange,
      List.mem_flatMap] at this
    obtain ⟨T, hT, hr⟩ := this
    exact ⟨T, (sE.mem_iff _ _ _ _ _ _).1 (by simpa using hT), by simpa using hr⟩
  choose T hTs hTr using hT
  rw [LOT.mem_effKeys]
  refine ⟨hj, dartsQ_subset P n hx, fun i => o.get ⟨i, by omega⟩, ?_, ?_⟩
  · simp only [DirectedProblem.effOutcomes, Finset.mem_biUnion, Fintype.mem_piFinset]
    exact ⟨T, hTs, fun i => hrep _ _ (hTr i)⟩
  · apply List.ext_get (by simp [hlen])
    intro i h1 h2
    simp

/-! ## 5. v1 additions (statement review P5, P6, P8) -/

/-- **[PROVED] (v1)** The key list of level `t` is the union of the per-layer lists (`rfl`). -/
theorem effKeysL_eq_flatMap {𝔗 : PublicTable V d} (Ls : List (Letter d))
    (Ds : List (Option V × V)) (sE : SuppEnum 𝔗) (t : ℕ) :
    effKeysL Ls Ds sE t = (List.range t).flatMap (effKeysAtL Ls Ds sE) := rfl

/-- **[PROVED] (v1)** The canonical key list of level `t` is the union of the canonical per-layer
lists (`rfl`). -/
theorem effKeysList_eq_flatMap (P : DirectedProblem V d) (n : ℕ) {𝔗 : PublicTable V d}
    (sE : SuppEnum 𝔗) (t : ℕ) :
    effKeysList P n sE t = (List.range t).flatMap (effKeysAtList P n sE) := rfl

open CriticalCounting.Walks.Cost (flatMapL) in
/-- **[PROVED] (v1)** The mirror of the key list is the mirror union of the per-layer mirrors
(`rfl`: `effKeysAtLM` is the body of `effKeysLM`). -/
theorem effKeysLM_eq_flatMapL {𝔗 : PublicTable V d} (ce : ℕ) (Ls : List (Letter d))
    (Ds : List (Option V × V)) (sE : SuppEnum 𝔗) (t : ℕ) :
    effKeysLM ce Ls Ds sE t = flatMapL (effKeysAtLM ce Ls Ds sE) (List.range t) := rfl

/-- **[PROVED] (v1)** A key of the layer-`j` list has time `j`. -/
theorem fst_of_mem_effKeysAtList (P : DirectedProblem V d) (n : ℕ) {𝔗 : PublicTable V d}
    (sE : SuppEnum 𝔗) {j : ℕ} {κ : TKey V d} (h : κ ∈ effKeysAtList P n sE j) : κ.1 = j := by
  simp only [effKeysAtList, effKeysAtL, List.mem_flatMap, List.mem_map] at h
  obtain ⟨x, -, ℓ, -, o, -, rfl⟩ := h
  rfl

/-- **[PROVED] (v1)** Membership in the level-`t` list, layer by layer. -/
theorem mem_effKeysList_iff (P : DirectedProblem V d) (n : ℕ) {𝔗 : PublicTable V d}
    (sE : SuppEnum 𝔗) (t : ℕ) (κ : TKey V d) :
    κ ∈ effKeysList P n sE t ↔ κ.1 < t ∧ κ ∈ effKeysAtList P n sE κ.1 := by
  rw [effKeysList_eq_flatMap, List.mem_flatMap]
  constructor
  · rintro ⟨j, hj, hκ⟩
    have h1 := fst_of_mem_effKeysAtList P n sE hκ
    subst h1
    exact ⟨List.mem_range.1 hj, hκ⟩
  · rintro ⟨hj, hκ⟩
    exact ⟨κ.1, List.mem_range.2 hj, hκ⟩

/-- **[PROVED] (v1, per-layer coverage of keys)** With `P.S.card ≤ n`, the key queried by a live
step at a history of length `j` is in the layer-`j` list (from `key_mem_effKeysList` at
`t = j + 1`). -/
theorem key_mem_effKeysAtList (P : DirectedProblem V d) {n : ℕ} (hn : P.S.card ≤ n)
    {𝔗 : PublicTable V d} (sE : SuppEnum 𝔗) {j : ℕ} (w : Word d j)
    {st : WalkState V} (hst : P.run w = some st) (ℓ : Letter d) {T : Fin 𝔗.k → List V}
    (hT : ∀ i, T i ∈ 𝔗.supp i j st.pred st.cur ℓ) :
    ((j, st.pred, st.cur, ℓ, List.ofFn (P.report w T)) : TKey V d) ∈ effKeysAtList P n sE j :=
  ((mem_effKeysList_iff P n sE (j + 1) _).1
    (key_mem_effKeysList P hn sE (Nat.lt_succ_self j) w hst ℓ hT)).2

/-- **[PROVED] (v1)** Every key of the layer-`j` list is an effective key of level `j + 1`. -/
theorem effKeysAtList_subset [Fintype V] (P : DirectedProblem V d) (n : ℕ)
    {𝔗 : PublicTable V d} (sE : SuppEnum 𝔗) {j : ℕ} {κ : TKey V d}
    (hκ : κ ∈ effKeysAtList P n sE j) : κ ∈ LOT.effKeys P 𝔗 (j + 1) := by
  have h1 := fst_of_mem_effKeysAtList P n sE hκ
  refine effKeysList_subset P n sE (j + 1) ((mem_effKeysList_iff P n sE (j + 1) κ).2 ⟨?_, ?_⟩)
  · omega
  · rw [h1]; exact hκ

open CriticalCounting.Ising.Cost CriticalCounting.Ising.Cost.TimeM
  CriticalCounting.Walks.Cost in
/-- **[PROVED] (v1, statement review P5) Time of the letter list**: `d!·(d+2) + 1`, a constant
for fixed `d` (`flatMapL_time`, `mapL_time`, `length_permsOfList`). -/
theorem lettersQM_time (d : ℕ) : (lettersQM d).time = d.factorial * (d + 2) + 1 := by
  rw [lettersQM, flatMapL_time]
  have h : ∀ π : Equiv.Perm (Fin d),
      (mapL (fun i => (pure (π, i) : TimeM (Letter d))) (List.finRange d)).time = d + 1 := by
    intro π
    rw [mapL_time]
    simp
  simp only [h, List.map_const', List.sum_replicate, length_permsOfList, List.length_finRange,
    smul_eq_mul]
  ring

/-- **[PROVED] (v1, statement review P8)** `listProd` has exactly the members of Batteries'
`List.sections` (Mathlib `List.mem_sections`; the evaluation orders differ: `sections` flat-maps
over the rest first). -/
theorem mem_listProd_iff_mem_sections {α : Type*} (Ls : List (List α)) (r : List α) :
    r ∈ listProd Ls ↔ r ∈ List.sections Ls :=
  (mem_listProd Ls r).trans List.mem_sections.symm

end Darts

end CritFPTAS.KEnum
