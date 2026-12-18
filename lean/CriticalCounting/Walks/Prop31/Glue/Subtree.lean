import CriticalCounting.Walks.Prop31.Lift.Inst

/-!
# Glue/Subtree: the subtree embedding S8.0 for L6's concrete instance

Lane L12 (glue). Paper (§6, tex 497–501):

> Use the tree of internally legal prefixes of a directed start. Restrictions from this tree itself
> stop a branch. The prior `D` and the vacancies `U` of the assignment enter every row without
> pruning the tree. Deleted sites have angle zero.

Blueprint B3 **S8.0** (ROUTINE): "For `p ∈ 𝒯_y` let `v_p = (v_p, ι_p)`. If `pr ∈ 𝒯_y` then
`r ∈ 𝒯_{v_p}` and `Y^{D'}_{pr}(U) = Y^{D' ∪ E_p}_r(U)` (rooted at `v_p`)."

In L6's instance (`Lift.sysOf`) a prefix is a slot word run from an `HState` (`PortNumbering.runF`),
the alive set being part of the state; directed starts are `DirStart P S_* st u`
(`st.S = S_* ∖ {u}`). Here:

* `runL P st q` runs a *list* word (first letter first); `runL_append`, `runL_ofFn`
  (`runL st (ofFn r) = runF st t r`), `runL_good`, `runL_subset`, `runL_pred` (the state reached
  has a predecessor `u`, either the initial one or a vertex of `S_*` erased along the way).
* `angL P st p E`: the angle at the end of a list word, vacancy set `E` (`0` if dead);
  `angL_append_ofFn`, `angL_ofFn`.
* `subStart P Sst sq u = ⟨S_* ∖ {u}, v_q, ι_q⟩`: the directed start at the end of the prefix `q`;
  `dirStart_subStart` (it is a directed start) and **`angAt_subStart`** (S8.0): every word `r` live
  from the state `sq` reached by `q` is live from `subStart`, and
  `angle_{q r}(D ∪ E) = angle^{subStart}_r((D ∪ E_q) ∪ E)` with `E_q = S_* ∖ S(sq)` (the vertices
  erased along `q`, plus the initial predecessor).

## Deviations
* `E_q` is taken to be `S_* ∖ S(sq)` (everything not alive after `q`); this is the paper's
  emission set of the strict prefix together with the initial predecessor (already in the prior).
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset

namespace CriticalCounting.Walks.Prop31.Glue

open CriticalCounting CriticalCounting.Walks.HardCore CriticalCounting.Walks.Prop31.Scale
open CriticalCounting.Walks.Prop31.Lift

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {d : ℕ} (P : PortNumbering G d)

/-- Run a list word from a state (first letter first). -/
def runL (st : HState V d) : List (Fin d) → Option (HState V d)
  | [] => some st
  | k :: q => (P.child st k).bind fun c => runL c q

@[simp] lemma runL_nil (st : HState V d) : runL P st [] = some st := rfl

lemma runL_cons (st : HState V d) (k : Fin d) (q : List (Fin d)) :
    runL P st (k :: q) = (P.child st k).bind fun c => runL P c q := rfl

lemma runL_append (st : HState V d) (q r : List (Fin d)) :
    runL P st (q ++ r) = (runL P st q).bind fun s => runL P s r := by
  induction q generalizing st with
  | nil => rfl
  | cons k q ih =>
    rw [List.cons_append, runL_cons, runL_cons]
    rcases P.child st k with _ | c
    · rfl
    · simp only [Option.bind_some]; exact ih c

/-- Reindexing L5's snoc recursion of `runF` by the first slot. -/
lemma runF_cons' (s : HState V d) (k : Fin d) :
    ∀ (j : ℕ) (w : Fin j → Fin d),
      P.runF s (j + 1) (Fin.cons k w) = (P.child s k).bind (fun s' => P.runF s' j w)
  | 0, w => by
    simp only [PortNumbering.runF, Option.bind_some, show Fin.last 0 = 0 from rfl, Fin.cons_zero]
    cases P.child s k <;> rfl
  | j + 1, w => by
    rw [← Fin.snoc_init_self w, Fin.cons_snoc_eq_snoc_cons, PortNumbering.runF_snoc,
      runF_cons' s k j (Fin.init w)]
    cases P.child s k with
    | none => rfl
    | some c => simp only [Option.bind_some]; rw [PortNumbering.runF_snoc]

lemma runL_ofFn (st : HState V d) :
    ∀ (t : ℕ) (r : Fin t → Fin d), runL P st (List.ofFn r) = P.runF st t r
  | 0, r => by simp [PortNumbering.runF]
  | t + 1, r => by
    rw [List.ofFn_succ, runL_cons]
    conv_rhs => rw [← Fin.cons_self_tail r]
    rw [runF_cons']
    rcases P.child st (r 0) with _ | c
    · rfl
    · simp only [Option.bind_some]
      exact runL_ofFn c t (Fin.tail r)

lemma child_subset {s c : HState V d} {k : Fin d} (h : P.child s k = some c) : c.S ⊆ s.S := by
  unfold PortNumbering.child at h
  rcases hu : P.slotNbr s k with _ | u
  · rw [hu] at h; simp at h
  · rw [hu] at h
    simp only [Option.bind_some] at h
    by_cases hmem : u ∈ P.childSet s k
    · rw [if_pos hmem] at h; cases h
      exact sdiff_subset.trans (erase_subset _ _)
    · rw [if_neg hmem] at h; cases h

lemma child_nbr {s c : HState V d} {k : Fin d} (h : P.child s k = some c) :
    P.nbr c.x c.inc = some s.x := by
  unfold PortNumbering.child at h
  rcases hu : P.slotNbr s k with _ | u
  · rw [hu] at h; simp at h
  · rw [hu] at h
    simp only [Option.bind_some] at h
    by_cases hmem : u ∈ P.childSet s k
    · rw [if_pos hmem] at h; cases h
      have hadj : G.Adj s.x u := (P.adj_iff s.x u).mpr ⟨_, hu⟩
      exact P.nbr_backPort ((P.adj_iff u s.x).mp hadj.symm)
    · rw [if_neg hmem] at h; cases h

lemma runL_good {st : HState V d} (hst : P.Good st) :
    ∀ {q : List (Fin d)} {s : HState V d}, runL P st q = some s → P.Good s := by
  intro q
  induction q generalizing st with
  | nil => intro s h; cases h; exact hst
  | cons k q ih =>
    intro s h
    rw [runL_cons] at h
    rcases hc : P.child st k with _ | c
    · rw [hc] at h; cases h
    · rw [hc, Option.bind_some] at h
      exact ih (P.child_good hc) h

lemma runL_subset {st : HState V d} :
    ∀ {q : List (Fin d)} {s : HState V d}, runL P st q = some s → s.S ⊆ st.S := by
  intro q
  induction q generalizing st with
  | nil => intro s h; cases h; exact subset_rfl
  | cons k q ih =>
    intro s h
    rw [runL_cons] at h
    rcases hc : P.child st k with _ | c
    · rw [hc] at h; cases h
    · rw [hc, Option.bind_some] at h
      exact (ih h).trans (child_subset P hc)

/-- The state reached has a predecessor: the initial state itself, or a vertex of the initial
alive set (the previous vertex). -/
lemma runL_pred {st : HState V d} (hst : P.Good st) :
    ∀ {q : List (Fin d)} {s : HState V d}, runL P st q = some s →
      s = st ∨ ∃ u ∈ st.S, P.nbr s.x s.inc = some u := by
  intro q
  induction q generalizing st with
  | nil => intro s h; cases h; exact Or.inl rfl
  | cons k q ih =>
    intro s h
    rw [runL_cons] at h
    rcases hc : P.child st k with _ | c
    · rw [hc] at h; cases h
    · rw [hc, Option.bind_some] at h
      right
      rcases ih (P.child_good hc) h with h1 | ⟨u, hu, hn⟩
      · subst h1; exact ⟨st.x, hst.1, child_nbr P hc⟩
      · exact ⟨u, child_subset P hc hu, hn⟩

/-! ### Angles of list words -/

/-- The angle at the end of a list word with vacancy set `E` (`0` on a dead word). -/
def angL (st : HState V d) (p : List (Fin d)) (E : Finset V) : ℝ :=
  match runL P st p with
  | none => 0
  | some s' => hcAngle G (lamC d) (s'.S \ E) s'.x

lemma angL_ofFn (st : HState V d) {t : ℕ} (r : Fin t → Fin d) (E : Finset V) :
    angL P st (List.ofFn r) E = angAt P st ⟨t, r⟩ E := by
  unfold angL angAt; rw [runL_ofFn]; rfl

lemma angL_append_ofFn {st sq : HState V d} {q : List (Fin d)} (hq : runL P st q = some sq)
    {t : ℕ} (r : Fin t → Fin d) (E : Finset V) :
    angL P st (q ++ List.ofFn r) E = angAt P sq ⟨t, r⟩ E := by
  unfold angL angAt
  rw [runL_append, hq, Option.bind_some, runL_ofFn]; rfl

lemma angL_of_none {st : HState V d} {q : List (Fin d)} (hq : runL P st q = none)
    (r : List (Fin d)) (E : Finset V) : angL P st (q ++ r) E = 0 := by
  unfold angL; rw [runL_append, hq]; rfl

lemma angAt_of_none {st : HState V d} {t : ℕ} {r : Fin t → Fin d} (h : P.runF st t r = none)
    (E : Finset V) : angAt P st ⟨t, r⟩ E = 0 := by
  unfold angAt; rw [h]

/-! ### The directed start at the end of a prefix (S8.0) -/

/-- The directed start at the end of the prefix: alive set `S_* ∖ {u}`. -/
def subStart (Sst : Finset V) (sq : HState V d) (u : V) : HState V d := ⟨Sst.erase u, sq.x, sq.inc⟩

lemma dirStart_subStart {Sst : Finset V} {sq : HState V d} (hgood : P.Good sq)
    (hsub : sq.S ⊆ Sst) {u : V} (hu : P.nbr sq.x sq.inc = some u) :
    DirStart P Sst (subStart Sst sq u) u := by
  have hun : u ∉ sq.S := hgood.2 u hu
  refine ⟨⟨?_, fun u' hu' => ?_⟩, hu, rfl⟩
  · show sq.x ∈ Sst.erase u
    refine mem_erase.mpr ⟨fun h => hun (h ▸ hgood.1), hsub hgood.1⟩
  · have : u' = u := Option.some_injective _ (hu'.symm.trans hu)
    subst this
    exact fun h => (mem_erase.mp h).1 rfl

/-- **S8.0 (subtree embedding).** A word live from the state `sq` at the end of a prefix is live
from the directed start `subStart`, and its angle with vacancies `D ∪ E` equals the angle from
`subStart` with vacancies `(D ∪ E_q) ∪ E`, `E_q = S_* ∖ S(sq)`. -/
theorem angAt_subStart {Sst : Finset V} {sq : HState V d} (hgood : P.Good sq) (hsub : sq.S ⊆ Sst)
    {u : V} (hu : P.nbr sq.x sq.inc = some u) {t : ℕ} {r : Fin t → Fin d}
    (hlive : (P.runF sq t r).isSome) (D E : Finset V) :
    (P.runF (subStart Sst sq u) t r).isSome ∧
      angAt P sq ⟨t, r⟩ (D ∪ E) = angAt P (subStart Sst sq u) ⟨t, r⟩ ((D ∪ (Sst \ sq.S)) ∪ E) := by
  have hun : u ∉ sq.S := hgood.2 u hu
  have hS : sq.S ⊆ Sst.erase u := fun y hy =>
    mem_erase.mpr ⟨fun h => hun (h ▸ hy), hsub hy⟩
  have hsq : sq = ⟨sq.S, sq.x, sq.inc⟩ := rfl
  have hL : Live P sq.S (some (sq.x, sq.inc)) r := by
    rw [hsq] at hlive; exact (runF_isSome_iff P _ _ _ r).1 hlive
  have hL' : Live P (Sst.erase u) (some (sq.x, sq.inc)) r := hL.mono P hS
  have e1 := runF_of_live P hL
  have e2 := runF_of_live P hL'
  rw [← hsq] at e1
  have e2' : P.runF (subStart Sst sq u) t r = _ := e2
  refine ⟨by rw [e2', Option.isSome_map]; exact Live.drt_isSome P hL' t, ?_⟩
  unfold angAt
  simp only
  rw [e1, e2']
  rcases hβ : drt P (some (sq.x, sq.inc)) r t with _ | β
  · rfl
  · simp only [Option.map_some]
    congr 1
    ext y
    simp only [mem_sdiff, mem_union, mem_erase]
    constructor
    · rintro ⟨⟨hy, hW⟩, hDE⟩
      exact ⟨⟨⟨fun h => hun (h ▸ hy), hsub hy⟩, hW⟩, by tauto⟩
    · rintro ⟨⟨⟨_, hy⟩, hW⟩, hDE⟩
      have hy' : y ∈ sq.S := by by_contra h; exact hDE (Or.inl (Or.inr ⟨hy, h⟩))
      exact ⟨⟨hy', hW⟩, by tauto⟩

end CriticalCounting.Walks.Prop31.Glue
