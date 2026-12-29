import CritFPTAS.citnDefsNodes

/-!
# citn node `stepK_eq` (Node CN-F3a: the scalar step operator of a key)

Frozen statement: `lean/CritFPTAS/CITNNodes.lean`, theorem `CritFPTAS.CITN.stepK_eq` (v1); its
type is `P_stepK_eq` (`citnDefsNodes.lean`).  Proved here as `N.stepK_eq : P_stepK_eq` and, with
the frozen binders written out verbatim, as `N.stepK_eq_proof`.  `may_assume` is empty; no other
node is used.

Source (contact.md Proposition 11): "`T_rep` is the list of addresses in `rep`; it fixes `T`."
With "*Basis.* `tableStep` sums over `T ∈ piFinset supp` with weight `Π law`, and keys `(t, pred,
cur, ℓ, report w T)`. `report` lists `(a, pastType w a)`."

## Proof

Write `κ = (t, pr, cu, l, rep)` with `rep.length = k` and `T_rep i = (rep.getD i []).map fst`.
At a live history `p` (run state `st`) `stepK` is the `piFinset` sum of
`1{(t, st.pred, st.cur, ℓ, ofFn (report p T)) = κ} · Π law(T)`.
* `stepK_eq_ofFn_iff`: for any `f`, `ofFn (fun i => (T i).map (a ↦ (a, f a))) = rep` iff
  `T = T_rep` and every `(a, o)` in `rep.flatten` has `f a = o` (`→`: read off entry `i` with
  `List.getD`/`List.getElem_ofFn` and `List.map_map`, and every element of the flattened list is
  of the form `(a, f a)`; `←`: `List.ext_getElem` and `List.map_congr_left`, using that
  `(x.1, f x.1) = x` on the flattened list).  With `f = pastType p` this is the report.
* If the dart, letter and report condition hold, the indicator is `1{T = T_rep}`, so the sum is
  `1{T_rep ∈ piFinset} Π law(T_rep)` (`Finset.sum_ite_eq'`); if `T_rep ∉ piFinset` some
  `T_rep i ∉ supp i`, so `law i (T_rep i) = 0` (`PublicTable.law_supp`) and the product is `0`
  (`Finset.prod_eq_zero`).
* Otherwise every indicator is `0` (`Finset.sum_eq_zero`): a matching key would give the dart and
  letter (`Prod.mk.injEq`) and the report condition (`stepK_eq_ofFn_iff`, `→`).

## Reuse

Definitions `CritFPTAS.CITN.stepK` (CITNSem), `DirectedProblem.report`, `DirectedProblem.pastType`,
`PublicTable.law_supp` (root `PublicTable`), `TKey` (root `AlgTRep`).  Mathlib:
`Finset.sum_congr`, `Finset.sum_ite_eq'`, `Finset.sum_eq_zero`, `Finset.prod_eq_zero`,
`Fintype.mem_piFinset`, `if_congr`, `if_pos`, `if_neg`, `List.ext_getElem`, `List.getElem_ofFn`,
`List.getD_eq_getElem?_getD`, `List.getElem?_eq_getElem`, `Option.getD_some`, `List.map_map`,
`List.map_id`, `List.map_congr_left`, `List.mem_flatten`, `List.mem_ofFn`, `List.mem_map`,
`List.getElem_mem`, `Prod.mk.injEq`.
Negative search (one line): no lemma in the CritFPTAS root, `CriticalCounting` or Mathlib
characterizes `List.ofFn (P.report w T) = rep` (the root's `IntegT4KFac` has only `take`/`drop` of
an appended report; Mathlib's `List.ofFn_inj` compares two `ofFn`s, not an `ofFn` with an arbitrary
list); the general `stepK_eq_ofFn_iff` below is new.
-/

set_option linter.unusedSectionVars false

namespace CritFPTAS.CITN.N

open Finset
open CritFPTAS CritFPTAS.CITN

variable {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}

/-- **The report determines the drawn tuples.**  For any past-type function `f`, the joint report
`ofFn (fun i => (T i).map (a ↦ (a, f a)))` equals a list `rep` of length `k` iff `T` is the tuple
`T_rep` of addresses listed in `rep` and every listed pair `(a, o)` has `f a = o`. -/
theorem stepK_eq_ofFn_iff {α β : Type*} {k : ℕ} (f : α → β) (T : Fin k → List α)
    (rep : List (List (α × β))) (hlen : rep.length = k) :
    List.ofFn (fun i => (T i).map (fun a => (a, f a))) = rep ↔
      T = (fun i : Fin k => (rep.getD i.val []).map Prod.fst) ∧
        ∀ x ∈ rep.flatten, f x.1 = x.2 := by
  constructor
  · rintro rfl
    refine ⟨?_, ?_⟩
    · funext i
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp), Option.getD_some,
        List.getElem_ofFn, List.map_map]
      exact (List.map_id (T i)).symm
    · intro x hx
      obtain ⟨l, hl, hxl⟩ := List.mem_flatten.1 hx
      obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hl
      obtain ⟨a, -, rfl⟩ := List.mem_map.1 hxl
      rfl
  · rintro ⟨rfl, hx⟩
    apply List.ext_getElem (by simp [hlen])
    intro n h1 h2
    rw [List.getElem_ofFn]
    dsimp only
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2, Option.getD_some, List.map_map]
    conv_rhs => rw [← List.map_id rep[n]]
    apply List.map_congr_left
    intro x hxm
    exact Prod.ext rfl (hx x (List.mem_flatten.2 ⟨_, List.getElem_mem h2, hxm⟩))

open Classical in
/-- **Node CN-F3a `stepK_eq`**, the frozen binders written out verbatim (`CITNNodes.lean:377`). -/
theorem stepK_eq_proof (P : DirectedProblem V d) (𝔗 : PublicTable V d) (κ : TKey V d) {t : ℕ}
    (p : Word d t) (ℓ : Letter d) (st : WalkState V) (hst : P.run p = some st) (hκ : κ.1 = t)
    (hlen : κ.2.2.2.2.length = 𝔗.k) :
    stepK P 𝔗 κ p ℓ =
      if κ.2.1 = st.pred ∧ κ.2.2.1 = st.cur ∧ κ.2.2.2.1 = ℓ ∧
          ∀ x ∈ κ.2.2.2.2.flatten, P.pastType p x.1 = x.2 then
        ∏ i : Fin 𝔗.k,
          (𝔗.law i t st.pred st.cur ℓ ((κ.2.2.2.2.getD i.val []).map Prod.fst) : ℝ)
      else 0 := by
  obtain ⟨t', pr, cu, l, rep⟩ := κ
  dsimp only at hκ hlen ⊢
  subst hκ
  simp only [stepK, hst]
  -- the key of a draw `T` equals `κ` iff the dart/letter match and the report is `rep`
  have hkey : ∀ T : Fin 𝔗.k → List V,
      (((t', st.pred, st.cur, ℓ, List.ofFn (P.report p T)) : TKey V d) =
          (t', pr, cu, l, rep)) ↔
        (pr = st.pred ∧ cu = st.cur ∧ l = ℓ) ∧
          (T = (fun i : Fin 𝔗.k => (rep.getD i.val []).map Prod.fst) ∧
            ∀ x ∈ rep.flatten, P.pastType p x.1 = x.2) := by
    intro T
    rw [← stepK_eq_ofFn_iff (P.pastType p) T rep hlen]
    simp only [Prod.mk.injEq, true_and]
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      exact ⟨⟨h1.symm, h2.symm, h3.symm⟩, h4⟩
    · rintro ⟨⟨h1, h2, h3⟩, h4⟩
      exact ⟨h1.symm, h2.symm, h3.symm, h4⟩
  by_cases hc :
      pr = st.pred ∧ cu = st.cur ∧ l = ℓ ∧ ∀ x ∈ rep.flatten, P.pastType p x.1 = x.2
  · rw [if_pos hc]
    obtain ⟨hpr, hcu, hl, hx⟩ := hc
    set Trep : Fin 𝔗.k → List V := fun i => (rep.getD i.val []).map Prod.fst with hTrep
    -- only `T = T_rep` survives
    have hT : ∀ T : Fin 𝔗.k → List V,
        (((t', st.pred, st.cur, ℓ, List.ofFn (P.report p T)) : TKey V d) =
          (t', pr, cu, l, rep)) ↔ T = Trep :=
      fun T => (hkey T).trans ⟨fun h => h.2.1, fun h => ⟨⟨hpr, hcu, hl⟩, h, hx⟩⟩
    have hsum := Finset.sum_congr (s₁ := Fintype.piFinset
        (fun i => 𝔗.supp i t' st.pred st.cur ℓ)) rfl (fun T _ =>
      if_congr (hT T) (rfl : (∏ i, (𝔗.law i t' st.pred st.cur ℓ (T i) : ℝ)) = _)
        (rfl : (0 : ℝ) = 0))
    rw [hsum, Finset.sum_ite_eq']
    split_ifs with hmem
    · rfl
    · rw [Fintype.mem_piFinset, not_forall] at hmem
      obtain ⟨i, hi⟩ := hmem
      symm
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      rw [𝔗.law_supp i t' st.pred st.cur ℓ (Trep i) hi, Rat.cast_zero]
  · rw [if_neg hc]
    refine Finset.sum_eq_zero (fun T _ => if_neg ?_)
    intro hk
    obtain ⟨⟨h1, h2, h3⟩, -, h4⟩ := (hkey T).1 hk
    exact hc ⟨h1, h2, h3, h4⟩

/-- **Node CN-F3a `stepK_eq`** in the node-file convention (design report §12.5.2):
`P_stepK_eq` is literally the frozen type. -/
theorem stepK_eq : P_stepK_eq := @stepK_eq_proof

end CritFPTAS.CITN.N
