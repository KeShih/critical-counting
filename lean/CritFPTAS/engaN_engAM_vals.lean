import CritFPTAS.engaDefsEng

/-!
# enga node `engAM_vals` (Node E-VALS: the values of the engine mirrors)

Frozen statement: `lean/CritFPTAS/EngANodes.lean`, theorem `CritFPTAS.EngA.engAM_vals` (v1
sub-node E-VALS); its type is `P_engAM_vals` (`engaDefsEng.lean`; the skeleton checks
`example : P_engAM_vals := @engAM_vals`). Proved here as `N.engAM_vals : P_engAM_vals`, with no
assumed node.

Source (LOCAL_WORKFLOW §1 cost standard): "a value theorem `fptasAlgM.val = fptasAlg`"; here for
every engine mirror below `engAM`, with honest callbacks and the casts `Lq = (I.L : ℚ)`,
`Mq = (M : ℚ)` that `engAM` passes.

## Proof

Bottom-up through `EngAM.lean`. The callbacks are explicit arguments of the mirrors, and the
honesty record `InstM.Honest` gives their values.

* `hitM`: `anyL_eqC_val`. `appendM`: `flatMapL_val`, `mapL_val`. `isZeroQM`: trichotomy.
* `avoidMoveM`, `extendM`: `flatMapL_val` and a case split on the charged tests.
* `mergeRM`: `groupKL_val` is `groupK` by definition; `sumL_val`.
* `avoidRowM`, `runFromM`: induction on the counter (`addN j 1` has value `j + 1`).
* `herdPoolM`: the pure `herdPool` reads its Gram table through `Array.ofFn`/`Array.getD`; the
  table equals `fun i k => gramE …` (`Array.getD_eq_getD_getElem?`, `Array.getElem?_ofFn`), and
  `hc_herdM_val` gives `herd`. The filter `anyL (eqN k.val i.val)` is `decide (i ∈ idx)`
  (`Fin.val_inj`), the count `countL (eqN k.val i.val)` is `List.count i idx`
  (`List.count_eq_countP`, `List.countP_eq_length_filter`), and
  `(cnt : ℚ) · (m_t / M) = cnt · m_t / M` (`mul_div_assoc`).

## Reuse

Previous project (`Ising/Cost/TimeM.lean`, `Walks/Cost/HCBase.lean`, `Walks/Cost/HCHerd.lean`):
`val_bind`, `val_pure`, `val_charge`, `mapL_val`, `filterL_val`, `sumL_val`, `flatMapL_val`,
`anyL_val`, `anyL_eqC_val`, `countL_val`, `groupKL_val`, `tabF_val`, `hc_herdM_val`, `eqN_val`,
`ltQ_val`; `Sample.groupK`. Mathlib/core: `Array.getD_eq_getD_getElem?`, `Array.getElem?_ofFn`,
`List.count_eq_countP`, `List.countP_eq_length_filter`, `Fin.val_inj`, `mul_div_assoc`,
`lt_trichotomy`.
-/

namespace CritFPTAS.EngA.N

open CriticalCounting.Ising.Cost CriticalCounting.Ising.Cost.TimeM CriticalCounting.Walks.Cost
open CritFPTAS.EngA

section Vals

variable {U X : Type} [DecidableEq U] [DecidableEq X]

theorem engAM_vals_hitM (ceX : ℕ) (a : Option X) (E : List X) :
    (hitM ceX a E).val = hit a E := by
  cases a with
  | none => rfl
  | some x => exact anyL_eqC_val ceX x E

omit [DecidableEq X] in
theorem engAM_vals_appendM (E E' : List X) : (appendM E E').val = E ++ E' := by
  simp [appendM]

theorem engAM_vals_isZeroQM (w : ℚ) : (isZeroQM w).val = decide (w = 0) := by
  simp only [isZeroQM, val_bind, ltQ_val, val_pure]
  rcases lt_trichotomy w 0 with h | h | h
  · simp [h, h.ne]
  · simp [h]
  · simp [h, h.ne', not_lt.2 h.le]

omit [DecidableEq U] [DecidableEq X] in
/-- The two-level `Array.ofFn` table of `herdPool`, read with `getD`, is the function it
tabulates. -/
theorem engAM_vals_ofFn2 {n : ℕ} (g : Fin n → Fin n → ℚ) (i k : Fin n) :
    ((Array.ofFn fun i => Array.ofFn fun k => g i k).getD i.val #[]).getD k.val 0 = g i k := by
  simp

omit [DecidableEq U] [DecidableEq X] in
/-- The kept indices: `anyL (eqN k.val i.val)` is the membership test. -/
theorem engAM_vals_keep {n : ℕ} (idx : List (Fin n)) :
    (List.finRange n).filter (fun i => idx.any fun k => decide (k.val = i.val)) =
      (List.finRange n).filter (fun i => decide (i ∈ idx)) := by
  refine List.filter_congr fun i _ => ?_
  rw [Bool.eq_iff_iff]
  simp [Fin.val_inj]

omit [DecidableEq U] [DecidableEq X] in
/-- The multiplicity: `countL (eqN k.val i.val)` is `List.count`. -/
theorem engAM_vals_cnt {n : ℕ} (idx : List (Fin n)) (i : Fin n) :
    (idx.filter fun k => decide (k.val = i.val)).length = idx.count i := by
  rw [List.count_eq_countP, List.countP_eq_length_filter]
  congr 1
  refine List.filter_congr fun k _ => ?_
  rw [Bool.eq_iff_iff]
  simp [Fin.val_inj]

variable (I : Inst U X) (IM : InstM I) {cI : ℕ} (hIM : IM.Honest cI)
include hIM

omit [DecidableEq U] in
theorem engAM_vals_avoidMoveM (F : List X) (p : U × ℚ) :
    (avoidMoveM I IM.nextM IM.arrM IM.ceX (I.L : ℚ) F p).val = avoidMove I F p := by
  simp only [avoidMoveM, avoidMove, flatMapL_val]
  refine List.flatMap_congr fun ℓ _ => ?_
  simp only [val_bind, hIM.arr_val, engAM_vals_hitM]
  split
  · rfl
  · simp [hIM.next_val, divQ]

omit hIM [DecidableEq X] in
theorem engAM_vals_mergeRM (l : List (U × ℚ)) : (mergeRM IM.ceU l).val = mergeR l := by
  simp [mergeRM, mergeR, groupKL_val, CriticalCounting.Walks.HardCore.Sample.groupK]

theorem engAM_vals_avoidStepM (F : List X) (row : List (U × ℚ)) :
    (avoidStepM I IM.nextM IM.arrM IM.ceU IM.ceX (I.L : ℚ) F row).val = avoidStep I F row := by
  simp only [avoidStepM, avoidStep, val_bind, flatMapL_val, engAM_vals_avoidMoveM I IM hIM]
  exact engAM_vals_mergeRM I IM _

theorem engAM_vals_avoidRowM (F : List X) (u : U) :
    ∀ r : ℕ, (avoidRowM I IM.nextM IM.arrM IM.ceU IM.ceX (I.L : ℚ) F u r).val = avoidRow I F u r
  | 0 => rfl
  | r + 1 => by
    simp only [avoidRowM, avoidRow, val_bind, engAM_vals_avoidRowM F u r]
    exact engAM_vals_avoidStepM I IM hIM F _

theorem engAM_vals_avoidM (F : List X) (u : U) (r : ℕ) :
    (avoidM I IM.nextM IM.arrM IM.ceU IM.ceX (I.L : ℚ) F u r).val = avoid I F u r := by
  simp [avoidM, avoid, engAM_vals_avoidRowM I IM hIM]

theorem engAM_vals_gramEM (u : U) (r : ℕ) (c c' : Cand X) :
    (gramEM I IM.nextM IM.arrM IM.ceU IM.ceX (I.L : ℚ) u r c c').val = gramE I u r c c' := by
  simp [gramEM, gramE, engAM_vals_appendM, engAM_vals_avoidM I IM hIM, mulQ]

theorem engAM_vals_herdPoolM (M r : ℕ) (u : U) (cs : List (Cand X)) :
    (herdPoolM I IM.nextM IM.arrM IM.ceU IM.ceX (I.L : ℚ) (M : ℚ) M r u cs).val =
      herdPool I M r u cs := by
  cases cs with
  | nil => rfl
  | cons c0 cs =>
    simp only [herdPoolM, herdPool, val_bind, sumL_val, val_pure, tabF_val, getL, val_charge,
      divQ, engAM_vals_gramEM I IM hIM, hc_herdM_val, filterL_val, anyL_val, eqN_val, mapL_val,
      countL_val, castQ, mulQ]
    have hK : (fun i k : Fin (c0 :: cs).length =>
        ((Array.ofFn fun i : Fin (c0 :: cs).length => Array.ofFn fun k : Fin (c0 :: cs).length =>
          gramE I u r ((c0 :: cs).getD i.val c0) ((c0 :: cs).getD k.val c0)).getD i.val #[]).getD
            k.val 0) =
        fun i k => gramE I u r ((c0 :: cs).getD i.val c0) ((c0 :: cs).getD k.val c0) :=
      funext fun i => funext fun k => engAM_vals_ofFn2 _ i k
    have hm : (fun a : Cand X => a.m) = Cand.m := rfl
    rw [hK, hm]
    simp only [engAM_vals_keep, engAM_vals_cnt, mul_div_assoc]

omit [DecidableEq U] in
theorem engAM_vals_extendM (j : ℕ) (c : Rec U X) :
    (extendM I IM.nextM IM.arrM IM.ersM IM.wtM IM.ceX (I.L : ℚ) j c).val = extend I j c := by
  simp only [extendM, extend, flatMapL_val]
  refine List.flatMap_congr fun ℓ _ => ?_
  simp only [val_bind, hIM.arr_val, engAM_vals_hitM]
  split
  · rfl
  · simp only [val_bind, hIM.wt_val, mulQ, val_charge, engAM_vals_isZeroQM]
    by_cases hz : c.w * I.wt j c.u ℓ = 0
    · simp [hz]
    · simp [hz, hIM.next_val, hIM.ers_val, engAM_vals_appendM, divQ]

theorem engAM_vals_stepM (M j r : ℕ) (recs : List (Rec U X)) :
    (stepM I IM.nextM IM.arrM IM.ersM IM.wtM IM.ceU IM.ceX (I.L : ℚ) (M : ℚ) M j r recs).val =
      step I M j r recs := by
  simp only [stepM, step, val_bind, flatMapL_val, engAM_vals_extendM I IM hIM, groupKL_val,
    engAM_vals_herdPoolM I IM hIM]
  rfl

theorem engAM_vals_runFromM (M : ℕ) : ∀ (r j : ℕ) (recs : List (Rec U X)),
    (runFromM I IM.nextM IM.arrM IM.ersM IM.wtM IM.ceU IM.ceX (I.L : ℚ) (M : ℚ) M j r
      recs).val = runFrom I M j r recs
  | 0, _, _ => rfl
  | r + 1, j, recs => by
    simp only [runFromM, runFrom, val_bind, engAM_vals_stepM I IM hIM, addN, val_charge]
    exact engAM_vals_runFromM M r (j + 1) _

end Vals

/-- **Node E-VALS (v1 sub-node: values of the engine mirrors).** LOCAL_WORKFLOW §1 cost standard:
"a value theorem `fptasAlgM.val = fptasAlg`"; here for every engine mirror below `engAM`, with
honest callbacks and the casts `Lq = (I.L : ℚ)`, `Mq = (M : ℚ)` that `engAM` passes. -/
theorem engAM_vals : P_engAM_vals := by
  intro U X _ _ I IM cI hIM
  exact ⟨engAM_vals_avoidRowM I IM hIM, engAM_vals_avoidM I IM hIM, engAM_vals_gramEM I IM hIM,
    engAM_vals_herdPoolM I IM hIM, engAM_vals_extendM I IM hIM, engAM_vals_stepM I IM hIM,
    fun M j r recs => engAM_vals_runFromM I IM hIM M r j recs⟩

/-- **Node E-VALS**, restated verbatim (the frozen statement of `CritFPTAS.EngA.engAM_vals`,
`EngANodes.lean`, with its section variables as binders). -/
theorem engAM_vals_proof {U X : Type} [DecidableEq U] [DecidableEq X] (I : Inst U X)
    (IM : InstM I) (cI : ℕ) (hIM : IM.Honest cI) :
    (∀ (F : List X) (u : U) (r : ℕ),
      (avoidRowM I IM.nextM IM.arrM IM.ceU IM.ceX (I.L : ℚ) F u r).val = avoidRow I F u r) ∧
    (∀ (F : List X) (u : U) (r : ℕ),
      (avoidM I IM.nextM IM.arrM IM.ceU IM.ceX (I.L : ℚ) F u r).val = avoid I F u r) ∧
    (∀ (u : U) (r : ℕ) (c c' : Cand X),
      (gramEM I IM.nextM IM.arrM IM.ceU IM.ceX (I.L : ℚ) u r c c').val = gramE I u r c c') ∧
    (∀ (M r : ℕ) (u : U) (cs : List (Cand X)),
      (herdPoolM I IM.nextM IM.arrM IM.ceU IM.ceX (I.L : ℚ) (M : ℚ) M r u cs).val =
        herdPool I M r u cs) ∧
    (∀ (j : ℕ) (c : Rec U X),
      (extendM I IM.nextM IM.arrM IM.ersM IM.wtM IM.ceX (I.L : ℚ) j c).val = extend I j c) ∧
    (∀ (M j r : ℕ) (recs : List (Rec U X)),
      (stepM I IM.nextM IM.arrM IM.ersM IM.wtM IM.ceU IM.ceX (I.L : ℚ) (M : ℚ) M j r recs).val =
        step I M j r recs) ∧
    (∀ (M j r : ℕ) (recs : List (Rec U X)),
      (runFromM I IM.nextM IM.arrM IM.ersM IM.wtM IM.ceU IM.ceX (I.L : ℚ) (M : ℚ) M j r
        recs).val = runFrom I M j r recs) :=
  engAM_vals I IM cI hIM

end CritFPTAS.EngA.N
