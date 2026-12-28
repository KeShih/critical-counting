import CritFPTAS.MSARunDefs

namespace CritFPTAS.MSARun

open CriticalCounting.Ising.Cost CriticalCounting.Ising.Cost.TimeM
open CriticalCounting.Walks.Cost (anyL_val eqC_val flatMapL_val)
open CritFPTAS.EngA (slotM_val memSM_val)
open CritFPTAS.KEnum

variable {d : ℕ} {V : Type} [Fintype V] [DecidableEq V]

private theorem lookD_map {α β : Type} [DecidableEq α] {xs : List α} {x : α}
    (f : α → β) (b : β) (hx : x ∈ xs) : lookD xs (xs.map f) x b = f x := by
  unfold lookD
  induction xs with
  | nil => simp at hx
  | cons a xs ih =>
    by_cases ha : a = x
    · simp [ha, List.find?_cons]
    · simp [List.find?_cons, ha, ih ((List.mem_cons.mp hx).resolve_left (Ne.symm ha))]

private theorem inRM_val (P : DirectedProblem V d) (o : TrialReport V d) (z : V) :
    (inRM P o z).val = decide (z ∈ P.decodeR o) := by
  have he (v : V) (m : MoveType V d) :
      z ∈ (CITNM.earlierLM P m.1 v m.2).val ↔ z ∈ P.earlierAt v m.1 m.2 := by
    refine Iff.trans ?_ (CITN.N.kcol_split_mem_earlierL P ⟨∅, v, m.1⟩ m.2 z)
    simp only [CITNM.earlierLM, val_bind, filterL_val, ltN_val, flatMapL_val, slotM_val,
      CITN.earlierL, List.mem_flatMap, List.mem_filterMap]
    refine exists_congr fun j => and_congr Iff.rfl ?_
    cases P.slots v m.1 (m.2.1 j) <;> simp [eq_comm]
  rw [Bool.eq_iff_iff]
  simp only [inRM, val_bind, val_pure, memSM_val, anyL_val, eqC_val, Bool.and_eq_true,
    Bool.not_eq_true', Bool.eq_false_iff, List.any_eq_true, decide_eq_true_eq, exists_eq_right,
    DirectedProblem.decodeR, Finset.mem_sdiff, Finset.mem_filter, P.mem_delSet]
  refine and_congr Iff.rfl (not_congr ?_)
  simp only [List.any_eq_true]
  constructor
  · rintro ⟨e, ho, h⟩
    rcases e with ⟨v, mt⟩
    cases hmt : mt with
    | none => simp [hmt] at h
    | some m =>
      refine ⟨⟨v, some m⟩, hmt ▸ ho, m, rfl, ?_⟩
      simp only [hmt, val_bind, anyL_val, eqC_val, List.any_eq_true, decide_eq_true_eq] at h
      obtain ⟨y, hy, rfl⟩ := h
      exact (he v m).mp hy
  · rintro ⟨⟨v, mt⟩, ho, m, hm, hz⟩
    change mt = some m at hm
    cases hm
    refine ⟨⟨v, some m⟩, ho, ?_⟩
    simp only [val_bind, anyL_val, eqC_val, List.any_eq_true, decide_eq_true_eq]
    exact ⟨z, (he v m).mpr hz, rfl⟩

private theorem seenM_val (P : DirectedProblem V d) (o : TrialReport V d)
    (v : V) (p : Option V) (js : List (Fin d)) :
    (seenM P o v p js).val = P.seen (P.decodeR o) v p js := by
  induction js generalizing v p with
  | nil => rfl
  | cons j js ih =>
    simp only [seenM, DirectedProblem.seen, val_bind, slotM_val]
    cases P.slots v p j with
    | none => cases js <;> rfl
    | some u =>
      simp only [val_bind, inRM_val, decide_eq_true_eq]
      split
      · exact ih _ _
      · cases js <;> rfl

private theorem sameM_val (d : ℕ) (a b : Seen V) :
    (sameM d a b).val = Seen.same a b := by
  cases a <;> cases b <;> rfl

/-- The decoded list key agrees with the local key of IntegT4KFac.lean:285. -/
theorem decKeyM_val_proof (P : DirectedProblem V d) (rt : ℕ) (p : Option V) (cur : V)
    (o : TrialReport V d) :
    keyOfL rt (decKeyM P rt p cur o).val = I4.decKey P rt p cur o := by
  have paths (s : SlotPath d rt) : s ∈ spathsL d rt := by
    obtain ⟨k, f⟩ := s
    exact List.mem_flatMap.mpr ⟨k, List.mem_finRange k, List.mem_map.mpr
      ⟨f, MSATab.mem_funsL (fun a => List.mem_finRange a) _ f, rfl⟩⟩
  simp only [keyOfL, decKeyM, val_bind, val_pure, mapL_val, flatMapL_val, lettersQM_val,
    slotM_val, seenM_val, sameM_val, List.flatMap_map, List.map_map, Function.comp_def,
    I4.decKey, I4.locKey, DirectedProblem.ballView]
  refine Prod.ext (Prod.ext (funext fun s => ?_) (funext fun s => funext fun t => ?_))
    (funext fun ℓ => ?_)
  · exact lookD_map _ _ (paths s)
  · have hp : (s, t) ∈ spairsL d rt :=
      List.mem_flatMap.mpr ⟨s, paths s, List.mem_map.mpr ⟨t, paths t, rfl⟩⟩
    simpa only [spairsL, List.map_flatMap, List.map_map, Function.comp_def] using
      lookD_map (fun q : SlotPath d rt × SlotPath d rt =>
        Seen.same (P.seen (P.decodeR o) cur p (List.ofFn q.1.2))
          (P.seen (P.decodeR o) cur p (List.ofFn q.2.2))) false hp
  · simp only [lookD_map _ _ (mem_lettersQ d ℓ), DirectedProblem.step]
    cases P.slots cur p (ℓ.1 ℓ.2) with
    | none => rfl
    | some u => by_cases hu : u ∈ P.decodeR o <;> simp [inRM_val, hu]

end CritFPTAS.MSARun
