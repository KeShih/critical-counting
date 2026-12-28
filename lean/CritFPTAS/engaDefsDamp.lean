import CritFPTAS.engaDefsEng
import CritFPTAS.DampQM
import CritFPTAS.CycleSumBound

/-!
# DAMP-Q (obligation `enga`, v1): proved helpers, statement propositions, conditional assemblies
# (sorry-free)

Design log: `formalization/reports/ENGA-design.md` §12. This module is **sorry-free**; node proof
files `lean/CritFPTAS/engaN_<node>.lean` import it (never the skeleton `DampQNodes.lean`).

## Contents

1. **Proved helpers moved verbatim (v1) from the v0 skeleton `DampQNodes.lean`:** the neighbour
   listing (`mem_nbrBlock`, `mem_nbrList_tail`, `nbrList_spec`, `nbrList_length_le`), the grid
   facts (`onGrid_zero_one`, `onGrid_one_one`; v1 proofs by the `HCBase` lemmas), `dampValid`,
   the rounding (`dampRoundUp_sandwich`, `sizeQ_dampRoundUp_le`), the callback lemmas
   (`dNextM_val` … `dFinM_time`, `dampInstM_honest`), the mirror values (`nbrListM_val`,
   `dampStartM_val`, `dampMM_val`, `foldl_min_eq_inf'`, `dampRoundUpM_val`).
2. **New (v1):** `adjGSM_val`, `adjGSM_time` (the adjacency test of `G[S]`, now built in
   `DampQM.lean` from three kernel atoms), `dampErsLE` (the erased-set bound of the DAMP instance,
   from the v0 consumer check), `dampHatXM_eq` (the engine call of `dampHatXM` in the form of the
   engine statements).
3. **Statement propositions** `P_dampExInt_eq_greenTail`, `P_dampQM_time_of_engine` (the exact
   types of the frozen DAMP nodes; `DampQNodes.lean` checks `example : P_<node> := @<node>`).
4. **Conditional assemblies** (`*_of`): the v0 proofs of `dampTarget_eq`, `dampHatX_err`,
   `dampHatXM_val`, `dampSpecT_dampQ`, `dampQM_val`, and the v1 derivation of `dampQM_time_le` from
   `engAM_time_le`, `engA_size_le` and `dampQM_time_of_engine`.
-/

namespace CritFPTAS.DampQ

open CriticalCounting.Ising.Cost CriticalCounting.Ising.Cost.TimeM CriticalCounting.Walks.Cost
open CritFPTAS.EngA Finset

section Helpers

variable {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}

/-! ## The neighbour listing -/

omit [Fintype V] in
theorem mem_nbrBlock (P : DirectedProblem V d) (v x0 u : V) (j : Fin d) :
    u ∈ nbrBlock P v x0 j ↔ P.slots v (some x0) j = some u ∧ u ∈ P.S := by
  unfold nbrBlock
  rcases e : P.slots v (some x0) j with _ | z
  · simp
  · by_cases hz : z ∈ P.S
    · simp only [if_pos hz, List.mem_singleton, Option.some.injEq]
      constructor
      · rintro rfl; exact ⟨rfl, hz⟩
      · rintro ⟨rfl, -⟩; rfl
    · simp only [if_neg hz, List.not_mem_nil, false_iff, not_and, Option.some.injEq]
      rintro rfl; exact hz

omit [Fintype V] in
theorem mem_nbrList_tail (P : DirectedProblem V d) (v x0 u : V) :
    u ∈ (List.finRange d).flatMap (nbrBlock P v x0) ↔
      ∃ j, P.slots v (some x0) j = some u ∧ u ∈ P.S := by
  simp only [List.mem_flatMap, List.mem_finRange, true_and, mem_nbrBlock]

omit [Fintype V] in
/-- **Node D-NBR.** damp check P3: "`P.slots y (some z)` covers every incoming dart `(x, y)`,
`x ≠ z`, injectively, by `slot_inj` and `slot_cover`". The listing from a neighbour `x0` is a
duplicate-free enumeration of the `H`-neighbourhood. -/
theorem nbrList_spec (P : DirectedProblem V d) (v x0 : V) (h : P.GS.Adj v x0) :
    (nbrList P v x0).Nodup ∧ ∀ u, u ∈ nbrList P v x0 ↔ P.GS.Adj v u := by
  refine ⟨?_, fun u => ?_⟩
  · unfold nbrList
    refine List.nodup_cons.2 ⟨?_, ?_⟩
    · rw [mem_nbrList_tail]
      rintro ⟨j, hj, -⟩
      exact (P.slot_adj v (some x0) j x0 hj).2 rfl
    · refine List.nodup_flatMap.2 ⟨fun j _ => ?_, ?_⟩
      · unfold nbrBlock
        rcases P.slots v (some x0) j with _ | z
        · simp
        · by_cases hz : z ∈ P.S <;> simp [hz]
      · refine (List.nodup_finRange d).pairwise_of_forall_ne fun i _ k _ hik => ?_
        intro z hz hz'
        rw [mem_nbrBlock] at hz hz'
        exact hik (P.slot_inj v (some x0) i k z hz.1 hz'.1)
  · unfold nbrList
    rw [List.mem_cons, mem_nbrList_tail]
    constructor
    · rintro (rfl | ⟨j, hj, hu⟩)
      · exact h
      · exact ⟨(P.slot_adj v (some x0) j u hj).1, h.2.1, hu⟩
    · intro hu
      by_cases hux : u = x0
      · exact Or.inl hux
      · right
        obtain ⟨j, hj⟩ := P.slot_cover v (some x0) u hu.2.2 hu.1
          (fun e => hux (Option.some.inj e).symm) (fun e => by cases e)
          (fun x e => by cases e; exact h.1)
        exact ⟨j, hj, hu.2.2⟩

omit [Fintype V] in
theorem nbrList_length_le (P : DirectedProblem V d) (v x0 : V) :
    (nbrList P v x0).length ≤ d + 1 := by
  unfold nbrList
  rw [List.length_cons, List.length_flatMap]
  have : ∀ j ∈ List.finRange d, (nbrBlock P v x0 j).length ≤ 1 := by
    intro j _
    unfold nbrBlock
    rcases P.slots v (some x0) j with _ | z
    · simp
    · by_cases hz : z ∈ P.S <;> simp [hz]
  have h2 : ((List.finRange d).map fun j => (nbrBlock P v x0 j).length).sum ≤ d := by
    have h3 := List.sum_le_card_nsmul ((List.finRange d).map fun j => (nbrBlock P v x0 j).length) 1
      (by intro x hx; obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hx; exact this j hj)
    simpa using h3
  omega

/-- (v1 reuse: an instance of `HCBase` `OnGrid.zero` and `OnGrid.mono`.) -/
theorem onGrid_zero_one (D : ℕ) : OnGrid D 1 (0 : ℚ) := OnGrid.zero.mono zero_le_one
/-- (v1 reuse: an instance of `HCBase` `OnGrid.natCast`.) -/
theorem onGrid_one_one (D : ℕ) : OnGrid D 1 (1 : ℚ) := by
  simpa using (OnGrid.natCast (D := D) (B := 1) (n := 1) le_rfl)

omit [Fintype V] in
theorem dampValid (hd : 1 ≤ d) (P : DirectedProblem V d) (n : ℕ) (v x0 : V) :
    (dampInst P n v).Valid (d + 1) (dampStart P v x0) := by
  have hd1 : (0 : ℚ) < (d : ℚ) + 1 := by positivity
  have hw0 : OnGrid (d + 1) 1 (1 / ((d : ℚ) + 1)) := by
    refine ⟨1, ?_, ?_⟩
    · push_cast; field_simp
    · rw [abs_of_pos (by positivity)]
      push_cast
      rw [div_le_one hd1]; linarith
  refine ⟨hd, by omega, fun j u ℓ => ?_, fun u => ?_, fun c hc => ?_, fun c hc => ?_, ?_⟩
  · show OnGrid (d + 1) 1 (dWt P v j u ℓ)
    unfold dWt
    rcases dNext P v u ℓ with _ | _ | ⟨_, _⟩
    · exact onGrid_zero_one _
    · exact onGrid_one_one _
    · exact onGrid_one_one _
  · show OnGrid (d + 1) 1 (dFin u)
    rcases u with _ | _ | ⟨_, _⟩
    · exact onGrid_zero_one _
    · exact onGrid_one_one _
    · exact onGrid_zero_one _
  · obtain ⟨u, -, rfl⟩ := List.mem_map.1 hc
    exact onGrid_one_one _
  · obtain ⟨u, -, rfl⟩ := List.mem_map.1 hc
    exact ⟨hw0, by positivity⟩
  · unfold dampStart
    rw [List.map_map]
    simp only [Function.comp_def, List.map_const', List.sum_replicate]
    have hl := nbrList_length_le P v x0
    have : ((nbrList P v x0).length : ℚ) ≤ (d : ℚ) + 1 := by exact_mod_cast hl
    rw [nsmul_eq_mul, mul_one_div, div_le_one hd1]
    exact this

/-! ## The rounding (damp.md Theorem 9; proved) -/

/-- **Node D-ROUND (damp.md Theorem 9, rounding).** "Let `y = 4(n+1)D̂ + 3/2 ≥ 0`. Then
`⌈y⌉/(4(n+1)) ≥ D̂ + 3/(8(n+1)) ≥ D`, `⌈y⌉/(4(n+1)) < D̂ + 3/(8(n+1)) + 1/(4(n+1)) ≤ D + 1/(n+1)`.
… P14 gives `D ≤ 3/4 < 1`, so `min{1,·}` keeps the lower bound and respects the upper one." -/
theorem dampRoundUp_sandwich (n : ℕ) (D : ℝ) (x : ℚ) (hD0 : 0 ≤ D) (hD1 : D ≤ 3 / 4)
    (hx : |(x : ℝ) - D| ≤ 3 / (8 * ((n : ℝ) + 1))) :
    D ≤ (dampRoundUp n x : ℝ) ∧ (dampRoundUp n x : ℝ) ≤ min 1 (D + 1 / ((n : ℝ) + 1)) := by
  have hn0 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  set N : ℝ := 4 * ((n : ℝ) + 1) with hN
  have hN0 : 0 < N := by positivity
  set y : ℚ := 4 * ((n : ℚ) + 1) * x + 3 / 2 with hy
  have hyr : (y : ℝ) = N * x + 3 / 2 := by rw [hy, hN]; push_cast; ring
  obtain ⟨hx1, hx2⟩ := abs_le.1 hx
  have h38 : N * (3 / (8 * ((n : ℝ) + 1))) = 3 / 2 := by rw [hN]; field_simp; ring
  have hyD : N * D ≤ (y : ℝ) := by
    rw [hyr]
    have : N * (D - 3 / (8 * ((n : ℝ) + 1))) ≤ N * x := by
      apply mul_le_mul_of_nonneg_left _ hN0.le; linarith
    rw [mul_sub] at this
    linarith
  have hy0 : (0 : ℚ) ≤ y := by
    have : (0 : ℝ) ≤ y := le_trans (mul_nonneg hN0.le hD0) hyD
    exact_mod_cast this
  set k : ℕ := ⌈y⌉₊ with hk
  have hk1 : (y : ℝ) ≤ k := by exact_mod_cast Nat.le_ceil y
  have hk2 : (k : ℝ) < y + 1 := by exact_mod_cast Nat.ceil_lt_add_one hy0
  have hval : (dampRoundUp n x : ℝ) = min 1 ((k : ℝ) / N) := by
    simp only [dampRoundUp, hN]
    rw [Rat.cast_min]
    push_cast
    rfl
  rw [hval]
  have hlow : D ≤ (k : ℝ) / N := by
    rw [le_div_iff₀ hN0]; linarith
  have hup : (k : ℝ) / N ≤ D + 1 / ((n : ℝ) + 1) := by
    rw [div_le_iff₀ hN0]
    have e1 : (D + 1 / ((n : ℝ) + 1)) * N = N * D + 4 := by rw [hN]; field_simp
    rw [e1]
    have : N * (x : ℝ) ≤ N * (D + 3 / (8 * ((n : ℝ) + 1))) :=
      mul_le_mul_of_nonneg_left (by linarith) hN0.le
    nlinarith
  refine ⟨le_min (by linarith) hlow, min_le_min le_rfl hup⟩

/-- **Node D-BITS (damp.md Theorem 9, size).** "`D⁺ ∈ {a/(4(n+1)) : 0 ≤ a ≤ 4(n+1)} ∪ {1}`, so
`sizeQ(D⁺) ≤ (n+2)^4` by the proof of `dampSpecT_dampRound`." -/
theorem sizeQ_dampRoundUp_le (n : ℕ) (x : ℚ) : sizeQ (dampRoundUp n x) ≤ (n + 2) ^ 4 := by
  set M : ℕ := 4 * (n + 1) with hMdef
  set k : ℕ := ⌈4 * ((n : ℚ) + 1) * x + 3 / 2⌉₊
  have hMq : (4 * ((n : ℚ) + 1)) = (M : ℚ) := by rw [hMdef]; push_cast; ring
  have hval : dampRoundUp n x = min 1 ((k : ℚ) / (M : ℚ)) := by
    rw [show dampRoundUp n x = min 1 ((k : ℚ) / (4 * ((n : ℚ) + 1))) from rfl, hMq]
  rw [hval]
  have h3 : 8 ≤ (n + 2) ^ 3 := (show 8 = 2 ^ 3 from rfl) ▸ Nat.pow_le_pow_left (by omega) 3
  have h4 : (n + 2) ^ 4 = (n + 2) ^ 3 * (n + 2) := pow_succ _ _
  by_cases hkM : k ≤ M
  · rcases le_total 1 ((k : ℚ) / (M : ℚ)) with h | h
    · rw [min_eq_left h, sizeQ_one]; nlinarith
    · rw [min_eq_right h]
      have hs := CriticalCounting.Ising.Cost.sizeQ_div_le (k : ℚ) (M : ℚ)
      have hsk : sizeQ (k : ℚ) ≤ k + 1 := by
        rw [CriticalCounting.Ising.Cost.sizeQ_natCast]
        have := Nat.size_le.2 (Nat.lt_two_pow_self (n := k))
        omega
      have hsM : sizeQ (M : ℚ) ≤ M + 1 := by
        rw [CriticalCounting.Ising.Cost.sizeQ_natCast]
        have := Nat.size_le.2 (Nat.lt_two_pow_self (n := M))
        omega
      have : 2 * M + 2 ≤ (n + 2) ^ 4 := by rw [h4, hMdef]; nlinarith
      omega
  · have hM0 : (0 : ℚ) < M := by rw [hMdef]; positivity
    have h1 : 1 ≤ (k : ℚ) / (M : ℚ) := by
      rw [le_div_iff₀ hM0, one_mul]; exact_mod_cast (Nat.lt_of_not_le hkM).le
    rw [min_eq_left h1, sizeQ_one]; nlinarith

/-! ## The mirror -/

theorem dNextM_val (P : DirectedProblem V d) (v : V) (u : DSt V) (ℓ : Fin d) :
    (dNextM P v u ℓ).val = dNext P v u ℓ := by
  rcases u with _ | _ | ⟨x, y⟩
  · rfl
  · rfl
  · simp only [dNextM, dNext, val_bind, slotM_val]
    cases P.slots y (some x) ℓ with
    | none => rfl
    | some z =>
      simp only [val_bind, memSM_val]
      by_cases hz : z ∈ P.S
      · simp only [hz, decide_true, if_true, val_bind, eqC_val]
        by_cases hzv : z = v <;> simp [hzv]
      · simp [hz]

theorem dNextM_time (P : DirectedProblem V d) (v : V) (u : DSt V) (ℓ : Fin d) :
    (dNextM P v u ℓ).time ≤ 3 * gT V d := by
  rcases u with _ | _ | ⟨x, y⟩
  · simp [dNextM]
  · simp [dNextM]
  · simp only [dNextM, time_bind, slotM_time, slotM_val]
    cases P.slots y (some x) ℓ with
    | none => simp only [time_pure]; omega
    | some z =>
      simp only [time_bind, memSM_time, memSM_val]
      by_cases hz : z ∈ P.S
      · simp only [hz, decide_true, if_true, time_bind, eqC_time, eqC_val]
        by_cases hzv : z = v <;> simp [hzv] <;> omega
      · simp [hz]; omega

theorem dArrM_val (P : DirectedProblem V d) (v : V) (u : DSt V) (ℓ : Fin d) :
    (dArrM P v u ℓ).val = dArr P v u ℓ := by
  rcases u with _ | _ | ⟨x, y⟩
  · rfl
  · rfl
  · simp only [dArrM, dArr, val_bind, slotM_val]
    cases P.slots y (some x) ℓ with
    | none => rfl
    | some z =>
      simp only [val_bind, memSM_val]
      by_cases hz : z ∈ P.S
      · simp only [hz, decide_true, if_true, val_bind, eqC_val]
        by_cases hzv : z = v <;> simp [hzv]
      · simp [hz]

theorem dArrM_time (P : DirectedProblem V d) (v : V) (u : DSt V) (ℓ : Fin d) :
    (dArrM P v u ℓ).time ≤ 3 * gT V d := by
  rcases u with _ | _ | ⟨x, y⟩
  · simp [dArrM]
  · simp [dArrM]
  · simp only [dArrM, time_bind, slotM_time, slotM_val]
    cases P.slots y (some x) ℓ with
    | none => simp only [time_pure]; omega
    | some z =>
      simp only [time_bind, memSM_time, memSM_val]
      by_cases hz : z ∈ P.S
      · simp only [hz, decide_true, if_true, time_bind, eqC_time, eqC_val]
        by_cases hzv : z = v <;> simp [hzv] <;> omega
      · simp [hz]; omega

theorem dErsM_val (P : DirectedProblem V d) (v : V) (u : DSt V) (ℓ : Fin d) :
    (dErsM P v u ℓ).val = dErs P v u ℓ := by
  simp only [dErsM, dErs, val_bind, dArrM_val]
  cases dArr P v u ℓ <;> rfl

theorem dErsM_time (P : DirectedProblem V d) (v : V) (u : DSt V) (ℓ : Fin d) :
    (dErsM P v u ℓ).time ≤ 3 * gT V d := by
  simp only [dErsM, time_bind, dArrM_val]
  have := dArrM_time P v u ℓ
  cases dArr P v u ℓ <;> simpa using this

theorem dWtM_val (P : DirectedProblem V d) (v : V) (j : ℕ) (u : DSt V) (ℓ : Fin d) :
    (dWtM P v u ℓ).val = dWt P v j u ℓ := by
  simp only [dWtM, dWt, val_bind, dNextM_val]
  cases dNext P v u ℓ <;> rfl

theorem dWtM_time (P : DirectedProblem V d) (v : V) (u : DSt V) (ℓ : Fin d) :
    (dWtM P v u ℓ).time ≤ 3 * gT V d := by
  simp only [dWtM, time_bind, dNextM_val]
  have := dNextM_time P v u ℓ
  cases dNext P v u ℓ <;> simpa using this

omit [Fintype V] [DecidableEq V] in
theorem dFinM_val (u : DSt V) : (dFinM u).val = dFin u := by cases u <;> rfl

omit [DecidableEq V] in
theorem dFinM_time (u : DSt V) : (dFinM u).time ≤ 3 * gT V d := by cases u <;> simp [dFinM]

/-- **Node DM-HONEST.** The DAMP callbacks compute the instance; each call costs at most three
graph primitives (a slot lookup, a membership test, a vertex comparison). -/
theorem dampInstM_honest (P : DirectedProblem V d) (n : ℕ) (v : V) :
    (dampInstM P n v).Honest (3 * gT V d) where
  next_val u ℓ := dNextM_val P v u ℓ
  arr_val u ℓ := dArrM_val P v u ℓ
  ers_val u ℓ := dErsM_val P v u ℓ
  wt_val j u ℓ := dWtM_val P v j u ℓ
  fin_val u := dFinM_val u
  next_time u ℓ := dNextM_time P v u ℓ
  arr_time u ℓ := dArrM_time P v u ℓ
  ers_time u ℓ := dErsM_time P v u ℓ
  wt_time _ u ℓ := dWtM_time P v u ℓ
  fin_time u := dFinM_time u

theorem nbrListM_val (P : DirectedProblem V d) (v x0 : V) :
    (nbrListM P v x0).val = nbrList P v x0 := by
  simp only [nbrListM, nbrList, val_bind, val_pure, flatMapL_val]
  congr 1
  refine List.flatMap_congr fun j _ => ?_
  simp only [slotM_val, nbrBlock]
  cases P.slots v (some x0) j with
  | none => rfl
  | some z =>
    simp only [val_bind, memSM_val]
    by_cases hz : z ∈ P.S <;> simp [hz]

theorem dampStartM_val (P : DirectedProblem V d) (v x0 : V) :
    (dampStartM P v x0).val = dampStart P v x0 := by
  simp only [dampStartM, dampStart, val_bind, nbrListM_val, addN, castQ, divQ, val_charge,
    mapL_val, val_pure]
  push_cast
  rfl

theorem dampMM_val (n : ℕ) : (dampMM n).val = dampM n := by
  simp only [dampMM, dampM, val_bind, mulN, addN, val_charge]
  ring

/-- **Node DM-MIN.** The left fold of `min` along a listing of a finset is its `inf'`. -/
theorem foldl_min_eq_inf' {α : Type} [DecidableEq α] (f : α → ℚ) (s : Finset α) (hs : s.Nonempty)
    (x0 : α) (rest : List α) (hl : ∀ a, a ∈ x0 :: rest ↔ a ∈ s) :
    rest.foldl (fun acc x => if f x < acc then f x else acc) (f x0) = s.inf' hs f := by
  set g : ℚ → α → ℚ := fun acc x => if f x < acc then f x else acc
  have hA : ∀ (l : List α) (acc : ℚ), l.foldl g acc ≤ acc ∧ ∀ y ∈ l, l.foldl g acc ≤ f y := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons a l ih =>
      intro acc
      obtain ⟨h1, h2⟩ := ih (g acc a)
      have hg1 : g acc a ≤ acc := by simp only [g]; split_ifs with hh <;> [exact hh.le; exact le_rfl]
      have hg2 : g acc a ≤ f a := by
        simp only [g]; split_ifs with hh <;> [exact le_rfl; exact not_lt.1 hh]
      refine ⟨by simpa using h1.trans hg1, fun y hy => ?_⟩
      rw [List.foldl_cons]
      rcases List.mem_cons.1 hy with rfl | hy
      · exact h1.trans hg2
      · exact h2 y hy
  have hB : ∀ (l : List α) (acc : ℚ), l.foldl g acc = acc ∨ ∃ y ∈ l, l.foldl g acc = f y := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons a l ih =>
      intro acc
      rw [List.foldl_cons]
      rcases ih (g acc a) with h | ⟨y, hy, h⟩
      · rw [h]; simp only [g]
        split_ifs
        · exact Or.inr ⟨a, List.mem_cons_self, rfl⟩
        · exact Or.inl rfl
      · exact Or.inr ⟨y, List.mem_cons_of_mem _ hy, h⟩
  obtain ⟨hA1, hA2⟩ := hA rest (f x0)
  refine le_antisymm ?_ ?_
  · refine Finset.le_inf' hs _ fun a ha => ?_
    rcases List.mem_cons.1 ((hl a).2 ha) with rfl | ha'
    · exact hA1
    · exact hA2 a ha'
  · rcases hB rest (f x0) with h | ⟨y, hy, h⟩
    · rw [h]; exact Finset.inf'_le _ ((hl x0).1 List.mem_cons_self)
    · rw [h]; exact Finset.inf'_le _ ((hl y).1 (List.mem_cons_of_mem _ hy))

/-- **Node DM-RND-VAL.** The mirror of the rounding has the rounding's value. -/
theorem dampRoundUpM_val (n : ℕ) (x : ℚ) : (dampRoundUpM n x).val = dampRoundUp n x := by
  simp only [dampRoundUpM, dampRoundUp, val_bind, addN, mulQ, castQ, addQ, ceilQ, divQ, ltQ,
    val_charge, val_pure]
  push_cast
  set r : ℚ := (⌈4 * ((n : ℚ) + 1) * x + 3 / 2⌉₊ : ℚ) / (4 * ((n : ℚ) + 1))
  by_cases h : 1 < r
  · simp [h, min_eq_left h.le]
  · simp [h, min_eq_right (not_lt.1 h)]

/-! ## New in v1 -/

/-- The adjacency mirror of `G[S]` has the value of `P.GS.Adj`. -/
theorem adjGSM_val (P : DirectedProblem V d) (u v : V) :
    (adjGSM P u v).val = decide (P.GS.Adj u v) := by
  simp only [adjGSM, val_bind, val_pure, adjGM_val, memSM_val]
  by_cases h1 : P.G.Adj u v <;> by_cases h2 : u ∈ P.S <;> by_cases h3 : v ∈ P.S <;>
    simp [h1, h2, h3, DirectedProblem.GS]

theorem adjGSM_time (P : DirectedProblem V d) (u v : V) :
    (adjGSM P u v).time = 3 * gT V d := by
  simp only [adjGSM, time_bind, time_pure, adjGM_time, memSM_time, adjGM_val, memSM_val]
  ring

omit [Fintype V] in
/-- The erased sets of the DAMP instance and of its start records have length `≤ 1`. -/
theorem dampErsLE (P : DirectedProblem V d) (n : ℕ) (v x0 : V) :
    ErsLE (dampInst P n v) (dampStart P v x0) 1 := by
  refine ⟨fun u ℓ => ?_, fun c hc => ?_⟩
  · show (dErs P v u ℓ).length ≤ 1
    unfold dErs; rcases dArr P v u ℓ with _ | z <;> simp
  · obtain ⟨u, -, rfl⟩ := List.mem_map.1 hc; simp

/-- The engine call of `dampHatXM`, written with the fields of `dampInstM` (the form of the engine
statements `engAM_val`, `engAM_time_le`). -/
theorem dampHatXM_eq (P : DirectedProblem V d) (n : ℕ) (v x0 : V) :
    dampHatXM P n v x0 = (do
      let st ← dampStartM P v x0
      let Mn ← dampMM n
      let e ← engAM (dampInst P n v) (dampInstM P n v).nextM (dampInstM P n v).arrM
        (dampInstM P n v).ersM (dampInstM P n v).wtM (dampInstM P n v).finM
        (dampInstM P n v).ceU (dampInstM P n v).ceX Mn st
      let d1 ← addN d 1
      let a ← castQ d1
      let d2 ← mulN 2 d
      let b ← castQ d2
      let c ← divQ a b
      mulQ c e) := rfl

end Helpers

/-! ## The frozen DAMP node statements as propositions (v1) -/

section Props

/-- Node D-TARGET (`dampExInt_eq_greenTail`). -/
def P_dampExInt_eq_greenTail : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] {d : ℕ} (P : DirectedProblem V d) (n : ℕ) (v u : V),
    P.S.card ≤ n → P.GS.Adj v u →
    (exInt (dampInst P n v) 0 (n - 1) (.dart v u) [u] : ℝ) = Walks.greenTail P.GS d 2 u v

/-- Node DM-TIME-OV (`dampQM_time_of_engine`, v1; replaces the v0 node `dampQM_time_le_node`). -/
def P_dampQM_time_of_engine : Prop :=
  ∀ {d : ℕ}, 2 ≤ d → ∀ (CA : ℕ),
    (∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (n : ℕ) (v x0 : V),
      (engAM (dampInst P n v) (dampInstM P n v).nextM (dampInstM P n v).arrM
          (dampInstM P n v).ersM (dampInstM P n v).wtM (dampInstM P n v).finM
          (dampInstM P n v).ceU (dampInstM P n v).ceX (dampM n) (dampStart P v x0)).time ≤
        ((dampInst P n v).s + (dampInst P n v).L + dampM n + Fintype.card (DSt V) + 1 +
          (dampStart P v x0).length + Nat.size (d + 1) + 3 * gT V d + (dampInstM P n v).ceU +
          (dampInstM P n v).ceX + 2) ^ CA) →
    (∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (n : ℕ) (v x0 : V),
      sizeQ (engA (dampInst P n v) (dampM n) (dampStart P v x0)) ≤
        ((dampInst P n v).s + (dampInst P n v).L + dampM n + Nat.size (d + 1) + 2) ^ CA) →
    ∃ C : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (n : ℕ) (v : V)
      (vs : List V), (dampQM vs P n v).time ≤ (vs.length + Fintype.card V + n + 2) ^ C

end Props

/-! ## Conditional assemblies -/

section Of

variable {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}

/-- `target = (2d/(d+1)) · cycleSum`, from `dampExInt_eq_greenTail` (the v0 proof). -/
theorem dampTarget_eq_of (H_dampExInt_eq_greenTail : P_dampExInt_eq_greenTail) (hd : 1 ≤ d)
    (P : DirectedProblem V d) (n : ℕ) (v x0 : V) (hS : P.S.card ≤ n) (h : P.GS.Adj v x0) :
    (target (dampInst P n v) (dampStart P v x0) : ℝ) =
      2 * (d : ℝ) / ((d : ℝ) + 1) * cycleSum P.GS d v := by
  obtain ⟨hnd, hmem⟩ := nbrList_spec P v x0 h
  have hfs : (nbrList P v x0).toFinset = univ.filter (P.GS.Adj v) := by
    ext u; simp [hmem u]
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hd1 : (d : ℝ) + 1 ≠ 0 := by positivity
  have e : (target (dampInst P n v) (dampStart P v x0) : ℝ) =
      ((nbrList P v x0).map fun u => 1 / ((d : ℝ) + 1) * Walks.greenTail P.GS d 2 u v).sum := by
    unfold target dampStart
    rw [List.map_map, Rat.cast_list_sum, List.map_map]
    congr 1
    refine List.map_congr_left fun u hu => ?_
    simp only [Function.comp]
    rw [show (dampInst P n v).s = n - 1 from rfl]
    push_cast
    rw [H_dampExInt_eq_greenTail P n v u hS ((hmem u).1 hu)]
    ring
  rw [e]
  rw [← List.sum_toFinset _ hnd, hfs]
  unfold cycleSum
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  field_simp

/-- **Node D-ERR (damp.md Theorem 9, step 1).** "By Lemma 1 and Theorem 8,
`|D̂ − D| ≤ ((d+1)/(2d))·((n−1)/(2n(n+1))) ≤ ¾ · 1/(2(n+1)) = 3/(8(n+1))`." Proved from
`engA_error` (Theorem 8's bound `(n−1)/√M`, `M = 4n²(n+1)²`), `dampValid`, `dampTarget_eq`. -/
theorem dampHatX_err_of (H_step_error : P_step_error)
    (H_dampExInt_eq_greenTail : P_dampExInt_eq_greenTail) (hd : 2 ≤ d) (P : DirectedProblem V d) (n : ℕ) (v x0 : V)
    (hS : P.S.card ≤ n) (h : P.GS.Adj v x0) :
    |(dampHatX P n v x0 : ℝ) - cycleSum P.GS d v| ≤ 3 / (8 * ((n : ℝ) + 1)) := by
  -- `n ≥ 2`: `v ≠ x0` both lie in `S`
  have hvS : v ∈ P.S := h.2.1
  have hxS : x0 ∈ P.S := h.2.2
  have hne : v ≠ x0 := fun e => P.GS.loopless.irrefl v (e ▸ h)
  have hn2 : 2 ≤ n := by
    have : ({v, x0} : Finset V) ⊆ P.S := by
      intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl <;> assumption
    have := Finset.card_le_card this
    rw [Finset.card_pair hne] at this; omega
  have hd1 : 1 ≤ d := by omega
  have hM : 1 ≤ dampM n := by
    have : 0 < dampM n := by unfold dampM; positivity
    omega
  have herr := engA_error_of H_step_error (dampInst P n v) (dampStart P v x0) (d + 1) (dampM n)
    (dampValid hd1 P n v x0) hM
  rw [dampTarget_eq_of H_dampExInt_eq_greenTail hd1 P n v x0 hS h] at herr
  have hsq : Real.sqrt (dampM n : ℝ) = 2 * n * (n + 1) := by
    rw [show (dampM n : ℝ) = (2 * n * (n + 1)) ^ 2 by unfold dampM; push_cast; ring]
    exact Real.sqrt_sq (by positivity)
  rw [hsq] at herr
  have hs : ((dampInst P n v).s : ℝ) ≤ n - 1 := by
    show ((n - 1 : ℕ) : ℝ) ≤ n - 1
    rw [Nat.cast_sub (by omega)]; simp
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn2
  set E := (engA (dampInst P n v) (dampM n) (dampStart P v x0) : ℝ)
  set D := cycleSum P.GS d v
  have e1 : (dampHatX P n v x0 : ℝ) - D = ((d : ℝ) + 1) / (2 * d) * (E - 2 * d / (d + 1) * D) := by
    simp only [dampHatX, E]; push_cast; field_simp
  rw [e1, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < ((d : ℝ) + 1) / (2 * d))]
  have hc : ((d : ℝ) + 1) / (2 * d) ≤ 3 / 4 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have hb : ((dampInst P n v).s : ℝ) / (2 * n * (n + 1)) ≤ 1 / (2 * (n + 1)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  calc ((d : ℝ) + 1) / (2 * d) * |E - 2 * d / (d + 1) * D|
      ≤ 3 / 4 * (1 / (2 * (n + 1))) :=
        mul_le_mul hc (herr.trans hb) (abs_nonneg _) (by norm_num)
    _ = 3 / (8 * ((n : ℝ) + 1)) := by field_simp; ring

/-- The value of one run's mirror, from `engAM_val` (the post-freeze v0 proof). -/
theorem dampHatXM_val_of (H_engAM_val : P_engAM_val) (P : DirectedProblem V d) (n : ℕ)
    (v x0 : V) : (dampHatXM P n v x0).val = dampHatX P n v x0 := by
  rw [dampHatXM_eq]
  simp only [val_bind, dampStartM_val, dampMM_val,
    H_engAM_val (dampInst P n v) (dampInstM P n v) _ (dampInstM_honest P n v), addN, castQ, mulN,
    divQ, mulQ, val_charge, dampHatX]
  push_cast
  ring

end Of

/-- **DAMP-Q meets the unchanged damping specification**, from `step_error` and
`dampExInt_eq_greenTail` (the v0 proof of `dampSpecT_dampQ`). -/
theorem dampSpecT_dampQ_of (H_step_error : P_step_error)
    (H_dampExInt_eq_greenTail : P_dampExInt_eq_greenTail) {d : ℕ} (hd : 2 ≤ d) :
    DampSpecT (dampQ (d := d)) := by
  refine ⟨4, fun V _ _ P n hS => ⟨fun v => ?_, fun v => ?_⟩⟩
  · by_cases hN : (nbrs P v).Nonempty
    · have hval : dampQ V P n v = dampRoundUp n (dampHat P n v) := by
        simp only [dampQ, if_pos hN]
      show cycleSum P.GS d v ≤ ((dampQ V P n v : ℚ) : ℝ) ∧
        ((dampQ V P n v : ℚ) : ℝ) ≤ min 1 (cycleSum P.GS d v + 1 / ((n : ℝ) + 1))
      rw [hval]
      obtain ⟨x0, hx0, he⟩ := Finset.exists_mem_eq_inf' hN (dampHatX P n v)
      have hadj : P.GS.Adj v x0 := (Finset.mem_filter.1 hx0).2
      have herr : |(dampHat P n v : ℝ) - cycleSum P.GS d v| ≤ 3 / (8 * ((n : ℝ) + 1)) := by
        rw [dampHat, dif_pos hN, he]
        exact dampHatX_err_of H_step_error H_dampExInt_eq_greenTail hd P n v x0 hS hadj
      exact dampRoundUp_sandwich n _ _ (cycleSum_nonneg' P.GS d v)
        (cycleSum_le_three_quarters d hd P.GS (fun w => P.GS_degree_le w) v) herr
    · have hval : dampQ V P n v = 0 := by simp only [dampQ, if_neg hN]
      have hD : cycleSum P.GS d v = 0 := by
        have h0 : univ.filter (P.GS.Adj v) = ∅ := Finset.not_nonempty_iff_eq_empty.1 hN
        unfold cycleSum; rw [h0]; simp
      show cycleSum P.GS d v ≤ ((dampQ V P n v : ℚ) : ℝ) ∧
        ((dampQ V P n v : ℚ) : ℝ) ≤ min 1 (cycleSum P.GS d v + 1 / ((n : ℝ) + 1))
      rw [hval, hD]
      refine ⟨by simp, ?_⟩
      simp only [Rat.cast_zero, zero_add, le_min_iff]
      exact ⟨by norm_num, by positivity⟩
  · by_cases hN : (nbrs P v).Nonempty
    · have hval : dampQ V P n v = dampRoundUp n (dampHat P n v) := by
        simp only [dampQ, if_pos hN]
      rw [hval]; exact sizeQ_dampRoundUp_le n _
    · have hval : dampQ V P n v = 0 := by simp only [dampQ, if_neg hN]
      rw [hval, sizeQ_zero]
      exact Nat.one_le_pow _ _ (by omega)

/-- **The value of the DAMP mirror** for a complete vertex list, from `engAM_val` (the v0 proof of
`dampQM_val`, with the v1 adjacency mirror). -/
theorem dampQM_val_of (H_engAM_val : P_engAM_val) {d : ℕ} (V : Type) [Fintype V]
    [DecidableEq V] (P : DirectedProblem V d) (n : ℕ) (v : V) (vs : List V)
    (hvs : ∀ u, u ∈ vs) : (dampQM vs P n v).val = dampQ V P n v := by
  have hfil : (CriticalCounting.Ising.Cost.filterL (fun u => adjGSM P v u) vs).val =
      vs.filter fun u => decide (P.GS.Adj v u) := by
    simp only [CriticalCounting.Ising.Cost.filterL_val, adjGSM_val]
  have hmemN : ∀ a, a ∈ vs.filter (fun u => decide (P.GS.Adj v u)) ↔ a ∈ nbrs P v := by
    intro a; simp [nbrs, hvs a]
  unfold dampQM
  simp only [CriticalCounting.Ising.Cost.TimeM.val_bind, hfil]
  rcases hN : vs.filter (fun u => decide (P.GS.Adj v u)) with _ | ⟨x0, rest⟩
  · -- no neighbour
    have hne : ¬ (nbrs P v).Nonempty := by
      rintro ⟨a, ha⟩
      have := (hmemN a).2 ha
      rw [hN] at this; simp at this
    simp only [CriticalCounting.Ising.Cost.TimeM.val_pure, dampQ, if_neg hne]
  · have hN' : ∀ a, a ∈ x0 :: rest ↔ a ∈ nbrs P v := by
      intro a; rw [← hN]; exact hmemN a
    have hne : (nbrs P v).Nonempty := ⟨x0, (hN' x0).1 (List.mem_cons_self)⟩
    simp only [CriticalCounting.Ising.Cost.TimeM.val_bind, dampHatXM_val_of H_engAM_val]
    rw [CriticalCounting.Walks.Cost.foldlL_val _
      (fun acc x => if dampHatX P n v x < acc then dampHatX P n v x else acc)
      (fun b a => by simp [dampHatXM_val_of H_engAM_val])]
    rw [dampRoundUpM_val, foldl_min_eq_inf' (dampHatX P n v) (nbrs P v) hne x0 rest hN']
    simp only [dampQ, if_pos hne, dampHat, dif_pos hne]

/-- **The time of the DAMP mirror**, from the engine nodes `engAM_time_le`, `engA_size_le` and
the DAMP node `dampQM_time_of_engine` (v1; in v0 the target was the node `dampQM_time_le_node`
verbatim). The engine statements are instantiated at the DAMP instance: `U = DSt V`, `X = V`,
`I = dampInst P n v`, `IM = dampInstM P n v`, `start = dampStart P v x0`, `M = dampM n`,
`D = d + 1` (`dampValid`), `nE = 1` (`dampErsLE`), `cI = 3·gT V d` (`dampInstM_honest`). -/
theorem dampQM_time_le_of (H_engAM_time_le : P_engAM_time_le) (H_engA_size_le : P_engA_size_le)
    (H_dampQM_time_of_engine : P_dampQM_time_of_engine) {d : ℕ} (hd : 2 ≤ d) :
    ∃ C : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V]
      (P : DirectedProblem V d) (n : ℕ) (v : V) (vs : List V),
        (dampQM vs P n v).time ≤ (vs.length + Fintype.card V + n + 2) ^ C := by
  obtain ⟨C₁, h₁⟩ := H_engAM_time_le
  obtain ⟨C₂, h₂⟩ := H_engA_size_le
  refine H_dampQM_time_of_engine hd (max C₁ C₂) (fun V _ _ P n v x0 => ?_)
    (fun V _ _ P n v x0 => ?_)
  · exact (h₁ (DSt V) V (dampInst P n v) (dampInstM P n v) (dampStart P v x0) (dampM n) (d + 1) 1
      (3 * gT V d) (dampValid (by omega) P n v x0) (dampErsLE P n v x0)
      (dampInstM_honest P n v)).trans (Nat.pow_le_pow_right (by omega) (le_max_left _ _))
  · exact (h₂ (DSt V) V (dampInst P n v) (dampStart P v x0) (d + 1) (dampM n)
      (dampValid (by omega) P n v x0)).trans (Nat.pow_le_pow_right (by omega) (le_max_right _ _))

end CritFPTAS.DampQ
