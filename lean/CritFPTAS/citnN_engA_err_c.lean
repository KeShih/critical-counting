import CritFPTAS.citnDefsNodes

/-!
# citn node `engA_err_c` (Node CN-A: ENGINE-A accuracy on the CIT-N instances)

Frozen statement: `lean/CritFPTAS/CITNNodes.lean`, theorem `CritFPTAS.CITN.engA_err_c` (v1); its
type is `P_engA_err_c` (`citnDefsNodes.lean`).  Proved here as `N.engA_err_c`, assuming no other
node (`may_assume` empty; the interface hypothesis `EngASpecStmt` is part of the statement).
Written by the planner to validate the node-file convention (design report §12.6).

Source (contact.md §5.3, Corollary 3): "`|T̂ − T| ≤ s/√M` with the **exact** Gram"; the instance is
valid when the final weight lies on a grid `1/D` with modulus `≤ 1` (the unary weights are `0/1`,
the start record has weight and mass `1`).

## Proof

Apply the accuracy clause of `EngASpecStmt` (= `EngA.engA_spec` v1) to the instance
`cInst P cs K s fin`, the start list `[cStart P cs.J K]`, the trivial honest mirrors (`pure` of the
instance's functions, price `0`), `nE = d + 1` and the given grid `D`:
- `Valid`: `L = nL d = d!·d > 0` (`length_lettersQ`); every unary weight of `cStep` is `0` or `1`
  (`engA_err_c_wt01`), hence on every grid; the final weight is on the grid by hypothesis; the
  start record has weight and mass `1`.
- `ErsLE`: an erased set of `cStep` is `[]` or `c :: earlierL …`, of length `≤ d + 1`.
- `Honest`: the values hold by `rfl`, the times are `0`.

## Reuse

`CriticalCounting.Walks.Cost.OnGrid.zero`, `.mono`, `.natCast` (HCBase; as in `engaDefsDamp`'s
`onGrid_zero_one`, `onGrid_one_one`); `CritFPTAS.KEnum.length_lettersQ` (klakitDefsEnum); Mathlib
`List.length_filterMap_le`, `List.length_filter_le`, `List.length_finRange`, `Nat.factorial_pos`.
-/

namespace CritFPTAS.CITN.N

open CritFPTAS CritFPTAS.CITN CritFPTAS.EngA CritFPTAS.KEnum
open CriticalCounting.Walks.Cost (OnGrid)

/-- `0` and `1` lie on every grid with modulus `1`. -/
private theorem engA_err_c_grid01 (D : ℕ) (x : ℚ) (hx : x = 0 ∨ x = 1) : OnGrid D 1 x := by
  rcases hx with rfl | rfl
  · exact CriticalCounting.Walks.Cost.OnGrid.zero.mono zero_le_one
  · simpa using (CriticalCounting.Walks.Cost.OnGrid.natCast (D := D) (B := 1) (n := 1) le_rfl)

/-- The unary weight of a move of the counter automaton is `0` or `1`. -/
theorem engA_err_c_wt01 {V : Type} [DecidableEq V] {d : ℕ} (P : DirectedProblem V d)
    (cs : CSpec V d) (K : ℕ) (u : CSt V cs.J K) (ℓ : Letter d) :
    (cStep P cs K u ℓ).2.2.2 = 0 ∨ (cStep P cs K u ℓ).2.2.2 = 1 := by
  unfold cStep
  rcases u with ⟨_ | ⟨p, c⟩, a, b, t⟩
  · simp
  · dsimp only
    split
    · simp
    · split_ifs <;> simp

/-- The earlier slots of a move are at most `d`. -/
theorem engA_err_c_earlierL_le {V : Type} [DecidableEq V] {d : ℕ} (P : DirectedProblem V d)
    (p : Option V) (c : V) (ℓ : Letter d) : (earlierL P p c ℓ).length ≤ d := by
  unfold earlierL
  exact (List.length_filterMap_le _ _).trans ((List.length_filter_le _ _).trans (by simp))

/-- The erased set of a move of the counter automaton has length at most `d + 1`. -/
theorem engA_err_c_ers_le {V : Type} [DecidableEq V] {d : ℕ} (P : DirectedProblem V d)
    (cs : CSpec V d) (K : ℕ) (u : CSt V cs.J K) (ℓ : Letter d) :
    (cStep P cs K u ℓ).2.2.1.length ≤ d + 1 := by
  unfold cStep
  rcases u with ⟨_ | ⟨p, c⟩, a, b, t⟩
  · simp
  · dsimp only
    split
    · simp
    · split_ifs <;> simp [engA_err_c_earlierL_le P p c ℓ]

/-- **Node CN-A (ENGINE-A accuracy on the CIT-N instances), from the interface `engA_spec`.**
Source (Corollary 3): "`|T̂ − T| ≤ s/√M` with the **exact** Gram"; the instance is valid when the
final weight lies on a grid `1/D` with modulus `≤ 1` (the unary weights are `0/1`, the start record
has weight and mass `1`). -/
theorem engA_err_c : P_engA_err_c := by
  intro V _ _ d hEA hd P cs K s fin D hD hfin M hM
  obtain ⟨C, hC⟩ := hEA
  let I : Inst (CSt V cs.J K) V := cInst P cs K s fin
  let IM : InstM I :=
    ⟨fun u ℓ => pure (I.next u ℓ), fun u ℓ => pure (I.arr u ℓ), fun u ℓ => pure (I.ers u ℓ),
      fun j u ℓ => pure (I.wt j u ℓ), fun u => pure (I.fin u), 0, 0⟩
  have hL : 0 < I.L := by
    show 0 < (lettersQ d).length
    rw [length_lettersQ]
    exact Nat.mul_pos (Nat.factorial_pos d) hd
  have hV : I.Valid D [cStart P cs.J K] :=
    { L_pos := hL
      D_pos := hD
      wt_grid := fun _ u ℓ => engA_err_c_grid01 D _ (engA_err_c_wt01 P cs K u (letQ ℓ))
      fin_grid := hfin
      start_w := by
        intro c hc
        rw [List.mem_singleton] at hc
        subst hc
        exact engA_err_c_grid01 D _ (Or.inr rfl)
      start_m := by
        intro c hc
        rw [List.mem_singleton] at hc
        subst hc
        exact ⟨engA_err_c_grid01 D _ (Or.inr rfl), zero_le_one⟩
      mass_le := by simp [cStart] }
  have hE : ErsLE I [cStart P cs.J K] (d + 1) := by
    refine ⟨fun u ℓ => engA_err_c_ers_le P cs K u (letQ ℓ), ?_⟩
    intro c hc
    rw [List.mem_singleton] at hc
    subst hc
    simp [cStart]
  have hH : IM.Honest 0 :=
    { next_val := fun _ _ => rfl
      arr_val := fun _ _ => rfl
      ers_val := fun _ _ => rfl
      wt_val := fun _ _ _ => rfl
      fin_val := fun _ => rfl
      next_time := fun _ _ => le_rfl
      arr_time := fun _ _ => le_rfl
      ers_time := fun _ _ => le_rfl
      wt_time := fun _ _ _ => le_rfl
      fin_time := fun _ => le_rfl }
  exact (hC (CSt V cs.J K) V I IM [cStart P cs.J K] M D (d + 1) 0 hV hE hH hM).1

end CritFPTAS.CITN.N
