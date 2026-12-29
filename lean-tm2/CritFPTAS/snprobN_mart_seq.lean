import CritFPTAS.SCProbDefs
import Mathlib.Data.List.GetD

/-!
# SCPROB v1 node `mart_seq` (MART on finite sequential experiments)

Design: `formalization/reports/SCPROB-design.md` §11.2 (MART-CANON, instance map for M2) and §12
(node-file convention, hint for `mart_seq`).  Frozen statement: `SCProbNodes.lean:95`
(`CritFPTAS.SCProb.mart_seq`).

Source (G8 S2): "On a finite filtered probability space (𝔽_j), let Y_j ≥ 0 be 𝔽_j-measurable and
A_j be 𝔽_{j−1}-measurable with E[Y_j|𝔽_{j−1}] ≤ e^{A_j}. Then E[∏_j Y_j e^{−A_j}] ≤ 1, by backward
induction."

## Proof (canonical route, `may_assume`: `mart_nn`, `seq_ex_bridge`)

The sequence-model sum is rewritten by `seq_ex_bridge` as `ex (listKer a₀ κ) n []` of the
integrand read on padded lists, and the kernel-model MART `mart_nn` is applied from the empty
history to the list step functionals
`Y' v a = Y_{|v|}(seqOfList a₀ (v ++ [a]))`, `A' v = A_{|v|}(seqOfList a₀ v)` (for `|v| < n`;
`1` and `0` beyond the horizon).  The fibre bound of `mart_nn` is `hstep` at the padded sequence
of the history (with `hYp`: `seqOfList a₀ (v ++ [a])` and `Function.update (seqOfList a₀ v) |v| a`
agree on the coordinates `≤ |v|`); the integrands agree on lists of length `n`
(`mart_seq_pathProd`: `pathProd` along `v` is the product over the coordinates `< |v|` at any
sequence agreeing with `v` there; `hYp`, `hAp`).

Main theorem `N.mart_seq_proof` (name requested by the workflow) and the convention alias
`N.mart_seq` (design report §12.2), same type.  No `sorry`; the only hypotheses beyond the frozen
statement are the two `may_assume` nodes (both proved in their own node files), so the assembled
`mart_seq` is unconditional.

Reused: `CriticalCounting.HardCore.Walk.Entropy.ex_congr`; `CritFPTAS.SCProb.pathProd_nil`,
`pathProd_concat` (`SCProbKernel`); `seqOfList`, `listKer` (`SCProbDefs`); Mathlib
`List.getD_append`, `List.getD_append_right`, `Finset.prod_insert`, `Finset.filter_true_of_mem`.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.SCProb.N

open Finset Real
open CriticalCounting.HardCore.Walk.Entropy (IsKernel ex ex_congr)

variable {α : Type*} [Fintype α]

/-- `seqOfList` of an extended history agrees with `seqOfList` of the history below its length. -/
private theorem mart_seq_seqOfList_concat {n : ℕ} (a₀ : α) (v : List α) (a : α) (i : Fin n)
    (hi : (i : ℕ) < v.length) :
    (seqOfList a₀ (v ++ [a]) : Fin n → α) i = (seqOfList a₀ v : Fin n → α) i := by
  simp only [seqOfList]
  exact List.getD_append _ _ _ _ hi

/-- The new letter sits at the old length. -/
private theorem mart_seq_seqOfList_last {n : ℕ} (a₀ : α) (v : List α) (a : α) (i : Fin n)
    (hi : (i : ℕ) = v.length) :
    (seqOfList a₀ (v ++ [a]) : Fin n → α) i = a := by
  simp only [seqOfList]
  rw [List.getD_append_right _ _ _ _ hi.ge, hi, Nat.sub_self]
  exact List.getD_cons_zero

/-- `pathProd` of the list step functional along a history `v` (`|v| ≤ n`) is the product over the
coordinates `< |v|` at any sequence `ω` agreeing with the padded history there. -/
private theorem mart_seq_pathProd {n : ℕ} (a₀ : α) (Y A : Fin n → (Fin n → α) → ℝ)
    (hYp : ∀ j ω ω', (∀ i, i ≤ j → ω i = ω' i) → Y j ω = Y j ω')
    (hAp : ∀ j ω ω', (∀ i, i < j → ω i = ω' i) → A j ω = A j ω') (v : List α) :
    v.length ≤ n → ∀ ω : Fin n → α,
      (∀ i : Fin n, (i : ℕ) < v.length → ω i = (seqOfList a₀ v : Fin n → α) i) →
      pathProd (fun v a =>
          (if h : v.length < n then Y ⟨v.length, h⟩ (seqOfList a₀ (v ++ [a])) else 1) *
            Real.exp (-(if h : v.length < n then A ⟨v.length, h⟩ (seqOfList a₀ v) else 0))) v =
        ∏ j ∈ univ.filter (fun j : Fin n => (j : ℕ) < v.length), (Y j ω * Real.exp (-A j ω)) := by
  classical
  induction v using List.reverseRecOn with
  | nil =>
    intro _ ω _
    simp
  | append_singleton v a ih =>
    intro hlen ω hω
    simp only [List.length_append, List.length_singleton] at hlen hω ⊢
    have hv : v.length < n := by omega
    have hω' : ∀ i : Fin n, (i : ℕ) < v.length → ω i = (seqOfList a₀ v : Fin n → α) i :=
      fun i hi => by
        rw [hω i (by omega), mart_seq_seqOfList_concat a₀ v a i hi]
    rw [pathProd_concat, ih (by omega) ω hω', dif_pos hv, dif_pos hv]
    have hYj : Y ⟨v.length, hv⟩ (seqOfList a₀ (v ++ [a])) = Y ⟨v.length, hv⟩ ω :=
      hYp _ _ _ fun i hi => (hω i (by have h' : (i : ℕ) ≤ v.length := hi; omega)).symm
    have hAj : A ⟨v.length, hv⟩ (seqOfList a₀ v) = A ⟨v.length, hv⟩ ω :=
      hAp _ _ _ fun i hi => (hω' i hi).symm
    have hset : univ.filter (fun i : Fin n => (i : ℕ) < v.length + 1) =
        insert ⟨v.length, hv⟩ (univ.filter (fun i : Fin n => (i : ℕ) < v.length)) := by
      ext i
      simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]
      omega
    have hnot : (⟨v.length, hv⟩ : Fin n) ∉ univ.filter (fun i : Fin n => (i : ℕ) < v.length) := by
      simp
    rw [hset, prod_insert hnot, hYj, hAj]
    ring

/-- **node `mart_seq`** (`may_assume`: `mart_nn`, `seq_ex_bridge`, as explicit hypotheses
specialised to the node's `α`).  Frozen statement `SCProbNodes.lean:95`. -/
theorem mart_seq_proof
    (H_mart_nn : ∀ (κ : List α → α → ℝ) (hκ : ∀ v a, 0 ≤ κ v a) (Y : List α → α → ℝ)
      (A : List α → ℝ) (hY : ∀ v a, 0 ≤ Y v a) (n : ℕ) (w : List α)
      (hmean : ∀ u : List α, u.length < n →
        ∑ a, κ (w ++ u) a * Y (w ++ u) a ≤ Real.exp (A (w ++ u))),
      ex κ n w (pathProd fun v a => Y v a * Real.exp (-A v)) ≤
        pathProd (fun v a => Y v a * Real.exp (-A v)) w)
    (H_seq_ex_bridge : ∀ {n : ℕ} (a₀ : α) (κ : Fin n → (Fin n → α) → α → ℝ)
      (hκp : ∀ j ω ω', (∀ i, i < j → ω i = ω' i) → κ j ω = κ j ω') (G : (Fin n → α) → ℝ),
      ∑ ω, (∏ j, κ j ω (ω j)) * G ω = ex (listKer a₀ κ) n [] (fun l => G (seqOfList a₀ l)))
    {n : ℕ} (κ : Fin n → (Fin n → α) → α → ℝ) (hκ0 : ∀ j ω a, 0 ≤ κ j ω a)
    (hκp : ∀ j ω ω', (∀ i, i < j → ω i = ω' i) → κ j ω = κ j ω')
    (Y A : Fin n → (Fin n → α) → ℝ) (hY0 : ∀ j ω, 0 ≤ Y j ω)
    (hYp : ∀ j ω ω', (∀ i, i ≤ j → ω i = ω' i) → Y j ω = Y j ω')
    (hAp : ∀ j ω ω', (∀ i, i < j → ω i = ω' i) → A j ω = A j ω')
    (hstep : ∀ j ω, ∑ a, κ j ω a * Y j (Function.update ω j a) ≤ Real.exp (A j ω)) :
    ∑ ω, (∏ j, κ j ω (ω j)) * ∏ j, (Y j ω * Real.exp (-A j ω)) ≤ 1 := by
  classical
  rcases isEmpty_or_nonempty α with hα | ⟨⟨a₀⟩⟩
  · cases n with
    | zero => simp
    | succ n => simp
  -- the list step functionals of `mart_nn`
  let Y' : List α → α → ℝ := fun v a =>
    if h : v.length < n then Y ⟨v.length, h⟩ (seqOfList a₀ (v ++ [a])) else 1
  let A' : List α → ℝ := fun v =>
    if h : v.length < n then A ⟨v.length, h⟩ (seqOfList a₀ v) else 0
  have hκ' : ∀ v a, 0 ≤ listKer a₀ κ v a := fun v a => by
    unfold listKer; split_ifs
    · exact hκ0 _ _ _
    · exact le_rfl
  have hY'0 : ∀ v a, 0 ≤ Y' v a := fun v a => by
    simp only [Y']; split_ifs
    · exact hY0 _ _
    · exact zero_le_one
  have hmean : ∀ u : List α, u.length < n →
      ∑ a, listKer a₀ κ ([] ++ u) a * Y' ([] ++ u) a ≤ Real.exp (A' ([] ++ u)) := by
    intro u hu
    simp only [List.nil_append, listKer, Y', A', dif_pos hu]
    refine le_of_eq_of_le (sum_congr rfl fun a _ => ?_) (hstep ⟨u.length, hu⟩ (seqOfList a₀ u))
    congr 1
    refine hYp _ _ _ fun i hi => ?_
    have h' : (i : ℕ) ≤ u.length := hi
    rcases Nat.lt_or_eq_of_le h' with hlt | heq
    · rw [mart_seq_seqOfList_concat a₀ u a i hlt, Function.update_of_ne]
      intro h
      rw [h] at hlt
      exact lt_irrefl _ hlt
    · have hij : i = ⟨u.length, hu⟩ := Fin.ext heq
      rw [mart_seq_seqOfList_last a₀ u a i heq, hij, Function.update_self]
  have hM := H_mart_nn (listKer a₀ κ) hκ' Y' A' hY'0 n [] hmean
  rw [pathProd_nil] at hM
  refine (H_seq_ex_bridge a₀ κ hκp (fun ω => ∏ j, (Y j ω * Real.exp (-A j ω)))).trans_le ?_
  refine le_of_eq_of_le (ex_congr n [] fun u hu => ?_) hM
  simp only [List.nil_append]
  have hP := mart_seq_pathProd a₀ Y A hYp hAp u hu.le (seqOfList a₀ u) (fun i _ => rfl)
  rw [hu, filter_true_of_mem fun j _ => j.2] at hP
  exact hP.symm

/-- **node `mart_seq`** under the node-file convention name (design report §12.2): the frozen
statement `CritFPTAS.SCProb.mart_seq` verbatim, preceded by its `may_assume` hypotheses. -/
theorem mart_seq
    (H_mart_nn : ∀ (κ : List α → α → ℝ) (hκ : ∀ v a, 0 ≤ κ v a) (Y : List α → α → ℝ)
      (A : List α → ℝ) (hY : ∀ v a, 0 ≤ Y v a) (n : ℕ) (w : List α)
      (hmean : ∀ u : List α, u.length < n →
        ∑ a, κ (w ++ u) a * Y (w ++ u) a ≤ Real.exp (A (w ++ u))),
      ex κ n w (pathProd fun v a => Y v a * Real.exp (-A v)) ≤
        pathProd (fun v a => Y v a * Real.exp (-A v)) w)
    (H_seq_ex_bridge : ∀ {n : ℕ} (a₀ : α) (κ : Fin n → (Fin n → α) → α → ℝ)
      (hκp : ∀ j ω ω', (∀ i, i < j → ω i = ω' i) → κ j ω = κ j ω') (G : (Fin n → α) → ℝ),
      ∑ ω, (∏ j, κ j ω (ω j)) * G ω = ex (listKer a₀ κ) n [] (fun l => G (seqOfList a₀ l)))
    {n : ℕ} (κ : Fin n → (Fin n → α) → α → ℝ) (hκ0 : ∀ j ω a, 0 ≤ κ j ω a)
    (hκp : ∀ j ω ω', (∀ i, i < j → ω i = ω' i) → κ j ω = κ j ω')
    (Y A : Fin n → (Fin n → α) → ℝ) (hY0 : ∀ j ω, 0 ≤ Y j ω)
    (hYp : ∀ j ω ω', (∀ i, i ≤ j → ω i = ω' i) → Y j ω = Y j ω')
    (hAp : ∀ j ω ω', (∀ i, i < j → ω i = ω' i) → A j ω = A j ω')
    (hstep : ∀ j ω, ∑ a, κ j ω a * Y j (Function.update ω j a) ≤ Real.exp (A j ω)) :
    ∑ ω, (∏ j, κ j ω (ω j)) * ∏ j, (Y j ω * Real.exp (-A j ω)) ≤ 1 :=
  mart_seq_proof H_mart_nn H_seq_ex_bridge κ hκ0 hκp Y A hY0 hYp hAp hstep

end CritFPTAS.SCProb.N
