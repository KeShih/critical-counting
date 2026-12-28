import CritFPTAS.SCProbKernel
import CritFPTAS.SCProbDefs

/-!
# SCPROB v1 node `seq_ex_bridge` (MART-CANON, SEQ-BRIDGE)

Frozen statement: `SCProbNodes.lean:84` (`CritFPTAS.SCProb.seq_ex_bridge`); design report
`formalization/reports/SCPROB-design.md` §11.2, §12.3.  `may_assume`: none.

A finite sequential experiment on `Fin n → α` whose kernels `κ j ω` depend on `ω` only through
`ω_{<j}` is the kernel model `ex` with the list kernel `listKer a₀ κ`.

Proof: `ex_eq_sum` (SCProbKernel) writes `ex` as `Σ_u exW κ' n [] u · F (List.ofFn u)`;
`seq_ex_bridge_exW_eq_prod` unfolds the weights `exW κ' m w u` as the product of the kernel along the
prefixes `w ++ (List.ofFn u).take i`; at `w = []` the prefix of length `i` read as a sequence agrees
with `u` below `i`, so predictability (`hκp`) gives `κ i u`; finally `seqOfList a₀ (List.ofFn u) = u`.

Reused: `CritFPTAS.SCProb.ex_eq_sum`, `CritFPTAS.SCProb.exW` (SCProbKernel),
`CritFPTAS.SCProb.seqOfList`, `CritFPTAS.SCProb.listKer` (SCProbDefs),
`CriticalCounting.HardCore.Walk.Entropy.ex`; Mathlib/core `Fin.prod_univ_succ`, `List.ofFn_succ`,
`List.take_succ_cons`, `List.getD_eq_getElem?_getD`, `List.getElem?_take`, `List.getElem?_ofFn`.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.SCProb.N

open Finset
open CriticalCounting.HardCore.Walk.Entropy (ex)

variable {α : Type*} [Fintype α]

/-- The explicit weight `exW κ' m w u` is the product of the kernel along the prefixes of the
continuation `u`: `∏_{i<m} κ' (w ++ u_{<i}) (u_i)`. -/
theorem seq_ex_bridge_exW_eq_prod (κ' : List α → α → ℝ) (m : ℕ) (w : List α) (u : Fin m → α) :
    exW κ' m w u = ∏ i : Fin m, κ' (w ++ (List.ofFn u).take (i : ℕ)) (u i) := by
  induction m generalizing w with
  | zero => simp [exW]
  | succ m ih =>
    rw [Fin.prod_univ_succ]
    simp only [exW]
    rw [ih]
    congr 1
    · simp
    · have ht : Fin.tail u = fun k => u k.succ := rfl
      refine Finset.prod_congr rfl fun i _ => ?_
      simp [List.ofFn_succ, ht]

/-- The length-`i` prefix of `List.ofFn u`, read as a sequence padded with `a₀`, agrees with `u`
below `i`. -/
theorem seq_ex_bridge_seqOfList_take {n : ℕ} (a₀ : α) (u : Fin n → α) (i : ℕ) (j : Fin n)
    (hj : (j : ℕ) < i) : seqOfList a₀ ((List.ofFn u).take i) j = u j := by
  simp only [seqOfList, List.getD_eq_getElem?_getD, List.getElem?_take, if_pos hj,
    List.getElem?_ofFn]
  simp

/-- `seqOfList a₀` inverts `List.ofFn` on sequences of the same length. -/
theorem seq_ex_bridge_seqOfList_ofFn {n : ℕ} (a₀ : α) (u : Fin n → α) :
    seqOfList a₀ (List.ofFn u) = u := by
  funext j
  simp [seqOfList, List.getD_eq_getElem?_getD]

/-- `listKer a₀ κ` at a history of length `i < n` is `κ i` at its padded sequence. -/
theorem seq_ex_bridge_listKer_of_length {n : ℕ} (a₀ : α) (κ : Fin n → (Fin n → α) → α → ℝ)
    (v : List α) (i : Fin n) (hv : v.length = (i : ℕ)) (a : α) :
    listKer a₀ κ v a = κ i (seqOfList a₀ v) a := by
  have h : v.length < n := hv ▸ i.2
  have hi : (⟨v.length, h⟩ : Fin n) = i := Fin.ext hv
  simp only [listKer, dif_pos h, hi]

/-- **SEQ-BRIDGE**, proof of the frozen statement `CritFPTAS.SCProb.seq_ex_bridge`
(`SCProbNodes.lean:84`), statement verbatim.
Source (statement review 2026-12-23, item 2): "Option (b): add a bridge lemma
`∑ ω, K.law ω * G ω = ex κ' n [] G'`". -/
theorem seq_ex_bridge_proof {n : ℕ} (a₀ : α) (κ : Fin n → (Fin n → α) → α → ℝ)
    (hκp : ∀ j ω ω', (∀ i, i < j → ω i = ω' i) → κ j ω = κ j ω') (G : (Fin n → α) → ℝ) :
    ∑ ω, (∏ j, κ j ω (ω j)) * G ω = ex (listKer a₀ κ) n [] (fun l => G (seqOfList a₀ l)) := by
  rw [ex_eq_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [List.nil_append, seq_ex_bridge_seqOfList_ofFn, seq_ex_bridge_exW_eq_prod]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [List.nil_append,
    seq_ex_bridge_listKer_of_length a₀ κ _ i (by simp)]
  rw [hκp i u (seqOfList a₀ ((List.ofFn u).take (i : ℕ)))
    (fun j hj => (seq_ex_bridge_seqOfList_take a₀ u i j hj).symm)]

/-- **SEQ-BRIDGE** under the node-file convention name (design report §12.2): the frozen statement
`CritFPTAS.SCProb.seq_ex_bridge`, verbatim (`may_assume`: none). -/
theorem seq_ex_bridge {n : ℕ} (a₀ : α) (κ : Fin n → (Fin n → α) → α → ℝ)
    (hκp : ∀ j ω ω', (∀ i, i < j → ω i = ω' i) → κ j ω = κ j ω') (G : (Fin n → α) → ℝ) :
    ∑ ω, (∏ j, κ j ω (ω j)) * G ω = ex (listKer a₀ κ) n [] (fun l => G (seqOfList a₀ l)) :=
  seq_ex_bridge_proof a₀ κ hκp G

end CritFPTAS.SCProb.N
