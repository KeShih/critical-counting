import CritFPTAS.klakitDefsEnum
import CriticalCounting.Walks.Cost.HCBase

/-!
# klakit node `length_effKeysAtList_le` (number of keys of one layer)

Frozen statement: `KEnumNodes.lean:51` (`CritFPTAS.KEnum.length_effKeysAtList_le`, `section Darts`,
new in v1, statement review P6); design report `formalization/reports/KLA-design.md` §12.5–§12.6
(node 27).  Node-file convention (§12.5): namespace `CritFPTAS.KEnum.N`, the skeleton's
`open Finset` and `section Darts` variable line, main theorem `length_effKeysAtList_le` with the
frozen statement verbatim, preceded (after the node's own `[Fintype V]` binder, before its explicit
binders) by one explicit hypothesis for the single `may_assume` entry: `H_length_pastTypesL_le`,
whose type is the frozen statement of `length_pastTypesL_le` (`KEnumNodes.lean:45`) verbatim,
specialised to the node's `V` and `d` (and its `[Fintype V]` instance).  The alias
`length_effKeysAtList_le_proof` (same type) is the name requested by the workflow task.

Source: the frozen docstring, "The number of keys of one layer (the per-layer form of
`length_effKeysList_le`): at most `|S|(d+2)·d!d·N^k·q^{km}`, `q = qEff d`."

## Proof

`effKeysAtList P n sE j` is `Ds.flatMap (x ↦ Ls.flatMap (ℓ ↦ (outcomesL … j x.1 x.2 ℓ).map _))`
with `Ds = dartsQ P n`, `Ls = lettersQ d`.  By `List.length_flatMap` and the old project's
`hc_sum_map_le_mul` (Walks/Cost/HCBase) its length is at most `|Ds| · (|Ls| · B)` with
`B = N^k·q^{km}` a bound on every outcome list; `|Ds| ≤ |S|(d+2)` (`length_dartsQ_le`) and
`|Ls| = d!·d` (`length_lettersQ`).  The outcome bound: `outcomesL` is `listProd` of `k` lists,
each `(sE.L i j p c ℓ).flatMap (reportsL Ls Ds)`, of length `≤ N · q^m` (at most `N` tuples `T`,
each with `|reportsL T| ≤ q^{|T|} ≤ q^m`: `H_length_pastTypesL_le`, `T ∈ supp` by `sE.mem_iff`,
`|T| ≤ m` by `hm`, `q ≥ 1`); `|listProd Xs| ≤ B'^{|Xs|}` when every factor is `≤ B'`; and
`(N q^m)^k = N^k q^{km}` (`mul_pow`, `pow_mul`).
-/

namespace CritFPTAS.KEnum.N

open Finset

section Darts

variable {V : Type} [DecidableEq V] {d : ℕ}

/-- **[PROVED] (helper)** A product of lists each of length `≤ B` has at most `B^{|Ls|}` members. -/
theorem length_effKeysAtList_le_listProd {α : Type*} {B : ℕ} :
    ∀ (Ls : List (List α)), (∀ xs ∈ Ls, xs.length ≤ B) → (listProd Ls).length ≤ B ^ Ls.length
  | [], _ => by simp [listProd]
  | xs :: rest, h => by
    have ih := length_effKeysAtList_le_listProd rest
      (fun ys hys => h ys (List.mem_cons_of_mem _ hys))
    have hxs := h xs List.mem_cons_self
    simp only [listProd, List.length_flatMap, List.length_map, List.map_const',
      List.sum_replicate, smul_eq_mul, List.length_cons, pow_succ]
    calc xs.length * (listProd rest).length ≤ B * B ^ rest.length := Nat.mul_le_mul hxs ih
      _ = B ^ rest.length * B := Nat.mul_comm _ _

/-- **[PROVED] (helper)** With at most `q` listed past types per vertex, a tuple `T` has at most
`q^{|T|}` listed reports. -/
theorem length_effKeysAtList_le_reportsL (Ls : List (Letter d)) (Ds : List (Option V × V))
    {q : ℕ} (hq : ∀ a, (pastTypesL Ls Ds a).length ≤ q) :
    ∀ T : List V, (reportsL Ls Ds T).length ≤ q ^ T.length
  | [] => by simp [reportsL]
  | a :: T => by
    have ih := length_effKeysAtList_le_reportsL Ls Ds hq T
    simp only [reportsL, List.length_flatMap, List.length_map, List.map_const',
      List.sum_replicate, smul_eq_mul, List.length_cons, pow_succ]
    calc (pastTypesL Ls Ds a).length * (reportsL Ls Ds T).length ≤ q * q ^ T.length :=
          Nat.mul_le_mul (hq a) ih
      _ = q ^ T.length * q := Nat.mul_comm _ _

set_option linter.unusedVariables false in
/-- **[PROVED from `length_pastTypesL_le`] (v1, statement review P6) The number of keys of one
layer** (the per-layer form of `length_effKeysList_le`): at most `|S|(d+2)·d!d·N^k·q^{km}`,
`q = qEff d`. -/
theorem length_effKeysAtList_le [Fintype V]
    (H_length_pastTypesL_le : ∀ (P : DirectedProblem V d) (n : ℕ) (a : V),
      (pastTypesL (lettersQ d) (dartsQ P n) a).length ≤ qEff d)
    (P : DirectedProblem V d) (n : ℕ)
    {𝔗 : PublicTable V d} (sE : SuppEnum 𝔗) (j N m : ℕ)
    (hN : ∀ i j p c ℓ, (sE.L i j p c ℓ).length ≤ N) (hm : 𝔗.TupleLenLE m) :
    (effKeysAtList P n sE j).length ≤
      (P.S.card * (d + 2)) * (d.factorial * d) * (N ^ 𝔗.k * qEff d ^ (𝔗.k * m)) := by
  have hq1 : 1 ≤ qEff d := by unfold qEff; omega
  -- reports of one listed tuple
  have hrep : ∀ i p c ℓ T, T ∈ sE.L i j p c ℓ →
      (reportsL (lettersQ d) (dartsQ P n) T).length ≤ qEff d ^ m := by
    intro i p c ℓ T hT
    have hlen : T.length ≤ m := hm i j p c ℓ T ((sE.mem_iff _ _ _ _ _ _).1 hT)
    exact (length_effKeysAtList_le_reportsL _ _ (H_length_pastTypesL_le P n) T).trans
      (Nat.pow_le_pow_right hq1 hlen)
  -- joint outcomes of one context
  have hout : ∀ p c ℓ, (outcomesL (lettersQ d) (dartsQ P n) sE j p c ℓ).length ≤
      N ^ 𝔗.k * qEff d ^ (𝔗.k * m) := by
    intro p c ℓ
    unfold outcomesL
    refine (length_effKeysAtList_le_listProd (B := N * qEff d ^ m) _ ?_).trans (le_of_eq ?_)
    · intro xs hxs
      obtain ⟨i, -, rfl⟩ := List.mem_map.1 hxs
      rw [List.length_flatMap]
      refine (CriticalCounting.Walks.Cost.hc_sum_map_le_mul (sE.L i j p c ℓ)
        (fun T => (reportsL (lettersQ d) (dartsQ P n) T).length)
        (fun T hT => hrep i p c ℓ T hT)).trans ?_
      exact Nat.mul_le_mul_right _ (hN i j p c ℓ)
    · rw [List.length_map, List.length_finRange, mul_pow, ← pow_mul, Nat.mul_comm m]
  -- the layer
  unfold effKeysAtList effKeysAtL
  rw [List.length_flatMap]
  refine (CriticalCounting.Walks.Cost.hc_sum_map_le_mul (dartsQ P n) _
    (c := d.factorial * d * (N ^ 𝔗.k * qEff d ^ (𝔗.k * m))) ?_).trans ?_
  · intro x _
    rw [List.length_flatMap]
    refine (CriticalCounting.Walks.Cost.hc_sum_map_le_mul (lettersQ d) _
      (c := N ^ 𝔗.k * qEff d ^ (𝔗.k * m)) ?_).trans (le_of_eq ?_)
    · intro ℓ _
      rw [List.length_map]
      exact hout _ _ _
    · rw [length_lettersQ]
  · rw [Nat.mul_assoc (P.S.card * (d + 2))]
    exact Nat.mul_le_mul_right _ (length_dartsQ_le P n)

set_option linter.unusedVariables false in
/-- The same theorem under the name requested by the workflow task. -/
theorem length_effKeysAtList_le_proof [Fintype V]
    (H_length_pastTypesL_le : ∀ (P : DirectedProblem V d) (n : ℕ) (a : V),
      (pastTypesL (lettersQ d) (dartsQ P n) a).length ≤ qEff d)
    (P : DirectedProblem V d) (n : ℕ)
    {𝔗 : PublicTable V d} (sE : SuppEnum 𝔗) (j N m : ℕ)
    (hN : ∀ i j p c ℓ, (sE.L i j p c ℓ).length ≤ N) (hm : 𝔗.TupleLenLE m) :
    (effKeysAtList P n sE j).length ≤
      (P.S.card * (d + 2)) * (d.factorial * d) * (N ^ 𝔗.k * qEff d ^ (𝔗.k * m)) :=
  length_effKeysAtList_le H_length_pastTypesL_le P n sE j N m hN hm

end Darts

end CritFPTAS.KEnum.N
