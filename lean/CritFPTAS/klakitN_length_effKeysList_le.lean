import CritFPTAS.klakitDefsEnum
import CriticalCounting.Walks.Cost.HCBase

/-!
# klakit node `length_effKeysList_le` (number of keys of level `t`)

Frozen statement: `KEnumNodes.lean:34` (`CritFPTAS.KEnum.length_effKeysList_le`, `section Darts`);
design report `formalization/reports/KLA-design.md` §12.5–§12.6 (node 25).  Node-file convention
(§12.5): namespace `CritFPTAS.KEnum.N`, the skeleton's `open Finset` and `section Darts` variable
line, main theorem `length_effKeysList_le` with the frozen statement verbatim, preceded (after the
node's own `[Fintype V]` binder, before its explicit binders) by one explicit hypothesis for the
single `may_assume` entry: `H_length_effKeysAtList_le`, whose type is the frozen statement of
`length_effKeysAtList_le` (`KEnumNodes.lean:51`) verbatim, specialised to the node's `V` and `d`.
The alias `length_effKeysList_le_proof` (same type) is the name requested by the workflow task.

Source: the frozen docstring, "The number of enumerated keys (cf. `LOT.card_effKeys_le`): with
support lists of length `≤ N` and tuples of length `≤ m`, at most `t·|S|(d+2)·d!d·N^k·q^{km}`,
`q = qEff d`."

## Proof

`effKeysList P n sE t = (List.range t).flatMap (effKeysAtList P n sE)` (`effKeysList_eq_flatMap`,
`rfl`, klakitDefsEnum); `List.length_flatMap` turns the length into the sum over `j < t` of the
per-layer lengths, each `≤ B := |S|(d+2)·d!d·N^k·q^{km}` by `H_length_effKeysAtList_le`; the old
project's `hc_sum_map_le_mul` (Walks/Cost/HCBase) bounds the sum by `|range t| · B = t · B`, and
`Nat.mul_assoc` rearranges `t · (a · b · c)` into `t · a · b · c`.
-/

namespace CritFPTAS.KEnum.N

open Finset

section Darts

variable {V : Type} [DecidableEq V] {d : ℕ}

set_option linter.unusedVariables false in
/-- **[PROVED from `length_effKeysAtList_le`]** The number of enumerated keys (cf.
`LOT.card_effKeys_le`): with support lists of length `≤ N` and tuples of length `≤ m`, at most
`t·|S|(d+2)·d!d·N^k·q^{km}`, `q = qEff d`.  (The linter option only silences the unused binder
names `hN`, `hm` inside the verbatim type of `H_length_effKeysAtList_le`.) -/
theorem length_effKeysList_le [Fintype V]
    (H_length_effKeysAtList_le : ∀ (P : DirectedProblem V d) (n : ℕ)
      {𝔗 : PublicTable V d} (sE : SuppEnum 𝔗) (j N m : ℕ)
      (hN : ∀ i j p c ℓ, (sE.L i j p c ℓ).length ≤ N) (hm : 𝔗.TupleLenLE m),
      (effKeysAtList P n sE j).length ≤
        (P.S.card * (d + 2)) * (d.factorial * d) * (N ^ 𝔗.k * qEff d ^ (𝔗.k * m)))
    (P : DirectedProblem V d) (n : ℕ)
    {𝔗 : PublicTable V d} (sE : SuppEnum 𝔗) (t N m : ℕ)
    (hN : ∀ i j p c ℓ, (sE.L i j p c ℓ).length ≤ N) (hm : 𝔗.TupleLenLE m) :
    (effKeysList P n sE t).length ≤
      t * (P.S.card * (d + 2)) * (d.factorial * d) * (N ^ 𝔗.k * qEff d ^ (𝔗.k * m)) := by
  rw [effKeysList_eq_flatMap, List.length_flatMap]
  have h := CriticalCounting.Walks.Cost.hc_sum_map_le_mul (List.range t)
    (fun j => (effKeysAtList P n sE j).length)
    (fun j _ => H_length_effKeysAtList_le P n sE j N m hN hm)
  rw [List.length_range] at h
  refine h.trans (le_of_eq ?_)
  simp only [Nat.mul_assoc]

set_option linter.unusedVariables false in
/-- The same theorem under the name requested by the workflow task. -/
theorem length_effKeysList_le_proof [Fintype V]
    (H_length_effKeysAtList_le : ∀ (P : DirectedProblem V d) (n : ℕ)
      {𝔗 : PublicTable V d} (sE : SuppEnum 𝔗) (j N m : ℕ)
      (hN : ∀ i j p c ℓ, (sE.L i j p c ℓ).length ≤ N) (hm : 𝔗.TupleLenLE m),
      (effKeysAtList P n sE j).length ≤
        (P.S.card * (d + 2)) * (d.factorial * d) * (N ^ 𝔗.k * qEff d ^ (𝔗.k * m)))
    (P : DirectedProblem V d) (n : ℕ)
    {𝔗 : PublicTable V d} (sE : SuppEnum 𝔗) (t N m : ℕ)
    (hN : ∀ i j p c ℓ, (sE.L i j p c ℓ).length ≤ N) (hm : 𝔗.TupleLenLE m) :
    (effKeysList P n sE t).length ≤
      t * (P.S.card * (d + 2)) * (d.factorial * d) * (N ^ 𝔗.k * qEff d ^ (𝔗.k * m)) :=
  length_effKeysList_le H_length_effKeysAtList_le P n sE t N m hN hm

end Darts

end CritFPTAS.KEnum.N
