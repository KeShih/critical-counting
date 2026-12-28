import CritFPTAS.LinOracleTKeys
import Mathlib.Data.Fintype.Perm

/-!
# K-ENUM: canonical enumerations over an abstract vertex type (pure definitions)

Obligation `klakit` (computable layer, Step 2), specification
`reports/simplify/COMPUTABLE-SIMPLIFIED.md` §2 row K-ENUM:

> K-ENUM | canonical enumeration over abstract `V` | slot-BFS from `P.root` with letter order
> `Fin d` (`slot_inj`, `slot_cover`), `Multiset.map` over `univ`, dedup by `DecidableEq`

and §3 Step 2 "K-ENUM: `dartsQ P`, `effKeysList`".  Design log `reports/KLA-design.md` §6.

`V` carries only `DecidableEq` (no order, no `Fintype` needed for the data); `Finset.toList` is never
used (guard G3).  The order is generated from the problem itself:

* `dartsQ P n` — the darts reachable from `(none, P.root)` by slot moves into `S`, in breadth-first
  order (slot order `Fin d` inside a dart, deduplicated after each round), after `n` rounds.  With
  `P.S.card ≤ n` it contains the dart of every run (`RunInv.card`: a run has at most `|S|` moves).
* `lettersQ d` — all letters `Equiv.Perm (Fin d) × Fin d` (Mathlib's computable `permsOfList`).
* `pastTypesL`, `reportsL`, `outcomesL`, `effKeysL` — the effective past types, trial reports,
  joint outcomes and keys, enumerated from a given dart list and letter list; `effKeysList P n sE t`
  uses `dartsQ P n` and `lettersQ d`; `effKeysAtL`/`effKeysAtList P n sE j` are the keys of the
  single layer `j` (v1).  The table supports are `Finset`s; their enumeration is an
  explicit input `sE : SuppEnum 𝔗` (a list per context with the same members): the order of a
  table's support is part of the table's representation, not derivable from `V`.

The keys enumerated are those a run can query (past types only from run darts), a subset of the
`Finset` `LOT.effKeys` (which allows every `G[S]`-neighbour as an arrival tail).
-/

namespace CritFPTAS.KEnum

/-- The product of a list of lists (all choices, lexicographic). -/
def listProd {α : Type*} : List (List α) → List (List α)
  | [] => [[]]
  | xs :: rest =>
    let R := listProd rest
    xs.flatMap fun a => R.map fun r => a :: r

/-- All letters, in a canonical order. -/
def lettersQ (d : ℕ) : List (Letter d) :=
  (permsOfList (List.finRange d)).flatMap fun π => (List.finRange d).map fun i => (π, i)

section Darts

variable {V : Type*} [DecidableEq V] {d : ℕ}

/-- The slot successors of a dart `(p, c)` in slot order: `(some c, u)` for `u = slots c p j ∈ S`. -/
def dartSucc (P : DirectedProblem V d) (x : Option V × V) : List (Option V × V) :=
  (List.finRange d).flatMap fun j =>
    match P.slots x.2 x.1 j with
    | none => []
    | some u => if u ∈ P.S then [(some x.2, u)] else []

/-- One breadth-first round: every dart followed by its successors, deduplicated. -/
def dartStep (P : DirectedProblem V d) (L : List (Option V × V)) : List (Option V × V) :=
  (L.flatMap fun x => x :: dartSucc P x).dedup

/-- `k` breadth-first rounds from the root dart `(none, root)`. -/
def dartsIter (P : DirectedProblem V d) : ℕ → List (Option V × V)
  | 0 => [(none, P.root)]
  | k + 1 => dartStep P (dartsIter P k)

/-- **The canonical dart list**: `n` rounds (complete for `P.S.card ≤ n`). -/
def dartsQ (P : DirectedProblem V d) (n : ℕ) : List (Option V × V) := dartsIter P n

/-- Effective past types of a vertex `a`, from a dart list `Ds` and a letter list `Ls`: `none`, and
`some (p, ℓ)` for every listed dart `(p, a)` into `a` and every letter. -/
def pastTypesL (Ls : List (Letter d)) (Ds : List (Option V × V)) (a : V) :
    List (Option (MoveType V d)) :=
  none :: Ds.flatMap fun x => if x.2 = a then Ls.map fun ℓ => some (x.1, ℓ) else []

/-- Effective reports of a tuple: each address paired with one of its effective past types. -/
def reportsL (Ls : List (Letter d)) (Ds : List (Option V × V)) : List V → List (TrialReport V d)
  | [] => [[]]
  | a :: T =>
    let R := reportsL Ls Ds T
    (pastTypesL Ls Ds a).flatMap fun h => R.map fun r => (a, h) :: r

/-- **An enumeration of the supports of a public table**: one list per trial and context, with the
same members as the `Finset` support.  (Inhabited for every table, e.g. by `Finset.toList`; a
computable table construction supplies a computable one.) -/
structure SuppEnum (𝔗 : PublicTable V d) where
  /-- the support lists -/
  L : Fin 𝔗.k → ℕ → Option V → V → Letter d → List (List V)
  /-- they enumerate the supports -/
  mem_iff : ∀ i t p c ℓ T, T ∈ L i t p c ℓ ↔ T ∈ 𝔗.supp i t p c ℓ

/-- Effective joint outcomes (as lists of trial reports) at the context `(j, p, c, ℓ)`. -/
def outcomesL {𝔗 : PublicTable V d} (Ls : List (Letter d)) (Ds : List (Option V × V))
    (sE : SuppEnum 𝔗) (j : ℕ) (p : Option V) (c : V) (ℓ : Letter d) :
    List (List (TrialReport V d)) :=
  listProd ((List.finRange 𝔗.k).map fun i => (sE.L i j p c ℓ).flatMap (reportsL Ls Ds))

/-- The effective keys of level `t` from a dart list and a letter list. -/
def effKeysL {𝔗 : PublicTable V d} (Ls : List (Letter d)) (Ds : List (Option V × V))
    (sE : SuppEnum 𝔗) (t : ℕ) : List (TKey V d) :=
  (List.range t).flatMap fun j => Ds.flatMap fun x => Ls.flatMap fun ℓ =>
    (outcomesL Ls Ds sE j x.1 x.2 ℓ).map fun o => ((j, x.1, x.2, ℓ, o) : TKey V d)

/-- **The canonical effective-key list** of level `t`. -/
def effKeysList (P : DirectedProblem V d) (n : ℕ) {𝔗 : PublicTable V d} (sE : SuppEnum 𝔗)
    (t : ℕ) : List (TKey V d) :=
  effKeysL (lettersQ d) (dartsQ P n) sE t

/-- The effective keys of the single layer `j` from a dart list and a letter list (v1, statement
review P6: CIT's `keysAt` is per layer).  `effKeysL Ls Ds sE t` is, definitionally, the union of
these lists over `j < t` (`effKeysL_eq_flatMap`, by `rfl`). -/
def effKeysAtL {𝔗 : PublicTable V d} (Ls : List (Letter d)) (Ds : List (Option V × V))
    (sE : SuppEnum 𝔗) (j : ℕ) : List (TKey V d) :=
  Ds.flatMap fun x => Ls.flatMap fun ℓ =>
    (outcomesL Ls Ds sE j x.1 x.2 ℓ).map fun o => ((j, x.1, x.2, ℓ, o) : TKey V d)

/-- **The canonical effective-key list of the layer `j`** (v1). -/
def effKeysAtList (P : DirectedProblem V d) (n : ℕ) {𝔗 : PublicTable V d} (sE : SuppEnum 𝔗)
    (j : ℕ) : List (TKey V d) :=
  effKeysAtL (lettersQ d) (dartsQ P n) sE j

end Darts

end CritFPTAS.KEnum
