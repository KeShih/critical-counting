import CriticalCounting.Integration.Tapes.CachedMessages

/-!
# First-order integer message tables

The reference equations in CachedMessages are function-valued. In compiled
code tabulating inside a function returning a lookup function can repeat
the tabulation at every query. Here the constructor returns actual lists of
integers. Its recursive argument is a *list* of rows, and lookup never
calls the constructor. The old equations remain the proof specification.

Integration notes (review). Scope. This module adds list-based ('first-order') counterparts of the CachedMessages definitions. packed dom f is the key-value list dom.map (i, f i), which is definitionally the list inside cache. readJournal Z reads a Journal (a list of node rows) and falls back to the boundary function Z on a miss. installRow prepends one row computed by updateRow from the current journal. buildJournal installs rows for nodes tc−1, …, 0 under the same guard (k < tc ∧ tc ≤ N) as rows. totalList is the root product read from buildJournal … tc. The proved content is the set of exact identities with the existing specification. fetch_packed_mem is cache_mem restated. read_install covers one step. read_build (readJournal Z (buildJournal … k) = rows … k) holds for every k, every Z and every dom, with no hypotheses. totalList_eq (totalList … roots = total roots …) is also unconditional. So every theorem stated for rows/total, including Data.rows_cast, total_cast and rows_bound, transfers to the journal through these equalities. The magnitude bound on stored journal cells is not stated separately; it follows by composing read_build with rows_bound. build_cells (k ≤ tc ≤ N) counts stored list entries, k·dom.length, including any duplicates in dom. It is not an evaluation count, bit bound, memory bound or time bound. There is no cost model. Phrases such as 'actual lists of integers', 'first-order', 'lookup never calls the constructor', 'share the tail' and '@[noinline]' describe the syntactic shape of the definitions and the intended compiled behaviour. None of them is a proved property of the generated code. The boundary function Z, which is leafZ in ScaledInput, is re-evaluated at every miss. Lookups scan the journal and each row linearly. The author's inspection of generated C and the toy call counts (258 vs 18 kernel calls on a three-node chain; 16 vs 4 Gram callbacks) are informal. They were taken on the helper's combined check file, not on these split modules, and are not reproduced in the repository. The CachedMessages definitions stay as the proof specification; this module does not replace their theorems. Contributed through the Dot helper handoff resumed-forecast-20261213/ising-first-order-journal (journal-verified/FirstOrder.lean, installed verbatim).

Contributed through the Dot helper handoff resumed-forecast-20261213/ising-first-order-journal (journal-verified/FirstOrder.lean, sha256 a60e13f0...); rechecked here.
-/

set_option linter.unusedSectionVars false
open Finset

namespace CriticalCounting.Integration.Tapes.Compact.DP

/-- A strict list of keys and integer values, not an indexed function. -/
@[noinline] def packed {α : Type*} (dom : List α) (f : α → ℤ) : List (α × ℤ) :=
  dom.map fun i => (i, f i)

theorem fetch_packed_mem {α : Type*} [DecidableEq α] (dom : List α) (f : α → ℤ)
    (i : α) (hi : i ∈ dom) : fetch i (packed dom f) = f i :=
  cache_mem dom f i hi

theorem packed_length {α : Type*} (dom : List α) (f : α → ℤ) :
    (packed dom f).length = dom.length := by simp [packed]

abbrev Journal (N : ℕ) (σ : Type*) := List (Fin N × List (Option σ × ℤ))

variable {N : ℕ} {σ : Type*} [Fintype σ] [DecidableEq σ]

/-- The fallback is evaluated only for vertices without an installed row. -/
def readJournal (Z : Fin N → Option σ → ℤ) : Journal N σ → Fin N → Option σ → ℤ
  | [], u, y => Z u y
  | (v,tab) :: rest, u, y => if u = v then fetch y tab else readJournal Z rest u y

variable (child : Fin N → Finset (Fin N)) (dom : List (Option σ)) (m tc : ℕ)
    (K : Fin N → Option σ → σ → ℤ) (G : Fin N → σ → ℤ)
    (Z : Fin N → Option σ → ℤ)

/-- Consume a concrete prefix, install one complete row, share the tail. -/
@[noinline] def installRow (J : Journal N σ) (v : Fin N) : Journal N σ :=
  (v, packed dom (updateRow child m K G (readJournal Z J) v)) :: J

theorem read_install (J : Journal N σ) (v : Fin N) :
    readJournal Z (installRow child dom m K G Z J v) =
      fun u => if u = v then cache dom (updateRow child m K G (readJournal Z J) v)
        else readJournal Z J u := by
  funext u y
  rw [installRow, readJournal]
  by_cases h : u = v
  · simp only [if_pos h, cache, packed]
  · simp only [if_neg h]

/-- Exactly one structural recursion on the step counter. -/
def buildJournal : ℕ → Journal N σ
  | 0 => []
  | k+1 =>
    let J := buildJournal k
    if h : k < tc ∧ tc ≤ N then
      installRow child dom m K G Z J ⟨tc-1-k, by omega⟩
    else J

theorem read_build (k : ℕ) :
    readJournal Z (buildJournal child dom m tc K G Z k) =
      rows child dom m tc K G Z k := by
  induction k with
  | zero => funext u y; rfl
  | succ k ih =>
    by_cases h : k < tc ∧ tc ≤ N
    · simp only [buildJournal, rows, dif_pos h, read_install, ih]
    · simp only [buildJournal, rows, dif_neg h, ih]

def journalCells (J : Journal N σ) : ℕ :=
  (J.map (fun p => p.2.length)).sum

theorem build_cells (k : ℕ) (hk : k ≤ tc) (ht : tc ≤ N) :
    journalCells (buildJournal child dom m tc K G Z k) = k * dom.length := by
  induction k with
  | zero => simp [journalCells, buildJournal]
  | succ k ih =>
    have h : k < tc ∧ tc ≤ N := ⟨hk,ht⟩
    have e := ih (Nat.le_of_succ_le hk)
    unfold journalCells at e ⊢
    simp only [buildJournal, dif_pos h, installRow, List.map_cons, List.sum_cons,
      packed_length, e, Nat.succ_mul, Nat.add_comm]

/-- The root readout uses a single concrete journal. -/
def totalList (roots : Finset (Fin N)) : ℤ :=
  let J := buildJournal child dom m tc K G Z tc
  ∏ u ∈ roots, readJournal Z J u none

theorem totalList_eq (roots : Finset (Fin N)) :
    totalList child dom m tc K G Z roots = total roots child dom m tc K G Z := by
  simp only [totalList, total, read_build]

end CriticalCounting.Integration.Tapes.Compact.DP
