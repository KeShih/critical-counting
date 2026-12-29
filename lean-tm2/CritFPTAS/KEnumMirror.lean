import CritFPTAS.KEnumDefs
import CriticalCounting.Walks.Cost.HCBase
import CriticalCounting.Walks.SolveCost

/-!
# K-ENUM: TimeM mirrors and value theorems

Obligation `klakit`; design log `formalization/reports/KLA-design.md` §6.

Written in the reflectable fragment C10 (MILESTONE-A-STATEMENT §4.3): the priced primitives of
`Ising/Cost/TimeM.lean` (`mapL`, `readF`) and of the previous project's `Walks/Cost/HCBase.lean`
(`flatMapL`, `dedupL`, `eqC`) and `Walks/SolveCost.lean` (none needed beyond these), structural
recursion on a natural number (`dartsIterM`) or on an atom list (`listProdM`, `reportsLM`), `if` on
a `Bool` produced by `eqC`, `match` on a value bound by `←`.  No `charge`/`tick`/`TimeM.mk` (G2);
none of the G3 tokens.  `pure` is applied to constant-size constructors of atoms only (a cons cell,
a pair, a key tuple, `[]`, `[[]]`, the root dart).

Value theorems (all proved): `listProdM_val`, `lettersQM_val`, `dartSuccM_val`, `dartStepM_val`,
`dartsIterM_val`, `dartsQM_val`, `pastTypesLM_val`, `reportsLM_val`, `outcomesLM_val`,
`effKeysLM_val`, `effKeysListM_val`, and (v1, per layer) `effKeysAtLM_val`, `effKeysAtListM_val`.
Time bounds: `KEnumNodes.lean` (skeleton) and `klakitDefsEnum.lean` (`lettersQM_time`).

## Declared prices and undercharges (review items C7) — the oracle cost model of `V`

`V` is abstract, so the problem data are oracles.  Every query is charged, at a declared price:
* vertex and dart equality (`dedupL ce`, `eqC ce`) and membership `u ∈ P.S` (`eqC ce` on the oracle
  bit `decide (u ∈ P.S)`): price `ce` each, a parameter; an honest instantiation for the concrete
  encoding `V = Fin n` with `S` a bit vector needs `ce ≥ 2·size n + 1`;
* a slot `P.slots c p j`: `readF` at cost `j + 1`; the lookup of the row `(c, p)` is not charged
  (undercharge U-SLOT; on the concrete encoding it is `O(poly n)` per query, and every query is
  accompanied by a charge `≥ 1`, so the true time is at most the charged time times `poly n`);
* a support list `sE.L i j p c ℓ`: `readF` at cost `i + 1`; the lookup of the context `(j, p, c, ℓ)`
  is not charged (undercharge U-SUPP, the `PublicTable` cost model of contact review P6);
* `lettersQM d` maps over the closed list `permsOfList (List.finRange d)` (a constant for fixed `d`,
  review item U-LET);
* `flatMapL` charges the append of a block as `1` (old-cost-numerics §9; every block here is built
  by a mirror charging `≥ 1` per cell).
-/

namespace CritFPTAS.KEnum

open CriticalCounting.Ising.Cost
open CriticalCounting.Ising.Cost.TimeM
open CriticalCounting.Walks.Cost (flatMapL flatMapL_val dedupL dedupL_val eqC eqC_val)

/-- Mirror of `listProd`. -/
def listProdM {α : Type} : List (List α) → TimeM (List (List α))
  | [] => pure [[]]
  | xs :: rest => do
    let R ← listProdM rest
    flatMapL (fun a => mapL (fun r => pure (a :: r)) R) xs

theorem listProdM_val {α : Type} : ∀ L : List (List α), (listProdM L).val = listProd L
  | [] => rfl
  | xs :: rest => by
    simp only [listProdM, val_bind, listProdM_val rest, flatMapL_val, mapL_val, val_pure,
      listProd]

/-- Mirror of `lettersQ` (a constant for fixed `d`). -/
def lettersQM (d : ℕ) : TimeM (List (Letter d)) :=
  flatMapL (fun π => mapL (fun i => pure (π, i)) (List.finRange d)) (permsOfList (List.finRange d))

theorem lettersQM_val (d : ℕ) : (lettersQM d).val = lettersQ d := by
  simp only [lettersQM, flatMapL_val, mapL_val, val_pure, lettersQ]

section Darts

variable {V : Type} [DecidableEq V] {d : ℕ}

/-- Mirror of `dartSucc` (slot reads by `readF`, membership in `S` by `eqC ce`). -/
def dartSuccM (P : DirectedProblem V d) (ce : ℕ) (x : Option V × V) :
    TimeM (List (Option V × V)) :=
  flatMapL (fun j => do
    let o ← readF (P.slots x.2 x.1) j
    match o with
    | none => pure []
    | some u => do
      let b ← eqC ce (decide (u ∈ P.S)) true
      if b then pure [(some x.2, u)] else pure []) (List.finRange d)

theorem dartSuccM_val (P : DirectedProblem V d) (ce : ℕ) (x : Option V × V) :
    (dartSuccM P ce x).val = dartSucc P x := by
  simp only [dartSuccM, flatMapL_val, dartSucc]
  congr 1
  funext j
  simp only [val_bind, readF, val_charge]
  cases P.slots x.2 x.1 j with
  | none => rfl
  | some u => by_cases h : u ∈ P.S <;> simp [h]

/-- Mirror of `dartStep`. -/
def dartStepM (P : DirectedProblem V d) (ce : ℕ) (L : List (Option V × V)) :
    TimeM (List (Option V × V)) := do
  let M ← flatMapL (fun x => do
    let s ← dartSuccM P ce x
    pure (x :: s)) L
  dedupL ce M

theorem dartStepM_val (P : DirectedProblem V d) (ce : ℕ) (L : List (Option V × V)) :
    (dartStepM P ce L).val = dartStep P L := by
  simp only [dartStepM, val_bind, flatMapL_val, dartSuccM_val, val_pure, dedupL_val, dartStep]

/-- Mirror of `dartsIter`. -/
def dartsIterM (P : DirectedProblem V d) (ce : ℕ) : ℕ → TimeM (List (Option V × V))
  | 0 => pure [(none, P.root)]
  | k + 1 => do
    let L ← dartsIterM P ce k
    dartStepM P ce L

theorem dartsIterM_val (P : DirectedProblem V d) (ce : ℕ) :
    ∀ k, (dartsIterM P ce k).val = dartsIter P k
  | 0 => rfl
  | k + 1 => by
    simp only [dartsIterM, val_bind, dartsIterM_val P ce k, dartStepM_val, dartsIter]

/-- Mirror of `dartsQ`. -/
def dartsQM (P : DirectedProblem V d) (ce n : ℕ) : TimeM (List (Option V × V)) :=
  dartsIterM P ce n

theorem dartsQM_val (P : DirectedProblem V d) (ce n : ℕ) : (dartsQM P ce n).val = dartsQ P n :=
  dartsIterM_val P ce n

/-- Mirror of `pastTypesL`. -/
def pastTypesLM (ce : ℕ) (Ls : List (Letter d)) (Ds : List (Option V × V)) (a : V) :
    TimeM (List (Option (MoveType V d))) := do
  let R ← flatMapL (fun x => do
    let b ← eqC ce x.2 a
    if b then mapL (fun ℓ => pure (some (x.1, ℓ))) Ls else pure []) Ds
  pure (none :: R)

theorem pastTypesLM_val (ce : ℕ) (Ls : List (Letter d)) (Ds : List (Option V × V)) (a : V) :
    (pastTypesLM ce Ls Ds a).val = pastTypesL Ls Ds a := by
  simp only [pastTypesLM, val_bind, flatMapL_val, val_pure, pastTypesL]
  congr 2
  funext x
  by_cases h : x.2 = a <;> simp [h]

/-- Mirror of `reportsL`. -/
def reportsLM (ce : ℕ) (Ls : List (Letter d)) (Ds : List (Option V × V)) :
    List V → TimeM (List (TrialReport V d))
  | [] => pure [[]]
  | a :: T => do
    let R ← reportsLM ce Ls Ds T
    let H ← pastTypesLM ce Ls Ds a
    flatMapL (fun h => mapL (fun r => pure ((a, h) :: r)) R) H

theorem reportsLM_val (ce : ℕ) (Ls : List (Letter d)) (Ds : List (Option V × V)) :
    ∀ T, (reportsLM ce Ls Ds T).val = reportsL Ls Ds T
  | [] => rfl
  | a :: T => by
    simp only [reportsLM, val_bind, reportsLM_val ce Ls Ds T, pastTypesLM_val, flatMapL_val,
      mapL_val, val_pure, reportsL]

/-- Mirror of `outcomesL`. -/
def outcomesLM {𝔗 : PublicTable V d} (ce : ℕ) (Ls : List (Letter d)) (Ds : List (Option V × V))
    (sE : SuppEnum 𝔗) (j : ℕ) (p : Option V) (c : V) (ℓ : Letter d) :
    TimeM (List (List (TrialReport V d))) := do
  let Xs ← mapL (fun i => do
    let Ts ← readF (fun i => sE.L i j p c ℓ) i
    flatMapL (reportsLM ce Ls Ds) Ts) (List.finRange 𝔗.k)
  listProdM Xs

theorem outcomesLM_val {𝔗 : PublicTable V d} (ce : ℕ) (Ls : List (Letter d))
    (Ds : List (Option V × V)) (sE : SuppEnum 𝔗) (j : ℕ) (p : Option V) (c : V) (ℓ : Letter d) :
    (outcomesLM ce Ls Ds sE j p c ℓ).val = outcomesL Ls Ds sE j p c ℓ := by
  simp only [outcomesLM, val_bind, mapL_val, readF, val_charge, flatMapL_val, reportsLM_val,
    listProdM_val, outcomesL]

/-- Mirror of `effKeysL`. -/
def effKeysLM {𝔗 : PublicTable V d} (ce : ℕ) (Ls : List (Letter d)) (Ds : List (Option V × V))
    (sE : SuppEnum 𝔗) (t : ℕ) : TimeM (List (TKey V d)) :=
  flatMapL (fun j => flatMapL (fun x => flatMapL (fun ℓ => do
    let Os ← outcomesLM ce Ls Ds sE j x.1 x.2 ℓ
    mapL (fun o => pure ((j, x.1, x.2, ℓ, o) : TKey V d)) Os) Ls) Ds) (List.range t)

theorem effKeysLM_val {𝔗 : PublicTable V d} (ce : ℕ) (Ls : List (Letter d))
    (Ds : List (Option V × V)) (sE : SuppEnum 𝔗) (t : ℕ) :
    (effKeysLM ce Ls Ds sE t).val = effKeysL Ls Ds sE t := by
  simp only [effKeysLM, flatMapL_val, val_bind, outcomesLM_val, mapL_val, val_pure, effKeysL]

/-- Mirror of `effKeysList`. -/
def effKeysListM (P : DirectedProblem V d) (ce n : ℕ) {𝔗 : PublicTable V d} (sE : SuppEnum 𝔗)
    (t : ℕ) : TimeM (List (TKey V d)) := do
  let Ds ← dartsQM P ce n
  let Ls ← lettersQM d
  effKeysLM ce Ls Ds sE t

theorem effKeysListM_val (P : DirectedProblem V d) (ce n : ℕ) {𝔗 : PublicTable V d}
    (sE : SuppEnum 𝔗) (t : ℕ) : (effKeysListM P ce n sE t).val = effKeysList P n sE t := by
  simp only [effKeysListM, val_bind, dartsQM_val, lettersQM_val, effKeysLM_val, effKeysList]

/-- Mirror of `effKeysAtL` (v1): the body of `effKeysLM` at one layer `j`, so that
`effKeysLM ce Ls Ds sE t = flatMapL (effKeysAtLM ce Ls Ds sE) (List.range t)` by `rfl`. -/
def effKeysAtLM {𝔗 : PublicTable V d} (ce : ℕ) (Ls : List (Letter d))
    (Ds : List (Option V × V)) (sE : SuppEnum 𝔗) (j : ℕ) : TimeM (List (TKey V d)) :=
  flatMapL (fun x => flatMapL (fun ℓ => do
    let Os ← outcomesLM ce Ls Ds sE j x.1 x.2 ℓ
    mapL (fun o => pure ((j, x.1, x.2, ℓ, o) : TKey V d)) Os) Ls) Ds

theorem effKeysAtLM_val {𝔗 : PublicTable V d} (ce : ℕ) (Ls : List (Letter d))
    (Ds : List (Option V × V)) (sE : SuppEnum 𝔗) (j : ℕ) :
    (effKeysAtLM ce Ls Ds sE j).val = effKeysAtL Ls Ds sE j := by
  simp only [effKeysAtLM, flatMapL_val, val_bind, outcomesLM_val, mapL_val, val_pure, effKeysAtL]

/-- Mirror of `effKeysAtList` (v1). -/
def effKeysAtListM (P : DirectedProblem V d) (ce n : ℕ) {𝔗 : PublicTable V d}
    (sE : SuppEnum 𝔗) (j : ℕ) : TimeM (List (TKey V d)) := do
  let Ds ← dartsQM P ce n
  let Ls ← lettersQM d
  effKeysAtLM ce Ls Ds sE j

theorem effKeysAtListM_val (P : DirectedProblem V d) (ce n : ℕ) {𝔗 : PublicTable V d}
    (sE : SuppEnum 𝔗) (j : ℕ) : (effKeysAtListM P ce n sE j).val = effKeysAtList P n sE j := by
  simp only [effKeysAtListM, val_bind, dartsQM_val, lettersQM_val, effKeysAtLM_val, effKeysAtList]

end Darts

end CritFPTAS.KEnum
