import CritFPTAS.KEnumMirror
import CritFPTAS.EngAKernel
import CritFPTAS.KEnum2Kernel

/-!
# K-ENUM, re-priced (obligation `kenum2`): the TimeM mirrors and their value theorems

Coordinator decision **D-P2** (`formalization/GAPS.md`, 2026-12-23 ~15:10): "`EngAKernel.lean` is
ADOPTED as the single new cost-kernel file … Consequence: K-ENUM's own pricing (free row lookup
U-SLOT; free `decide (u ∈ P.S)`) must migrate to `slotM`/`memSM`/`eqC (gT V d)` with time lemmas
restated in |V|".  Migration recipe (`reports/KLA-design.md` §12.8, D-P2): "`dartSuccM` reads slots
by `slotM` and membership by `memSM`, `dedupL`/`eqC` prices become `2·gT V d + 1`/`gT V d`,
`[Fintype V]` is added to the mirrors, and the five K-ENUM time statements are restated with
`(… + Fintype.card V + 2)^C` in place of `(ce + 1)·…` … `ce` stays only for key comparisons
(`matM`)."  Design log: `formalization/reports/KENUM2-design.md`.

The pure definitions (`KEnum.dartsQ`, `KEnum.effKeysList`, `KEnum.effKeysAtList`, …) and their
correctness theorems are those of `KEnumDefs.lean`/`klakitDefsEnum.lean`, unchanged; only the
mirrors are new.  Every mirror here has the value of the old pure definition (`*_val`) and hence of
the old mirror at every price `ce` (`*_val_eq_old`).

## Prices (C7; from the kernels `Ising/Cost/TimeM.lean`, `EngAKernel.lean`, `KEnum2Kernel.lean`)

* slot lookup `P.slots c p j`: `slotM` (EngAKernel), `gT V d = (|V|+1)²(d+2)²` (was `readF` at
  `j + 1` with the row lookup free: **U-SLOT removed**);
* membership `u ∈ P.S`: `memSM` (EngAKernel), `gT V d` (was `eqC ce` on the free oracle bit);
* vertex equality (`pastTypesLM`): `eqC (gT V d)`, by reusing the old mirrors
  `KEnum.pastTypesLM`/`KEnum.reportsLM` at the price `ce := gT V d` (DampQM's vertex price);
* dart equality (`dedupL` in `dartStepM`): `2·gT V d + 1` (two vertex comparisons and a tag, DampQM's
  `ceU`);
* support lists (D-P1: `sE : SuppEnum 𝔗` is an explicit input): the **context lookup** of the row
  `(j, p, c, ℓ)` is now charged: `suppRowM` is the kernel atom `EngA.ctxRowM` (staged in
  `KEnum2Kernel.lean` for `EngAKernel.lean`; statement review J1) on the input table `sE.L`, at the
  declared price `EngA.suppT V d j + 1`, `suppT V d j = (j + 1)·gT V d·(d!·d + 1)` (it dominates the
  pointer index of the context in a layer-major table of all contexts of layers `≤ j`,
  `suppT_dominates`); then trial `i` of the row is read by `readF` at `i + 1` (**U-SUPP removed**);
* letters: `KEnum.lettersQM` (unchanged; U-LET, a constant for fixed `d`);
* `flatMapL` appends: `1` (old declared price; every block is built by a mirror charging `≥ 1` per
  cell).

`ce` does not occur: key comparisons (`matM`) are K-LA's, not K-ENUM's.

Written in the reflectable fragment C10: kernel primitives (`readF`, `mapL`, `slotM`, `memSM`,
`ctxRowM`),
routines (`flatMapL`, `dedupL`), the old mirrors `KEnum.listProdM`, `KEnum.reportsLM`,
`KEnum.lettersQM`, structural recursion on a natural number (`dartsIterM`), `if` on a `Bool`
produced by `memSM`, `match` on a value bound by `←`.  No `charge`/`tick`/`TimeM.mk` (G2).

Status labels: **[PROVED]** sorry-free.
-/

namespace CritFPTAS.KEnum2

open CriticalCounting.Ising.Cost
open CriticalCounting.Ising.Cost.TimeM
open CriticalCounting.Walks.Cost (flatMapL flatMapL_val dedupL dedupL_val eqC eqC_val)
open CritFPTAS.EngA (gT suppT ctxRowM slotM memSM slotM_val memSM_val slotM_time memSM_time)

section Mirrors

variable {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}

/-- **The support row of the context `(j, p, c, ℓ)`**: the kernel context-row atom `EngA.ctxRowM`
on the input support table `sE.L` (D-P1), at the declared price `EngA.suppT V d j + 1` (statement
review J1: the price is a kernel tariff, not a `readF` at a made-up position); the row's trial `i`
is then read by `readF` at `i + 1` (`outcomesLM`). -/
def suppRowM {𝔗 : PublicTable V d} (sE : KEnum.SuppEnum 𝔗) (j : ℕ) (p : Option V) (c : V)
    (ℓ : Letter d) :
    TimeM (Fin 𝔗.k → List (List V)) :=
  ctxRowM sE.L j p c ℓ

/-- Mirror of `KEnum.dartSucc` (slot reads by `slotM`, membership by `memSM`). -/
def dartSuccM (P : DirectedProblem V d) (x : Option V × V) :
    TimeM (List (Option V × V)) :=
  flatMapL (fun j => do
    let o ← slotM P x.2 x.1 j
    match o with
    | none => pure []
    | some u => do
      let b ← memSM P u
      if b then pure [(some x.2, u)] else pure []) (List.finRange d)

/-- Mirror of `KEnum.dartStep` (dart equality priced `2·gT V d + 1`). -/
def dartStepM (P : DirectedProblem V d) (L : List (Option V × V)) :
    TimeM (List (Option V × V)) := do
  let M ← flatMapL (fun x => do
    let s ← dartSuccM P x
    pure (x :: s)) L
  dedupL (2 * gT V d + 1) M

/-- Mirror of `KEnum.dartsIter`. -/
def dartsIterM (P : DirectedProblem V d) : ℕ → TimeM (List (Option V × V))
  | 0 => pure [(none, P.root)]
  | k + 1 => do
    let L ← dartsIterM P k
    dartStepM P L

/-- **Mirror of `KEnum.dartsQ`** (re-priced). -/
def dartsQM (P : DirectedProblem V d) (n : ℕ) : TimeM (List (Option V × V)) :=
  dartsIterM P n

/-- Mirror of `KEnum.outcomesL` (context lookup charged by `suppRowM`; past types and reports by
the old mirrors at the vertex price `gT V d`). -/
def outcomesLM {𝔗 : PublicTable V d} (Ls : List (Letter d)) (Ds : List (Option V × V))
    (sE : KEnum.SuppEnum 𝔗) (j : ℕ) (p : Option V) (c : V) (ℓ : Letter d) :
    TimeM (List (List (TrialReport V d))) := do
  let row ← suppRowM sE j p c ℓ
  let Xs ← mapL (fun i => do
    let Ts ← readF row i
    flatMapL (KEnum.reportsLM (gT V d) Ls Ds) Ts) (List.finRange 𝔗.k)
  KEnum.listProdM Xs

/-- Mirror of `KEnum.effKeysL`. -/
def effKeysLM {𝔗 : PublicTable V d} (Ls : List (Letter d)) (Ds : List (Option V × V))
    (sE : KEnum.SuppEnum 𝔗) (t : ℕ) : TimeM (List (TKey V d)) :=
  flatMapL (fun j => flatMapL (fun x => flatMapL (fun ℓ => do
    let Os ← outcomesLM Ls Ds sE j x.1 x.2 ℓ
    mapL (fun o => pure ((j, x.1, x.2, ℓ, o) : TKey V d)) Os) Ls) Ds) (List.range t)

/-- **Mirror of `KEnum.effKeysList`** (re-priced). -/
def effKeysListM (P : DirectedProblem V d) (n : ℕ) {𝔗 : PublicTable V d}
    (sE : KEnum.SuppEnum 𝔗) (t : ℕ) : TimeM (List (TKey V d)) := do
  let Ds ← dartsQM P n
  let Ls ← KEnum.lettersQM d
  effKeysLM Ls Ds sE t

/-- Mirror of `KEnum.effKeysAtL`: the body of `effKeysLM` at one layer `j`, so that
`effKeysLM Ls Ds sE t = flatMapL (effKeysAtLM Ls Ds sE) (List.range t)` by `rfl`. -/
def effKeysAtLM {𝔗 : PublicTable V d} (Ls : List (Letter d)) (Ds : List (Option V × V))
    (sE : KEnum.SuppEnum 𝔗) (j : ℕ) : TimeM (List (TKey V d)) :=
  flatMapL (fun x => flatMapL (fun ℓ => do
    let Os ← outcomesLM Ls Ds sE j x.1 x.2 ℓ
    mapL (fun o => pure ((j, x.1, x.2, ℓ, o) : TKey V d)) Os) Ls) Ds

/-- **Mirror of `KEnum.effKeysAtList`** (re-priced). -/
def effKeysAtListM (P : DirectedProblem V d) (n : ℕ) {𝔗 : PublicTable V d}
    (sE : KEnum.SuppEnum 𝔗) (j : ℕ) : TimeM (List (TKey V d)) := do
  let Ds ← dartsQM P n
  let Ls ← KEnum.lettersQM d
  effKeysAtLM Ls Ds sE j

end Mirrors

/-! ## Value theorems (all proved by unfolding) -/

section Values

variable {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}

omit [DecidableEq V] in
/-- **[PROVED]** The support row is the row of the input table. -/
@[simp] theorem suppRowM_val {𝔗 : PublicTable V d} (sE : KEnum.SuppEnum 𝔗) (j : ℕ)
    (p : Option V) (c : V) (ℓ : Letter d) :
    (suppRowM sE j p c ℓ).val = fun i => sE.L i j p c ℓ := rfl

omit [DecidableEq V] in
/-- **[PROVED]** The exact time of a support-context lookup: `suppT V d j + 1` (`EngA.suppT`). -/
@[simp] theorem suppRowM_time {𝔗 : PublicTable V d} (sE : KEnum.SuppEnum 𝔗) (j : ℕ)
    (p : Option V) (c : V) (ℓ : Letter d) :
    (suppRowM sE j p c ℓ).time = suppT V d j + 1 := rfl

/-- **[PROVED]** -/
theorem dartSuccM_val (P : DirectedProblem V d) (x : Option V × V) :
    (dartSuccM P x).val = KEnum.dartSucc P x := by
  simp only [dartSuccM, flatMapL_val, KEnum.dartSucc]
  congr 1
  funext j
  simp only [val_bind, slotM_val]
  cases P.slots x.2 x.1 j with
  | none => rfl
  | some u => by_cases h : u ∈ P.S <;> simp [h, memSM_val]

/-- **[PROVED]** -/
theorem dartStepM_val (P : DirectedProblem V d) (L : List (Option V × V)) :
    (dartStepM P L).val = KEnum.dartStep P L := by
  simp only [dartStepM, val_bind, flatMapL_val, dartSuccM_val, val_pure, dedupL_val,
    KEnum.dartStep]

/-- **[PROVED]** -/
theorem dartsIterM_val (P : DirectedProblem V d) :
    ∀ k, (dartsIterM P k).val = KEnum.dartsIter P k
  | 0 => rfl
  | k + 1 => by
    simp only [dartsIterM, val_bind, dartsIterM_val P k, dartStepM_val, KEnum.dartsIter]

/-- **[PROVED] Value of the re-priced dart list.** -/
theorem dartsQM_val (P : DirectedProblem V d) (n : ℕ) : (dartsQM P n).val = KEnum.dartsQ P n :=
  dartsIterM_val P n

/-- **[PROVED]** -/
theorem outcomesLM_val {𝔗 : PublicTable V d} (Ls : List (Letter d))
    (Ds : List (Option V × V)) (sE : KEnum.SuppEnum 𝔗) (j : ℕ) (p : Option V) (c : V)
    (ℓ : Letter d) :
    (outcomesLM Ls Ds sE j p c ℓ).val = KEnum.outcomesL Ls Ds sE j p c ℓ := by
  simp only [outcomesLM, val_bind, suppRowM_val, mapL_val, readF, val_charge, flatMapL_val,
    KEnum.reportsLM_val, KEnum.listProdM_val, KEnum.outcomesL]

/-- **[PROVED]** -/
theorem effKeysLM_val {𝔗 : PublicTable V d} (Ls : List (Letter d))
    (Ds : List (Option V × V)) (sE : KEnum.SuppEnum 𝔗) (t : ℕ) :
    (effKeysLM Ls Ds sE t).val = KEnum.effKeysL Ls Ds sE t := by
  simp only [effKeysLM, flatMapL_val, val_bind, outcomesLM_val, mapL_val, val_pure,
    KEnum.effKeysL]

/-- **[PROVED] Value of the re-priced key list.** -/
theorem effKeysListM_val (P : DirectedProblem V d) (n : ℕ) {𝔗 : PublicTable V d}
    (sE : KEnum.SuppEnum 𝔗) (t : ℕ) :
    (effKeysListM P n sE t).val = KEnum.effKeysList P n sE t := by
  simp only [effKeysListM, val_bind, dartsQM_val, KEnum.lettersQM_val, effKeysLM_val,
    KEnum.effKeysList]

/-- **[PROVED]** -/
theorem effKeysAtLM_val {𝔗 : PublicTable V d} (Ls : List (Letter d))
    (Ds : List (Option V × V)) (sE : KEnum.SuppEnum 𝔗) (j : ℕ) :
    (effKeysAtLM Ls Ds sE j).val = KEnum.effKeysAtL Ls Ds sE j := by
  simp only [effKeysAtLM, flatMapL_val, val_bind, outcomesLM_val, mapL_val, val_pure,
    KEnum.effKeysAtL]

/-- **[PROVED] Value of the re-priced per-layer key list.** -/
theorem effKeysAtListM_val (P : DirectedProblem V d) (n : ℕ) {𝔗 : PublicTable V d}
    (sE : KEnum.SuppEnum 𝔗) (j : ℕ) :
    (effKeysAtListM P n sE j).val = KEnum.effKeysAtList P n sE j := by
  simp only [effKeysAtListM, val_bind, dartsQM_val, KEnum.lettersQM_val, effKeysAtLM_val,
    KEnum.effKeysAtList]

/-- **[PROVED]** The key-list mirror is the `flatMapL` of the per-layer mirrors (`rfl`). -/
theorem effKeysLM_eq_flatMapL {𝔗 : PublicTable V d} (Ls : List (Letter d))
    (Ds : List (Option V × V)) (sE : KEnum.SuppEnum 𝔗) (t : ℕ) :
    effKeysLM Ls Ds sE t = flatMapL (effKeysAtLM Ls Ds sE) (List.range t) := rfl

end Values

end CritFPTAS.KEnum2
