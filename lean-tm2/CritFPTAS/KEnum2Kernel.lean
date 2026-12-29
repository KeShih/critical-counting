import CritFPTAS.EngAKernel

/-!
# Staged EngAKernel amendment: the context-row atom (obligation `kenum2`, statement review J1)

**Status: proposed cost-kernel addition. Adopting it is a coordinator decision (C0/G2,
LOCAL_WORKFLOW §4d).** Design log: `formalization/reports/KENUM2-design.md` §12.

**Why this file exists.** The statement review of kenum2 (2026-12-23, item J1) found that the v0
`KEnum2.suppRowM` was definitionally `TimeM.charge (fun i => sE.L i j p c ℓ) (suppT V d j + 1)`:
a new tariff, introduced outside the kernel through `readF` on a made-up constant table. Its
preferred fix: "add a kernel atom to EngAKernel over the raw context function, e.g.
`ctxRowM {β} {k} (L : Fin k → ℕ → Option V → V → Letter d → β) j p c ℓ := charge (fun i =>
L i j p c ℓ) (suppT V d j + 1)`, with `suppT` moved there too". The kenum2 workstream may not edit
`EngAKernel.lean` (enga's file, frozen in `frozen/enga`). The atom is therefore staged here, in
namespace `CritFPTAS.EngA`, as a block ready to be pasted into that file:

* **Option A (the review's preferred fix).** The coordinator appends the `namespace CritFPTAS.EngA`
  block below, verbatim, to `EngAKernel.lean`. No new import is needed: `Letter` is in `Histories`,
  which `Process` imports. This file then becomes the single line `import CritFPTAS.EngAKernel`.
  The declaration names stay the same (`CritFPTAS.EngA.suppT`, `CritFPTAS.EngA.ctxRowM`,
  `ctxRowM_val`, `ctxRowM_time`), so no other KEnum2 file and no statement changes.
* **Option B (the review's fallback).** The coordinator admits this file as a second kernel
  module (`kernel.modules` in `tools/guards/guards.toml`) and lists `suppT` on the C7 list as a
  D-P2 amendment.

**Declared tariff (C7): the cost model of a context lookup.**
* *Storage.* A context table is stored as an array of row pointers, one per context
  `(j', p, c, ℓ)` (layer, predecessor option, current vertex, raw letter), in layer-major order.
  Examples are the support enumeration `sE.L` of a `KEnum.SuppEnum` (D-P1) and the law `𝔗.law` of
  a `PublicTable`. A row is `k` pointers, one per trial.
* *Charges.* Trial `i` of a row is read by the old kernel's `readF` at `i + 1`. The lists the
  pointers lead to are traversed element by element by the charged mirrors that consume them
  (`flatMapL`, `mapL`).
* *The price.* `suppT V d j = (j + 1)·gT V d·(d!·d + 1)` dominates the pointer index of every
  context of layer `≤ j`. That index is `< (j + 1)·(|V| + 1)·|V|·d!·d`
  (`KEnum2.suppT_dominates`). So one lookup at time `suppT V d j + 1` follows the index `+ 1`
  convention of `readF`, and EngAKernel's convention that a primitive dominates an
  index-proportional read.
* *What the price does not dominate.* This justification is **weaker than the one for `gT`**:
  `gT V d` dominates a scan of the whole slot table (`n(n+1)d` entries), but `suppT V d j` does
  not dominate a scan of the serialized support table, which can hold
  `#contexts·k·N·m·log|V|` bits. The model relies on the lists themselves being charged cell by
  cell by their consumers.
* *`k = 0`.* The price is charged even when `k = 0`, where there is no row. That is an
  overcharge, harmless for upper bounds.
* *One tariff per lookup.* The atom is generic in the row type `β`, so the law lookups of CIT-N
  can use the same tariff (`β = List V → ℚ`). The same `PublicTable` context lookup is then never
  priced twice in two different ways.

Status labels: **[PROVED]** sorry-free.
-/

namespace CritFPTAS.EngA

open CriticalCounting.Ising.Cost CriticalCounting.Ising.Cost.TimeM

/-- **The declared price of one context lookup** (C7):
`suppT V d j = (j + 1)·gT V d·(d!·d + 1)`. It dominates the pointer index of a context
`(j', p, c, ℓ)`, `j' ≤ j`, in a layer-major table of all contexts (`KEnum2.suppT_dominates`). -/
def suppT (V : Type) [Fintype V] (d j : ℕ) : ℕ := (j + 1) * gT V d * (d.factorial * d + 1)

/-- **A context-row lookup** in a table `L` of `k` trials indexed by (trial, layer, predecessor
option, current vertex, raw letter). It returns the row of the context `(j, p, c, ℓ)`, the `k`
trial pointers, at the declared price `suppT V d j + 1`. -/
def ctxRowM {V : Type} [Fintype V] {d : ℕ} {β : Type} {k : ℕ}
    (L : Fin k → ℕ → Option V → V → Letter d → β) (j : ℕ) (p : Option V) (c : V)
    (ℓ : Letter d) : TimeM (Fin k → β) :=
  charge (fun i => L i j p c ℓ) (suppT V d j + 1)

/-- **[PROVED]** -/
@[simp] theorem ctxRowM_val {V : Type} [Fintype V] {d : ℕ} {β : Type} {k : ℕ}
    (L : Fin k → ℕ → Option V → V → Letter d → β) (j : ℕ) (p : Option V) (c : V)
    (ℓ : Letter d) : (ctxRowM L j p c ℓ).val = fun i => L i j p c ℓ := rfl

/-- **[PROVED]** -/
@[simp] theorem ctxRowM_time {V : Type} [Fintype V] {d : ℕ} {β : Type} {k : ℕ}
    (L : Fin k → ℕ → Option V → V → Letter d → β) (j : ℕ) (p : Option V) (c : V)
    (ℓ : Letter d) : (ctxRowM L j p c ℓ).time = suppT V d j + 1 := rfl

end CritFPTAS.EngA
