import CritFPTAS.Process
import CriticalCounting.Ising.Cost.TimeM

/-!
# ENGINE-A cost kernel: priced graph primitives of a directed problem (obligation `enga`)

**Status: proposed cost-kernel file** (C0 of `reports/MILESTONE-A-STATEMENT.md` §4.3 allows "at
most one new cost-kernel file"; G2 allows `charge` only in kernel files). This file is the only
`charge` site of the ENGINE-A/DAMP-Q mirrors. Adopting it as the main line's kernel file, or
moving its definitions into the coordinator's kernel file, is a **coordinator decision**
(recorded in `reports/ENGA-design.md`). v1 (statement review, 2026-12-23): the kernel imports only
`Process` (not `ScaleLocal`); the adjacency atom is `adjGM` (adjacency in `G`), and the test in
`G[S]` is built in `DampQM.lean` from three charged atoms (`adjGM` and two `memSM`).

**Declared tariff (C7).** Patterned on the graph cost convention of the previous hard-core lane
(`CriticalCounting/Walks/Cost/HCRun.lean`, "Graph cost model": every graph primitive costs
`gU V d = (n + 1)(d + 2)²`, `n = |V|`). A `DirectedProblem`'s slot table is indexed by the vertex,
the predecessor option and the letter, i.e. a flat array of `n(n+1)d` entries, so the tariff here
is squared in `n` to dominate an index-proportional read:
`gT V d = (n + 1)²(d + 2)²` per primitive, for
* a slot lookup `P.slots y p j` (index `< n(n+1)d ≤ gT V d`),
* a membership test `u ∈ P.S` (bitmap of length `n`),
* an adjacency test in `G` (`P.G.Adj u v`; adjacency matrix of `n²` bits),
* an equality test of vertices (charged through the old kernel's `eqC (gT V d)`; `O(log n)` bit
  comparisons).
Each of these dominates the index-proportional cost of the old model (`getL`/`readF`: index
`+ 1`), provided the caller supplies materialized rows. A general DirectedProblem does not guarantee
this representation. In the fixed run the graph matrix and predecessor slots come from
MSA.graphM. The set-specific slots are tabulated by MSARun.rootSlotsM. The decider reads
the stored matrix bit. In particular this tariff never pays for an edge-list scan.

The old lane's `gU` is not imported: `HCRun`'s import closure
contains `HardCore/Recursion`, whose `IsIndep` clashes with ours (REUSE_AUDIT.md §5).
-/

namespace CritFPTAS.EngA

open CriticalCounting.Ising.Cost CriticalCounting.Ising.Cost.TimeM

variable {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}

/-- The declared cost of one graph primitive: `(|V| + 1)²(d + 2)²`. -/
def gT (V : Type) [Fintype V] (d : ℕ) : ℕ := (Fintype.card V + 1) ^ 2 * (d + 2) ^ 2

/-- A slot lookup. -/
def slotM (P : DirectedProblem V d) (y : V) (p : Option V) (j : Fin d) : TimeM (Option V) :=
  charge (P.slots y p j) (gT V d)

/-- A membership test `z ∈ S`. -/
def memSM (P : DirectedProblem V d) (z : V) : TimeM Bool :=
  charge (decide (z ∈ P.S)) (gT V d)

/-- An adjacency test in `G`. The caller must supply a matrix-backed decider (C5). -/
def adjGM (P : DirectedProblem V d) (u v : V) : TimeM Bool :=
  charge (decide (P.G.Adj u v)) (gT V d)

@[simp] theorem slotM_val (P : DirectedProblem V d) (y : V) (p : Option V) (j : Fin d) :
    (slotM P y p j).val = P.slots y p j := rfl
@[simp] theorem slotM_time (P : DirectedProblem V d) (y : V) (p : Option V) (j : Fin d) :
    (slotM P y p j).time = gT V d := rfl
@[simp] theorem memSM_val (P : DirectedProblem V d) (z : V) :
    (memSM P z).val = decide (z ∈ P.S) := rfl
@[simp] theorem memSM_time (P : DirectedProblem V d) (z : V) : (memSM P z).time = gT V d := rfl
@[simp] theorem adjGM_val (P : DirectedProblem V d) (u v : V) :
    (adjGM P u v).val = decide (P.G.Adj u v) := rfl
@[simp] theorem adjGM_time (P : DirectedProblem V d) (u v : V) :
    (adjGM P u v).time = gT V d := rfl

end CritFPTAS.EngA
