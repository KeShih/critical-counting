import CritFPTAS.MSADefs
import CriticalCounting.Walks.Cost.HCBase
import CriticalCounting.Walks.SolveCost

/-!
# MS-A closure, part 1b: the assembly mirror (obligation `msa`; design log `reports/MSA-design.md`)

The TimeM mirror `coreMOf` of the pure core `coreOf` (`MSADefs.lean`), written in the fragment
C10 under G1–G4 (MILESTONE-A-STATEMENT.md §4.3–§4.4). Kept in its own file so that G3 (no
`noncomputable`, `Classical`, …) applies to the mirror text only; the proof-only objects of
`MSADefs.lean` are not mirror code.

## Honest-charging notes (C0–C10)

* **C9 input reading.** The fixed run folds once over the edge list. Each step pays
  both endpoint tests and a loop check. A valid edge updates the stored matrix through
  charged table reads and writes. Neighbours are filtered from this matrix in vertex
  order. The old scan-based queries below are reference operations for comparison only.
* **C9 rejection.** The degree check (`allL`/`lengthL`/`leN`) and `m ≥ 1` (`leN`) are charged on
  every input; the rejection branch returns the literal `0`.
* **C1 sets as lists.** The `Finset`s of `zEstQ`/`seqEstQ` are duplicate-free lists; membership
  `memLM` (`anyL` + `eqN`) and erasure `eraseLM` (`filterL` + `eqN`) are charged.
* **C3 branches** only on `Bool` atoms from charged comparisons (`same`, `b`, `okD && okM`,
  `hu && ok`, `lo`, `hi`).
* **C2.** `pure` only of literals, atoms and constant-size `Bool` combinations of atoms.
* **C1.** `lamcQ d` is computed by the charged `lamcQM`; the vertex order is materialized by
  `mapL` before `zEstM` consumes it; `d + 1` by `addN`. Review items left: R-ZF, the callback
  `zhatFamM zhatM K x g er` is a TimeM function (a mirror), not data; R-X, the per-problem
  mirror receives the whole input `x` as an atom, and RUN-M's review must check that it reads
  `x` only through charged primitives.
* **C4 loops.** `seqEstM`, `zEstM` are structural recursions over atom lists, every step charged
  `≥ 1` (`memLM` charges `≥ 1` even on `[]`).
* **C7.** No new `charge`/`tick` site: only kernel primitives (`eqN leN ltQ castQ divQ ceilQ addQ
  mulQ filterL allL lengthL`) and routines (`anyL`, `tabM`, `readV`).
-/

set_option linter.unusedSectionVars false

namespace CritFPTAS.MSA

open Finset
open CriticalCounting.Ising.Cost
open CriticalCounting.Walks.Cost (anyL foldlL)
open CriticalCounting.Walks.Solve (tabM readV)
open FPTASInputQ

/-! ## 7. The assembly mirror -/

section Mirror

variable {d : ℕ}

/-- One edge `e` joins `a` and `b` (four charged comparisons). -/
def edgeHitM (a b : ℕ) (e : ℕ × ℕ) : TimeM Bool := do
  let h1 ← eqN e.1 a
  let h2 ← eqN e.2 b
  let h3 ← eqN e.1 b
  let h4 ← eqN e.2 a
  pure ((h1 && h2) || (h3 && h4))

/-- Adjacency in `x.graph` by a charged scan of the edge list (C9). -/
def adjXM (x : FPTASInput) (v u : Fin x.n) : TimeM Bool := do
  let same ← eqN v.val u.val
  if same then pure false else anyL (edgeHitM v.val u.val) x.edges

/-- Mirror of `nblOf x v`. -/
def nblM (x : FPTASInput) (v : Fin x.n) : TimeM (List (Fin x.n)) :=
  filterL (adjXM x v) (List.finRange x.n)

/-- The neighbour table, materialized at charged cost (C5). -/
def nbTabM (x : FPTASInput) : TimeM (Fin x.n → List (Fin x.n)) :=
  tabM x.n (nblM x) []

/-- Mirror of `DegOK d x` on the materialized table. -/
def degOKM (d : ℕ) (x : FPTASInput) (nb : Fin x.n → List (Fin x.n)) : TimeM Bool := do
  let d1 ← addN d 1
  allL (fun v => do
    let l ← readV nb v
    let k ← lengthL l
    leN k d1) (List.finRange x.n)

/-- Mirror of `lamcQ d = d^d/(d-1)^(d+1)` (charged; constant cost in `d`). -/
def lamcQM (d : ℕ) : TimeM ℚ := do
  let dq ← castQ d
  let dm ← subQ dq 1
  let d1 ← addN d 1
  let a ← powQ dq d
  let b ← powQ dm d1
  divQ a b

/-- Membership in a list of vertices (charged comparisons). -/
def memLM {n : ℕ} (u : Fin n) (l : List (Fin n)) : TimeM Bool :=
  anyL (fun y => eqN y.val u.val) l

/-- Erasure from a list of vertices (charged comparisons). -/
def eraseLM {n : ℕ} (u : Fin n) (l : List (Fin n)) : TimeM (List (Fin n)) :=
  filterL (fun y => do
    let b ← eqN y.val u.val
    pure (!b)) l

/-- A fresh table is built from stored rows. Invalid edges keep the old table.
All reads, including those of the previous bit, use index-priced primitives. -/
def insertEdgeM (n : ℕ) (a : Fin n → Fin n → Bool) (e : ℕ × ℕ) :
    TimeM (Fin n → Fin n → Bool) := do
  let u ← ltN e.1 n
  let v ← ltN e.2 n
  let loop ← eqN e.1 e.2
  if u && v && !loop then
    tabM n (fun i => do
      let row ← readV a i
      tabM n (fun j => do
        let old ← readV row j
        let hit ← edgeHitM i.val j.val e
        pure (old || hit)) false) (fun _ => false)
  else pure a

/-- One pass over the raw input, starting with a charged all-false table. -/
def matrixM (x : FPTASInput) : TimeM (Fin x.n → Fin x.n → Bool) := do
  let a ← tabM x.n (fun _ => tabM x.n (fun _ => pure false) false) (fun _ => false)
  foldlL (insertEdgeM x.n) a x.edges

/-- Extract the ordered, duplicate-free neighbours from the stored matrix. -/
def neighboursM (n : ℕ) (a : Fin n → Fin n → Bool) : TimeM (Fin n → List (Fin n)) :=
  tabM n (fun v => do
    let row ← readV a v
    filterL (fun w => readV row w) (List.finRange n)) []

/-- Retain the adjacency bit alongside the predecessor-deleted slot row. -/
def graphRowsM (x : FPTASInput) : TimeM (GraphRows x) := do
  let a ← matrixM x
  let nb ← neighboursM x.n a
  let cells ← tabM x.n (fun v => do
    let ns ← readV nb v
    let row ← readV a v
    tabM x.n (fun w => do
      let b ← readV row w
      let l ← eraseLM w ns
      pure (b, l)) (false, [])) (fun _ => (false, []))
  pure (nb, cells)

namespace N
open CriticalCounting.Ising.Cost.TimeM
open CriticalCounting.Walks.Cost (anyL_val)
open CriticalCounting.Walks.Solve (tabM_val readV_val)

theorem memLM_val {n : ℕ} (u : Fin n) (l : List (Fin n)) : (memLM u l).val = decide (u ∈ l) := by
  unfold memLM
  rw [anyL_val]
  simp only [eqN_val, Fin.val_inj]
  by_cases h : u ∈ l
  · simp only [h, decide_true, List.any_eq_true, decide_eq_true_eq]
    exact ⟨u, h, rfl⟩
  · simp only [h, decide_false, List.any_eq_false, decide_eq_true_eq]
    intro y hy hyu
    exact h (hyu ▸ hy)

theorem eraseLM_val {n : ℕ} (u : Fin n) (l : List (Fin n)) :
    (eraseLM u l).val = l.filter (fun y => !decide (y = u)) := by
  unfold eraseLM
  rw [filterL_val]
  congr 1
  funext y
  simp [eqN_val, Fin.val_inj]

theorem adjXM_val (x : FPTASInput) (v u : Fin x.n) :
    (adjXM x v u).val = decide (x.graph.Adj v u) := by
  rw [Bool.eq_iff_iff, decide_eq_true_iff, FPTASInput.graph_adj]
  unfold adjXM
  by_cases h : v = u
  · subst h
    simp
  · have hv : (v : ℕ) ≠ u := fun h' => h (Fin.ext h')
    simp only [val_bind, eqN_val, hv, decide_false, Bool.false_eq_true, if_false, anyL_val]
    unfold edgeHitM
    simp only [val_bind, eqN_val, val_pure]
    simp only [List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
      ne_eq, h, not_false_eq_true, true_and]
    constructor
    · rintro ⟨e, he, (⟨h1, h2⟩ | ⟨h1, h2⟩)⟩
      · left
        have : e = ((v : ℕ), (u : ℕ)) := Prod.ext h1 h2
        exact this ▸ he
      · right
        have : e = ((u : ℕ), (v : ℕ)) := Prod.ext h1 h2
        exact this ▸ he
    · rintro (he | he)
      · exact ⟨_, he, Or.inl ⟨rfl, rfl⟩⟩
      · exact ⟨_, he, Or.inr ⟨rfl, rfl⟩⟩

theorem nbTabM_val (x : FPTASInput) : (nbTabM x).val = nblOf x := by
  unfold nbTabM
  rw [tabM_val]
  funext v
  unfold nblM nblOf
  rw [filterL_val]
  congr 1
  funext u
  exact adjXM_val x v u

private theorem insertEdgeM_val (n : ℕ) (a : Fin n → Fin n → Bool) (e : ℕ × ℕ)
    (i j : Fin n) :
    (insertEdgeM n a e).val i j = true ↔
      a i j = true ∨ i ≠ j ∧ ((i.val, j.val) = e ∨ (j.val, i.val) = e) := by
  rcases e with ⟨u,v⟩
  simp only [insertEdgeM, val_bind, ltN_val, eqN_val, Bool.and_eq_true, Bool.not_eq_true',
    decide_eq_true_eq, decide_eq_false_iff_not, ne_eq, Prod.mk.injEq, ← Fin.val_inj]
  split
  · simp only [tabM_val, val_bind, val_pure, readV_val, edgeHitM, eqN_val,
      Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    grind
  · rw [val_pure]
    have hi := i.isLt
    have hj := j.isLt
    grind

theorem matrixM_val (x : FPTASInput) :
    (matrixM x).val = fun v w => decide (x.graph.Adj v w) := by
  funext i j
  have aux (l : List (ℕ × ℕ)) (a : Fin x.n → Fin x.n → Bool) :
      (foldlL (insertEdgeM x.n) a l).val i j = true ↔ a i j = true ∨
        i ≠ j ∧ ((i.val, j.val) ∈ l ∨ (j.val, i.val) ∈ l) := by
    induction l generalizing a with
    | nil => simp [foldlL]
    | cons e l ih =>
      simp only [foldlL, val_bind, val_charge, ih, insertEdgeM_val, List.mem_cons]
      tauto
  rw [Bool.eq_iff_iff, decide_eq_true_iff, FPTASInput.graph_adj]
  simp only [matrixM, val_bind, aux, tabM_val, val_pure, Bool.false_eq_true, false_or]

theorem neighboursM_val (x : FPTASInput) :
    (neighboursM x.n (matrixM x).val).val = nblOf x := by
  funext v
  simp only [neighboursM, tabM_val, val_bind, readV_val, filterL_val, matrixM_val, nblOf]

theorem graphRowsM_val (x : FPTASInput) : (graphRowsM x).val = rowsOf x := by
  simp only [graphRowsM, rowsOf, val_bind, val_pure, tabM_val, readV_val,
    neighboursM_val, eraseLM_val]
  rw [matrixM_val]
  congr 1
  funext v w
  rw [(nblOf_nodup x v).erase_eq_filter]
  congr 1

end N

/-- The certificates are erased. The data come from graphRowsM. -/
def graphM (x : FPTASInput) : TimeM (PaidGraph x) :=
  TimeM.certify (graphRowsM x) (P := fun g => g = rowsOf x) (N.graphRowsM_val x)

theorem N.graphM_val (x : FPTASInput) : (graphM x).val = graphSpec x :=
  Subtype.ext (N.graphRowsM_val x)

/-- Mirror of `clip01Q`. -/
def clipM (q : ℚ) : TimeM ℚ := do
  let lo ← ltQ q 0
  if lo then pure 0 else do
    let hi ← ltQ 1 q
    if hi then pure 1 else pure q

/-- Mirror of `zhatFamE … T u` on the input graph (`T` as a list): the root conditions by charged
tests, then the kit's per-problem mirror. -/
def zhatFamM (zhatM : MSAConsts d → (x : FPTASInput) → PaidGraph x →
      List (Fin x.n) → Fin x.n → ℚ → TimeM ℚ)
    (K : MSAConsts d) (x : FPTASInput) (g : PaidGraph x) (ε : ℚ)
    (Tl : List (Fin x.n)) (u : Fin x.n) : TimeM ℚ := do
  let hu ← memLM u Tl
  let nu ← readV g.val.1 u
  let nT ← filterL (fun y => memLM y Tl) nu
  let k ← lengthL nT
  let ok ← leN k d
  if hu && ok then zhatM K x g Tl u ε else pure 0

/-- Mirror of `seqEstQ` (sets as lists). -/
def seqEstM {n : ℕ} (zf : List (Fin n) → Fin n → TimeM ℚ) :
    List (Fin n) → List (Fin n) → TimeM ℚ
  | _, [] => pure 1
  | Tl, u :: l => do
    let b ← memLM u Tl
    let Tl' ← eraseLM u Tl
    let r ← seqEstM zf Tl' l
    if b then do
      let z ← zf Tl u
      let c ← clipM z
      mulQ c r
    else pure r

/-- Mirror of `zEstQ` (sets as lists). -/
def zEstM {n : ℕ} (lam : ℚ) (nb : Fin n → List (Fin n)) (zf : List (Fin n) → Fin n → TimeM ℚ) :
    List (Fin n) → List (Fin n) → TimeM ℚ
  | _, [] => pure 1
  | Sl, v :: l => do
    let b ← memLM v Sl
    let Sl' ← eraseLM v Sl
    let r ← zEstM lam nb zf Sl' l
    if b then do
      let nv ← readV nb v
      let q ← seqEstM zf Sl' nv
      let lq ← mulQ lam q
      let a ← addQ 1 lq
      mulQ a r
    else pure r

/-- Mirror of `epsRound (1/m)`. -/
def epsRoundM (m : ℕ) : TimeM ℚ := do
  let mq ← castQ m
  let e0 ← divQ 1 mq
  let ie ← divQ 1 e0
  let ce ← ceilQ ie
  let cq ← castQ ce
  divQ 1 cq

/-- The vertex order `List.finRange n`, materialized by a charging combinator. -/
def orderM (n : ℕ) : TimeM (List (Fin n)) := mapL (fun v => pure v) (List.finRange n)

/-- **The assembly mirror** (MILESTONE-A-STATEMENT.md §9 item 12, ALG-MIRROR): parse the input
(neighbour table, degree check, `m ≥ 1`; both rejection paths charged), compute the rounded
accuracy `epsRound (1/m)`, and run the `zEstQ` recursion over the vertex list with the per-problem
mirror `zhatM` (a TimeM function argument; at the final instantiation the fixed RUN-M mirror). -/
def coreMOf (zhatM : MSAConsts d → (x : FPTASInput) → PaidGraph x →
      List (Fin x.n) → Fin x.n → ℚ → TimeM ℚ)
    (K : MSAConsts d) (x : FPTASInput) : TimeM ℚ := do
  let g ← graphM x
  let nb := g.val.1
  let okD ← degOKM d x nb
  let okM ← leN 1 x.m
  if okD && okM then do
    let er ← epsRoundM x.m
    let ord ← orderM x.n
    let lam ← lamcQM d
    zEstM lam nb (zhatFamM zhatM K x g er) ord ord
  else pure 0

end Mirror

end CritFPTAS.MSA
