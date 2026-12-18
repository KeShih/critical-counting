import CriticalCounting.Walks.Prop31.Glue.All
import CriticalCounting.Walks.Prop31.Sec8.FinalSim
import CriticalCounting.Walks.Prop31.Join.All
import CriticalCounting.Walks.Prop31.Geom.All

/-!
# Concrete8/Defs: the concrete objects of §8 on L6's instance (rows, costs, events, stops)

Lane L15. Paper (§8, Lemma 8.1 and its proof, tex 631–681), blueprint B3 §1.2, §1.4, S8.13, S8.22:

> `s_j(p) := P_p(the raw continuation reaches z_j before any vertex of D^{(j)})` … `s(K)(p) :=
> P_p(reach a vertex of N_K)`, value 1 once reached; it ignores all priors, masks and cutoffs.
> **Auxiliary cutoff**: a descent started at a row `p_0` is stopped at the first row `q` at which
> the list `(N[v_r])_{p_0 ⪯ r ⪯ q}` has `b > 2S`.

The abstract §8 of lane L8 (`Sec8.lemma81_sim`) lives on the `d`-ary tree of list words
`Transport.Word d = List (Fin d)` (root `[]`, uniform letters, horizon `n`). Here the rows of that
tree are the list words run from the query start `st` (`Glue.runL`).

## Objects (all for a fixed port numbering `P` and query start `st`)
* `rowV P st y` — the vertex of the row `y` (`none` if `y` is dead);
  `rowList P st y` — the vertices of the live rows `y.take 0, …, y.take |y|` (root first);
  `CutAt P st Sst c y` — the list cost exceeds `c`: `¬ b_{S_*}(Σ_r 1_{N[v_r]}) ≤ c` (L5's `AccLe`).
* Path events of a word `ω` (they look at the whole word, *past included*):
  `Hit P st T B ω` — some live row of `ω` has its vertex in `T`, and no live row up to that one
  has its vertex in `B`; `Cut P st Sst c ω` — some live row of `ω` has cost `> c`.
* `cp n F y` — the conditional probability of the event `F` given the prefix `y` (horizon `n`):
  `tE ⊥ 1_F y (n − |y|)` (a martingale in `y`, `Concrete8.Prob`).
* `hered B y` — some prefix of `y` (incl. `y`) satisfies `B`; `hstop B` its Boolean form. All stopping
  rules below are hereditary closures.
* `baseCmp P st Sst c n B y` — the base stop of a comparison: dead, vertex in `B`, cost `> c`, or
  depth `≥ n`; `baseO` the outer base stop (dead, cost `> 2S`, depth `≥ n`); `keepC` (no strict
  prefix of cost `> 6S`; the second cutoff of L8's `FinalWin`).
* Word data (Lemma 8.1): `X : List V` (forward), emissions `E`, extra sites `X'`, targets `z`,
  common prior `Dc`; indices `κ = Fin X.length`; `Dj` (= L9's `prior Dc E X' j`), `Djp` (with `z_j`),
  `Dref I = Dc ∪ E_{< min I}`, `NK K = ⋃_{i ∈ K} N[X_i]`.

## Deviations
* Costs are measured on the rows of the query tree (`rowList`), which is dominated by L3's nominal
  list `nbW (nomPath …)`; the outer cutoff uses `2S`, the comparison (second) cutoff `6S`.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset
open scoped Classical

namespace CriticalCounting.Walks.Prop31.Concrete8

open CriticalCounting CriticalCounting.Walks.HardCore CriticalCounting.Walks.Prop31.Scale
open CriticalCounting.Walks.Prop31.Glue CriticalCounting.Walks.Prop31.Lift Transport

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {d : ℕ}

/-! ### Rows of the query tree -/

section Rows

variable (P : PortNumbering G d) (st : HState V d)

/-- The vertex of the row `y` (`none` if `y` is dead). -/
def rowV (y : List (Fin d)) : Option V := (runL P st y).map HState.x

/-- The vertices of the live rows `y.take 0, …, y.take |y|` (root first). -/
def rowList (y : List (Fin d)) : List V :=
  (List.range (y.length + 1)).filterMap fun k => rowV P st (y.take k)

/-- The row `y` is dead. -/
def Dead (y : List (Fin d)) : Prop := runL P st y = none

/-- The vertex of the row `y` is live and lies in `B`. -/
def VIn (B : Finset V) (y : List (Fin d)) : Prop := ∃ v, rowV P st y = some v ∧ v ∈ B

/-- The list cost of the rows up to `y` exceeds `c` (`b_{S_*}` of L5's `AccLe`). -/
def CutAt (Sst : Finset V) (c : ℝ) (y : List (Fin d)) : Prop :=
  ¬ AccLe G d Sst (Geom.nbW G (rowList P st y)) c

/-- **Hitting event** (past included): a live row of `ω` has its vertex in `T`, and no live row up
to and including it has its vertex in `B`. -/
def Hit (T B : Finset V) (ω : List (Fin d)) : Prop :=
  ∃ k ≤ ω.length, VIn P st T (ω.take k) ∧ ∀ k' ≤ k, ¬ VIn P st B (ω.take k')

/-- **Cutoff event** (past included): a live row of `ω` has cost `> c`. -/
def Cut (Sst : Finset V) (c : ℝ) (ω : List (Fin d)) : Prop :=
  ∃ k ≤ ω.length, (rowV P st (ω.take k)).isSome ∧ CutAt P st Sst c (ω.take k)

end Rows

/-! ### Conditional probabilities and hereditary stops -/

/-- Indicator of a proposition. -/
def ind (p : Prop) : ℝ := if p then 1 else 0

/-- **Conditional probability** of the path event `F` given the prefix `y`, horizon `n`. -/
def cp (n : ℕ) (F : List (Fin d) → Prop) (y : List (Fin d)) : ℝ :=
  tE (fun _ => false) (fun ω => ind (F ω)) y (n - y.length)

/-- Hereditary closure: some prefix of `y` (including `y`) satisfies `B`. -/
def hered (B : List (Fin d) → Prop) (y : List (Fin d)) : Prop := ∃ k ≤ y.length, B (y.take k)

/-- The hereditary stopping rule of a base condition. -/
def hstop (B : List (Fin d) → Prop) (y : List (Fin d)) : Bool := decide (hered B y)

section Stops

variable (P : PortNumbering G d) (st : HState V d) (Sst : Finset V)

/-- The base stop of a comparison: dead, vertex in `B`, cost `> c`, or depth `≥ n`. -/
def baseCmp (c : ℝ) (n : ℕ) (B : Finset V) (y : List (Fin d)) : Prop :=
  Dead P st y ∨ VIn P st B y ∨ CutAt P st Sst c y ∨ n ≤ y.length

/-- The outer base stop: dead, cost `> 2S` (auxiliary cutoff), depth `≥ n`. -/
def baseO (S : ℝ) (n : ℕ) (y : List (Fin d)) : Prop :=
  Dead P st y ∨ CutAt P st Sst (2 * S) y ∨ n ≤ y.length

/-- Kept rows: no strict prefix has cost `> 6S` (the second cutoff). -/
def keepC (S : ℝ) (y : List (Fin d)) : Bool :=
  decide (∀ k < y.length, ¬ CutAt P st Sst (6 * S) (y.take k))

end Stops

/-! ### Word data of Lemma 8.1 -/

section WordData

variable (G) (X : List V) (E X' : ℕ → Finset V) (z : ℕ → V) (Dc : Finset V)

/-- The fixed prior of index `j` (L9's `Join.prior Dc E X' j`). -/
def Dj (j : Fin X.length) : Finset V := Join.prior Dc E X' j

/-- The prior of index `j` with the target `z_j` added. -/
def Djp (j : Fin X.length) : Finset V := insert (z j) (Dj X E X' Dc j)

/-- The least index of a piece (`0` for the empty piece). -/
def minIdx {m : ℕ} (I : Finset (Fin m)) : ℕ := if h : I.Nonempty then (I.min' h : ℕ) else 0

/-- The reference prior of an interval stage: `D_0 ∪ E_{< min I}`. -/
def Dref (I : Finset (Fin X.length)) : Finset V := Dc ∪ (range (minIdx I)).biUnion E

/-- The closed neighbourhoods of the indices of `K`: `N_K = ⋃_{i ∈ K} N[X_i]`. -/
def NK (K : Finset (Fin X.length)) : Finset V := K.biUnion fun i => Join.cnbhd G (X.get i)

end WordData

end CriticalCounting.Walks.Prop31.Concrete8
