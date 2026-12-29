import CritFPTAS.CA1V2_P7K_S5a

/-!
# CA-1 v2, P7K, Step 1. Objects of the filter step (cover.md:52–62)

`Step1` (CA1V2_P7K_I.lean) removes `D4.filterPair` from the menus of a residual history.
A placement that passes `validNF` but fails a filter is cancelled inside the class of one of
its rows: the row's label is kept and its term (`D4.terms`) and (B22) face
(`D4.alternatives`) run over the whole menu, restricted to the faces whose forbidden window
misses every mark of the placement and every permanent site (the window clauses of
`validNF`). This module fixes the objects of that cancellation; nothing is assumed.

* `er r` — the label of a row: term static, no face, cap and query zero, edge count recomputed.
* `rowMenu L x w s dir r` — the term and face menu of the label of `r` (as in `D4.atSlot`).
* `swapInc`, `swapRec`, `swapPart`, `swap` — replace row `k` of part `a` by a menu entry and
  recompute every derived field exactly as `D4.emit` does.
* `winOK x w c t` — the (B22) window of `t` misses the marks of `c` and the permanent sites.
* `Vanishes L p x w c a k` — the class sum of row `k` of part `a` vanishes at every sample.
* `erRec I` — a record with every row label erased (for the filter skeleton, piece 1a).
* `FreeFace L x w J q` — a demand landing on an unshifted face of a free terminal (piece 1d).
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P7K.S1
open Finset MeasureTheory AH ReadoutAsm CA2 SC.Phi SC.Words

set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

variable {d m : ℕ}

/-- The label of a row: every field fixed by the term and face menus is reset. -/
def er (r : RowD) : RowD :=
  {r with term := .static, alt := none, rho := 0, qry := 0, traj := legsEdgeCount r}

/-- A row datum without its (Z12) read request. -/
def erx (u : RowX d) : RowX d := {u with rd := none}

/-- A record with all row labels erased and no auxiliary grade. -/
def erRec (I : IRec2 d) : IRec2 d :=
  ⟨{I.base with rows := I.base.rows.map er, aux := 0}, I.rx.map erx⟩

section Menu
variable (L : Plan d) (x : Instc d) (w : Word d x.t)

/-- The term and (B22) face menu of the label of `r`, at slot `s` (`D4.atSlot`, gap 0). -/
def rowMenu (s : Fin d) (dir : Bool) (r : RowD) : List RowD :=
  (D4.alternatives x.t dir (er r)).flatMap (D4.terms L x w s dir 0)

end Menu

/-- The (Z12) read label that `D4.annotate` gives to a row. -/
def rdLabel (r : RowD) (u : RowX d) : ℕ :=
  Nat.pair ((u.nm.map fun n => D4.roleNo n.role).getD 0) (Nat.pair (r.pos - u.wd) (r.slot.getD 0))

/-- The read request of a row datum carrying the row `t` (`D4.annotate`). -/
def setRd (t : RowD) (u : RowX d) : RowX d :=
  {u with rd := if t.term = .z4 then some (rdLabel t u) else none}

/-- An incidence with its row replaced by `t`. -/
def swapInc (q : D4.Inc d) (t : RowD) : D4.Inc d := (t, setRd t q.2)

/-- A record with row `k` replaced by `t`; the auxiliary grade is recomputed (`D4.project`). -/
def swapRec (I : IRec2 d) (k : ℕ) (t : RowD) : IRec2 d :=
  ⟨{I.base with rows := I.base.rows.set k t, aux := ((I.base.rows.set k t).map D4.auxGrade).sum},
    I.rx.modify k (setRd t)⟩

section Swap
variable (L : Plan d) (x : Instc d)

/-- A part with row `k` replaced by `t`; every field that `D4.emit` derives from the record
is recomputed, the others (history, intrinsic degree, roles, declarations) are kept. -/
def swapPart (P : Part d x.t) (k : ℕ) (t : RowD) : Part d x.t :=
  let J := swapRec P.recd k t
  { P with
    recd := J
    receive := D4.receipts J
    depends := D4.depends L.block x.t J
    positive := D4.wallTests L.block.g P.hist ++ J.base.rows.filterMap D4.testAt
    signedStops := J.base.rows.filterMap D4.window
    cost := J.base.cost L.block.toV1
    aux := J.base.aux }

/-- A placement with row `k` of part `a` replaced by `t`. -/
def swap (c : List (Part d x.t)) (a k : ℕ) (t : RowD) : List (Part d x.t) :=
  c.modify a fun P => swapPart L x P k t

end Swap

/-- The (B22) window of `t` misses every mark of the placement and every permanent site
(the window clauses of `validNF`: `Disjoint marks forb` and `D4.obstacles`). -/
def winOK (x : Instc d) (w : Word d x.t) (c : List (Part d x.t)) (t : RowD) : Prop :=
  (∀ P ∈ c, Disjoint P.recd.base.marks t.forbWin) ∧ Disjoint t.forbWin (wallMk (permanents x.P w))

open Classical in
/-- **The class sum of row `k` of part `a` vanishes.** The row is short; at its slot, the sum of
its averaged values over the term and face menu of its label, restricted to the faces allowed
in the placement, is zero at every sample. The record and the deliveries are those of `c`. -/
def Vanishes (L : Plan d) (p : Par) (x : Instc d) (w : Word d x.t) (c : List (Part d x.t))
    (a k : ℕ) : Prop :=
  ∃ P ∈ c[a]?, ∃ q ∈ (D4.rows P.recd)[k]?, D4.short q.1 = true ∧
    ∀ s : Fin d, q.1.slot = some s.val → ∀ η : Ω L p x,
      ((rowMenu L x w s q.2.nm.isNone q.1).map fun t =>
        if winOK x w c t then P7.averagedRow L p x w η (P.recd, swapInc q t) (P7.deliveries x w c)
        else 0).sum = 0

/-- A demand landing on an unshifted face of a free terminal (the `.dset` branch of
`D4.scalarTest` with `f.shifted = false`). -/
def FreeFace (L : Plan d) (x : Instc d) (w : Word d x.t) (J : IRec2 d) (q : D4.Inc d) : Prop :=
  (∃ o, q.2.out = OutK.dset o) ∧ ∃ k n f, q.1.wit = some (Nat.pair k n) ∧
    (D4.terminalFaces L x w J)[n]? = some f ∧ f.shifted = false

end CritFPTAS.CA1V2J.P7K.S1
end
