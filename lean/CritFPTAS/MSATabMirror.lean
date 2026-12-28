import CritFPTAS.MSATabDefs
import CritFPTAS.KEnum2Mirror
import CriticalCounting.Walks.Cost.HCBase

/-!
# MS-A TABLE-CONSTRUCT, part 2: the TimeM mirror TABLE-M (obligation `msatab`)

Design log `reports/MSATAB-design.md` §3 (TABLE-M). The mirrors of the computable tables of
`MSATabDefs.lean`, written in the fragment C10 under G1–G4 (MILESTONE-A-STATEMENT.md §4.3–§4.4),
kept in their own file so that G3 applies to mirror text only. Value and time theorems are nodes
(`MSATabNodes.lean`, TM-VAL, TM-TIME, TM-LAW).

* **Context rows.** `tabRowM tp P n q t p c ℓ` returns the support lists of all trials of
  `tabQ tp V P Dp n q t` at the context `(t, p, c, ℓ)`, as a list indexed by the trial (TM-VAL:
  `= List.ofFn fun i => (tabQ …).enum.L i t p c ℓ`). The RUN-M consumer materializes the rows it
  reads (C5) and then reads them through `EngA.ctxRowM`.
* **Law callback.** `tabLawM tp P n q t i p c ℓ T` returns the law of trial `i` (a natural index;
  TM-LAW: `= (tabQ …).tab.law ⟨i, _⟩ t p c ℓ T`, i.e. `CITNM.LawHonest` at a price `e^{O(L)}`).

## Honest-charging notes (C0–C10)

* **C7 prices.** Graph primitives only through `EngA.slotM`, `EngA.memSM`, `EngA.adjGM` (price
  `gT V d`). In the fixed run P.decAdj and P.slots index the rows paid for by graphM
  and rootSlotsM. The generic interface requires these rows from its caller. Vertex equality `eqC (gT V d)`; dart equality in `dedupL` at `2·gT V d + 1` (as
  `KEnum2.dartStepM`); equality of two tuples at `(|T| + 1)·gT V d` (`|T|` read by `lengthL`,
  the product by `mulN`). No new `charge`/`tick` site.
* **C1 constants.** The numbers `d`, `nL d = d!·d` and the record `tp` (κ rule, `MSADefs.lean:55`:
  numeric constants only) are constants; `kOf tp n q` is computed by `kOfM` from charged
  primitives; `List.finRange` is consumed by `mapL` before any other use.
* **C2.** `pure` only of literals, atoms, and cons/pairs of atoms; the constant-length
  concatenations of rows (6 + 6, and the six blocks of `uadaTableC`) are done by `flatMapL` over
  a literal list of row atoms.
* **C3.** Branches only on `Bool` atoms of charged tests, and `match` on values bound by `←`.
* **C4.** Structural recursion only (`decodeFromCM` on the string, `pathsIterM`, `ballIterM`,
  `strLM` on a natural); every recursive step is sequenced with a charge `≥ 1`.
-/

set_option linter.unusedSectionVars false

namespace CritFPTAS.MSATab

open CriticalCounting.Ising.Cost
open CriticalCounting.Ising.Cost.TimeM
open CriticalCounting.Walks.Cost (flatMapL dedupL eqC anyL foldlL findL)
open CritFPTAS.EngA (gT slotM memSM adjGM)
open CritFPTAS.MSA (TabParams)

variable {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}

/-! ## 1. Ports and decoding -/

/-- Mirror of `revPort`. -/
def revPortM (P : DirectedProblem V d) (p : Option V) (x : V) : TimeM (List V) :=
  match p with
  | none => pure []
  | some y => do
    let a ← memSM P x
    let b ← memSM P y
    let e ← adjGM P x y
    if a && b && e then pure [y] else pure []

/-- Mirror of `slotPorts`. -/
def slotPortsM (P : DirectedProblem V d) (p : Option V) (x : V) : TimeM (List V) := do
  let a ← memSM P x
  if a then do
    let js ← mapL (fun j => pure j) (List.finRange d)
    flatMapL (fun j => do
      let o ← slotM P x p j
      match o with
      | none => pure []
      | some u => do
        let b ← memSM P u
        if b then pure [u] else pure []) js
  else pure []

/-- Mirror of `portsC` (the reverse port has length `≤ 1`). -/
def portsCM (P : DirectedProblem V d) (p : Option V) (x : V) : TimeM (List V) := do
  let r ← revPortM P p x
  let s ← slotPortsM P p x
  match r with
  | [] => pure s
  | y :: _ => pure (y :: s)

/-- The `j`-th port of a dart (charged list read). -/
def portAtM (P : DirectedProblem V d) (q : Option V) (x : V) (j : ℕ) : TimeM (Option V) := do
  let ps ← portsCM P q x
  let os ← mapL (fun y => pure (some y)) ps
  getL os j none

/-- Mirror of `decodeFromC`. -/
def decodeFromCM (P : DirectedProblem V d) (u : V) (p₀ : Option V) :
    Option V → V → List (Fin (d + 2)) → TimeM (List V)
  | _, _, [] => pure []
  | q, x, j :: σ => do
    let d1 ← addN d 1
    let sep ← eqN j.val d1
    if sep then decodeFromCM P u p₀ p₀ u σ
    else do
      let o ← portAtM P q x j.val
      match o with
      | some y => do
        let r ← decodeFromCM P u p₀ (some x) y σ
        pure (y :: r)
      | none => decodeFromCM P u p₀ q x σ

/-- Mirror of `decodeC`. -/
def decodeCM (P : DirectedProblem V d) (p : Option V) (u : V) (σ : List (Fin (d + 2))) :
    TimeM (List V) := do
  let r ← decodeFromCM P u p p u σ
  pure (u :: r)

/-! ## 2. Request strings and the request row -/

/-- All strings of length `q` over `Fin (d + 2)`, as lists (`List.ofFn` of `funsL`). -/
def strLM (d : ℕ) : ℕ → TimeM (List (List (Fin (d + 2))))
  | 0 => pure [[]]
  | q + 1 => do
    let S ← strLM d q
    let as ← mapL (fun a => pure a) (List.finRange (d + 2))
    flatMapL (fun a => mapL (fun σ => pure (a :: σ)) S) as

/-- The address list of one request label `(q, σ)`. -/
def reqAddrM (P : DirectedProblem V d) (p : Option V) (c : V) (q : ℕ)
    (σ : List (Fin (d + 2))) : TimeM (List V) := do
  let z ← eqN q 0
  if z then pure [] else decodeCM P p c σ

/-- **The request row** (mirror of `(seReq P B Q).L 0 t p c ℓ`). -/
def reqRowM (P : DirectedProblem V d) (Q : ℕ) (p : Option V) (c : V) : TimeM (List (List V)) := do
  let Q1 ← addN Q 1
  let qs ← mapL (fun q => pure q) (List.finRange Q1)
  flatMapL (fun q => do
    let S ← strLM d q.val
    mapL (fun σ => reqAddrM P p c q.val σ) S) qs

/-! ## 3. Simple paths and the reverse row -/

/-- Mirror of `pathStep`. -/
def pathStepM (P : DirectedProblem V d) (L : List (List V × (Option V × V))) :
    TimeM (List (List V × (Option V × V))) :=
  flatMapL (fun e => do
    let ps ← portsCM P e.2.1 e.2.2
    flatMapL (fun y => do
      let b ← anyL (eqC (gT V d) y) e.1
      if b then pure [] else pure [(y :: e.1, (some e.2.2, y))]) ps) L

/-- Mirror of `pathsIter`. -/
def pathsIterM (P : DirectedProblem V d) (p : Option V) (u : V) :
    ℕ → TimeM (List (List V × (Option V × V)))
  | 0 => pure [([u], (p, u))]
  | b + 1 => do
    let L ← pathsIterM P p u b
    pathStepM P L

/-- Reversal of a list by a charged fold. -/
def revLM (l : List V) : TimeM (List V) := foldlL (fun acc a => pure (a :: acc)) [] l

/-- Mirror of `simplePathsC`. -/
def simplePathsCM (P : DirectedProblem V d) (p : Option V) (u : V) (b : ℕ) :
    TimeM (List (List V)) := do
  let L ← pathsIterM P p u b
  mapL (fun e => revLM e.1) L

/-- The edge counts `1, …, H` (charged). -/
def lensM (H : ℕ) : TimeM (List ℕ) := mapL (fun j => addN j.val 1) (List.finRange H)

/-- **The reverse row** (mirror of `(seRev P H κ c).L 0 t p c ℓ`). -/
def revRowM (P : DirectedProblem V d) (H : ℕ) (p : Option V) (c : V) : TimeM (List (List V)) := do
  let bs ← lensM H
  let Ls ← flatMapL (fun b => simplePathsCM P p c b) bs
  pure ([] :: Ls)

/-! ## 4. The ball list -/

/-- Mirror of `ContactAsm.dartRev`. -/
def dartRevM (P : DirectedProblem V d) (x : Option V × V) : TimeM (List (Option V × V)) :=
  match x.1 with
  | none => pure []
  | some y => do
    let a ← memSM P y
    let e ← adjGM P x.2 y
    if a && e then pure [(some x.2, y)] else pure []

/-- Mirror of `ContactAsm.ballStep`. -/
def ballStepM (P : DirectedProblem V d) (L : List (Option V × V)) :
    TimeM (List (Option V × V)) := do
  let M ← flatMapL (fun x => do
    let s ← KEnum2.dartSuccM P x
    let r ← dartRevM P x
    flatMapL (fun l => pure l) [[x], s, r]) L
  let g2 ← mulN 2 (gT V d)
  let ce ← addN g2 1
  dedupL ce M

/-- Mirror of `ContactAsm.ballIter`. -/
def ballIterM (P : DirectedProblem V d) : ℕ → List (Option V × V) → TimeM (List (Option V × V))
  | 0, L => pure L
  | k + 1, L => do
    let L' ← ballStepM P L
    ballIterM P k L'

/-- Mirror of `ContactAsm.ballL`. -/
def ballLM (P : DirectedProblem V d) (r : ℕ) (p : Option V) (c : V) : TimeM (List V) := do
  let b ← memSM P c
  if b then do
    let L ← ballIterM P r [(p, c)]
    let H ← mapL (fun x => pure x.2) L
    dedupL (gT V d) H
  else pure [c]

/-! ## 5. Rows of the readout table and of the level tables -/

/-- Mirror of `dummyTarget` (= `shiftTarget`). -/
def targetM (P : DirectedProblem V d) (p : Option V) (c : V) (ℓ : Letter d) :
    TimeM (Option V) := do
  let o ← slotM P c p (ℓ.1 ℓ.2)
  match o with
  | none => pure none
  | some x => do
    let a ← memSM P c
    let b ← memSM P x
    if a && b then pure (some x) else pure none

/-- The six base rows at the dart `(p, c)`. -/
def baseRowM (P : DirectedProblem V d) (H Q r₁ : ℕ) (p : Option V) (c : V) :
    TimeM (List (List (List V))) := do
  let a ← revRowM P H p c
  let b ← reqRowM P Q p c
  let z ← ballLM P r₁ p c
  pure [a, b, b, b, b, [z]]

/-- **The twelve rows of `readTableC`** at the context `(p, c, ℓ)` (the dummy block reads the base
block at the terminal dart). -/
def readRowM (P : DirectedProblem V d) (H Q r₁ : ℕ) (p : Option V) (c : V) (ℓ : Letter d) :
    TimeM (List (List (List V))) := do
  let A ← baseRowM P H Q r₁ p c
  let o ← targetM P p c ℓ
  let D ← match o with
    | some x => baseRowM P H Q r₁ (some c) x
    | none => pure [[[]], [[]], [[]], [[]], [[]], [[]]]
  flatMapL (fun l => pure l) [A, D]

/-- Mirror of `kOf`. -/
def kOfM (tp : TabParams) (n : ℕ) (q : ℚ) : TimeM ℕ := do
  let nq ← castQ n
  let a ← mulQ 2 nq
  let b ← addQ a 2
  let r ← divQ b q
  let m ← ceilQ r
  let l ← clog2 m
  let l1 ← addN l 1
  let xl ← mulN tp.X l1
  addN xl tp.Cv

/-- **TABLE-M rows: all trials of `tabQ tp V P Dp n q t` at the context `(t, p, c, ℓ)`**
(`uadaTableC`: `𝔄, β, 𝔄, shift 𝔄, β, β`; the level tables do not depend on `t`). -/
def tabRowM (tp : TabParams) (P : DirectedProblem V d) (n : ℕ) (q : ℚ) (p : Option V) (c : V)
    (ℓ : Letter d) : TimeM (List (List (List V))) := do
  let k ← kOfM tp n q
  let H ← mulN tp.CH k
  let Q ← mulN tp.CQ k
  let A ← readRowM P H Q tp.r₁ p c ℓ
  let R1 ← addN tp.R 1
  let z ← ballLM P R1 p c
  let o ← targetM P p c ℓ
  let Ls ← KEnum.lettersQM d
  let Sh ← match o with
    | some u => flatMapL (fun lt => readRowM P H Q tp.r₁ (some c) u lt) Ls
    | none => flatMapL (fun _ => pure [[[]], [[]], [[]], [[]], [[]], [[]], [[]], [[]], [[]], [[]], [[]], [[]]]) Ls
  flatMapL (fun l => pure l) [A, [[z]], A, Sh, [[z]], [[z]]]

/-! ## 6. Laws -/

/-- Equality of a tuple `a` with an arbitrary tuple `T`, charging `gT V d` per entry of `a` only
(so the price is independent of `T`, as `CITNM.LawHonest` requires). -/
def listEqM (d : ℕ) : List V → List V → TimeM Bool
  | [], [] => pure true
  | [], _ :: _ => pure false
  | _ :: _, [] => pure false
  | a :: as, b :: bs => do
    let e ← anyL (eqC (gT V d) a) [b]
    let r ← listEqM d as bs
    pure (e && r)

/-- `c κ^b / d^b` (charged). -/
def revWeightM (d : ℕ) (κ c : ℚ) (b : ℕ) : TimeM ℚ := do
  let kb ← powQ κ b
  let dq ← castQ d
  let db ← powQ dq b
  let x ← mulQ c kb
  divQ x db

/-- Mirror of `revMassG` for `pathsC` (the path count by `dedupL`, `lengthL`). -/
def revMassM (P : DirectedProblem V d) (H : ℕ) (κ c : ℚ) (p : Option V) (u : V) : TimeM ℚ := do
  let bs ← lensM H
  sumL (fun b => do
    let L ← simplePathsCM P p u b
    let b2 ← addN b 2
    let ce ← mulN b2 (gT V d)
    let D ← dedupL ce L
    let m ← lengthL D
    let mq ← castQ m
    let w ← revWeightM d κ c b
    mulQ mq w) bs

/-- Mirror of `revLawG` for `pathsC` (the length of `T` is read off the matching path). -/
def revLawM (P : DirectedProblem V d) (H : ℕ) (κ c : ℚ) (p : Option V) (u : V) (T : List V) :
    TimeM ℚ := do
  let M ← revMassM P H κ c p u
  let n1 ← ltQ c 0
  let n2 ← ltQ κ 0
  let n3 ← ltQ 1 M
  let e ← listEqM d [] T
  if !n1 && !n2 && !n3 then
    if e then subQ 1 M
    else do
      let bs ← lensM H
      let Ls ← flatMapL (fun b => simplePathsCM P p u b) bs
      let o ← findL (fun L => listEqM d L T) Ls
      match o with
      | some L => do
        let m ← lengthL L
        let m' ← subN m 1
        revWeightM d κ c m'
      | none => pure 0
  else if e then pure 1 else pure 0

/-- `reqMass d B Q = ∑_{q < Q} (d+2)^{q+1}/B^{q+1}` (charged). -/
def reqMassM (d B Q : ℕ) : TimeM ℚ := do
  let qs ← mapL (fun j => addN j.val 1) (List.finRange Q)
  let a ← castQ d
  let a2 ← addQ a 2
  let bq ← castQ B
  sumL (fun q => do
    let x ← powQ a2 q
    let y ← powQ bq q
    divQ x y) qs

/-- Mirror of `reqLabLaw d B Q` at a label of length `q`, given the mass. -/
def reqLabLawM (B : ℕ) (M : ℚ) (q : ℕ) : TimeM ℚ := do
  let g ← ltQ 1 M
  let z ← eqN q 0
  if !g then
    if z then subQ 1 M
    else do
      let bq ← castQ B
      let y ← powQ bq q
      divQ 1 y
  else if z then pure 1 else pure 0

/-- Mirror of the law of `reqTableC P B Q` (the pushforward sum over all labels). -/
def reqLawM (P : DirectedProblem V d) (B Q : ℕ) (p : Option V) (c : V) (T : List V) :
    TimeM ℚ := do
  let M ← reqMassM d B Q
  let Q1 ← addN Q 1
  let qs ← mapL (fun q => pure q) (List.finRange Q1)
  sumL (fun q => do
    let S ← strLM d q.val
    sumL (fun σ => do
      let a ← reqAddrM P p c q.val σ
      let e ← listEqM d a T
      if e then reqLabLawM B M q.val else pure 0) S) qs

/-- Mirror of the law of `ballReadQ P r` (the point mass on `ballL`). -/
def ballLawM (P : DirectedProblem V d) (r : ℕ) (p : Option V) (c : V) (T : List V) :
    TimeM ℚ := do
  let l ← ballLM P r p c
  let e ← listEqM d l T
  if e then pure 1 else pure 0

/-- The law of the point mass on `[]`. -/
def nilLawM (d : ℕ) (T : List V) : TimeM ℚ := do
  let e ← listEqM d [] T
  if e then pure 1 else pure 0

/-- The law of trial `j < 6` of `readBaseC` at the dart `(p, c)`. -/
def baseLawM (P : DirectedProblem V d) (H : ℕ) (κ c₀ : ℚ) (B Q r₁ : ℕ) (j : ℕ) (p : Option V)
    (c : V) (T : List V) : TimeM ℚ := do
  let j0 ← eqN j 0
  let j5 ← eqN j 5
  if j0 then revLawM P H κ c₀ p c T
  else if j5 then ballLawM P r₁ p c T
  else reqLawM P B Q p c T

/-- The law of trial `j < 12` of `readTableC` at the context `(p, c, ℓ)`. -/
def readLawM (P : DirectedProblem V d) (H : ℕ) (κ c₀ : ℚ) (B Q r₁ : ℕ) (j : ℕ) (p : Option V)
    (c : V) (ℓ : Letter d) (T : List V) : TimeM ℚ := do
  let lo ← ltN j 6
  if lo then baseLawM P H κ c₀ B Q r₁ j p c T
  else do
    let j' ← subN j 6
    let o ← targetM P p c ℓ
    match o with
    | some x => baseLawM P H κ c₀ B Q r₁ j' (some c) x T
    | none => nilLawM d T

/-- **TABLE-M law callback: the law of trial `i` of `tabQ tp V P Dp n q t`** (blocks
`𝔄 (12), β (1), 𝔄 (12), shift 𝔄 (12·nL d), β (1), β (1)`). -/
def tabLawM (tp : TabParams) (P : DirectedProblem V d) (n : ℕ) (q : ℚ) (i : ℕ) (p : Option V)
    (c : V) (ℓ : Letter d) (T : List V) : TimeM ℚ := do
  let k ← kOfM tp n q
  let H ← mulN tp.CH k
  let Q ← mulN tp.CQ k
  let R1 ← addN tp.R 1
  let Ls ← KEnum.lettersQM d
  let nl ← lengthL Ls
  let nS ← mulN 12 nl
  let b1 ← ltN i 12
  if b1 then readLawM P H tp.κ tp.c tp.B Q tp.r₁ i p c ℓ T
  else do
    let i1 ← subN i 12
    let b2 ← eqN i1 0
    if b2 then ballLawM P R1 p c T
    else do
      let i2 ← subN i1 1
      let b3 ← ltN i2 12
      if b3 then readLawM P H tp.κ tp.c tp.B Q tp.r₁ i2 p c ℓ T
      else do
        let i3 ← subN i2 12
        let b4 ← ltN i3 nS
        if b4 then do
          let o ← targetM P p c ℓ
          match o with
          | some u => do
            let lams ← mapL (fun x => pure x) (List.finRange nl)
            let lam ← findL (fun x => do
              let x1 ← addN x.val 1
              let hi ← mulN 12 x1
              ltN i3 hi) lams
            match lam with
            | some x => do
              let lo ← mulN 12 x.val
              let j ← subN i3 lo
              let lt ← getL Ls x.val ℓ
              readLawM P H tp.κ tp.c tp.B Q tp.r₁ j (some c) u lt T
            | none => nilLawM d T
          | none => nilLawM d T
        else ballLawM P R1 p c T

end CritFPTAS.MSATab
