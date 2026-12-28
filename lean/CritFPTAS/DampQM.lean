import CritFPTAS.DampQDefs
import CritFPTAS.EngAM
import CritFPTAS.EngAKernel

/-!
# DAMP-Q: the TimeM mirror (definitions; obligation `enga`)

The mirror `dampQM vs P n v` of `dampQ V P n v`, written under C1–C10 and G1–G4
(`reports/MILESTONE-A-STATEMENT.md` §4.3–§4.4):

* graph primitives through the priced kernel of `EngAKernel.lean` (`slotM`, `memSM`, `adjGM`,
  tariff `gT V d`; v1: the adjacency test in `G[S]`, `adjGSM`, is built here from the three charged
  atoms `adjGM`, `memSM`, `memSM`, cost `3·gT V d`), vertex equality through `eqC (gT V d)`; the
  equality of two DAMP states is
  charged `2·gT V d + 1` (two vertex comparisons and a tag), declared to the engine as `ceU`;
* the engine through `engAM` with the honest DAMP callbacks `dNextM dArrM dErsM dWtM dFinM`
  passed explicitly (v1; `dampInstM` bundles the same callbacks and prices for the theorems);
* arithmetic through `castQ addN mulN mulQ divQ addQ ceilQ ltQ`.

**The vertex list.** `DampProcT` gives no list of the vertices of an abstract `V`. The mirror
takes one, `vs`, as an argument (the final algorithm passes the input's `List.finRange n`, built at
a charged cost by the caller); the value theorem `dampQM_val` assumes `∀ u, u ∈ vs`, and the time
bound holds for every `vs` and is polynomial in `vs.length + |V| + n`.
-/

namespace CritFPTAS.DampQ

open CriticalCounting.Ising.Cost CriticalCounting.Ising.Cost.TimeM CriticalCounting.Walks.Cost
open CritFPTAS.EngA

variable {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}

/-- Mirror of `dNext`. -/
def dNextM (P : DirectedProblem V d) (v : V) (u : DSt V) (ℓ : Fin d) : TimeM (DSt V) :=
  match u with
  | .dart x y => do
    let o ← slotM P y (some x) ℓ
    match o with
    | none => pure .dead
    | some z => do
      let b ← memSM P z
      if b then do
        let e ← eqC (gT V d) z v
        if e then pure .absorbed else pure (.dart y z)
      else pure .dead
  | .dead => pure .dead
  | .absorbed => pure .absorbed

/-- Mirror of `dArr`. -/
def dArrM (P : DirectedProblem V d) (v : V) (u : DSt V) (ℓ : Fin d) : TimeM (Option V) :=
  match u with
  | .dart x y => do
    let o ← slotM P y (some x) ℓ
    match o with
    | none => pure none
    | some z => do
      let b ← memSM P z
      if b then do
        let e ← eqC (gT V d) z v
        if e then pure none else pure (some z)
      else pure none
  | .dead => pure none
  | .absorbed => pure none

/-- Mirror of `dErs`. -/
def dErsM (P : DirectedProblem V d) (v : V) (u : DSt V) (ℓ : Fin d) : TimeM (List V) := do
  let a ← dArrM P v u ℓ
  match a with
  | none => pure []
  | some z => pure [z]

/-- Mirror of `dWt`. -/
def dWtM (P : DirectedProblem V d) (v : V) (u : DSt V) (ℓ : Fin d) : TimeM ℚ := do
  let u' ← dNextM P v u ℓ
  match u' with
  | .dead => pure 0
  | .absorbed => pure 1
  | .dart _ _ => pure 1

/-- Mirror of `dFin`. -/
def dFinM (u : DSt V) : TimeM ℚ :=
  match u with
  | .absorbed => pure 1
  | .dead => pure 0
  | .dart _ _ => pure 0

/-- **The honest DAMP callbacks** for Engine A, bundled for the theorems (`InstM.Honest`). The
mirror `dampHatXM` passes the same fields to `engAM` explicitly. -/
def dampInstM (P : DirectedProblem V d) (n : ℕ) (v : V) : InstM (dampInst P n v) where
  nextM := dNextM P v
  arrM := dArrM P v
  ersM := dErsM P v
  wtM := fun _ => dWtM P v
  finM := dFinM
  ceU := 2 * gT V d + 1
  ceX := gT V d

/-- An adjacency test in `G[S]` (`P.GS.Adj u v ↔ P.G.Adj u v ∧ u ∈ P.S ∧ v ∈ P.S`), from three
charged atoms. -/
def adjGSM (P : DirectedProblem V d) (u v : V) : TimeM Bool := do
  let a ← adjGM P u v
  let b ← memSM P u
  let c ← memSM P v
  pure (a && (b && c))

/-- Mirror of `nbrList`. -/
def nbrListM (P : DirectedProblem V d) (v x0 : V) : TimeM (List V) := do
  let l ← flatMapL (fun j => do
    let o ← slotM P v (some x0) j
    match o with
    | none => pure []
    | some z => do
      let b ← memSM P z
      if b then pure [z] else pure []) (List.finRange d)
  pure (x0 :: l)

/-- Mirror of `dampStart`. -/
def dampStartM (P : DirectedProblem V d) (v x0 : V) : TimeM (List (Rec (DSt V) V)) := do
  let nl ← nbrListM P v x0
  let d1 ← addN d 1
  let dq ← castQ d1
  let w0 ← divQ 1 dq
  mapL (fun u => pure (⟨.dart v u, [u], 1, w0⟩ : Rec (DSt V) V)) nl

/-- Mirror of `dampM`. -/
def dampMM (n : ℕ) : TimeM ℕ := do
  let a ← mulN n n
  let n1 ← addN n 1
  let b ← mulN n1 n1
  let c ← mulN a b
  mulN 4 c

/-- Mirror of `dampHatX`. -/
def dampHatXM (P : DirectedProblem V d) (n : ℕ) (v x0 : V) : TimeM ℚ := do
  let st ← dampStartM P v x0
  let Mn ← dampMM n
  let e ← engAM (dampInst P n v) (dNextM P v) (dArrM P v) (dErsM P v) (fun _ => dWtM P v) dFinM
    (2 * gT V d + 1) (gT V d) Mn st
  let d1 ← addN d 1
  let a ← castQ d1
  let d2 ← mulN 2 d
  let b ← castQ d2
  let c ← divQ a b
  mulQ c e

/-- Mirror of `dampRoundUp`. -/
def dampRoundUpM (n : ℕ) (x : ℚ) : TimeM ℚ := do
  let n1 ← addN n 1
  let nq ← castQ n1
  let a ← mulQ 4 nq
  let y ← mulQ a x
  let y' ← addQ y (3 / 2)
  let k ← ceilQ y'
  let kq ← castQ k
  let r ← divQ kq a
  let c ← ltQ 1 r
  pure (if c then 1 else r)

/-- **The TimeM mirror of DAMP-Q**, given a list `vs` of the vertices. -/
def dampQM (vs : List V) (P : DirectedProblem V d) (n : ℕ) (v : V) : TimeM ℚ := do
  let N ← filterL (fun u => adjGSM P v u) vs
  match N with
  | [] => pure 0
  | x0 :: rest => do
    let h0 ← dampHatXM P n v x0
    let hmin ← foldlL (fun acc x => do
        let h ← dampHatXM P n v x
        let c ← ltQ h acc
        pure (if c then h else acc)) h0 rest
    dampRoundUpM n hmin

end CritFPTAS.DampQ
