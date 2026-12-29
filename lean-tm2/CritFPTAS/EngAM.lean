import CritFPTAS.EngADefs
import CriticalCounting.Walks.Cost.HCHerd

/-!
# ENGINE-A: the TimeM mirror (definitions; obligation `enga`)

Cost standard: the TimeM mirror of the previous projects (`LOCAL_WORKFLOW.md`, D1 of
`reports/MILESTONE-A-STATEMENT.md`), written in the reflectable fragment C10 under the guards
G1–G4 (§4.3–§4.4 there).

* Only kernel primitives and costed routines are used: `castQ addN divQ mulQ ltQ getL`
  (`Ising/Cost/TimeM.lean`), `mapL filterL flatMapL sumL anyL countL tabF eqC groupKL foldlL`
  (`Walks/Cost/HCBase.lean`), the herding routine `hc_herdM` with `hc_herdM_val` and
  `hc_herdM_time_le` (`Walks/Cost/HCHerd.lean`). No `charge`/`tick`/`TimeM.mk` here (G2).
* **Callbacks.** The instance functions are supplied as monadic mirrors; a client proves them
  honest (`InstM.Honest`: values agree, each call costs `≤ cI`). The equality tests of states and
  sites are charged the declared prices `ceU`, `ceX` through `eqC` (C7 item: `eqC` is an
  old-project declared tariff; a client must justify its prices, e.g. DAMP uses the old lane's
  graph-primitive tariff, `EngAKernel.lean`).
* **v1 (statement review, 2026-12-23; guard G1): the callbacks are explicit arguments.** Every
  engine mirror takes the pure instance `I` (for `I.L`, `I.s`) and, unbundled, exactly the
  callbacks `nextM arrM ersM wtM finM` and prices `ceU ceX` it uses, in this order. Inside the
  engine a callback is a bound variable with a `TimeM` result, like the function argument of a
  combinator; the client passes mirrors (DAMP: `dNextM … dFinM`, `DampQM.lean`). The bundle
  `InstM` (with `InstM.Honest`) is kept for the theorem statements, which pass its fields
  (`IM.nextM`, …) explicitly. In v0 the mirrors took `IM : InstM I` and read its fields by
  projections; the projections joined the G4 closure without compiled code (5 G1 FAILs).
* Branching only on `Bool` atoms of charged comparisons (C3); loops are combinators over atom
  lists or structural recursion on a counter (C4); tables (`wv`, `K`) are materialized by `tabF`
  (C5); `pure` only of constant-size constructors of atoms (C2).
* `List.finRange k` appears only as the list of a combinator charging `≥ k + 1` (C1 allow-list).

The value theorem `engAM_val` and the time theorem `engAM_time_le` are nodes in
`EngANodes.lean`.
-/

namespace CritFPTAS.EngA

open CriticalCounting.Ising.Cost CriticalCounting.Ising.Cost.TimeM CriticalCounting.Walks.Cost

variable {U X : Type} [DecidableEq U] [DecidableEq X]

/-- **Monadic mirrors of an instance**, and the declared prices of the equality tests on states
(`ceU`) and on sites (`ceX`). -/
structure InstM (I : Inst U X) where
  nextM : U → Fin I.L → TimeM U
  arrM : U → Fin I.L → TimeM (Option X)
  ersM : U → Fin I.L → TimeM (List X)
  wtM : ℕ → U → Fin I.L → TimeM ℚ
  finM : U → TimeM ℚ
  ceU : ℕ
  ceX : ℕ

/-- **Honest instance mirrors**: the values are the instance's, and each call costs at most
`cI`. -/
structure InstM.Honest {I : Inst U X} (IM : InstM I) (cI : ℕ) : Prop where
  next_val : ∀ u ℓ, (IM.nextM u ℓ).val = I.next u ℓ
  arr_val : ∀ u ℓ, (IM.arrM u ℓ).val = I.arr u ℓ
  ers_val : ∀ u ℓ, (IM.ersM u ℓ).val = I.ers u ℓ
  wt_val : ∀ j u ℓ, (IM.wtM j u ℓ).val = I.wt j u ℓ
  fin_val : ∀ u, (IM.finM u).val = I.fin u
  next_time : ∀ u ℓ, (IM.nextM u ℓ).time ≤ cI
  arr_time : ∀ u ℓ, (IM.arrM u ℓ).time ≤ cI
  ers_time : ∀ u ℓ, (IM.ersM u ℓ).time ≤ cI
  wt_time : ∀ j u ℓ, (IM.wtM j u ℓ).time ≤ cI
  fin_time : ∀ u, (IM.finM u).time ≤ cI

/-- The crossing test, membership by charged equality tests. -/
def hitM (ceX : ℕ) (a : Option X) (E : List X) : TimeM Bool :=
  match a with
  | none => pure false
  | some x => anyL (eqC ceX x) E

/-- List append, one charged step per copied cell. -/
def appendM (E E' : List X) : TimeM (List X) :=
  flatMapL (fun l => mapL (fun x => pure x) l) [E, E']

/-- Zero test of a rational by two charged comparisons. -/
def isZeroQM (w : ℚ) : TimeM Bool := do
  let a ← ltQ w 0
  let b ← ltQ 0 w
  pure (!(a || b))

/-- Mirror of `avoidMove` (`Lq` is the cast of `I.L`). -/
def avoidMoveM (I : Inst U X) (nextM : U → Fin I.L → TimeM U)
    (arrM : U → Fin I.L → TimeM (Option X)) (ceX : ℕ) (Lq : ℚ) (F : List X) (p : U × ℚ) :
    TimeM (List (U × ℚ)) :=
  flatMapL (fun ℓ => do
    let a ← arrM p.1 ℓ
    let h ← hitM ceX a F
    if h then pure [] else do
      let u' ← nextM p.1 ℓ
      let q ← divQ p.2 Lq
      pure [(u', q)]) (List.finRange I.L)

/-- Mirror of `mergeR`. -/
def mergeRM (ceU : ℕ) (l : List (U × ℚ)) : TimeM (List (U × ℚ)) := do
  let g ← groupKL ceU l
  mapL (fun aL => do
    let s ← sumL (fun x => pure x) aL.2
    pure (aL.1, s)) g

/-- Mirror of `avoidStep`. -/
def avoidStepM (I : Inst U X) (nextM : U → Fin I.L → TimeM U)
    (arrM : U → Fin I.L → TimeM (Option X)) (ceU ceX : ℕ) (Lq : ℚ) (F : List X)
    (row : List (U × ℚ)) : TimeM (List (U × ℚ)) := do
  let fl ← flatMapL (avoidMoveM I nextM arrM ceX Lq F) row
  mergeRM ceU fl

/-- Mirror of `avoidRow`. -/
def avoidRowM (I : Inst U X) (nextM : U → Fin I.L → TimeM U)
    (arrM : U → Fin I.L → TimeM (Option X)) (ceU ceX : ℕ) (Lq : ℚ) (F : List X) (u : U) :
    ℕ → TimeM (List (U × ℚ))
  | 0 => pure [(u, 1)]
  | r + 1 => do
    let row ← avoidRowM I nextM arrM ceU ceX Lq F u r
    avoidStepM I nextM arrM ceU ceX Lq F row

/-- Mirror of `avoid`. -/
def avoidM (I : Inst U X) (nextM : U → Fin I.L → TimeM U)
    (arrM : U → Fin I.L → TimeM (Option X)) (ceU ceX : ℕ) (Lq : ℚ) (F : List X) (u : U)
    (r : ℕ) : TimeM ℚ := do
  let row ← avoidRowM I nextM arrM ceU ceX Lq F u r
  sumL (fun p => pure p.2) row

/-- Mirror of `gramE`. -/
def gramEM (I : Inst U X) (nextM : U → Fin I.L → TimeM U)
    (arrM : U → Fin I.L → TimeM (Option X)) (ceU ceX : ℕ) (Lq : ℚ) (u : U) (r : ℕ)
    (c c' : Cand X) : TimeM ℚ := do
  let F ← appendM c.E c'.E
  let a ← avoidM I nextM arrM ceU ceX Lq F u r
  let x ← mulQ c.w c'.w
  mulQ x a

/-- Mirror of `herdPool` (`Lq`, `Mq` are the casts of `I.L` and `M`). The weight and Gram
tables are materialized by `tabF` and handed to the costed routine `hc_herdM`. -/
def herdPoolM (I : Inst U X) (nextM : U → Fin I.L → TimeM U)
    (arrM : U → Fin I.L → TimeM (Option X)) (ceU ceX : ℕ) (Lq Mq : ℚ) (M r : ℕ) (u : U) :
    List (Cand X) → TimeM (List (Rec U X))
  | [] => pure []
  | c0 :: cs => do
    let mt ← sumL (fun c => pure c.m) (c0 :: cs)
    let wv ← tabF (s := (c0 :: cs).length) fun i => do
      let c ← getL (c0 :: cs) i.val c0
      divQ c.m mt
    let K ← tabF (s := (c0 :: cs).length) fun i => tabF fun k => do
      let c ← getL (c0 :: cs) i.val c0
      let c' ← getL (c0 :: cs) k.val c0
      gramEM I nextM arrM ceU ceX Lq u r c c'
    let idx ← hc_herdM M wv K
    let keep ← filterL (fun i => anyL (fun k => eqN k.val i.val) idx)
      (List.finRange (c0 :: cs).length)
    let mm ← divQ mt Mq
    mapL (fun i => do
      let c ← getL (c0 :: cs) i.val c0
      let cnt ← countL (fun k => eqN k.val i.val) idx
      let cq ← castQ cnt
      let m' ← mulQ cq mm
      pure (⟨u, c.E, c.w, m'⟩ : Rec U X)) keep

/-- Mirror of `extend`. -/
def extendM (I : Inst U X) (nextM : U → Fin I.L → TimeM U)
    (arrM : U → Fin I.L → TimeM (Option X)) (ersM : U → Fin I.L → TimeM (List X))
    (wtM : ℕ → U → Fin I.L → TimeM ℚ) (ceX : ℕ) (Lq : ℚ) (j : ℕ) (c : Rec U X) :
    TimeM (List (U × Cand X)) :=
  flatMapL (fun ℓ => do
    let a ← arrM c.u ℓ
    let h ← hitM ceX a c.E
    if h then pure [] else do
      let wt ← wtM j c.u ℓ
      let w' ← mulQ c.w wt
      let z ← isZeroQM w'
      if z then pure [] else do
        let u' ← nextM c.u ℓ
        let er ← ersM c.u ℓ
        let E' ← appendM c.E er
        let m' ← divQ c.m Lq
        pure [(u', (⟨E', w', m'⟩ : Cand X))]) (List.finRange I.L)

/-- Mirror of `step`. -/
def stepM (I : Inst U X) (nextM : U → Fin I.L → TimeM U)
    (arrM : U → Fin I.L → TimeM (Option X)) (ersM : U → Fin I.L → TimeM (List X))
    (wtM : ℕ → U → Fin I.L → TimeM ℚ) (ceU ceX : ℕ) (Lq Mq : ℚ) (M j r : ℕ)
    (recs : List (Rec U X)) : TimeM (List (Rec U X)) := do
  let cands ← flatMapL (extendM I nextM arrM ersM wtM ceX Lq j) recs
  let groups ← groupKL ceU cands
  flatMapL (fun g => herdPoolM I nextM arrM ceU ceX Lq Mq M r g.1 g.2) groups

/-- Mirror of `runFrom`. -/
def runFromM (I : Inst U X) (nextM : U → Fin I.L → TimeM U)
    (arrM : U → Fin I.L → TimeM (Option X)) (ersM : U → Fin I.L → TimeM (List X))
    (wtM : ℕ → U → Fin I.L → TimeM ℚ) (ceU ceX : ℕ) (Lq Mq : ℚ) (M : ℕ) :
    ℕ → ℕ → List (Rec U X) → TimeM (List (Rec U X))
  | _, 0, recs => pure recs
  | j, r + 1, recs => do
    let recs' ← stepM I nextM arrM ersM wtM ceU ceX Lq Mq M j r recs
    let j' ← addN j 1
    runFromM I nextM arrM ersM wtM ceU ceX Lq Mq M j' r recs'

/-- **The TimeM mirror of Engine A**, with the callbacks and the declared equality prices as
explicit arguments (v1). -/
def engAM (I : Inst U X) (nextM : U → Fin I.L → TimeM U)
    (arrM : U → Fin I.L → TimeM (Option X)) (ersM : U → Fin I.L → TimeM (List X))
    (wtM : ℕ → U → Fin I.L → TimeM ℚ) (finM : U → TimeM ℚ) (ceU ceX : ℕ) (M : ℕ)
    (start : List (Rec U X)) : TimeM ℚ := do
  let Lq ← castQ I.L
  let Mq ← castQ M
  let recs ← runFromM I nextM arrM ersM wtM ceU ceX Lq Mq M 0 I.s start
  sumL (fun c => do
    let f ← finM c.u
    let x ← mulQ c.m c.w
    mulQ x f) recs

end CritFPTAS.EngA
