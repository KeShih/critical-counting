import CritFPTAS.CostfixControl
import CritFPTAS.citnFinal
import CritFPTAS.KEnum2Final

/-!
# CITN-M: the TimeM mirror of CIT-N (definitions)

Obligation `contactasm`, part CITN-M (COMPUTABLE-SIMPLIFIED.md §3 Step 5 "`citNM_val`,
`citNM_time_le`"; shapes in reports/CITN-design.md §8 and §12.1 S3); design log
`formalization/reports/CONTACTASM-design.md` §8. The mirror follows `CITNDefs.lean` operation by
operation, in the fragment C10 under G1–G4 (MILESTONE-A-STATEMENT.md §4.3–§4.4):

* graph primitives through the priced kernel `EngAKernel` (`slotM`, `memSM`), vertex equality
  `eqC (gT V d)`; declared composite prices `ceW` (darts), `ceT` (typed departures), `ceS` (automaton
  states); keys compared at the caller's declared price `ceK` (as `LOPerc.lmoPercM`);
* the table: supports through `KEnum2.effKeysAtListM` (kernel atom `ctxRowM` on `sE.L`), the law
  through an explicit callback `lawM` (honest at a declared price, `LawHonest`);
* Engine A through `EngA.engAM`/`EngA.avoidM` with the callbacks of `CITN.cInst`; herding through
  `hc_herdM`; LDLᵀ, inverses and square-root brackets through `KLA.ldlQM`, `KLA.invQM`,
  `KLA.sqrtLoRelM`;
* tables are function tables `tabF` (the pure code materializes them as arrays; the value theorem
  relates `aget (mkArr f) = f`); `n` is the vertex count read from the input (`citNM_val` assumes
  `n = Fintype.card V`).
-/

set_option linter.unusedSectionVars false

namespace CritFPTAS.CITNM

open CriticalCounting.Ising.Cost CriticalCounting.Ising.Cost.TimeM CriticalCounting.Walks.Cost
open CriticalCounting.Walks.Solve (readM)
open CritFPTAS.EngA CritFPTAS.KLA CritFPTAS.KEnum CritFPTAS.CITN

variable {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}

/-! ## Declared prices (C7) -/

/-- Equality of two darts `Option V × V` (and of two walk states): two vertex comparisons and a
tag. -/
def ceW (V : Type) [Fintype V] (d : ℕ) : ℕ := 2 * gT V d + 1

/-- Equality of two typed departures `V × MoveType V d` (or `V × Option (MoveType V d)`): three
vertex comparisons and a letter comparison (`(d+2)² ≤ gT V d` dominates a letter). -/
def ceT (V : Type) [Fintype V] (d : ℕ) : ℕ := 3 * gT V d + 1

/-- Equality of two automaton states `CSt V J K`: a walk state and three counters below `J + K + 2`. -/
def ceS (V : Type) [Fintype V] (d J K : ℕ) : ℕ := 2 * gT V d + 3 * (J + K + 4) + 1

/-- **An honest law callback** at price `cL`: the values are the table's law, each call costs at
most `cL`. -/
def LawHonest (𝔗 : PublicTable V d)
    (lawM : Fin 𝔗.k → ℕ → Option V → V → Letter d → List V → TimeM ℚ) (cL : ℕ) : Prop :=
  ∀ i j p c ℓ T, (lawM i j p c ℓ T).val = 𝔗.law i j p c ℓ T ∧ (lawM i j p c ℓ T).time ≤ cL

/-! ## The walk automaton -/

/-- Mirror of `CITN.earlierL`. -/
def earlierLM (P : DirectedProblem V d) (p : Option V) (c : V) (ℓ : Letter d) :
    TimeM (List V) := do
  let js ← filterL (fun j => ltN j.val ℓ.2.val) (List.finRange d)
  flatMapL (fun j => do
    let o ← slotM P c p (ℓ.1 j)
    match o with
    | none => pure []
    | some u => pure [u]) js

/-- Mirror of `CITN.capInc`. -/
def capIncM {J : ℕ} (a : Fin (J + 2)) (b : Bool) : TimeM (Fin (J + 2)) :=
  if b then do
    let s ← addN a.val 1
    Costfix.checkedM (s ≤ J + 1) (leN s (J + 1)) (by simp [leN_val])
      (fun h => pure ⟨s, Nat.lt_succ_of_le h⟩)
      (fun _ => pure ⟨J + 1, Nat.lt_succ_self _⟩)
  else pure a

/-- Mirror of `CITN.trkStep`. -/
def trkStepM {K : ℕ} (req : List (V × Option (MoveType V d))) (c : V) (mt : MoveType V d)
    (t : Fin (K + 2)) : TimeM (Bool × Fin (K + 2)) := do
  let o ← findL (fun x => eqC (gT V d) x.1 c) req
  match o with
  | none => pure (true, t)
  | some (_, none) => pure (false, t)
  | some (_, some τ) => do
    let e ← eqC (ceW V d) τ mt
    if e then do
      let t' ← capIncM t true
      pure (true, t')
    else pure (false, t)

/-- Mirror of `CITN.cStep`. -/
def cStepM (P : DirectedProblem V d) (cs : CSpec V d) (K : ℕ) (u : CSt V cs.J K) (ℓ : Letter d) :
    TimeM (CSt V cs.J K × Option V × List V × ℚ) :=
  match u with
  | (.dead, a, b, t) => pure ((.dead, a, b, t), none, [], 0)
  | (.dart p c, a, b, t) => do
    let o ← slotM P c p (ℓ.1 ℓ.2)
    match o with
    | none => pure ((.dead, a, b, t), none, [], 0)
    | some x => do
      let bS ← memSM P x
      if bS then do
        let el ← earlierLM P p c ℓ
        let tr ← trkStepM (K := K) cs.req c (p, ℓ) t
        let av ← match cs.xa with
          | none => pure true
          | some y => do
            let h ← anyL (eqC (gT V d) y) (c :: el)
            pure (!h)
        let ia ← anyL (eqC (ceT V d) (c, (p, ℓ))) cs.Da
        let ib ← anyL (eqC (ceT V d) (c, (p, ℓ))) cs.Db
        let a' ← capIncM a ia
        let b' ← capIncM b ib
        pure ((.dart (some c) x, a', b', tr.2), some x, c :: el, if tr.1 && av then 1 else 0)
      else pure ((.dead, a, b, t), none, [], 0)

/-- The `next` callback of `CITN.cInst` (the letter read from the canonical list, U-LET). -/
def cNextM (P : DirectedProblem V d) (cs : CSpec V d) (K : ℕ) (u : CSt V cs.J K)
    (ℓ : Fin (CITN.nL d)) : TimeM (CSt V cs.J K) := do
  let l ← readF (letQ (d := d)) ℓ
  let r ← cStepM P cs K u l
  pure r.1

/-- The `arr` callback of `CITN.cInst`. -/
def cArrM (P : DirectedProblem V d) (cs : CSpec V d) (K : ℕ) (u : CSt V cs.J K)
    (ℓ : Fin (CITN.nL d)) : TimeM (Option V) := do
  let l ← readF (letQ (d := d)) ℓ
  let r ← cStepM P cs K u l
  pure r.2.1

/-- The `ers` callback of `CITN.cInst`. -/
def cErsM (P : DirectedProblem V d) (cs : CSpec V d) (K : ℕ) (u : CSt V cs.J K)
    (ℓ : Fin (CITN.nL d)) : TimeM (List V) := do
  let l ← readF (letQ (d := d)) ℓ
  let r ← cStepM P cs K u l
  pure r.2.2.1

/-- The `wt` callback of `CITN.cInst`. -/
def cWtM (P : DirectedProblem V d) (cs : CSpec V d) (K : ℕ) (u : CSt V cs.J K)
    (ℓ : Fin (CITN.nL d)) : TimeM ℚ := do
  let l ← readF (letQ (d := d)) ℓ
  let r ← cStepM P cs K u l
  pure r.2.2.2

/-- **Engine A on a counter instance** (`EngA.engAM` with the callbacks of `CITN.cInst`). -/
def engCM (P : DirectedProblem V d) (cs : CSpec V d) (K s : ℕ) (fin : CSt V cs.J K → ℚ)
    (finM : CSt V cs.J K → TimeM ℚ) (M : ℕ) (start : List (Rec (CSt V cs.J K) V)) : TimeM ℚ :=
  engAM (cInst P cs K s fin) (cNextM P cs K) (cArrM P cs K) (cErsM P cs K)
    (fun _ => cWtM P cs K) finM (ceS V d cs.J K) (gT V d) M start

/-! ## Final weights -/

/-- Mirror of `CITN.cgFin`. -/
def cgFinM (θ B : ℚ) (J : ℕ) (u : CSt V J 0) : TimeM ℚ :=
  match u with
  | (.dart _ _, a, b, _) => do
    let e ← eqN a.val b.val
    let l ← leN a.val J
    if e && l then do
      let x ← addQ 1 θ
      let k ← mulN 2 a.val
      let y ← powQ x k
      let B2 ← mulQ B B
      divQ y B2
    else pure 0
  | (.dead, _, _, _) => pure 0

/-- Mirror of `CITN.ygFin`. -/
def ygFinM (θ B : ℚ) (J : ℕ) (δi δk : Option (Option V × V)) (u : CSt V J 0) : TimeM ℚ :=
  match u with
  | (w, a, b, _) => do
    let e1 ← eqC (ceW V d) w.toDart δi
    let e2 ← eqC (ceW V d) δi δk
    let la ← leN a.val J
    let lb ← leN b.val J
    if e1 && e2 && δi.isSome && la && lb then do
      let x ← addQ 1 θ
      let k ← addN a.val b.val
      let y ← powQ x k
      let B2 ← mulQ B B
      divQ y B2
    else pure 0

/-- Mirror of `CITN.colF`. -/
def colFM (θ B : ℚ) (J N : ℕ) : TimeM ℚ := do
  let l ← leN N J
  if l then do
    let x ← addQ 1 θ
    let y ← powQ x N
    divQ y B
  else pure 0

/-- Mirror of `CITN.gamFin`. -/
def gamFinM {d : ℕ} (θ B : ℚ) (J K : ℕ) (pred : Option V) (cur y : V) (ℓ : Letter d) (last : Bool)
    (δa : Option (Option V × V)) (Da : List (V × MoveType V d)) (δb : Option (Option V × V))
    (nR : ℕ) (u : CSt V J K) : TimeM ℚ :=
  match u with
  | (w, a, b, t) => do
    let e1 ← eqC (ceW V d) w (.dart pred cur)
    let e2 ← eqN t.val nR
    if e1 && e2 then do
      let x ← if last then divQ 1 B else do
        let ea ← eqC (ceW V d) δa (some (some cur, y))
        if ea then do
          let m ← anyL (eqC (ceT V d) (cur, (pred, ℓ))) Da
          let N ← addN a.val (if m then 1 else 0)
          colFM θ B J N
        else pure 0
      let eb ← eqC (ceW V d) δb (some (pred, cur))
      let z ← if eb then colFM θ B J b.val else pure 0
      mulQ x z
    else pure 0

/-! ## Centre herding -/

/-- Mirror of `CITN.ghat`. -/
def ghatM (P : DirectedProblem V d) (θ B : ℚ) (J s MA : ℕ) (D D' : List (V × MoveType V d)) :
    TimeM ℚ :=
  engCM P ⟨J, D, D', [], none⟩ 0 s (cgFin θ B J) (cgFinM θ B J) MA
    [⟨(.dart none P.root, 0, 0, 0), [], 1, 1⟩]

/-- Mirror of `CITN.hExtend`. -/
def hExtendM (P : DirectedProblem V d) (c : HRec V d) : TimeM (List (WSt V × HRec V d)) := do
  let Ls ← lettersQM d
  let nl ← lengthL Ls
  let nq ← castQ nl
  flatMapL (fun ℓ => do
    let st ← cStepM P wSpec 0 (c.u, 0, 0, 0) ℓ
    let z ← isZeroQM st.2.2.2
    if z then pure [] else do
      let h ← hitM (gT V d) st.2.1 c.E
      if h then pure [] else do
        let E' ← appendM c.E st.2.2.1
        let D' ← appendM c.D (match c.u with
          | .dead => []
          | .dart p cc => [(cc, (p, ℓ))])
        let m' ← divQ c.m nq
        pure [(st.1.1, (⟨st.1.1, E', D', m'⟩ : HRec V d))]) Ls

/-- Mirror of `CITN.hPool` (the Gram callback `GrM`). -/
def hPoolM (GrM : HRec V d → HRec V d → TimeM ℚ) (Mc : ℕ) :
    List (HRec V d) → TimeM (List (HRec V d))
  | [] => pure []
  | c0 :: cs => do
    let mt ← sumL (fun c => pure c.m) (c0 :: cs)
    let wv ← tabF (s := (c0 :: cs).length) fun i => do
      let c ← getL (c0 :: cs) i.val c0
      divQ c.m mt
    let Km ← tabF (s := (c0 :: cs).length) fun i => tabF fun k => do
      let c ← getL (c0 :: cs) i.val c0
      let c' ← getL (c0 :: cs) k.val c0
      GrM c c'
    let idx ← hc_herdM Mc wv Km
    let keep ← filterL (fun i => anyL (fun k => eqN k.val i.val) idx)
      (List.finRange (c0 :: cs).length)
    let Mq ← castQ Mc
    mapL (fun i => do
      let c ← getL (c0 :: cs) i.val c0
      let cnt ← countL (fun k => eqN k.val i.val) idx
      let cq ← castQ cnt
      let x ← mulQ cq mt
      let m' ← divQ x Mq
      pure (⟨c.u, c.E, c.D, m'⟩ : HRec V d)) keep

/-- Mirror of `CITN.hGram`. -/
def hGramM (P : DirectedProblem V d) (θ B : ℚ) (J s MA r : ℕ) (u : WSt V) (c c' : HRec V d) :
    TimeM ℚ := do
  let F ← appendM c.E c'.E
  let Lq ← castQ (CITN.nL d)
  let a ← avoidM (wInst P) (cNextM P wSpec 0) (cArrM P wSpec 0) (ceS V d 0 0) (gT V d) Lq F
    (u, 0, 0, 0) r
  let g ← ghatM P θ B J s MA c.D c'.D
  let g2 ← mulQ g g
  mulQ a g2

/-- Mirror of `CITN.hStep`. -/
def hStepM (P : DirectedProblem V d) (θ B : ℚ) (J s MA Mc j : ℕ) (recs : List (HRec V d)) :
    TimeM (List (HRec V d)) := do
  let cands ← flatMapL (hExtendM P) recs
  let groups ← groupKL (ceW V d) cands
  let j1 ← addN j 1
  let r ← subN s j1
  flatMapL (fun g => hPoolM (hGramM P θ B J s MA r g.1) Mc g.2) groups

/-- Mirror of `CITN.hRun`. -/
def hRunM (P : DirectedProblem V d) (θ B : ℚ) (J s MA Mc : ℕ) :
    ℕ → ℕ → List (HRec V d) → TimeM (List (HRec V d))
  | _, 0, recs => pure recs
  | j, r + 1, recs => do
    let recs' ← hStepM P θ B J s MA Mc j recs
    let j' ← addN j 1
    hRunM P θ B J s MA Mc j' r recs'

/-- Mirror of `CITN.centres`. -/
def centresM (P : DirectedProblem V d) (θ B : ℚ) (J MA Mc s : ℕ) : TimeM (List (HRec V d)) :=
  hRunM P θ B J s MA Mc 0 s [⟨.dart none P.root, [], [], 1⟩]

/-! ## Nyström cut data -/

/-- Mirror of `CITN.gEnt`. -/
def gEntM (P : DirectedProblem V d) (θ B : ℚ) (J s MA : ℕ) (c c' : HRec V d) : TimeM ℚ := do
  let e ← engCM P ⟨J, c.D, c'.D, [], none⟩ 0 s (ygFin θ B J c.u.toDart c'.u.toDart)
    (ygFinM (d := d) θ B J c.u.toDart c'.u.toDart) MA [⟨(.dart none P.root, 0, 0, 0), [], 1, 1⟩]
  let B2 ← mulQ B B
  mulQ B2 e

/-- Mirror of `CITN.gArr` (a function table). -/
def gArrM (P : DirectedProblem V d) (θ B : ℚ) (J s MA : ℕ) (cs : List (HRec V d)) :
    TimeM (Fin cs.length → Fin cs.length → ℚ) :=
  tabF fun i => tabF fun k => do
    let le ← leN i.val k.val
    let ci ← readF cs.get i
    let ck ← readF cs.get k
    if le then gEntM P θ B J s MA ci ck else gEntM P θ B J s MA ck ci

/-- Mirror of `CITN.whitenArr` (a function table). -/
def whitenM (m : ℕ) (S : Matrix (Fin m) (Fin m) ℚ) (ρ : ℚ) : TimeM (Fin m → Fin m → ℚ) := do
  let res ← ldlQM m S
  match res with
  | .psd L D => do
    let Li ← invQM m L
    let dh ← tabF fun k : Fin m => do
      let Dk ← readF D k
      let pos ← ltQ 0 Dk
      if pos then do
        let iv ← divQ 1 Dk
        sqrtLoRelM iv ρ
      else pure 0
    tabF fun k => tabF fun i => do
      let a ← readF dh k
      let b ← readM Li k i
      mulQ a b
  | .neg _ => tabF fun _ => tabF fun _ => pure 0

/-- **Mirror cut data**: the centres and the whitening matrix as a function table. -/
structure CutDM (V : Type) (d : ℕ) where
  cs : List (HRec V d)
  W : Fin cs.length → Fin cs.length → ℚ

/-- Mirror of `CITN.cut0`. -/
def cut0M (P : DirectedProblem V d) : CutDM V d := ⟨[⟨.dart none P.root, [], [], 1⟩], fun _ _ => 1⟩

/-- Mirror of `CITN.Par.MA2`. -/
def MA2M (q : Par) (m : ℕ) : TimeM ℕ := do
  let B2 ← mulQ q.B q.B
  let x ← mulQ B2 q.hh
  let mq ← castQ m
  let y ← mulQ x mq
  let z ← divQ y q.ζG
  let z2 ← mulQ z z
  let c ← ceilQ z2
  addN c 1

/-- Mirror of `CITN.cutS`. -/
def cutSM (P : DirectedProblem V d) (q : Par) (s : ℕ) : TimeM (CutDM V d) := do
  let cs ← centresM P q.θ q.B q.J q.MA1 q.Mc s
  let m ← lengthL cs
  let ma2 ← MA2M q m
  let Ga ← gArrM P q.θ q.B q.J s ma2 cs
  let δ2 ← mulQ q.δ q.δ
  let Sa ← tabF (s := cs.length) fun i => tabF fun k => do
    let a ← readM Ga i k
    let e ← eqN i.val k.val
    if e then do
      let ci ← readF cs.get i
      let x ← divQ δ2 ci.m
      addQ a x
    else pure a
  let W ← whitenM cs.length Sa q.ρ
  pure ⟨cs, W⟩

/-- Mirror of `CITN.cutD`. -/
def cutDM (P : DirectedProblem V d) (q : Par) (j : ℕ) : TimeM (CutDM V d) := do
  let z ← eqN j 0
  if z then pure (cut0M P) else cutSM P q j

/-- Mirror of `CITN.citCuts`: the cut data of cuts `0, …, h−1` as a list. -/
def citCutsM (P : DirectedProblem V d) (q : Par) (h : ℕ) : TimeM (List (CutDM V d)) :=
  mapL (fun j => cutDM P q j.val) (List.finRange h)

/-- Mirror of `CITN.cutAt`. -/
def cutAtM (P : DirectedProblem V d) (cu : List (CutDM V d)) (j : ℕ) : TimeM (CutDM V d) :=
  getL cu j (cut0M P)

/-- Mirror of `CITN.widthOf`. -/
def widthOfM (P : DirectedProblem V d) (cu : List (CutDM V d)) (h : ℕ) : TimeM ℕ := do
  let ms ← mapL (fun j => do
    let c ← cutAtM P cu j.val
    lengthL c.cs) (List.finRange h)
  foldlL (fun acc m => do
    let l ← leN m acc
    pure (if l then acc else m)) 1 ms

/-! ## Cores -/

/-- Mirror of `CITN.mkReq`. -/
def mkReqM (l : List (V × Option (MoveType V d))) :
    TimeM (Option (List (V × Option (MoveType V d)))) := do
  let R ← dedupL (ceT V d) l
  let ok ← allL (fun x => allL (fun y => do
    let a ← eqC (gT V d) x.1 y.1
    let b ← eqC (ceT V d) x y
    pure (!a || b)) R) R
  if ok then pure (some R) else pure none

/-- Mirror of `CITN.nReq`. -/
def nReqM (R : List (V × Option (MoveType V d))) : TimeM ℕ := do
  let F ← filterL (fun x => pure x.2.isSome) R
  lengthL F

/-- The law product of a key's report (`∏ i, law i t p c ℓ (tuple of report i)`), through the law
callback. -/
def lawProdM {𝔗 : PublicTable V d}
    (lawM : Fin 𝔗.k → ℕ → Option V → V → Letter d → List V → TimeM ℚ) (t : ℕ) (κ : TKey V d) :
    TimeM ℚ := do
  let xs ← mapL (fun i => do
    let o ← getL κ.2.2.2.2 i.val []
    let T ← mapL (fun e => pure e.1) o
    lawM i t κ.2.1 κ.2.2.1 κ.2.2.2.1 T) (List.finRange 𝔗.k)
  foldlL (fun acc x => mulQ acc x) 1 xs

/-- Mirror of `CITN.gamT`. -/
def gamTM (P : DirectedProblem V d) {𝔗 : PublicTable V d}
    (lawM : Fin 𝔗.k → ℕ → Option V → V → Letter d → List V → TimeM ℚ) (θ B : ℚ) (J MA t : ℕ)
    (last : Bool) (κ : TKey V d) (ca cb : HRec V d) : TimeM ℚ := do
  let o ← slotM P κ.2.2.1 κ.2.1 (κ.2.2.2.1.1 κ.2.2.2.1.2)
  match o with
  | none => pure 0
  | some y => do
    let bS ← memSM P y
    if bS then do
      let fl ← flatMapL (fun l => mapL (fun x => pure x) l) κ.2.2.2.2
      let rq ← mkReqM fl
      match rq with
      | none => pure 0
      | some R => do
        let nl ← castQ (CITN.nL d)
        let a ← divQ 1 nl
        let lp ← lawProdM lawM t κ
        let b ← mulQ a lp
        let B2 ← mulQ B B
        let c ← mulQ b B2
        let nR ← nReqM R
        let nr ← lengthL R
        let e ← engCM P ⟨J, ca.D, cb.D, R, some y⟩ nr t
          (gamFin θ B J nr κ.2.1 κ.2.2.1 y κ.2.2.2.1 last ca.u.toDart ca.D cb.u.toDart nR)
          (gamFinM θ B J nr κ.2.1 κ.2.2.1 y κ.2.2.2.1 last ca.u.toDart ca.D cb.u.toDart nR)
          MA [⟨(.dart none P.root, 0, 0, 0), [], 1, 1⟩]
        mulQ c e
    else pure 0

/-- Mirror of `CITN.rndC`. -/
def rndCM (N : ℕ) (x : ℚ) : TimeM ℚ := do
  let c1 ← ltQ 2 x
  let y : ℚ := if c1 then 2 else x
  let c2 ← ltQ y (-2)
  let z : ℚ := if c2 then -2 else y
  let Nq ← castQ N
  let zN ← mulQ z Nq
  let f ← floorQ zN
  let fq ← castZ f
  divQ fq Nq

/-- Mirror of the absolute value of a rational. -/
def absQM (x : ℚ) : TimeM ℚ := do
  let n ← ltQ x 0
  if n then subQ 0 x else pure x

/-- Mirror of `CITN.wNorm`. -/
def wNormM (cd : CutDM V d) : TimeM ℚ := do
  let s ← sumF fun k => sumF fun i => do
    let w ← readM cd.W k i
    absQM w
  addQ s 1

/-- Mirror of `CITN.Par.MA3`. -/
def MA3M (q : Par) (nK wa wb : ℚ) : TimeM ℕ := do
  let a ← mulQ 4 nK
  let b ← mulQ a wa
  let c ← mulQ b wb
  let B2 ← mulQ q.B q.B
  let e ← mulQ c B2
  let f ← mulQ e q.hh
  let g ← divQ f q.ζ
  let g2 ← mulQ g g
  let k ← ceilQ g2
  addN k 1

/-- Mirror of `CITN.Par.Nr`. -/
def NrM (q : Par) (nK : ℚ) (r : ℕ) : TimeM ℕ := do
  let a ← mulQ 4 nK
  let rq ← castQ r
  let r2 ← mulQ rq rq
  let b ← mulQ a r2
  let c ← divQ b q.ζ
  let k ← ceilQ c
  addN k 1

/-- Mirror of `CITN.citKs` (layer `t`, vertex count `n`, key price `ceK`). -/
def citKsM (n ceK : ℕ) (P : DirectedProblem V d) {𝔗 : PublicTable V d} (sE : SuppEnum 𝔗)
    (t : ℕ) : TimeM (List (TKey V d)) := do
  let L ← KEnum2.effKeysAtListM P n sE t
  dedupL ceK L

/-- Both cut bounds are tested once. The two certificates supply the array indices. -/
def cutBoundsM (k a i b : ℕ) (yes : k < a → i < b → TimeM ℚ)
    (no : Unit → TimeM ℚ) : TimeM ℚ := do
  let l ← certify (ltN k a) (P := fun x => x = true ↔ k < a) (by simp [ltN_val])
  let r ← certify (ltN i b) (P := fun x => x = true ↔ i < b) (by simp [ltN_val])
  if h : l.val = true then
    if g : r.val = true then yes (l.property.mp h) (r.property.mp g) else no ()
  else no ()

theorem cutBoundsM_eq (k a i b : ℕ) (yes : k < a → i < b → TimeM ℚ)
    (no : Unit → TimeM ℚ) :
    cutBoundsM k a i b yes no = (do
      let _ ← ltN k a
      let _ ← ltN i b
      dite (k < a) (fun h => dite (i < b) (yes h) (fun _ => no ())) (fun _ => no ())) := by
  have l : (ltN k a).val = true ↔ k < a := by simp [ltN_val]
  have r : (ltN i b).val = true ↔ i < b := by simp [ltN_val]
  apply TimeM.ext <;> simp only [cutBoundsM, val_bind, time_bind, time_certify, val_certify] <;>
    by_cases hl : k < a
  all_goals first | erw [dif_pos (l.mpr hl), dif_pos hl] | erw [dif_neg (mt l.mp hl), dif_neg hl]
  all_goals by_cases hr : i < b
  all_goals first | erw [dif_pos (r.mpr hr), dif_pos hr] | erw [dif_neg (mt r.mp hr), dif_neg hr]

/-- Mirror of `CITN.coreArr` (the core of layer `t` and key `κ`, width `r`, as a function table;
`nK` is the number of keys of layer `t`). -/
def coreM (P : DirectedProblem V d) {𝔗 : PublicTable V d}
    (lawM : Fin 𝔗.k → ℕ → Option V → V → Letter d → List V → TimeM ℚ) (q : Par) (h : ℕ)
    (cu : List (CutDM V d)) (r t : ℕ) (nK : ℕ) (κ : TKey V d) : TimeM (Fin r → Fin r → ℚ) := do
  let t1 ← addN t 1
  let last ← eqN t1 h
  let ca ← cutAtM P cu t1
  let cb ← cutAtM P cu t
  let nKq ← castQ nK
  let wa ← if last then pure 1 else wNormM ca
  let wb ← wNormM cb
  let MA3 ← MA3M q nKq wa wb
  let N ← NrM q nKq r
  if last then do
    let g ← tabF (s := cb.cs.length) fun i' => do
      let c' ← readF cb.cs.get i'
      gamTM P lawM q.θ q.B q.J MA3 t true κ ⟨.dart none P.root, [], [], 1⟩ c'
    tabF fun k => tabF fun i => do
      let k0 ← eqN k.val 0
      Costfix.checkedM (i.val < cb.cs.length) (ltN i.val cb.cs.length) (by simp [ltN_val]) (fun hi =>
        if k0 then do
          let sm ← sumF (s := cb.cs.length) fun i' => do
            let gi ← readF g i'
            let w ← readM cb.W ⟨i.val, hi⟩ i'
            mulQ gi w
          rndCM N sm
        else pure 0) (fun _ => pure 0)
  else do
    let Ga ← tabF (s := ca.cs.length) fun a => tabF (s := cb.cs.length) fun b => do
      let x ← readF ca.cs.get a
      let y ← readF cb.cs.get b
      gamTM P lawM q.θ q.B q.J MA3 t false κ x y
    tabF fun k => tabF fun i => do
      cutBoundsM k.val ca.cs.length i.val cb.cs.length (fun hk hi => do
          let sm ← sumF (s := ca.cs.length) fun k' => sumF (s := cb.cs.length) fun i' => do
            let w1 ← readM ca.W ⟨k.val, hk⟩ k'
            let g ← readM Ga k' i'
            let w2 ← readM cb.W ⟨i.val, hi⟩ i'
            let x ← mulQ w1 g
            mulQ x w2
          rndCM N sm) (fun _ => pure 0)

/-! ## Parameters, the objective, the procedure -/

/-- Mirror of `CITN.mkPar` (contact.md §5.9; `log₂ X = clog₂(X+1) − 1` for `X ≥ 1`). -/
def mkParM (p : Prec) (n h : ℕ) (η : ℚ) : TimeM Par := do
  -- X = 64 (n+2)² (h+1) (⌈1/η⌉ + 1)
  let ie ← divQ 1 η
  let ce ← ceilQ ie
  let ce1 ← addN ce 1
  let n2 ← addN n 2
  let n22 ← mulN n2 n2
  let a1 ← mulN 64 n22
  let h1 ← addN h 1
  let a2 ← mulN a1 h1
  let X ← mulN a2 ce1
  let Xq ← castQ X
  -- θ = 1/(kθ+1)
  let kq ← castQ p.kθ
  let kq1 ← addQ kq 1
  let θ ← divQ 1 kq1
  -- J = (kθ+1)(4kp+kθ+9)(log₂X+1)
  let X1 ← addN X 1
  let cl ← clog2 X1
  let lg ← subN cl 1
  let lg1 ← addN lg 1
  let kθ1 ← addN p.kθ 1
  let kp4 ← mulN 4 p.kp
  let e1 ← addN kp4 p.kθ
  let e2 ← addN e1 9
  let j1 ← mulN kθ1 e2
  let J ← mulN j1 lg1
  -- B = (1+θ)^J
  let tb ← addQ 1 θ
  let B ← powQ tb J
  -- δ = 1/X^(2kp+4), ρ = 1/(6 X^(kθ+kp+2)), ζ_G = δ²/(24 X^(kθ+kp+2)), ζ = 1/X
  let kp2 ← mulN 2 p.kp
  let ed ← addN kp2 4
  let Xd ← powQ Xq ed
  let δ ← divQ 1 Xd
  let er1 ← addN p.kθ p.kp
  let er ← addN er1 2
  let Xr ← powQ Xq er
  let r6 ← mulQ 6 Xr
  let ρ ← divQ 1 r6
  let δ2 ← mulQ δ δ
  let r24 ← mulQ 24 Xr
  let ζG ← divQ δ2 r24
  let ζ ← divQ 1 Xq
  -- M_c = ⌈(8(h+1)(J+1)B⁴/δ²)²⌉ + 1
  let hq ← castQ h
  let hq1 ← addQ hq 1
  let Jq ← castQ J
  let Jq1 ← addQ Jq 1
  let m1 ← mulQ 8 hq1
  let m2 ← mulQ m1 Jq1
  let B4 ← powQ B 4
  let m3 ← mulQ m2 B4
  let m4 ← divQ m3 δ2
  let m5 ← mulQ m4 m4
  let mc0 ← ceilQ m5
  let Mc ← addN mc0 1
  -- ζ_A = (δ²/(8(h+1)(J+1)B⁴))²/48, M_A1 = ⌈((h+1)/ζ_A)²⌉ + 1
  let za1 ← divQ δ2 m3
  let za2 ← mulQ za1 za1
  let ζA ← divQ za2 48
  let a3 ← divQ hq1 ζA
  let a4 ← mulQ a3 a3
  let ma0 ← ceilQ a4
  let MA1 ← addN ma0 1
  pure ⟨θ, J, B, δ, ρ, ζG, ζ, Mc, MA1, hq1⟩

/-- Mirror of `CITN.e0`. -/
def e0M (r : ℕ) : TimeM (Fin r → ℚ) :=
  tabF fun p => do
    let z ← eqN p.val 0
    pure (if z then 1 else 0)

/-- **Mirror of `CITN.citNP`** (any parameter record; vertex count `n`, key price `ceK`, law
callback `lawM`). -/
def citNPM (n ceK : ℕ) (P : DirectedProblem V d) (𝔗 : PublicTable V d) (sE : SuppEnum 𝔗)
    (lawM : Fin 𝔗.k → ℕ → Option V → V → Letter d → List V → TimeM ℚ) (q : Par) (h : ℕ) :
    TimeM (ObjRepT V d) := do
  let cu ← citCutsM P q h
  let r ← widthOfM P cu h
  let ent ← flatMapL (fun t => do
    let ks ← citKsM n ceK P sE t.val
    let nK ← lengthL ks
    mapL (fun κ => do
      let C ← coreM P lawM q h cu r t.val nK κ
      pure (κ, C)) ks) (List.finRange h)
  let f ← e0M r
  let e ← e0M r
  pure ⟨r, ent, f, e⟩

/-- **The TimeM mirror of CIT-N** (`CITN.citN`, CITNDefs.lean:559). -/
def citNM (p : Prec) (n ceK : ℕ) (P : DirectedProblem V d) (𝔗 : PublicTable V d)
    (sE : SuppEnum 𝔗) (lawM : Fin 𝔗.k → ℕ → Option V → V → Letter d → List V → TimeM ℚ)
    (h : ℕ) (η : ℚ) : TimeM (ObjRepT V d) := do
  let q ← mkParM p n h η
  citNPM n ceK P 𝔗 sE lawM q h

end CritFPTAS.CITNM
