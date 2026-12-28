import CritFPTAS.MSARunContactM
import CritFPTAS.CompCDefs
import CritFPTAS.LOPercMirror

/-!
# RUN-M, part 2: COMPRESS-M, the TimeM mirror of `CompC.compressQS` (obligation `runm`)

Design log `reports/RUNM-design.md` §3. Mirror of `CompCDefs.lean` (`compressWith (citN p) p.kc`:
`mixQ`, `cutsQ`/`cutStep`/`covQ`/`shiftQ`/`selHS`, `blkB`/`coreG`/`roundG`/`outEnt`, `outRep`,
`rootVal`) in the fragment C10 under G1–G4. CIT-N through `CITNM.citNM` on the doubled table
`𝔗.append 𝔗` with the law callback `law2M`; K-LA mirrors `matM`, `valQM`, `mulVecM`,
`projRankOneM`, `sqrtLoM`, `shrinkRoundM`, `contrCertOfLDLM`, `zeroMatM`; output keys through
`KEnum2.effKeysAtListM` and `dedupL` at the key price `ceK`.

The mixture's key matrices `(mixQ m τ).A κ` are never stored as a function: `fAM` computes the
reindexed block-diagonal matrix of one key on demand (`KLA.matM` per block).

## Honest-charging notes (C0–C10)

* **C7.** Key comparisons at `ce`. Both accumulated prefixes use `EngA.appendM`
  (EngAM.lean:75), paying the old length plus six on each singleton append.
* **Review items.** R-W: the widths `Σ_i (m.comp i).r` and `widthD cs t` appear as pure type
  indices; each is computed once at charged cost (`mixWM`, `widthDM`). R-IDX: decodes
  `finSigmaFinEquiv.symm X` (an `O(#blocks)` offset scan) are paid by `sigScanM` before use.
  R-DEP as in CONTACT-M. The SEL-HS loop runs on the charged fuel `fuel kc X` (structural on
  `ℕ`, every step charged by `selStepM`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.MSARun

open CriticalCounting.Ising.Cost
open CriticalCounting.Ising.Cost.TimeM
open CriticalCounting.Walks.Cost (flatMapL dedupL eqC anyL foldlL findL sumF tabF floorQ castZ
  hc_leQ)
open CriticalCounting.Walks.Solve (readM readV tabM isZeroQ)
open CritFPTAS.KEnum

variable {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}

/-- Exact price of the imported HCBase comparison, used by selStepM. -/
theorem hc_leQ_time (a b : ℚ) : (hc_leQ a b).time = (sizeQ a + sizeQ b + 1) ^ 2 := rfl

/-! ## 1. Natural powers, parameters -/

/-- `x ^ k` on naturals (charged products). -/
def powNM (x : ℕ) : ℕ → TimeM ℕ
  | 0 => pure 1
  | k + 1 => do
    let r ← powNM x k
    mulN r x

/-- Mirror of `CompC.c0`. -/
def c0M (η : ℚ) : TimeM ℕ := do
  let ie ← divQ 1 η
  let ce ← ceilQ ie
  let b ← leN 1 ce
  if b then pure ce else pure 1

/-- Mirror of `CompC.bigX`. -/
def bigXM (n t : ℕ) (η : ℚ) : TimeM ℕ := do
  let a ← addN n t
  let b ← addN a 2
  let c ← mulN 4 b
  let c0 ← c0M η
  mulN c c0

/-- Mirror of `CompC.gam`. -/
def gamM (kc X : ℕ) : TimeM ℚ := do
  let Xq ← castQ X
  let e1 ← mulN 6 kc
  let e ← addN e1 4
  let p ← powQ Xq e
  let q ← mulQ 2 p
  divQ 1 q

/-- Mirror of `CompC.theta`. -/
def thetaM (kc X : ℕ) : TimeM ℚ := do
  let g ← gamM kc X
  let g4 ← powQ g 4
  divQ g4 4

/-- Mirror of `CompC.fuel`. -/
def fuelM (kc X : ℕ) : TimeM ℕ := do
  let e1 ← mulN 24 kc
  let e ← addN e1 16
  let p ← powNM X e
  let q ← mulN 288 p
  addN q 1

/-- Mirror of `CompC.eta1`. -/
def eta1M (kc X r : ℕ) : TimeM ℚ := do
  let g ← gamM kc X
  let g2 ← powQ g 2
  let rq ← castQ r
  let r1 ← addQ rq 1
  let den ← mulQ 4 r1
  divQ g2 den

/-- Mirror of `CompC.nCov`. -/
def nCovM (kc X r : ℕ) : TimeM ℕ := do
  let r1 ← addN r 1
  let r2 ← powNM r1 2
  let a ← mulN 32 r2
  let e1 ← mulN 12 kc
  let e ← addN e1 8
  let p ← powNM X e
  mulN a p

/-- Mirror of `CompC.nSel`. -/
def nSelM (kc X r : ℕ) : TimeM ℕ := do
  let r1 ← addN r 1
  let a ← mulN 8 r1
  let e1 ← mulN 24 kc
  let e ← addN e1 16
  let p ← powNM X e
  let q ← mulN 1152 p
  let s ← addN 8 q
  mulN a s

/-- Mirror of `CompC.tauMix`. -/
def tauMixM (η : ℚ) (len : ℕ) : TimeM ℚ := do
  let c0 ← c0M η
  let cq ← castQ c0
  let a ← mulQ 8 cq
  let lq ← castQ len
  let l1 ← addQ lq 1
  let b ← mulQ a l1
  divQ 1 b

/-- Mirror of `CompC.kap0`. -/
def kap0M (t : ℕ) (η : ℚ) : TimeM ℚ := do
  let tq ← castQ t
  let t1 ← addQ tq 1
  let a ← mulQ 16 t1
  let c0 ← c0M η
  let cq ← castQ c0
  let b ← mulQ a cq
  divQ 1 b

/-- Mirror of `CompC.tolB`. -/
def tolBM (t : ℕ) (η : ℚ) (Ds r : ℕ) : TimeM ℚ := do
  let k ← kap0M t η
  let dq ← castQ Ds
  let d1 ← addQ dq 1
  let a ← mulQ 8 d1
  let rq ← castQ r
  let r1 ← addQ rq 1
  let b ← mulQ a r1
  divQ k b

/-- Mirror of `CompC.nOut`. -/
def nOutM (t : ℕ) (η : ℚ) (D : ℕ) : TimeM ℕ := do
  let t1 ← addN t 1
  let a ← mulN 128 t1
  let c0 ← c0M η
  let b ← mulN a c0
  let D1 ← addN D 1
  mulN b D1

/-! ## 2. Matrices and vectors -/

/-- Matrix difference, stored. -/
def subMatM {r : ℕ} (A B : Matrix (Fin r) (Fin r) ℚ) : TimeM (Matrix (Fin r) (Fin r) ℚ) :=
  tabM r (fun i => tabM r (fun j => do
    let a ← readM A i j
    let b ← readM B i j
    subQ a b) 0) (fun _ => 0)

/-- Matrix product, stored. -/
def matMulM {r : ℕ} (A B : Matrix (Fin r) (Fin r) ℚ) : TimeM (Matrix (Fin r) (Fin r) ℚ) :=
  tabM r (fun i => tabM r (fun j => sumF (fun k => do
    let a ← readM A i k
    let b ← readM B k j
    mulQ a b)) 0) (fun _ => 0)

/-- The charged offset scan of a decode `finSigmaFinEquiv.symm` over `m` blocks of sizes `n`
(R-IDX): one charged addition per block. -/
def sigScanM {m : ℕ} (n : Fin m → ℕ) : TimeM ℕ :=
  foldlL (fun a i => addN a (n i)) 0 (List.finRange m)

/-! ## 3. MIX-Q -/

/-- The width `Σ_i (m.comp i).r` (charged; R-W). -/
def mixWM (m : MixRepT V d) : TimeM ℕ :=
  foldlL (fun a i => do
    let c ← readF m.comp i
    addN a c.r) 0 (List.finRange m.len)

/-- **Mirror of the endpoints of `CompC.mixQ m τ`** (`u`, `v`). -/
def mixUVM (m : MixRepT V d) (τ : ℚ) :
    TimeM ((Fin (∑ i, (m.comp i).r) → ℚ) × (Fin (∑ i, (m.comp i).r) → ℚ)) := do
  let _ ← mixWM m
  let as ← tabF (fun i => do
    let c ← readF m.coef i
    let a ← CITNM.absQM c
    KLA.sqrtLoM a τ)
  let sg ← tabF (fun i => do
    let c ← readF m.coef i
    let b ← ltQ c 0
    if b then pure (-1 : ℚ) else pure 1)
  let u ← tabF (fun X => do
    let _ ← sigScanM (fun i => (m.comp i).r)
    let a ← readF as (finSigmaFinEquiv.symm X).1
    let _ ← readF m.comp (finSigmaFinEquiv.symm X).1
    let x ← readF (m.comp (finSigmaFinEquiv.symm X).1).u (finSigmaFinEquiv.symm X).2
    mulQ a x)
  let v ← tabF (fun X => do
    let _ ← sigScanM (fun i => (m.comp i).r)
    let s ← readF sg (finSigmaFinEquiv.symm X).1
    let a ← readF as (finSigmaFinEquiv.symm X).1
    let _ ← readF m.comp (finSigmaFinEquiv.symm X).1
    let x ← readF (m.comp (finSigmaFinEquiv.symm X).1).v (finSigmaFinEquiv.symm X).2
    let sa ← mulQ s a
    mulQ sa x)
  pure (u, v)

/-- **Mirror of `(CompC.mixQ m τ).A κ`** (reindexed block diagonal of the component matrices,
computed on demand). -/
def fAM (ce : ℕ) (m : MixRepT V d) (κ : TKey V d) :
    TimeM (Matrix (Fin (∑ i, (m.comp i).r)) (Fin (∑ i, (m.comp i).r)) ℚ) :=
  tabM _ (fun X => tabM _ (fun Y => do
    let _ ← sigScanM (fun i => (m.comp i).r)
    let _ ← sigScanM (fun i => (m.comp i).r)
    Costfix.checkedM ((finSigmaFinEquiv.symm X).1 = (finSigmaFinEquiv.symm Y).1)
      (eqN (finSigmaFinEquiv.symm X).1.val (finSigmaFinEquiv.symm Y).1.val)
      (by simp [eqN_val, Fin.val_inj]) (fun h => do
      let M ← KLA.matM ce (m.comp (finSigmaFinEquiv.symm X).1) κ
      readM M (finSigmaFinEquiv.symm X).2
        (cast (congrArg (fun i => Fin (m.comp i).r) h.symm) (finSigmaFinEquiv.symm Y).2))
      (fun _ => pure 0)) 0) (fun _ => 0)

/-! ## 4. SEL-HS -/

/-- Mirror of `CompC.trSq`. -/
def trSqM {r : ℕ} (A : Matrix (Fin r) (Fin r) ℚ) : TimeM ℚ :=
  sumF (fun i => sumF (fun j => do
    let a ← readM A i j
    let b ← readM A j i
    mulQ a b))

/-- `colOf A k ⬝ᵥ colOf A k`. -/
def colSqM {r : ℕ} (A : Matrix (Fin r) (Fin r) ℚ) (k : Fin r) : TimeM ℚ :=
  sumF (fun i => do
    let a ← readM A i k
    mulQ a a)

/-- Mirror of `CompC.rayQ A (colOf A k)`. -/
def rayQM {r : ℕ} (A : Matrix (Fin r) (Fin r) ℚ) (k : Fin r) : TimeM ℚ := do
  let Ac ← tabF (fun i => sumF (fun j => do
    let a ← readM A i j
    let c ← readM A j k
    mulQ a c))
  let num ← sumF (fun i => do
    let c ← readM A i k
    let y ← readF Ac i
    mulQ c y)
  let den ← colSqM A k
  divQ num den

/-- Mirror of `CompC.bestCol`. -/
def bestColM {r : ℕ} (A : Matrix (Fin r) (Fin r) ℚ) : TimeM (Option (Fin r)) :=
  foldlL (fun acc k => do
    let s ← colSqM A k
    let z ← isZeroQ s
    if z then pure acc
    else
      match acc with
      | none => pure (some k)
      | some k' => do
        let a ← rayQM A k'
        let b ← rayQM A k
        let lt ← ltQ a b
        if lt then pure (some k) else pure (some k')) none (List.finRange r)

/-- Mirror of `CompC.supNorm`. -/
def supNormM {r : ℕ} (c : Fin r → ℚ) : TimeM ℚ :=
  foldlL (fun m i => do
    let a ← readF c i
    let aa ← CITNM.absQM a
    LOPerc.maxQM m aa) 0 (List.finRange r)

/-- Mirror of `CompC.gridRound`. -/
def gridRoundM {r : ℕ} (N : ℕ) (x : Fin r → ℚ) : TimeM (Fin r → ℚ) := do
  let Nq ← castQ N
  tabF (fun i => do
    let a ← readF x i
    let y ← mulQ Nq a
    let z ← floorQ y
    let zq ← castZ z
    divQ zq Nq)

/-- Mirror of `CompC.selStep`. -/
def selStepM {r : ℕ} (C : Matrix (Fin r) (Fin r) ℚ) (θ : ℚ) (N : ℕ)
    (Q : Matrix (Fin r) (Fin r) ℚ) : TimeM (Option (Fin r → ℚ)) := do
  let QC ← matMulM Q C
  let A ← matMulM QC Q
  let tr ← trSqM A
  let le ← hc_leQ tr θ
  if le then pure none
  else do
    let bc ← bestColM A
    match bc with
    | none => pure none
    | some k => do
      let c ← tabF (fun i => readM A i k)
      let sn ← supNormM c
      let isn ← divQ 1 sn
      let sc ← tabF (fun i => do
        let a ← readF c i
        mulQ isn a)
      let g ← gridRoundM N sc
      let b ← KLA.mulVecM Q g
      let bb ← sumF (fun i => do
        let a ← readF b i
        mulQ a a)
      let z ← isZeroQ bb
      if z then pure none else pure (some b)

/-- Mirror of `CompC.selHS` (structural on the fuel). -/
def selHSM {r : ℕ} (C : Matrix (Fin r) (Fin r) ℚ) (θ : ℚ) (N : ℕ) :
    ℕ → Matrix (Fin r) (Fin r) ℚ → List (Fin r → ℚ) →
      TimeM (Matrix (Fin r) (Fin r) ℚ × List (Fin r → ℚ))
  | 0, Q, bs => pure (Q, bs)
  | f + 1, Q, bs => do
    let s ← selStepM C θ N Q
    match s with
    | none => pure (Q, bs)
    | some b => do
      let Q' ← KLA.projRankOneM Q b
      let bs' ← EngA.appendM bs [b]
      selHSM C θ N f Q' bs'

/-! ## 5. The cuts -/

/-- Mirror of `CompC.projAtQ`. -/
def projAtQM {r : ℕ} (cs : List (CompC.CutQ r)) (j : ℕ) : TimeM (Matrix (Fin r) (Fin r) ℚ) := do
  let z ← eqN j 0
  if z then oneMatM r
  else do
    let jm ← subN j 1
    let c ← getL cs jm (CompC.CutQ.none r)
    let I ← oneMatM r
    subMatM I c.Q

/-- Mirror of `CompC.projMat (mixQ m τ) cs κ`. -/
def projMatM (ce : ℕ) (m : MixRepT V d) (cs : List (CompC.CutQ (∑ i, (m.comp i).r)))
    (κ : TKey V d) : TimeM (Matrix (Fin (∑ i, (m.comp i).r)) (Fin (∑ i, (m.comp i).r)) ℚ) := do
  let A ← fAM ce m κ
  let Pm ← projAtQM cs κ.1
  matMulM A Pm

/-- Mirror of `CompC.dblMat (mixQ m τ) cs k s κ`. -/
def dblMatM (ce : ℕ) (m : MixRepT V d) (cs : List (CompC.CutQ (∑ i, (m.comp i).r))) (k s : ℕ)
    (κ : TKey V d) :
    TimeM (Matrix (Fin ((∑ i, (m.comp i).r) * (∑ i, (m.comp i).r)))
      (Fin ((∑ i, (m.comp i).r) * (∑ i, (m.comp i).r))) ℚ) := do
  let dr ← dropM k κ.2.2.2.2
  let A ← projMatM ce m cs (κ.1, κ.2.1, κ.2.2.1, κ.2.2.2.1, dr)
  let lt ← ltN κ.1 s
  let B ← if lt then do
      let tk ← takeM k κ.2.2.2.2
      projMatM ce m cs (κ.1, κ.2.1, κ.2.2.1, κ.2.2.2.1, tk)
    else oneMatM _
  kronQM A B

/-- Mirror of `CompC.kronUnit`. -/
def kronUnitM {r : ℕ} (a b : Fin r) : TimeM (Fin (r * r) → ℚ) :=
  tabM (r * r) (fun x => do
    let e ← eqN x.val (finProdFinEquiv (a, b)).val
    if e then pure 1 else pure 0) 0

/-- The law callback of `𝔗.append 𝔗` from the callback `lawT` of `𝔗` (`kT = 𝔗.k` trials). -/
def law2M (lawT : ℕ → Option V → V → Letter d → List V → TimeM ℚ) (kT i : ℕ) (p : Option V)
    (c : V) (ℓ : Letter d) (T : List V) : TimeM ℚ := do
  let b ← ltN i kT
  if b then lawT i p c ℓ T
  else do
    let i' ← subN i kT
    lawT i' p c ℓ T

/-- **Mirror of `CompC.covQ (citN p) P 𝔗 sE (mixQ m τ) cs s ηc`** (`u` = the stored `f.u`). -/
def covQM (p : Prec) (n ceK : ℕ) (P : DirectedProblem V d) (𝔗 : PublicTable V d)
    (sE : SuppEnum 𝔗) (lawT : ℕ → Option V → V → Letter d → List V → TimeM ℚ)
    (m : MixRepT V d) (u : Fin (∑ i, (m.comp i).r) → ℚ)
    (cs : List (CompC.CutQ (∑ i, (m.comp i).r))) (s : ℕ) (ηc : ℚ) :
    TimeM (Matrix (Fin (∑ i, (m.comp i).r)) (Fin (∑ i, (m.comp i).r)) ℚ) := do
  let o ← CITNM.citNM p n ceK P (𝔗.append 𝔗) (CompC.suppAppend sE sE)
    (fun i j q c ℓ T => law2M lawT 𝔗.k i.val q c ℓ T) s ηc
  let As ← tabF (fun i => do
    let e ← readF o.ent.get i
    dblMatM ceK m cs 𝔗.k s e.1)
  let uu ← kronVM u u
  tabM _ (fun a => tabM _ (fun b => do
    let ku ← kronUnitM a b
    KLA.valQM o s As uu ku) 0) (fun _ => 0)

/-- Mirror of `CompC.shiftQ`. -/
def shiftQM {r : ℕ} (N : ℕ) (η₁ : ℚ) (C : Matrix (Fin r) (Fin r) ℚ) :
    TimeM (Matrix (Fin r) (Fin r) ℚ) := do
  let Nq ← castQ N
  tabM r (fun a => tabM r (fun b => do
    let x ← readM C a b
    let y ← readM C b a
    let s ← addQ x y
    let h ← divQ s 2
    let q ← mulQ Nq h
    let z ← floorQ q
    let zq ← castZ z
    let w ← divQ zq Nq
    let e ← eqN a.val b.val
    if e then addQ w η₁ else addQ w 0) 0) (fun _ => 0)

/-- Mirror of `CompC.cutStep (citN p) p.kc`. -/
def cutStepM (p : Prec) (n ceK : ℕ) (P : DirectedProblem V d) (𝔗 : PublicTable V d)
    (sE : SuppEnum 𝔗) (lawT : ℕ → Option V → V → Letter d → List V → TimeM ℚ) (X : ℕ)
    (m : MixRepT V d) (u : Fin (∑ i, (m.comp i).r) → ℚ)
    (cs : List (CompC.CutQ (∑ i, (m.comp i).r))) (s : ℕ) :
    TimeM (CompC.CutQ (∑ i, (m.comp i).r)) := do
  let W ← mixWM m
  let e1 ← eta1M p.kc X W
  let ηc ← divQ e1 2
  let C ← covQM p n ceK P 𝔗 sE lawT m u cs s ηc
  let Nc ← nCovM p.kc X W
  let C' ← shiftQM Nc e1 C
  let θ ← thetaM p.kc X
  let Ns ← nSelM p.kc X W
  let fu ← fuelM p.kc X
  let I ← oneMatM _
  let res ← selHSM C' θ Ns fu I []
  pure ⟨res.1, res.2⟩

/-- Mirror of `CompC.cutsQ (citN p) p.kc` (structural on the cut count). -/
def cutsQM (p : Prec) (n ceK : ℕ) (P : DirectedProblem V d) (𝔗 : PublicTable V d)
    (sE : SuppEnum 𝔗) (lawT : ℕ → Option V → V → Letter d → List V → TimeM ℚ) (X : ℕ)
    (m : MixRepT V d) (u : Fin (∑ i, (m.comp i).r) → ℚ) :
    ℕ → TimeM (List (CompC.CutQ (∑ i, (m.comp i).r)))
  | 0 => pure []
  | j + 1 => do
    let cs ← cutsQM p n ceK P 𝔗 sE lawT X m u j
    let j1 ← addN j 1
    let c ← cutStepM p n ceK P 𝔗 sE lawT X m u cs j1
    EngA.appendM cs [c]

/-! ## 6. Blocks and the output -/

/-- Mirror of `CompC.blkDim`. -/
def blkDimM {r : ℕ} (cs : List (CompC.CutQ r)) (t : ℕ) (s : Fin (t + 1)) : TimeM ℕ := do
  let z ← eqN s.val 0
  let e ← eqN s.val t
  if z || e then pure 1
  else do
    let sm ← subN s.val 1
    let c ← getL cs sm (CompC.CutQ.none r)
    lengthL c.bs

/-- Mirror of `CompC.widthD` (charged; R-W). -/
def widthDM {r : ℕ} (cs : List (CompC.CutQ r)) (t : ℕ) : TimeM ℕ :=
  foldlL (fun a s => do
    let b ← blkDimM cs t s
    addN a b) 0 (List.finRange (t + 1))

/-- Mirror of one entry `CompC.blkB (mixQ m τ) cs t η s a i` (`u`, `v` the stored endpoints). -/
def blkBEntM {r : ℕ} (u v : Fin r → ℚ) (cs : List (CompC.CutQ r)) (t : ℕ) (η : ℚ)
    (s : Fin (t + 1)) (a : Fin r) (i : Fin (CompC.blkDim cs t s)) : TimeM ℚ := do
  let z ← eqN s.val 0
  if z then readF u a
  else do
    let e ← eqN s.val t
    if e then readF v a
    else do
      let sm ← subN s.val 1
      let c ← getL cs sm (CompC.CutQ.none r)
      let b ← getL c.bs i.val 0
      let bb ← sumF (fun k => do
        let x ← readF b k
        mulQ x x)
      let ib ← divQ 1 bb
      let L ← lengthL c.bs
      let tol ← tolBM t η L r
      let sq ← KLA.sqrtLoM ib tol
      let ba ← readF b a
      mulQ sq ba

/-- **Mirror of `CompC.roundG`'s core `reM finSigmaFinEquiv (coreG (mixQ m τ) cs t η κ)`.** -/
def coreGM (ce : ℕ) (m : MixRepT V d) (u v : Fin (∑ i, (m.comp i).r) → ℚ)
    (cs : List (CompC.CutQ (∑ i, (m.comp i).r))) (t : ℕ) (η : ℚ) (κ : TKey V d) :
    TimeM (Matrix (Fin (CompC.widthD cs t)) (Fin (CompC.widthD cs t)) ℚ) := do
  let A ← fAM ce m κ
  let k1 ← addN κ.1 1
  tabM _ (fun X => tabM _ (fun Y => do
    let _ ← sigScanM (fun s => CompC.blkDim cs t s)
    let _ ← sigScanM (fun s => CompC.blkDim cs t s)
    let e1 ← eqN (finSigmaFinEquiv.symm Y).1.val κ.1
    let e2 ← eqN (finSigmaFinEquiv.symm X).1.val k1
    if e1 && e2 then
      sumF (fun a => sumF (fun b => do
        let x ← blkBEntM u v cs t η (finSigmaFinEquiv.symm X).1 a (finSigmaFinEquiv.symm X).2
        let y ← readM A a b
        let z ← blkBEntM u v cs t η (finSigmaFinEquiv.symm Y).1 b (finSigmaFinEquiv.symm Y).2
        let xy ← mulQ x y
        mulQ xy z))
    else pure 0) 0) (fun _ => 0)

/-- **Mirror of `CompC.outEnt (mixQ m τ) cs t η κ`.** -/
def outEntM (ce : ℕ) (m : MixRepT V d) (u v : Fin (∑ i, (m.comp i).r) → ℚ)
    (cs : List (CompC.CutQ (∑ i, (m.comp i).r))) (t : ℕ) (η : ℚ) (κ : TKey V d) :
    TimeM (Matrix (Fin (CompC.widthD cs t)) (Fin (CompC.widthD cs t)) ℚ ×
      Matrix (Fin (CompC.widthD cs t)) (Fin (CompC.widthD cs t)) ℚ ×
      (Fin (CompC.widthD cs t) → ℚ)) := do
  let lt ← ltN κ.1 t
  if lt then do
    let G ← coreGM ce m u v cs t η κ
    let k0 ← kap0M t η
    let D ← widthDM cs t
    let N ← nOutM t η D
    let F ← KLA.shrinkRoundM k0 N G
    let cc ← KLA.contrCertOfLDLM F
    match cc with
    | some (L, Dv) => pure (F, L, Dv)
    | none => do
      let Z ← KLA.zeroMatM _
      let I ← oneMatM _
      let w ← tabF (fun _ => pure 1)
      pure (Z, I, w)
  else do
    let Z ← KLA.zeroMatM _
    let I ← oneMatM _
    let w ← tabF (fun _ => pure 1)
    pure (Z, I, w)

/-- Mirror of `CompC.blkUnit`. -/
def blkUnitM {r : ℕ} (cs : List (CompC.CutQ r)) (t s : ℕ) :
    TimeM (Fin (CompC.widthD cs t) → ℚ) := do
  Costfix.checkedM (s < t + 1) (do let t1 ← addN t 1; ltN s t1)
    (by simp [addN, ltN_val]) (fun h =>
    Costfix.checkedM (0 < CompC.blkDim cs t ⟨s, h⟩)
      (do let bd ← blkDimM cs t ⟨s, h⟩; ltN 0 bd)
      (by simp only [val_bind, ltN_val, decide_eq_true_eq, blkDimM, eqN, val_charge,
            Bool.or_eq_true, apply_ite TimeM.val, val_pure, subN, getL, lengthL, CompC.blkDim])
      (fun h' => do
      let _ ← sigScanM (fun s' => CompC.blkDim cs t s')
      tabF (fun x => do
        let e ← eqN x.val (finSigmaFinEquiv (⟨⟨s, h⟩, ⟨0, h'⟩⟩ : CompC.BIdx cs t)).val
        if e then pure 1 else pure 0))
      (fun _ => tabF (fun _ => pure 0)))
    (fun _ => tabF (fun _ => pure 0))

/-- **Mirror of `CompC.outRep P sE (mixQ m τ) cs t η`** (vertex count `n`, key price `ceK`). -/
def outRepM (n ceK : ℕ) (P : DirectedProblem V d) {𝔗 : PublicTable V d} (sE : SuppEnum 𝔗)
    (m : MixRepT V d) (u v : Fin (∑ i, (m.comp i).r) → ℚ)
    (cs : List (CompC.CutQ (∑ i, (m.comp i).r))) (t : ℕ) (η : ℚ) : TimeM (CPRepT V d) := do
  let js ← mapL (fun j => pure j) (List.range t)
  let ks ← flatMapL (fun j => do
    let L ← KEnum2.effKeysAtListM P n sE j
    dedupL ceK L) js
  let ents ← mapL (fun κ => do
    let e ← outEntM ceK m u v cs t η κ
    pure (⟨κ, e.1, e.2.1, e.2.2⟩ : CEntry V d (CompC.widthD cs t))) ks
  let bu ← blkUnitM cs t 0
  let bv ← blkUnitM cs t t
  pure ⟨CompC.widthD cs t, ents, bu, bv⟩

/-- Mirror of `CompC.rootVal (mixQ m τ) η` (`u`, `v` the stored endpoints). -/
def rootValCM {r : ℕ} (u v : Fin r → ℚ) (η : ℚ) : TimeM ℚ := do
  let k0 ← kap0M 0 η
  let g ← subQ 1 k0
  let s ← sumF (fun a => do
    let x ← readF v a
    let y ← readF u a
    mulQ x y)
  let N ← nOutM 0 η 1
  let Nq ← castQ N
  let p1 ← mulQ g s
  let p2 ← mulQ p1 Nq
  let z ← floorQ p2
  let zq ← castZ z
  let w ← divQ zq Nq
  let mn ← LOPerc.minQM 1 w
  LOPerc.maxQM (-1) mn

/-- **COMPRESS-M: the mirror of `CompC.compressQS p V P 𝔗 sE t m η`** (vertex count `n`, key price
`ceK`, law callback `lawT` of `𝔗`). -/
def compressQSM (p : Prec) (n ceK : ℕ) (P : DirectedProblem V d) (𝔗 : PublicTable V d)
    (sE : SuppEnum 𝔗) (lawT : ℕ → Option V → V → Letter d → List V → TimeM ℚ) (t : ℕ)
    (m : MixRepT V d) (η : ℚ) : TimeM (MixRepT V d) := do
  let τ ← tauMixM η m.len
  let uv ← mixUVM m τ
  let z ← eqN t 0
  if z then do
    let rv ← rootValCM uv.1 uv.2 η
    pure (MixRepT.single 1 ⟨1, [], fun _ => rv, fun _ => 1⟩)
  else do
    let X ← bigXM n t η
    let tm ← subN t 1
    let cs ← cutsQM p n ceK P 𝔗 sE lawT X m uv.1 tm
    let c ← outRepM n ceK P sE m uv.1 uv.2 cs t η
    pure (MixRepT.single 1 c)

end CritFPTAS.MSARun
