import CritFPTAS.MSATabMirror
import CritFPTAS.CITNMDefs
import CritFPTAS.MSAMirror

/-!
# RUN-M, part 1: CONTACT-M, the TimeM mirror of `ContactAsm.contactQE` (obligation `runm`)

Design log `reports/RUNM-design.md` §2. Mirror of `ContactAsmDefs.lean` (`compQ`, `jtermQ`,
`contractQ`, `termsE`, `objSumL`) operation by operation, in the fragment C10 under G1–G4
(MILESTONE-A-STATEMENT.md §4.3–§4.4). Value and time theorems are nodes (`MSARunNodes.lean`).

* **CIT-N** through `CITNM.citNM` (CITN-M) on the joint table of each term, with the joint law
  callback `jLawM` (trial dispatch of `PublicTable.append`/`substTab` to the level-table callback
  `lawT` and to `MSATab.ballLawM`).
* **Known matrices** `τ.A κ = I4.sched …` by `schedM`: `KLA.matM` (key price `ce`) below the special
  layer; at the special layer the local key decoded by `decKeyM` (`decodeR` membership `inRM`,
  slot walks `seenM` over the K-constant slot-path list `spathsL`, live letters) in list form
  `KeyL`, then a lookup in the K-constant record `LocC` (coordinator decision CONTACTASM-review
  item 7: `Kmax tab`, `Q0`, the spec tables precomputed from `tab`; review item U-KC).
* **Structure** (`kronObjM`, `foldLastM`, `smulQM`, `bsumM`, `objSumLM`): materialized with
  `tabM`/`tabF`; block indices through `finProdFinEquiv`, `Fin.addCases` (index arithmetic, G4
  review items as in `LOPercMirror`).
* `P.S.card` enters as the argument `sCard`, computed by the caller at charged cost
  (`lengthL` of the duplicate-free vertex list).

## Honest-charging notes (C0–C10)

* **C7.** No new `charge`/`tick`. Declared prices: `gT V d` (vertex equality), `CITNM.ceT V d`
  (typed departures), `ce` (keys, as `KLA.matM`), `sizeN s₀ + 1` (the layer test of `jLawM`).
* **C2 / C5 review items.** R-TAB: the joint table and its enumeration are built from the paid level
  and ball tables by the constant-size constructors `append`, `substTab`, `seAppend`, `seSubst`; their rows
  are materialized by the caller (RUN-M `matTabsM`). U-KC: reads of the K-constant record `LocC`
  at constant-size list keys. R-DEP: dependent fields (`(m.comp j).u` at a dependent index) are read
  after a charged `readF` of the same cell.
* **C3.** Branches on `Bool` atoms of charged tests; dependent indexing uses the certified
  comparison in Costfix.checkedM; `match` on bound values.
* **C4.** Structural recursion on atom lists (`seenM` on the K-constant path, `takeM`/`dropM`
  with a charged `subN` per step, `objSumLM`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.MSARun

open CriticalCounting.Ising.Cost
open CriticalCounting.Ising.Cost.TimeM
open CriticalCounting.Walks.Cost (flatMapL dedupL eqC anyL foldlL findL sumF tabF)
open CriticalCounting.Walks.Solve (readM readV tabM)
open CritFPTAS.EngA (gT slotM memSM)
open CritFPTAS.KEnum

variable {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}

/-! ## 1. List helpers -/

/-- `List.take` (one charged decrement per kept cell). -/
def takeM {α : Type} : ℕ → List α → TimeM (List α)
  | 0, _ => pure []
  | _ + 1, [] => pure []
  | k + 1, a :: l => do
    let _ ← subN (k + 1) 1
    let r ← takeM k l
    pure (a :: r)

/-- `List.drop` (one charged decrement per dropped cell). -/
def dropM {α : Type} : ℕ → List α → TimeM (List α)
  | 0, l => pure l
  | _ + 1, [] => pure []
  | k + 1, _ :: l => do
    let _ ← subN (k + 1) 1
    dropM k l

/-- Concatenation of a constant-length list of blocks (`flatMapL` over a literal list, as
`MSATab.tabRowM`). -/
def catM {α : Type} (ls : List (List α)) : TimeM (List α) := flatMapL (fun l => pure l) ls

/-! ## 2. The K-constant local record (CONTACTASM-review item 7) -/

/-- The slot paths of length `≤ r` (K-constant list). -/
def spathsL (d r : ℕ) : List (SlotPath d r) :=
  (List.finRange (r + 1)).flatMap fun k =>
    (MSATab.funsL (List.finRange d) k.val).map fun f => (⟨k, f⟩ : SlotPath d r)

/-- The ordered pairs of slot paths (K-constant list). -/
def spairsL (d r : ℕ) : List (SlotPath d r × SlotPath d r) :=
  (spathsL d r).flatMap fun a => (spathsL d r).map fun b => (a, b)

/-- A local key in list form: what is seen along each path of `spathsL`, the coincidences along
`spairsL`, the live letters along `lettersQ`. -/
abbrev KeyL (d r : ℕ) : Type := List SlotSeen × List Bool × List Bool

/-- Lookup along an index list (`b` if absent). -/
def lookD {α β : Type} [DecidableEq α] (xs : List α) (vs : List β) (x : α) (b : β) : β :=
  match (xs.zip vs).find? (fun q => decide (q.1 = x)) with
  | some q => q.2
  | none => b

/-- The function-form key of a list-form key. -/
def keyOfL (r : ℕ) (k : KeyL d r) : BallView d r × (Letter d → Bool) :=
  ((fun s => lookD (spathsL d r) k.1 s SlotSeen.blocked,
    fun s s' => lookD (spairsL d r) k.2.1 (s, s') false),
   fun ℓ => lookD (lettersQ d) k.2.2 ℓ false)

/-- The selector of the special coefficient of a joint term (the `spec` argument of
`ContactAsm.termOfE`). -/
inductive SpecSel (d : ℕ)
  | zero
  | a1 (c : Bool)
  | a2 (ℓ : Letter d) (c : Bool)
  | b0 (c : Bool)
  | b1 (ℓ : Letter d) (c : Bool)

/-- The special coefficient selected by `sel` (component `cmp`). -/
def specOf {rt : ℕ} (tab : LocalTable d rt) (cmp : Bool) :
    SpecSel d → BallView d rt × (Letter d → Bool) → Letter d → ℚ
  | .zero => fun _ _ => 0
  | .a1 c => I4.specA1 tab cmp c
  | .a2 ℓ c => I4.specA2 tab cmp ℓ c
  | .b0 c => I4.specB0 tab cmp c
  | .b1 ℓ c => I4.specB1 tab cmp ℓ c

/-- **The K-constant local record**: `Kmax tab`, the dead-end coefficients `Q0`, and the special
coefficients on list-form keys. -/
structure LocC (d rt : ℕ) where
  paths : List (SlotPath d rt)
  kmax : ℚ
  q0 : Bool → Bool → ℚ
  spec : Bool → SpecSel d → KeyL d rt → Letter d → ℚ

/-- The record of a local table (computed from `K` before the input; U-KC). -/
def locC {rt : ℕ} (tab : LocalTable d rt) : LocC d rt :=
  ⟨spathsL d rt, I4.Kmax tab, fun cmp c => I4.Q0 d cmp c,
    fun cmp sel k ℓ' => specOf tab cmp sel (keyOfL rt k) ℓ'⟩

/-! ## 3. The decoded local key -/

/-- Membership `z ∈ P.decodeR o` (charged: `memSM`, report scans at `ceT`, earlier slots). -/
def inRM (P : DirectedProblem V d) (o : TrialReport V d) (z : V) : TimeM Bool := do
  let s ← memSM P z
  let a ← anyL (fun e => eqC (CITNM.ceT V d) e (z, none)) o
  let dl ← anyL (fun e =>
    match e.2 with
    | none => pure false
    | some m => do
      let es ← CITNM.earlierLM P m.1 e.1 m.2
      anyL (fun y => eqC (gT V d) y z) es) o
  pure (s && a && !dl)

/-- Mirror of `DirectedProblem.seen (P.decodeR o)`. -/
def seenM (P : DirectedProblem V d) (o : TrialReport V d) :
    V → Option V → List (Fin d) → TimeM (Seen V)
  | v, _, [] => pure (Seen.present v)
  | v, p, j :: rest => do
    let s ← slotM P v p j
    match s with
    | none =>
      match rest with
      | [] => pure Seen.missing
      | _ :: _ => pure Seen.blocked
    | some u => do
      let b ← inRM P o u
      if b then seenM P o u (some v) rest
      else
        match rest with
        | [] => pure Seen.absent
        | _ :: _ => pure Seen.blocked

/-- Mirror of `Seen.same` (vertex comparison at `gT`). -/
def sameM (d : ℕ) (a b : Seen V) : TimeM Bool :=
  match a, b with
  | .present x, .present y => eqC (gT V d) x y
  | _, _ => pure false

/-- **Mirror of `I4.decKey`** in list form (`keyOfL rt` of the value is `decKey P rt p cur o`). -/
def decKeyM (P : DirectedProblem V d) (rt : ℕ) (p : Option V) (cur : V) (o : TrialReport V d)
    (paths : List (SlotPath d rt) := spathsL d rt) : TimeM (KeyL d rt) := do
  let ss ← mapL (fun s => seenM P o cur p (List.ofFn s.2)) paths
  let fs ← mapL (fun s => pure (Seen.forget s)) ss
  let sm ← flatMapL (fun a => mapL (fun b => sameM d a b) ss) ss
  let Ls ← KEnum.lettersQM d
  let lv ← mapL (fun ℓ => do
    let s ← slotM P cur p (ℓ.1 ℓ.2)
    match s with
    | none => pure false
    | some u => inRM P o u) Ls
  pure (fs, sm, lv)

/-! ## 4. Matrices -/

/-- The identity matrix, stored. -/
def oneMatM (r : ℕ) : TimeM (Matrix (Fin r) (Fin r) ℚ) :=
  tabM r (fun i => tabM r (fun j => do
    let b ← eqN i.val j.val
    if b then pure 1 else pure 0) 0) (fun _ => 0)

/-- A rational multiple of a matrix, stored. -/
def smulMatM {r : ℕ} (σ : ℚ) (B : Matrix (Fin r) (Fin r) ℚ) : TimeM (Matrix (Fin r) (Fin r) ℚ) :=
  tabM r (fun i => tabM r (fun j => do
    let b ← readM B i j
    mulQ σ b) 0) (fun _ => 0)

/-- Mirror of `I4.kronQ` (Kronecker product through `finProdFinEquiv`). -/
def kronQM {R r : ℕ} (C : Matrix (Fin R) (Fin R) ℚ) (B : Matrix (Fin r) (Fin r) ℚ) :
    TimeM (Matrix (Fin (R * r)) (Fin (R * r)) ℚ) :=
  tabM (R * r) (fun x => tabM (R * r) (fun y => do
    let a ← readM C (finProdFinEquiv.symm x).1 (finProdFinEquiv.symm y).1
    let b ← readM B (finProdFinEquiv.symm x).2 (finProdFinEquiv.symm y).2
    mulQ a b) 0) (fun _ => 0)

/-- The Kronecker vector `(f ⊗ u)_{(p,q)} = f_p u_q`, stored. -/
def kronVM {R r : ℕ} (f : Fin R → ℚ) (u : Fin r → ℚ) : TimeM (Fin (R * r) → ℚ) :=
  tabM (R * r) (fun x => do
    let a ← readV f (finProdFinEquiv.symm x).1
    let b ← readV u (finProdFinEquiv.symm x).2
    mulQ a b) 0

/-! ## 5. The known schedule -/

/-- **Mirror of `I4.sched`** at the joint key `(j, p, cur, ℓ, rest)` (`rest` = the known reports):
the known matrix below `s₀`, at `s₀` the special coefficient of the decoded key (K-constant
lookup `sp`) times the known matrix at `ℓs` or the identity, above `s₀` the identity. -/
def schedM (ce : ℕ) (P : DirectedProblem V d) (rt kK : ℕ) (c : CPRepT V d) (s₀ : ℕ)
    (ℓs : Letter d) (useStep : Bool) (sp : KeyL d rt → Letter d → ℚ) (j : ℕ) (p : Option V)
    (cur : V) (ℓ : Letter d) (rest : List (TrialReport V d))
    (paths : List (SlotPath d rt) := spathsL d rt) :
    TimeM (Matrix (Fin c.r) (Fin c.r) ℚ) := do
  let lt ← ltN j s₀
  if lt then do
    let tk ← takeM kK rest
    KLA.matM ce c (j, p, cur, ℓ, tk)
  else do
    let eq ← eqN j s₀
    if eq then do
      let dr ← dropM kK rest
      let o ← getL dr 0 []
      let key ← decKeyM P rt p cur o paths
      let B ← if useStep then do
          let tk ← takeM kK rest
          KLA.matM ce c (j, p, cur, ℓs, tk)
        else oneMatM c.r
      smulMatM (sp key ℓ) B
    else oneMatM c.r

/-! ## 6. Objective structure -/

/-- **Mirror of `I4.kronObj`** for a known side of width `r` with key matrices `AM` (the known
reports are the joint reports after the first `kU`). -/
def kronObjM {r : ℕ} (AM : TKey V d → TimeM (Matrix (Fin r) (Fin r) ℚ)) (kU : ℕ)
    (uK vK : Fin r → ℚ) (o : ObjRepT V d) : TimeM (ObjRepT V d) := do
  let ents ← mapL (fun e => do
    let tk ← takeM kU e.1.2.2.2.2
    let A ← AM e.1
    let M ← kronQM e.2 A
    pure ((e.1.1, e.1.2.1, e.1.2.2.1, e.1.2.2.2.1, tk), M)) o.ent
  let f ← kronVM o.f uK
  let e ← kronVM o.e vK
  pure ⟨o.r * r, ents, f, e⟩

/-- Mirror of `ObjRepT.foldE`. -/
def foldEM (o : ObjRepT V d) (t : ℕ) : TimeM (Fin o.r → ℚ) :=
  tabF (fun y => sumF (fun x => do
    let ex ← readF o.e x
    let s ← sumL (fun e => do
      let b ← eqN e.1.1 t
      if b then readM e.2 x y else pure 0) o.ent
    mulQ ex s))

/-- Mirror of `ObjRepT.foldLast`. -/
def foldLastM (o : ObjRepT V d) (t : ℕ) : TimeM (ObjRepT V d) := do
  let e ← foldEM o t
  pure ⟨o.r, o.ent, o.f, e⟩

/-- Mirror of `ObjRepT.smulQ`. -/
def smulQM (c : ℚ) (o : ObjRepT V d) : TimeM (ObjRepT V d) := do
  let e ← tabF (fun p => do
    let x ← readF o.e p
    mulQ c x)
  pure ⟨o.r, o.ent, o.f, e⟩

/-- Mirror of `ObjRepT.blk₁`. -/
def blk₁M {ra rb : ℕ} (C : Matrix (Fin ra) (Fin ra) ℚ) :
    TimeM (Matrix (Fin (ra + rb)) (Fin (ra + rb)) ℚ) :=
  tabM (ra + rb) (fun i => tabM (ra + rb) (fun j =>
    Fin.addCases (motive := fun _ => TimeM ℚ)
      (fun i' => Fin.addCases (motive := fun _ => TimeM ℚ) (fun j' => readM C i' j')
        (fun _ => pure 0) j) (fun _ => pure 0) i) 0) (fun _ => 0)

/-- Mirror of `ObjRepT.blk₂`. -/
def blk₂M {ra rb : ℕ} (C : Matrix (Fin rb) (Fin rb) ℚ) :
    TimeM (Matrix (Fin (ra + rb)) (Fin (ra + rb)) ℚ) :=
  tabM (ra + rb) (fun i => tabM (ra + rb) (fun j =>
    Fin.addCases (motive := fun _ => TimeM ℚ) (fun _ => pure 0)
      (fun i' => Fin.addCases (motive := fun _ => TimeM ℚ) (fun _ => pure 0)
        (fun j' => readM C i' j') j) i) 0) (fun _ => 0)

/-- `Fin.append` of two stored vectors, stored. -/
def appendVM {ra rb : ℕ} (a : Fin ra → ℚ) (b : Fin rb → ℚ) : TimeM (Fin (ra + rb) → ℚ) :=
  tabF (fun i => Fin.addCases (motive := fun _ => TimeM ℚ) (fun i' => readF a i')
    (fun j' => readF b j') i)

/-- Mirror of `ObjRepT.bsum`. -/
def bsumM (a b : ObjRepT V d) : TimeM (ObjRepT V d) := do
  let ea ← mapL (fun e => do
    let M ← blk₁M (rb := b.r) e.2
    pure (e.1, M)) a.ent
  let eb ← mapL (fun e => do
    let M ← blk₂M (ra := a.r) e.2
    pure (e.1, M)) b.ent
  let ents ← catM [ea, eb]
  let f ← appendVM a.f b.f
  let e ← appendVM a.e b.e
  pure ⟨a.r + b.r, ents, f, e⟩

/-- Mirror of `ContactAsm.objSumL`. -/
def objSumLM : List (ObjRepT V d) → TimeM (ObjRepT V d)
  | [] => pure ObjRepT.zero
  | o :: os => do
    let r ← objSumLM os
    bsumM o r

/-! ## 7. One joint term -/

/-- **The joint law callback** of `(tabs t).append ((substTab (tabs tK) s₀ ℓs).append
(ballReadQ P Rb))` (trial `i`, layer `j`), from the level-table callback `lawT` (both level tables
have `kT` trials) and `MSATab.ballLawM`. The layer test `j = s₀` is priced `sizeN s₀ + 1` (C7:
an early-exit comparison with the constant `s₀`), so the price of a call does not depend on `j`
(`CITNM.LawHonest` quantifies over every layer). -/
def jLawM (P : DirectedProblem V d) (lawT : ℕ → Option V → V → Letter d → List V → TimeM ℚ)
    (kT Rb s₀ : ℕ) (ℓs : Letter d) (i j : ℕ) (p : Option V) (c : V) (ℓ : Letter d) (T : List V) :
    TimeM ℚ := do
  let b ← ltN i kT
  if b then lawT i p c ℓ T
  else do
    let i' ← subN i kT
    let b2 ← ltN i' kT
    if b2 then do
      let e ← eqC (sizeN s₀ + 1) j s₀
      if e then lawT i' p c ℓs T else lawT i' p c ℓ T
    else MSATab.ballLawM P Rb p c T

/-- **Mirror of `ContactAsm.jtermQ` on the term `kTermE … t (tabs tK) (sEs tK) h cp s₀ ℓs useStep
spec σ`** (`sp` = the K-constant lookup of `spec`). -/
def jtermQM (p : Prec) (n ceK : ℕ) (P : DirectedProblem V d) (rt : ℕ)
    (tabs : ℕ → PublicTable V d) (sEs : (t : ℕ) → SuppEnum (tabs t))
    (lawT : ℕ → Option V → V → Letter d → List V → TimeM ℚ) (t tK h : ℕ) (cp : CPRepT V d)
    (s₀ : ℕ) (ℓs : Letter d) (useStep : Bool) (sp : KeyL d rt → Letter d → ℚ) (σ η : ℚ)
    (balls : MSA.TabE V d := MSA.TabE.mk (ContactAsm.ballReadQ P (rt + 2)) (ContactAsm.seBall P (rt + 2)))
    (paths : List (SlotPath d rt) := spathsL d rt) :
    TimeM (ObjRepT V d) := do
  let o ← CITNM.citNM p n ceK P
    ((tabs t).append ((I4.substTab (tabs tK) s₀ ℓs).append balls.tab))
    (ContactAsm.seAppend (sEs t) (ContactAsm.seAppend (ContactAsm.seSubst (sEs tK) s₀ ℓs)
      balls.enum))
    (fun i j q c ℓ T => jLawM P lawT (tabs t).k (rt + 2) s₀ ℓs i.val j q c ℓ T) h η
  let ok ← kronObjM (fun κ => do
      let rest ← dropM (tabs t).k κ.2.2.2.2
      schedM ceK P rt (tabs tK).k cp s₀ ℓs useStep sp κ.1 κ.2.1 κ.2.2.1 κ.2.2.2.1 rest paths)
    (tabs t).k cp.u cp.v o
  let t1 ← addN t 1
  let b ← eqN h t1
  let oc ← if b then foldLastM ok t else pure ok
  smulQM σ oc

/-! ## 8. The term list and one component -/

/-- The data of one joint term (the arguments of `ContactAsm.kTermE` other than the fixed ones). -/
structure TSpec (V : Type) (d : ℕ) where
  tK : ℕ
  h : ℕ
  cp : CPRepT V d
  s₀ : ℕ
  ℓs : Letter d
  useStep : Bool
  sel : SpecSel d
  σ : ℚ

/-- Mirror of `I4.KMix x c s`. -/
def kMixM {Lv : ℕ} (x : LPair V d Lv) (c : Bool) (s : ℕ) : TimeM (MixRepT V d) := do
  let z ← eqN s 0
  if c && z then pure (MixRepT.single 1 CPRepT.rootRep)
  else do
    Costfix.checkedM (s < Lv) (ltN s Lv) (by simp [ltN_val])
      (fun h => if c then readF x.1 ⟨s, h⟩ else readF x.2 ⟨s, h⟩)
      (fun _ => pure MixRepT.zero)

/-- One block of term data: `c ∈ [true, false]`, `j < (KMix x c s).len`, the term built by `mk c
cp coef` from the product and coefficient `j`. -/
def blockM {Lv : ℕ} (x : LPair V d Lv) (s : ℕ)
    (mk : Bool → CPRepT V d → ℚ → TimeM (TSpec V d)) : TimeM (List (TSpec V d)) :=
  flatMapL (fun c => do
    let m ← kMixM x c s
    let js ← mapL (fun j => pure j) (List.finRange m.len)
    mapL (fun j => do
      let a ← readF m.coef j
      let cp ← readF m.comp j
      mk c cp a) js) [true, false]

/-- Mirror of `I4.gamA P cmp t` (`sCard = P.S.card`). -/
def gamAM (d : ℕ) (sCard : ℕ) (cmp : Bool) (t : ℕ) : TimeM ℚ := do
  let b1 ← ltN t sCard
  let z ← eqN t 0
  if b1 && (!cmp || !z) then do
    let f ← castQ d.factorial
    divQ (-2) f
  else pure 0

/-- Mirror of `I4.gamB P t` (`sCard = P.S.card`). -/
def gamBM (d : ℕ) (sCard : ℕ) (t : ℕ) : TimeM ℚ := do
  let b1 ← leN 1 t
  let tm ← subN t 1
  let b2 ← ltN tm sCard
  if b1 && b2 then do
    let f ← castQ d.factorial
    divQ (-2) f
  else pure 0

/-- **The term data of one component at level `t`**, in the order of `ContactAsm.tidxL`
(blocks A0, A1, A2 × letters, B0, B1 × letters). -/
def termSpecsM {rt : ℕ} (KC : LocC d rt) (hd : 2 ≤ d) (sCard : ℕ) {Lv : ℕ} (x : LPair V d Lv)
    (t : ℕ) (cmp : Bool) : TimeM (List (TSpec V d)) := do
  let gA ← gamAM d sCard cmp t
  let gB ← gamBM d sCard t
  let t1 ← addN t 1
  let tm ← subN t 1
  let tm1 ← addN tm 1
  let gAK ← mulQ gA KC.kmax
  let gBK ← mulQ gB KC.kmax
  let B0 ← blockM x t (fun c cp a => do
    let g ← mulQ gA (KC.q0 cmp c)
    let σ ← mulQ g a
    pure ⟨t, t, cp, t, ContactAsm.ell0 hd, false, .zero, σ⟩)
  let B1 ← blockM x t (fun c cp a => do
    let σ ← mulQ gAK a
    pure ⟨t, t1, cp, t, ContactAsm.ell0 hd, false, .a1 c, σ⟩)
  let Ls ← KEnum.lettersQM d
  let B2 ← flatMapL (fun ℓ => blockM x t1 (fun c cp a => do
    let σ ← mulQ gAK a
    pure ⟨t1, t1, cp, t, ℓ, true, .a2 ℓ c, σ⟩)) Ls
  let B3 ← blockM x tm (fun c cp a => do
    let σ ← mulQ gBK a
    pure ⟨tm, t, cp, tm, ContactAsm.ell0 hd, false, .b0 c, σ⟩)
  let B4 ← flatMapL (fun ℓ => blockM x tm1 (fun c cp a => do
    let σ ← mulQ gBK a
    pure ⟨tm1, t, cp, tm, ℓ, true, .b1 ℓ c, σ⟩)) Ls
  catM [B0, B1, B2, B3, B4]

/-- **Mirror of `ContactAsm.compQ`** (one component): the term data, the total scale
`Σ|σ|`, the per-term accuracy `η/(Σ|σ| + 1)`, the term objectives, their block sum. -/
def compQM (p : Prec) (n ceK : ℕ) {rt : ℕ} (KC : LocC d rt) (hd : 2 ≤ d) (sCard : ℕ)
    (P : DirectedProblem V d) (tabs : ℕ → PublicTable V d) (sEs : (t : ℕ) → SuppEnum (tabs t))
    (lawT : ℕ → Option V → V → Letter d → List V → TimeM ℚ) {Lv : ℕ} (x : LPair V d Lv)
    (t : ℕ) (η : ℚ) (cmp : Bool)
    (balls : MSA.TabE V d := MSA.TabE.mk (ContactAsm.ballReadQ P (rt + 2)) (ContactAsm.seBall P (rt + 2))) : TimeM (ObjRepT V d) := do
  let ts ← termSpecsM KC hd sCard x t cmp
  let st ← sumL (fun s => CITNM.absQM s.σ) ts
  let den ← addQ st 1
  let η' ← divQ η den
  let os ← mapL (fun s => jtermQM p n ceK P rt tabs sEs lawT t s.tK s.h s.cp s.s₀ s.ℓs
    s.useStep (KC.spec cmp s.sel) s.σ η' balls KC.paths) ts
  objSumLM os

/-- **CONTACT-M: the mirror of `ContactAsm.contactQE hd tab p`** (vertex count `n`, key price
`ceK`, the K-constant record `KC = locC tab`, `sCard = P.S.card`, level-table law callback
`lawT`). -/
def contactQEM (p : Prec) (n ceK : ℕ) {rt : ℕ} (KC : LocC d rt) (hd : 2 ≤ d) (sCard : ℕ)
    (P : DirectedProblem V d) (tabs : ℕ → PublicTable V d) (sEs : (t : ℕ) → SuppEnum (tabs t))
    (lawT : ℕ → Option V → V → Letter d → List V → TimeM ℚ) {Lv : ℕ} (x : LPair V d Lv)
    (t : ℕ) (η : ℚ)
    (balls : MSA.TabE V d := MSA.TabE.mk (ContactAsm.ballReadQ P (rt + 2)) (ContactAsm.seBall P (rt + 2))) : TimeM (ObjRepT V d × ObjRepT V d) := do
  let a ← compQM p n ceK KC hd sCard P tabs sEs lawT x t η true balls
  let b ← compQM p n ceK KC hd sCard P tabs sEs lawT x t η false balls
  pure (a, b)

end CritFPTAS.MSARun
