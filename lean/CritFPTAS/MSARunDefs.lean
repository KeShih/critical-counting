import CritFPTAS.MSARunCompressM
import CritFPTAS.MSAN_coreM_val
import CritFPTAS.MSATabN_tabRowM_val
import CritFPTAS.engaN_engAM_vals
import Batteries.Tactic.OpenPrivate

/-!
# RUN-M, part 3: the per-problem mirror `zhatM` and the fixed kit `kitQ` (obligation `runm`)

Design log `reports/RUNM-design.md` §4. `zhatM K x g Tl u ε` is the TimeM mirror of
`MSA.repZhatE MSATab.tabQ K` (`MSADefs.lean:213`) on the directed problem
`DirectedProblem.ofLists x.graph (nblOf x) … Tl.toFinset u …`, realized using the paid store `g`:

1. **Root facts**. The paid graph provides the neighbours, adjacency bits and non-root
   slots. A certified test checks uniqueness of Tl, degrees, membership and root degree.
   The accepted branch materializes the root slots once for this remaining set.
2. **Constants** (`algParM`): `s, R, γ, ηL = c.etaLT, ηC = c.etaCT, steps` of `AlgConsts`
   (`AlgBridge.lean:94–129`, `AlgTBridge.lean:106–109`), charged rational arithmetic.
3. **Tables.** `D⁺` is not computed: `MSATab.tabQ` does not read its `Dp` argument (definitional;
   `MSATabDefs.lean:464`), so `runTabs` at `dampQ` and at `fun _ => 0` are the same tables.
   TABLE-M: `matTabsM` materializes every support row of the level tables (`MSATab.tabRowM` at
   every context `(p, c, ℓ)`; the level tables do not depend on the level) and every ball row of
   radius `K.r + 2` (`MSATab.ballLM`), at charged cost (C5, review item R-MAT: the rows read later
   by `EngA.ctxRowM` are these, TM-VAL). It retains those rows and returns the trial count and maximal tuple length,
   from which the declared key price `ceK` is computed (`ceKM`). Laws through the callback
   `MSATab.tabLawM` (TM-LAW).
4. **The run** (`repIterM`): `steps` charged iterations of the mirror of `repStepE`
   (`scalePairM`, `linPairM` = CONTACT-M + `LOPerc.lmoPercM`, `mixPairM`, `compressPairM` =
   COMPRESS-M), then `R · rootVal`.

`kitQ d :=
  ⟨MSATab.tabQ, fun K =>
    let fixed := prepare K
    fun x g Tl u ε => zhatM K x g Tl u ε fixed⟩` is the fixed kit of the MS-A target (`MSA.headline_of_kit`).

## Honest-charging notes (C0–C10)

* **C7.** No new `charge`/`tick`. Declared key price `ceK = (n + 2) + 3·gT + (kJ + 1)(mm + 1)(ceT
  + 1)` (a key is a layer `< n + 2`, a dart, a letter and at most `kJ` reports of length `≤ mm`
  with entries compared at `ceT`); computed by `ceKM` from charged statistics.
* **R-X.** The graph comes from MSA.graphM. No edge scan in zhatM.
* **R-TAB.** The fixed run passes certified StoredRows to both enumerators. The public
  table fields supply constant metadata and delayed specifications. locC is fixed by K.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.MSARun

open CriticalCounting.Ising.Cost
open CriticalCounting.Ising.Cost.TimeM
open CriticalCounting.Walks.Cost (flatMapL dedupL eqC anyL foldlL findL sumF tabF countL)
open CriticalCounting.Walks.Solve (readM readV tabM)
open CritFPTAS.EngA (gT)
open CritFPTAS.KEnum
open CritFPTAS.MSA (MSAConsts TabParams)

/-! ## 1. Learner-state operations -/

section LState

variable {V : Type} [DecidableEq V] {d : ℕ}

/-- Mirror of `MixRepT.scale`. -/
def scaleMixM (q : ℚ) (m : MixRepT V d) : TimeM (MixRepT V d) := do
  let c ← tabF (fun i => do
    let a ← readF m.coef i
    mulQ q a)
  pure ⟨m.len, c, m.comp⟩

/-- Mirror of `MixRepT.append`. -/
def appendMixM (m m' : MixRepT V d) : TimeM (MixRepT V d) := do
  let c ← tabF (fun i => Fin.addCases (motive := fun _ => TimeM ℚ) (fun i' => readF m.coef i')
    (fun j' => readF m'.coef j') i)
  let k ← tabF (fun i => Fin.addCases (motive := fun _ => TimeM (CPRepT V d))
    (fun i' => readF m.comp i') (fun j' => readF m'.comp j') i)
  pure ⟨m.len + m'.len, c, k⟩

/-- Mirror of `scalePairL`. -/
def scalePairM {Lv : ℕ} (q : ℚ) (p : LPair V d Lv) : TimeM (LPair V d Lv) := do
  let a ← tabF (fun t => do
    let m ← readF p.1 t
    scaleMixM q m)
  let b ← tabF (fun t => do
    let m ← readF p.2 t
    scaleMixM q m)
  pure (a, b)

/-- Mirror of `LRep.mix`. -/
def mixLM {Lv : ℕ} (γ : ℚ) (x y : LRep V d Lv) : TimeM (LRep V d Lv) := do
  let g1 ← subQ 1 γ
  tabF (fun t => do
    let mx ← readF x t
    let my ← readF y t
    let a ← scaleMixM g1 mx
    let b ← scaleMixM γ my
    appendMixM a b)

/-- Mirror of `mixPairL`. -/
def mixPairM {Lv : ℕ} (γ : ℚ) (p y : LPair V d Lv) : TimeM (LPair V d Lv) := do
  let a ← mixLM γ p.1 y.1
  let b ← mixLM γ p.2 y.2
  pure (a, b)

/-- Mirror of `LRep.rootVal`. -/
def rootValLM {Lv : ℕ} (x : LRep V d Lv) : TimeM ℚ := do
  Costfix.checkedM (0 < Lv) (ltN 0 Lv) (by simp [ltN_val]) (fun h => do
    let m ← readF x ⟨0, h⟩
    sumF (fun i => do
      let c ← readF m.coef i
      let ci ← readF m.comp i
      let s ← sumF (s := ci.r) (fun j => do
        let a ← readF ci.v j
        let b ← readF ci.u j
        mulQ a b)
      mulQ c s)) (fun _ => pure 0)

end LState

/-! ## 2. The constants of `AlgConsts` -/

/-- **Mirror of the run constants** `(c.s, c.R, c.gamma, c.etaLT, c.etaCT, c.steps)` at
`(d, n, ε)` (`AlgBridge.lean:94–129`, `AlgTBridge.lean:106–109`). -/
def algParM (c : AlgConsts) (d n : ℕ) (ε : ℚ) : TimeM (ℚ × ℚ × ℚ × ℚ × ℚ × ℕ) := do
  -- M = lamcQ d (d+1)(n+1) · ((qdQ d)⁻¹^d (d+1) Kb (n+1))
  let dq ← castQ d
  let d1 ← addQ dq 1
  let nq ← castQ n
  let n1 ← addQ nq 1
  let lam ← MSA.lamcQM d
  let dm ← subQ dq 1
  let qd ← divQ dm dq
  let iqd ← divQ 1 qd
  let pw ← powQ iqd d
  let kb ← castQ c.Kb
  let a1 ← mulQ lam d1
  let a2 ← mulQ a1 n1
  let b1 ← mulQ pw d1
  let b2 ← mulQ b1 kb
  let b3 ← mulQ b2 n1
  let M ← mulQ a2 b3
  -- η = ε/(2M), δ = min 1 (η²/2), s = min (1/4) (η/(2(Cf(n+1)+1)))
  let m2 ← mulQ 2 M
  let eta ← divQ ε m2
  let e2 ← powQ eta 2
  let h2 ← divQ e2 2
  let delta ← LOPerc.minQM 1 h2
  let cf ← castQ c.Cf
  let x1 ← mulQ cf n1
  let x2 ← addQ x1 1
  let x3 ← mulQ 2 x2
  let x4 ← divQ eta x3
  let q4 ← divQ 1 4
  let s ← LOPerc.minQM q4 x4
  -- R = ((2n+2)/s)^Cg, B = 3(n+1) R Kop
  let y1 ← mulQ 2 nq
  let y2 ← addQ y1 2
  let y3 ← divQ y2 s
  let R ← powQ y3 c.Cg
  let kop ← castQ c.Kop
  let z1 ← mulQ 3 n1
  let z2 ← mulQ z1 R
  let B ← mulQ z2 kop
  -- γ = δ/(8 Kop² B²), ξ = γδ/(16 B Kop)
  let k2 ← powQ kop 2
  let w1 ← mulQ 8 k2
  let B2 ← powQ B 2
  let w2 ← mulQ w1 B2
  let γ ← divQ delta w2
  let v1 ← mulQ γ delta
  let u1 ← mulQ 16 B
  let u2 ← mulQ u1 kop
  let xi ← divQ v1 u2
  -- ηL = δ/(48 R (n+1)), ηC = ξ/(2 R (n+1)), steps = ⌈8B²/(5δ)/γ⌉₊
  let l1 ← mulQ 48 R
  let l2 ← mulQ l1 n1
  let ηL ← divQ delta l2
  let c1 ← mulQ 2 R
  let c2 ← mulQ c1 n1
  let ηC ← divQ xi c2
  let s1 ← mulQ 8 B2
  let s2 ← mulQ 5 delta
  let s3 ← divQ s1 s2
  let s4 ← divQ s3 γ
  let st ← ceilQ s4
  pure (s, R, γ, ηL, ηC, st)

/-! ## 3. TABLE-M materialization and the key price -/

section Tables

variable {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}

/-- The larger of two naturals (charged comparison). -/
def maxNM (a b : ℕ) : TimeM ℕ := do
  let c ← ltN a b
  if c then pure b else pure a

/-- The largest length in a list of tuples. -/
def maxLenM (L : List (List V)) : TimeM ℕ :=
  foldlL (fun a T => do
    let l ← lengthL T
    maxNM a l) 0 L

/-- Row-major arrays. The lists contain references to the charged payloads. -/
structure StoredRows (V : Type) (d : ℕ) where
  letters : List (Letter d)
  opts : List (Option V)
  rows : List (List (List (List V)))
  balls : List (List V)

/-- **TABLE-M materialization** (C5, R-MAT): every support row of the level tables
`MSATab.tabQ tp V P _ n q t` (all contexts `(p, c, ℓ)`; the tables do not depend on `t`) and every
ball row of radius `Rb`, at charged cost. Retains the arrays and `(kT, mm)`, the largest trial count of a row
and the largest tuple length in the rows and balls. -/
def matTabsM (tp : TabParams) (P : DirectedProblem V d) (vs : List V) (n : ℕ) (q : ℚ)
    (Rb : ℕ) : TimeM ((ℕ × ℕ) × StoredRows V d) := do
  let Ls ← KEnum.lettersQM d
  let os ← mapL (fun v => pure (some v)) vs
  let opts ← catM [[none], os]
  let rows ← flatMapL (fun p => flatMapL (fun c => mapL (fun ℓ =>
    MSATab.tabRowM tp P n q p c ℓ) Ls) vs) opts
  let balls ← flatMapL (fun p => mapL (fun c => MSATab.ballLM P Rb p c) vs) opts
  let kT ← foldlL (fun a row => do
    let l ← lengthL row
    maxNM a l) 0 rows
  let mR ← foldlL (fun a row => do
    let b ← foldlL (fun a' L => do
      let l ← maxLenM L
      maxNM a' l) 0 row
    maxNM a b) 0 rows
  let mB ← maxLenM balls
  let mm ← maxNM mR mB
  pure ((kT, mm), ⟨Ls, opts, rows, balls⟩)

/-- **The declared key price** (C7): `(n + 2) + 3·gT + (kJ + 1)(mm + 1)(ceT + 1)` with
`gT = (n+1)²(d+2)²`, `ceT = 3 gT + 1`, `kJ = 2 kT + 1` (`n = |V|`). -/
def ceKM (d n kT mm : ℕ) : TimeM ℕ := do
  let n1 ← addN n 1
  let d2 ← addN d 2
  let a ← mulN n1 n1
  let b ← mulN d2 d2
  let g ← mulN a b
  let g3 ← mulN 3 g
  let cT ← addN g3 1
  let cT1 ← addN cT 1
  let k2 ← mulN 2 kT
  let kJ ← addN k2 1
  let kJ1 ← addN kJ 1
  let mm1 ← addN mm 1
  let e1 ← mulN kJ1 mm1
  let e2 ← mulN e1 cT1
  let n2 ← addN n 2
  let f1 ← addN n2 g3
  addN f1 e2

open private ballLM_val from CritFPTAS.MSATabN_tabRowM_val

/-- Each block has stride k. The first matching key suffices, including for repeated keys. -/
private theorem flatIndex {α β : Type} [BEq α] [LawfulBEq α] (xs : List α) (f : α → List β)
    (x : α) (k i : ℕ) (len : ∀ y, (f y).length = k) (hi : i < k) (hx : x ∈ xs) :
    (xs.flatMap f)[xs.idxOf x * k + i]? = (f x)[i]? := by
  induction xs with
  | nil => simp at hx
  | cons a xs ih =>
    rw [List.flatMap_cons]
    rcases eq_or_ne a x with ha | ha
    · rw [List.idxOf_cons_eq _ ha, Nat.zero_mul, Nat.zero_add,
        List.getElem?_append_left (by rw [len]; exact hi), ha]
    · rw [List.idxOf_cons_ne _ ha, Nat.succ_mul,
        List.getElem?_append_right (by rw [len]; omega), len,
        show xs.idxOf x * k + k + i - k = xs.idxOf x * k + i by omega]
      exact ih ((List.mem_cons.mp hx).resolve_left (Ne.symm ha))

/-- The kernel context read selects this row. The subsequent readF selects its trial. -/
def StoredRows.row (a : StoredRows V d) (vs : List V) (p : Option V) (c : V)
    (ℓ : Letter d) : List (List (List V)) :=
  a.rows.getD (a.opts.idxOf p * (vs.length * a.letters.length) +
    (vs.idxOf c * a.letters.length + a.letters.idxOf ℓ)) []

def StoredRows.ball (a : StoredRows V d) (vs : List V) (p : Option V) (c : V) : List V :=
  a.balls.getD (a.opts.idxOf p * vs.length + vs.idxOf c) []

/-- Constant-size metadata. The law and support specifications are delayed, never executed
by the fixed mirror. CITN-M uses the separate paid law and row arguments. -/
def tableHeader (tp : TabParams) (P : DirectedProblem V d) (n : ℕ) (q : ℚ) :
    PublicTable V d where
  k := 13 + (12 + nL d * 12 + 1 + 1)
  supp i j p c ℓ := (MSATab.tabQ tp V P 0 n q 0).tab.supp i j p c ℓ
  law i j p c ℓ T := (MSATab.tabQ tp V P 0 n q 0).tab.law i j p c ℓ T
  law_nonneg := (MSATab.tabQ tp V P 0 n q 0).tab.law_nonneg
  law_supp := (MSATab.tabQ tp V P 0 n q 0).tab.law_supp
  law_sum := (MSATab.tabQ tp V P 0 n q 0).tab.law_sum

theorem tableHeader_eq (tp : TabParams) (P : DirectedProblem V d) (n : ℕ) (q : ℚ) :
    tableHeader tp P n q = (MSATab.tabQ tp V P 0 n q 0).tab := rfl

def StoredOK (tp : TabParams) (P : DirectedProblem V d) (vs : List V) (n : ℕ)
    (q : ℚ) (Rb : ℕ) (a : StoredRows V d) : Prop :=
  (∀ i j p c ℓ, (a.row vs p c ℓ).getD i.val [] = (MSATab.tabQ tp V P 0 n q 0).enum.L i j p c ℓ) ∧
  (∀ p c, a.ball vs p c = ContactAsm.ballL P Rb p c)

set_option maxHeartbeats 1200000 in
theorem storedOK_val (tp : TabParams) (P : DirectedProblem V d) (vs : List V)
    (cover : ∀ v, v ∈ vs) (n : ℕ) (q : ℚ) (Rb : ℕ) :
    StoredOK tp P vs n q Rb (matTabsM tp P vs n q Rb).val.2 := by
  let opts := none :: vs.map some
  have hop (p : Option V) : p ∈ opts := by cases p <;> simp [opts, cover]
  have pos (c : V) : vs.idxOf c < vs.length := List.idxOf_lt_length_of_mem (cover c)
  have hos : (catM [[(none : Option V)], vs.map some]).val = opts := by
    simp [opts, catM, CriticalCounting.Walks.Cost.flatMapL_val, mapL_val]
  simp only [StoredOK, StoredRows.row, StoredRows.ball, matTabsM, val_bind, val_pure,
    CriticalCounting.Walks.Cost.flatMapL_val, hos, mapL_val, lettersQM_val,
    List.getD_eq_getElem?_getD]
  constructor
  · intro i j p c ℓ
    have hℓ := List.idxOf_lt_length_of_mem (mem_lettersQ d ℓ)
    have hi : vs.idxOf c * (lettersQ d).length + (lettersQ d).idxOf ℓ < vs.length * (lettersQ d).length := by
      have h := Nat.mul_le_mul_right (lettersQ d).length (pos c)
      rw [Nat.succ_mul] at h
      exact lt_of_lt_of_le (Nat.add_lt_add_left hℓ _) h
    rw [flatIndex opts (fun a => vs.flatMap (fun b => (lettersQ d).map (fun e =>
          (MSATab.tabRowM tp P n q a b e).val))) p (vs.length * (lettersQ d).length) _ (by
        intro a
        simp [List.length_flatMap, Function.comp_def, List.map_const', List.sum_replicate]) hi (hop p),
      flatIndex vs (fun b => (lettersQ d).map (fun e => (MSATab.tabRowM tp P n q p b e).val)) c (lettersQ d).length _ (fun _ => List.length_map _) hℓ (cover c),
      List.getElem?_map, List.getElem?_idxOf (mem_lettersQ d ℓ)]
    simp only [Option.map_some, Option.getD_some, MSATab.tabRowM_val_proof tp V P 0 n q j,
      List.getElem?_ofFn, dif_pos (show i.val < (MSATab.tabQ tp V P 0 n q j).tab.k from i.isLt)]
    all_goals rfl
  · intro p c
    rw [flatIndex opts (fun a => vs.map (fun b => (MSATab.ballLM P Rb a b).val)) p vs.length _ (fun _ => List.length_map _) (pos c) (hop p),
      List.getElem?_map, List.getElem?_idxOf (cover c)]
    simp only [Option.map_some, Option.getD_some, ballLM_val]

/-- A runtime table has a fixed arity and a support pointer for each trial. The proof
identifies the two delayed specification fields. -/
def storedEnum (tp : TabParams) (P : DirectedProblem V d) (vs : List V) (n : ℕ) (q : ℚ)
    (Rb : ℕ) (a : StoredRows V d) (h : StoredOK tp P vs n q Rb a)
    (header : PublicTable V d) (he : header = tableHeader tp P n q) :
    SuppEnum header where
  L i _ p c ℓ := (a.row vs p c ℓ).getD i.val []
  mem_iff i j p c ℓ T := by
    subst header
    rw [h.1 i j p c ℓ]
    exact (MSATab.tabQ tp V P 0 n q 0).enum.mem_iff i j p c ℓ T

theorem storedEnum_eq (tp : TabParams) (P : DirectedProblem V d) (vs : List V) (n : ℕ) (q : ℚ)
    (Rb : ℕ) (a : StoredRows V d) (h : StoredOK tp P vs n q Rb a) :
    storedEnum tp P vs n q Rb a h (tableHeader tp P n q) rfl =
      (MSATab.tabQ tp V P 0 n q 0).enum := by
  unfold storedEnum
  congr 1
  funext i j p c ℓ
  exact h.1 i j p c ℓ

/-- The ball header, its deterministic law and its enumerator share the same pointer. -/
def storedBalls (f : Option V → V → List V) : MSA.TabE V d :=
  ⟨{ k := 1
     supp := fun _ _ p c _ => {f p c}
     law := fun _ _ p c _ T => if T = f p c then 1 else 0
     law_nonneg := by intro i t p c ℓ T; split_ifs <;> norm_num
     law_supp := by
       intro i t p c ℓ T hT
       simp only [Finset.mem_singleton] at hT
       simp [hT]
     law_sum := by intro i t p c ℓ; simp },
    ⟨fun _ _ p c _ => [f p c], fun _ _ _ _ _ _ => by simp⟩⟩

def ballRows (tp : TabParams) (P : DirectedProblem V d) (vs : List V) (n : ℕ) (q : ℚ)
    (Rb : ℕ) (a : StoredRows V d) (_h : StoredOK tp P vs n q Rb a) : MSA.TabE V d :=
  storedBalls (a.ball vs)

theorem storedBalls_eq (tp : TabParams) (P : DirectedProblem V d) (vs : List V) (n : ℕ) (q : ℚ)
    (Rb : ℕ) (a : StoredRows V d) (h : StoredOK tp P vs n q Rb a) :
    ballRows tp P vs n q Rb a h = ⟨ContactAsm.ballReadQ P Rb, ContactAsm.seBall P Rb⟩ := by
  unfold ballRows
  rw [show a.ball vs = ContactAsm.ballL P Rb by funext p c; exact h.2 p c]
  rfl

/-- The finite local data and the constructor of delayed specifications are fixed before x.
No vertex data, row, input size or precision result is available at preparation time. -/
structure Prepared (K : MSAConsts d) where
  lc : LocC d K.r
  header : ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d)
    (n : ℕ) (q : ℚ), {t : PublicTable V d // t = tableHeader K.tp P n q}

def prepare (K : MSAConsts d) : Prepared K :=
  ⟨locC K.tab, fun _ _ _ P n q => ⟨tableHeader K.tp P n q, rfl⟩⟩

end Tables

/-! ## 4. The run -/

section Run

variable {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}

/-- **Mirror of `linPairE (contactQE hd tab p) lmoPerc`** (one contact call per level, both
components through `LOPerc.lmoPercM` at the key price `ceK`). -/
def linPairM (p : Prec) (n ceK : ℕ) {rt : ℕ} (KC : LocC d rt) (hd : 2 ≤ d) (sCard : ℕ)
    (P : DirectedProblem V d) (tabs : ℕ → PublicTable V d) (sEs : (t : ℕ) → SuppEnum (tabs t))
    (lawT : ℕ → Option V → V → Letter d → List V → TimeM ℚ) {Lv : ℕ} (x : LPair V d Lv)
    (η : ℚ)
    (balls : MSA.TabE V d := MSA.TabE.mk (ContactAsm.ballReadQ P (rt + 2)) (ContactAsm.seBall P (rt + 2))) : TimeM (LPair V d Lv) := do
  let lin ← tabF (fun t : Fin Lv => do
    let oo ← contactQEM p n ceK KC hd sCard P tabs sEs lawT x t.val η balls
    let m1 ← LOPerc.lmoPercM ceK V oo.1 t.val η
    let m2 ← LOPerc.lmoPercM ceK V oo.2 t.val η
    pure (m1, m2))
  let a ← tabF (fun t => do
    let pr ← readF lin t
    pure pr.1)
  let b ← tabF (fun t => do
    let pr ← readF lin t
    pure pr.2)
  pure (a, b)

/-- **Mirror of `compressPairE (compressQS p)`** (COMPRESS-M per level). -/
def compressPairM (p : Prec) (n ceK : ℕ) (P : DirectedProblem V d)
    (tabs : ℕ → PublicTable V d) (sEs : (t : ℕ) → SuppEnum (tabs t))
    (lawT : ℕ → Option V → V → Letter d → List V → TimeM ℚ) {Lv : ℕ} (m : LPair V d Lv)
    (η : ℚ) : TimeM (LPair V d Lv) := do
  let a ← tabF (fun t : Fin Lv => do
    let mt ← readF m.1 t
    compressQSM p n ceK P (tabs t.val) (sEs t.val) lawT t.val mt η)
  let b ← tabF (fun t : Fin Lv => do
    let mt ← readF m.2 t
    compressQSM p n ceK P (tabs t.val) (sEs t.val) lawT t.val mt η)
  pure (a, b)

/-- **Mirror of `repStepE`.** -/
def repStepM (p : Prec) (n ceK : ℕ) {rt : ℕ} (KC : LocC d rt) (hd : 2 ≤ d) (sCard : ℕ)
    (P : DirectedProblem V d) (tabs : ℕ → PublicTable V d) (sEs : (t : ℕ) → SuppEnum (tabs t))
    (lawT : ℕ → Option V → V → Letter d → List V → TimeM ℚ) {Lv : ℕ} (R γ ηL ηC : ℚ)
    (x : LPair V d Lv)
    (balls : MSA.TabE V d := MSA.TabE.mk (ContactAsm.ballReadQ P (rt + 2)) (ContactAsm.seBall P (rt + 2))) : TimeM (LPair V d Lv) := do
  let sx ← scalePairM R x
  let lx ← linPairM p n ceK KC hd sCard P tabs sEs lawT sx ηL balls
  let mx ← mixPairM γ x lx
  compressPairM p n ceK P tabs sEs lawT mx ηC

/-- **Mirror of `repIterE`** (structural on the charged step count). -/
def repIterM (p : Prec) (n ceK : ℕ) {rt : ℕ} (KC : LocC d rt) (hd : 2 ≤ d) (sCard : ℕ)
    (P : DirectedProblem V d) (tabs : ℕ → PublicTable V d) (sEs : (t : ℕ) → SuppEnum (tabs t))
    (lawT : ℕ → Option V → V → Letter d → List V → TimeM ℚ) (Lv : ℕ) (R γ ηL ηC : ℚ) (steps : ℕ)
    (balls : MSA.TabE V d := MSA.TabE.mk (ContactAsm.ballReadQ P (rt + 2)) (ContactAsm.seBall P (rt + 2))) :
    TimeM (LPair V d Lv) :=
  match steps with
  | 0 => do
    let z ← tabF (fun _ : Fin Lv => pure MixRepT.zero)
    pure (z, z)
  | j + 1 => do
    let x ← repIterM p n ceK KC hd sCard P tabs sEs lawT Lv R γ ηL ηC j balls
    repStepM p n ceK KC hd sCard P tabs sEs lawT R γ ηL ηC x balls

/-- **The run at given constants** `(s, R, γ, ηL, ηC, steps)`: materialization, key price,
`steps` iterations, `R · rootVal`. -/
def runCoreM (K : MSAConsts d) (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d)
    (vs : List V) (cover : ∀ v, v ∈ vs) (n sCard : ℕ) (s R γ ηL ηC : ℚ) (steps : ℕ) (pre : Prepared K := prepare K) : TimeM ℚ := do
  let st ← certify (matTabsM K.tp P vs n s (K.r + 2))
    (P := fun z => StoredOK K.tp P vs n s (K.r + 2) z.2)
    (storedOK_val K.tp P vs cover n s (K.r + 2))
  let ceK ← ceKM d n st.val.1.1 st.val.1.2
  let hdTab := pre.header V P n s
  let it ← repIterM K.p n ceK pre.lc K.hd sCard P
    (fun _ => hdTab.val)
    (fun _ => storedEnum K.tp P vs n s (K.r + 2) st.val.2 st.property hdTab.val hdTab.property)
    (fun i q c ℓ T => MSATab.tabLawM K.tp P n s i q c ℓ T) n R γ ηL ηC steps
    (ballRows K.tp P vs n s (K.r + 2) st.val.2 st.property)
  let rv ← rootValLM it.2
  mulQ R rv

/-- **The run on a directed problem** (`vs` lists `V`, `n = |V|`, `sCard = |S|`): the constants
(`algParM`), then `runCoreM`. -/
def zhatRunM (K : MSAConsts d) (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d)
    (vs : List V) (cover : ∀ v, v ∈ vs) (n sCard : ℕ) (ε : ℚ) (pre : Prepared K := prepare K) : TimeM ℚ := do
  let pr ← algParM K.c d n ε
  runCoreM K V P vs cover n sCard pr.1 pr.2.1 pr.2.2.1 pr.2.2.2.1 pr.2.2.2.2.1 pr.2.2.2.2.2 pre

end Run

/-! ## 5. From the raw atoms -/

open MSA.FPTASInputQ

/-- Only the properties still to be checked. Adjacency and uniqueness of neighbours follow
from the certificate of the single global materialization. -/
def NbFacts (d : ℕ) (x : FPTASInput) (Tl : List (Fin x.n)) (u : Fin x.n) : Prop :=
  Tl.Nodup ∧ DegOK d x ∧ u ∈ Tl.toFinset ∧ (Tl.toFinset.filter (x.graph.Adj u)).card ≤ d

def nodupLM {n : ℕ} (l : List (Fin n)) : TimeM Bool :=
  allL (fun y => do
    let c ← countL (fun z => eqN z.val y.val) l
    eqN c 1) l

def nbOKM (d : ℕ) (x : FPTASInput) (g : MSA.PaidGraph x) (Tl : List (Fin x.n))
    (u : Fin x.n) : TimeM Bool := do
  let b ← nodupLM Tl
  let c ← MSA.degOKM d x g.val.1
  let hu ← MSA.memLM u Tl
  let nu ← readV g.val.1 u
  let nT ← filterL (fun y => MSA.memLM y Tl) nu
  let k ← lengthL nT
  let hdir ← leN k d
  pure (b && c && hu && hdir)

open MSA.N CriticalCounting.Walks.Solve CriticalCounting.Walks.Cost in
theorem nbOKM_iff (d : ℕ) (x : FPTASInput) (g : MSA.PaidGraph x) (Tl : List (Fin x.n))
    (u : Fin x.n) : (nbOKM d x g Tl u).val = true ↔ NbFacts d x Tl u := by
  have e : g = MSA.graphSpec x := Subtype.ext g.property
  subst g
  simp only [nbOKM, graphSpec_nb, val_bind, val_pure, readV_val, memLM_val, degOKM_val,
    filterL_val, lengthL, val_charge, filter_mem_length, leN_val, Bool.and_eq_true,
    nodupLM, allL_val, List.all_eq_true, countL_val, eqN_val, EngA.N.engAM_vals_cnt,
    decide_eq_true_eq, NbFacts, List.nodup_iff_count_eq_one, List.mem_toFinset, and_assoc]

/-- The root rows depend on the remaining vertex set. The other rows are already in g. -/
def rootSlotsM (x : FPTASInput) (g : MSA.PaidGraph x) (Tl : List (Fin x.n)) :
    TimeM (Fin x.n → List (Fin x.n)) :=
  tabM x.n (fun v => do
    let l ← readV g.val.1 v
    filterL (fun w => MSA.memLM w Tl) l) []

open MSA.N CriticalCounting.Walks.Solve in
theorem rootSlotsM_val (x : FPTASInput) (g : MSA.PaidGraph x) (Tl : List (Fin x.n)) :
    (rootSlotsM x g Tl).val = fun v => slotList (nblOf x) Tl.toFinset v none := by
  have e : g = MSA.graphSpec x := Subtype.ext g.property
  subst g
  simp only [rootSlotsM, graphSpec_nb, tabM_val, val_bind, readV_val, filterL_val,
    memLM_val, slotList, List.mem_toFinset]

def matrixDec (x : FPTASInput) (g : MSA.PaidGraph x) : DecidableRel x.graph.Adj :=
  fun v w => decidable_of_iff ((g.val.2 v w).1 = true) (by
    rw [g.property]
    exact decide_eq_true_iff)

def storedProblem {d : ℕ} (x : FPTASInput) (g : MSA.PaidGraph x) (Tl : List (Fin x.n))
    (u : Fin x.n) (h : NbFacts d x Tl u) (rs : Fin x.n → List (Fin x.n))
    (hrs : rs = fun v => slotList (nblOf x) Tl.toFinset v none) :
    DirectedProblem (Fin x.n) d :=
  let slots := fun (v : Fin x.n) (p : Option (Fin x.n)) (j : Fin d) =>
    (match p with | none => rs v | some w => (g.val.2 v w).2)[j.val]?
  have he : slots = fun v p j => (slotList (nblOf x) Tl.toFinset v p)[j.val]? := by
    funext v p j
    cases p <;> simp only [slots, hrs, g.property, MSA.rowsOf, slotList]
  have hs : (⟨↑Tl, h.1⟩ : Finset (Fin x.n)) = Tl.toFinset := by ext v; exact List.mem_toFinset.symm
  { G := x.graph
    decAdj := matrixDec x g
    S := ⟨↑Tl, h.1⟩
    root := u
    root_mem := by rw [hs]; exact h.2.2.1
    slots := slots
    slot_adj := by
      rw [he]
      exact (DirectedProblem.ofLists x.graph (nblOf x) (nblOf_mem x) (nblOf_nodup x)
        h.2.1 Tl.toFinset u h.2.2.1 h.2.2.2).slot_adj
    slot_inj := by
      rw [he]
      exact (DirectedProblem.ofLists x.graph (nblOf x) (nblOf_mem x) (nblOf_nodup x)
        h.2.1 Tl.toFinset u h.2.2.1 h.2.2.2).slot_inj
    slot_cover := by
      rw [hs, he]
      exact (DirectedProblem.ofLists x.graph (nblOf x) (nblOf_mem x) (nblOf_nodup x)
        h.2.1 Tl.toFinset u h.2.2.1 h.2.2.2).slot_cover }

theorem storedProblem_eq {d : ℕ} (x : FPTASInput) (g : MSA.PaidGraph x) (Tl : List (Fin x.n))
    (u : Fin x.n) (h : NbFacts d x Tl u) (rs : Fin x.n → List (Fin x.n))
    (hrs : rs = fun v => slotList (nblOf x) Tl.toFinset v none) :
    storedProblem x g Tl u h rs hrs =
      DirectedProblem.ofLists x.graph (nblOf x) (nblOf_mem x) (nblOf_nodup x)
        h.2.1 Tl.toFinset u h.2.2.1 h.2.2.2 := by
  unfold storedProblem DirectedProblem.ofLists
  dsimp only
  congr 1
  · exact Subsingleton.elim _ _
  · ext v; exact List.mem_toFinset.symm
  · funext v p j
    cases p <;> simp only [hrs, g.property, MSA.rowsOf, slotList]

/-- The Boolean certificate supplies all proof fields by erasure. -/
def zhatM {d : ℕ} (K : MSAConsts d) (x : FPTASInput) (g : MSA.PaidGraph x)
    (Tl : List (Fin x.n)) (u : Fin x.n) (ε : ℚ) (pre : Prepared K := prepare K) : TimeM ℚ :=
  Costfix.checkedM (NbFacts d x Tl u) (nbOKM d x g Tl u) (nbOKM_iff d x g Tl u)
    (fun h => do
      let sc ← lengthL Tl
      let rs ← certify (rootSlotsM x g Tl)
        (P := fun l => l = fun v => slotList (nblOf x) Tl.toFinset v none)
        (rootSlotsM_val x g Tl)
      zhatRunM K (Fin x.n) (storedProblem x g Tl u h rs.val rs.property)
        (List.finRange x.n) (List.mem_finRange) x.n sc ε pre)
    (fun _ => pure 0)

/-- **The fixed kit of the MS-A target**: TABLE-CONSTRUCT's `MSATab.tabQ` and RUN-M's `zhatM`. -/
def kitQ (d : ℕ) : MSA.MSAKit d :=
  ⟨MSATab.tabQ, fun K =>
    let fixed := prepare K
    fun x g Tl u ε => zhatM K x g Tl u ε fixed⟩

end CritFPTAS.MSARun
