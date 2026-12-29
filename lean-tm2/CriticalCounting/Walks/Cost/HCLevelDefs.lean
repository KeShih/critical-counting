import CriticalCounting.Walks.Cost.HCLevelBase
import CriticalCounting.Walks.Cost.HCSampleTime

/-!
# Walks/Cost/HCLevelDefs: the `TimeM` mirror of one level step (fit, check, acceptance)

Paper: *Critical Ising and hard-core counting by compressing walks* (December 2026), §3.1 and
§3.3 (quoted in `Walks/HardCore/AlgLevel.lean`):

> On each history of `ν_t` apply `F` to the pulls of `Ŷ_{t+1}` and round within `τ` to obtain
> `r_t`. … With `K` the matrix in (3.6) on the sample and `W` its positive diagonal weight matrix,
> solve `(K + 2^{-2h} W^{-1}) b = r_t`. … compute `σ² = min_{c'} {…}` (3.10) … This is one more
> positive definite linear solve. … Accept the trial if at every check (3.11).

## Contents

* `levelOnF`: `Alg.levelOn` restated with plain functions instead of the `Vector` tables
  (`levelOn_eq_F`: the two are equal; the tables are only an evaluation device).
* Mirrors with value theorems: `snocM`, `pullQM` (`= Alg.pullQ`), `fitEntryM` (`= fitMat`),
  `predM` (the sample predictions `∑_{k'} K_{kk'} b_{k'}`), `lossM` (`= lossQ`),
  `exactAcceptQM` (`= exactAcceptQ`), `acceptQM` (`= acceptQ`), `coefBM` / `constBM`
  (`= coefB` / `constB`), `checkEntryM` (`= checkMat`), `checkRhsEntryM` (`= checkRhs`),
  `betaM` (`= betaOf`), `uQM`, `EQM`, `objQM` (`= objQ`), and the level step itself:
  **`lvlOnM`** (`lvlOnM_val`: `= Alg.levelOn`) and **`lvlStepM`** (`lvlStepM_val`:
  `= Alg.levelStep`), the sample being HC-cost-pre's `sampleM`.

## Cost conventions (deviations)

* Tables (`tabF`) are functions `Fin s → α`; reading entry `k` costs `k + 1` (`readF`), entry
  `(k, k')` of an `s × s` table `k s + k' + 1` (`read2`), as in `HCBase.lean`.
* **Index arithmetic** on naturals `< Nc` (the block decomposition `v ↦ (i, j, k)` of the
  unknowns of (3.10), its inverse, and the Boolean side conditions of `coefB`/`constB`/`uQ`/`EQ`
  — a bounded number of comparisons, one parity test, two divisions) is charged as one bundle
  `ixC Nc = 16 (size Nc + 4)²` (`ixM`); this dominates the operation-by-operation charges of
  `TimeM.lean` for these natural numbers.
* Negation of a rational is charged `sizeQ + 1`; the copy of a word in `Fin.snoc` costs `t + 2`;
  building the output list `List.ofFn` costs `N + 1`; the emptiness test of the sample costs `1`.
-/

set_option linter.unusedSectionVars false

namespace CriticalCounting.Walks.Cost

open CriticalCounting CriticalCounting.Ising.Cost TimeM Finset
open CriticalCounting.Walks.HardCore CriticalCounting.Walks.HardCore.Arith
open CriticalCounting.Walks.HardCore.Alg (Par Pred)

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {d : ℕ} (P : PortNumbering G d) (st : HState V d)

/-! ## `levelOn` without tables -/

/-- The check auxiliaries `β_{ijk}` read off the solution of the normal equations. -/
def betaF {N : ℕ} (J : ℕ) (βf : Fin ((d + 1) * (J * N)) → ℚ) : Fin (d + 1) → ℕ → Fin N → ℚ :=
  fun i j k => if hj : j < J then βf (finProdFinEquiv (i, finProdFinEquiv (⟨j, hj⟩, k))) else 0

/-- `Alg.levelOn` with plain functions instead of `Vector` tables. -/
def levelOnF (pp : Par) {t : ℕ} (out : List (Word d t × ℚ)) (unchanged : Bool)
    (pn : Pred d (t + 1)) : Option (Pred d t) :=
  if out.isEmpty then some [] else
  let pts : Fin out.length → Word d t := fun k => out[k].1
  let W : Fin out.length → ℚ := fun k => out[k].2
  let q : Fin out.length → Fin d → ℚ := fun k i => Alg.pullQ P st pp.h pn (pts k) i
  let r : Fin out.length → ℚ := fun k => evalF d pp.τ (q k)
  let Kh := Alg.kerMat P st pp.h pts
  let b := Solve.solve out.length (Alg.fitMat Kh W pp.h) r
  let p : Fin out.length → ℚ := fun k => ∑ k', Kh k k' * b k'
  let pr : Pred d t := List.ofFn fun k => (pts k, b k)
  if unchanged then
    (if exactAcceptQ pp.τ pp.θ (Alg.lossQ W p r) then some pr else none)
  else
    let Kl := Alg.kerMat P st pp.l pts
    let x := Alg.xOf q p
    let β := betaF (2 * pp.m + 1) (Solve.solve _ (Alg.checkMat (2 * pp.m + 1) pp.l W Kl x)
      (Alg.checkRhs (2 * pp.m + 1) pp.b0 W Kl x))
    if acceptQ d pp.m pp.τ pp.θ (Alg.objQ (2 * pp.m + 1) pp.l pp.b0 W Kl x β) then some pr
    else none

theorem betaOf_checkSolV {N : ℕ} (J l : ℕ) (b0 : ℚ) (W : Fin N → ℚ) (Kl : Fin N → Fin N → ℚ)
    (x : Fin N → Fin (d + 1) → ℚ) :
    Alg.betaOf J (Alg.checkSolV J l b0 W Kl x)
      = betaF J (Solve.solve _ (Alg.checkMat J l W Kl x) (Alg.checkRhs J b0 W Kl x)) := by
  funext i j k
  unfold Alg.betaOf betaF Alg.checkSolV
  have e1 : (fun v v' => (Alg.tab2 (Alg.checkMat J l W Kl x))[v][v'])
      = Alg.checkMat J l W Kl x := by
    funext v v'; exact Alg.tab2_get _ v v'
  have e2 : (fun v => (Alg.tab1 (Alg.checkRhs J b0 W Kl x))[v]) = Alg.checkRhs J b0 W Kl x := by
    funext v; exact Alg.tab1_get _ v
  simp only [e1, e2]
  rfl

theorem levelOn_eq_F (pp : Par) {t : ℕ} (out : List (Word d t × ℚ)) (unchanged : Bool)
    (pn : Pred d (t + 1)) :
    Alg.levelOn P st pp out unchanged pn = levelOnF P st pp out unchanged pn := by
  unfold Alg.levelOn levelOnF
  simp only [Alg.tab1_get, Alg.tab2_get, Alg.solveV_get, betaOf_checkSolV]

/-! ## Primitive helpers -/

/-- `Solve.solveM_val` for a matrix given as a function (`simp` does not see through
`Matrix`). -/
@[simp] theorem solveM_val_fn (n : ℕ) (A : Fin n → Fin n → ℚ) (y : Fin n → ℚ) :
    (Solve.solveM n A y).val = Solve.solve n A y := Solve.solveM_val n A y

/-- The bundled cost of index arithmetic on naturals `< Nc` (see the module docstring). -/
def ixC (Nc : ℕ) : ℕ := 16 * (Nat.size Nc + 4) ^ 2

/-- A value computed by index arithmetic on naturals `< Nc`. -/
def ixM {α : Type} (Nc : ℕ) (a : α) : TimeM α := charge a (ixC Nc)

@[simp] theorem ixM_val {α : Type} (Nc : ℕ) (a : α) : (ixM Nc a).val = a := rfl
@[simp] theorem ixM_time {α : Type} (Nc : ℕ) (a : α) : (ixM Nc a).time = ixC Nc := rfl

/-- Negation of a rational. -/
def negQ (a : ℚ) : TimeM ℚ := charge (-a) (sizeQ a + 1)

@[simp] theorem negQ_val (a : ℚ) : (negQ a).val = -a := rfl

/-- Access to entry `(i, j)` of an `s × m` table. -/
def readR {α : Type} {s m : ℕ} (G : Fin s → Fin m → α) (i : Fin s) (j : Fin m) : TimeM α :=
  charge (G i j) (i.val * m + j.val + 1)

@[simp] theorem readR_val {α : Type} {s m : ℕ} (G : Fin s → Fin m → α) (i : Fin s) (j : Fin m) :
    (readR G i j).val = G i j := rfl

theorem readR_time_le {α : Type} {s m : ℕ} (G : Fin s → Fin m → α) (i : Fin s) (j : Fin m) :
    (readR G i j).time ≤ s * m := by
  show i.val * m + j.val + 1 ≤ s * m
  have hi := i.isLt
  have hj := j.isLt
  have : i.val * m + m ≤ s * m := by nlinarith
  omega

/-- `if c then a else 0`: a branch on a computed Boolean. -/
def condM (c : Bool) (a : TimeM ℚ) : TimeM ℚ := if c then a else pure 0

@[simp] theorem condM_val (c : Bool) (a : TimeM ℚ) : (condM c a).val = if c then a.val else 0 := by
  cases c <;> rfl

theorem condM_time_le (c : Bool) (a : TimeM ℚ) : (condM c a).time ≤ a.time := by
  cases c <;> simp [condM]

@[simp] theorem condM_decide_val (p : Prop) [Decidable p] (a : TimeM ℚ) :
    (condM (decide p) a).val = if p then a.val else 0 := by
  by_cases h : p <;> simp [condM, h]

/-- `if c then 0 else a`: a branch on a computed Boolean. -/
def zeroIfM (c : Bool) (a : TimeM ℚ) : TimeM ℚ := if c then pure 0 else a

@[simp] theorem zeroIfM_decide_val (p : Prop) [Decidable p] (a : TimeM ℚ) :
    (zeroIfM (decide p) a).val = if p then 0 else a.val := by
  by_cases h : p <;> simp [zeroIfM, h]

theorem zeroIfM_time_le (c : Bool) (a : TimeM ℚ) : (zeroIfM c a).time ≤ a.time := by
  cases c <;> simp [zeroIfM]

/-- `Fin.snoc` (a copy of the word). -/
def snocM {t : ℕ} (w : Word d t) (i : Fin d) : TimeM (Word d (t + 1)) :=
  charge (Fin.snoc w i) (t + 2)

theorem sum_range_eq_list' (J : ℕ) (f : ℕ → ℚ) :
    ∑ j ∈ range J, f j = ((List.range J).map f).sum := by
  rw [Finset.sum, Finset.range_val, Multiset.range, Multiset.map_coe, Multiset.sum_coe]

/-! ## Pulls, fit system, predictions, loss, acceptance tests -/

/-- The pull of the depth-`(t+1)` predictor through slot `i` (`Alg.pullQ`). -/
def pullQM (h : ℕ) {t : ℕ} (pn : Pred d (t + 1)) (w : Word d t) (i : Fin d) : TimeM ℚ := do
  let w' ← snocM w i
  let o ← runCM P st (t + 1) w'
  match o with
  | some _ => predValM P st h pn w'
  | none => pure 0

theorem pullQM_val (h : ℕ) {t : ℕ} (pn : Pred d (t + 1)) (w : Word d t) (i : Fin d) :
    (pullQM P st h pn w i).val = Alg.pullQ P st h pn w i := by
  unfold pullQM Alg.pullQ
  simp only [val_bind', snocM, val_charge, runCM_val]
  rcases Sample.runC P st (t + 1) (Fin.snoc w i) with _ | s
  · rfl
  · simp only [Option.isSome_some, if_true]
    exact predValM_val P st h pn _

/-- An entry of the fit system `K + 2^{-2h} W^{-1}` (`c2h = 2^{-2h}`). -/
def fitEntryM {N : ℕ} (Kh : Fin N → Fin N → ℚ) (W : Fin N → ℚ) (c2h : ℚ) (k k' : Fin N) :
    TimeM ℚ := do
  let a ← read2 Kh k k'
  let e ← charge (decide (k = k')) (Nat.size N + Nat.size N + 1)
  let z ← condM e (do let w ← readF W k; divQ c2h w)
  addQ a z

theorem fitEntryM_val {N : ℕ} (Kh : Fin N → Fin N → ℚ) (W : Fin N → ℚ) (h : ℕ) (k k' : Fin N) :
    (fitEntryM Kh W ((2⁻¹ : ℚ) ^ (2 * h)) k k').val = Alg.fitMat Kh W h k k' := by
  unfold fitEntryM Alg.fitMat
  simp only [val_bind', read2_val, val_charge, addQ_v, condM_val, readF, divQ_v,
    decide_eq_true_eq]

/-- The sample prediction `∑_{k'} K_{kk'} b_{k'}` at sample point `k`. -/
def predM {N : ℕ} (Kh : Fin N → Fin N → ℚ) (b : Fin N → ℚ) (k : Fin N) : TimeM ℚ :=
  sumF fun k' => do
    let a ← read2 Kh k k'
    let c ← readF b k'
    mulQ a c

theorem predM_val {N : ℕ} (Kh : Fin N → Fin N → ℚ) (b : Fin N → ℚ) (k : Fin N) :
    (predM Kh b k).val = ∑ k', Kh k k' * b k' := by
  simp only [predM, sumF_val, val_bind', read2_val, readF, val_charge, mulQ_v]

/-- The squared loss `∑_k W_k (p_k − r_k)²` (`Alg.lossQ`). -/
def lossM {N : ℕ} (W p r : Fin N → ℚ) : TimeM ℚ :=
  sumF fun k => do
    let w ← readF W k
    let a ← readF p k
    let c ← readF r k
    let e ← subQ a c
    let e2 ← mulQ e e
    mulQ w e2

theorem lossM_val {N : ℕ} (W p r : Fin N → ℚ) : (lossM W p r).val = Alg.lossQ W p r := by
  simp only [lossM, sumF_val, val_bind', readF, val_charge, subQ_v, mulQ_v, Alg.lossQ, sq]

/-- The exact-sample test (`exactAcceptQ`). -/
def exactAcceptQM (τ θ loss : ℚ) : TimeM Bool := do
  let c1 ← hc_leQ τ θ
  let s ← subQ θ τ
  let s2 ← mulQ s s
  let c2 ← hc_leQ loss s2
  pure (c1 && c2)

theorem exactAcceptQM_val (τ θ loss : ℚ) : (exactAcceptQM τ θ loss).val = exactAcceptQ τ θ loss := by
  simp only [exactAcceptQM, val_bind', leQ_v, subQ_v, mulQ_v, pure_v, exactAcceptQ, sq]

/-- The test (3.11) (`acceptQ`). -/
def acceptQM (d m : ℕ) (τ θ σsq : ℚ) : TimeM Bool := do
  let a ← castQ (2 * (d + 1))
  let aτ ← mulQ a τ
  let num ← subQ θ aτ
  let c ← charge (10 * (d + 1) * (2 * m + 1) ^ 2)
    (4 * (Nat.size (10 * (d + 1) * (2 * m + 1) ^ 2) + 1) ^ 2)
  let cq ← castQ c
  let quo ← divQ num cq
  let L ← subQ quo τ
  let c1 ← hc_leQ 0 L
  let L2 ← mulQ L L
  let c2 ← hc_leQ σsq L2
  pure (c1 && c2)

theorem acceptQM_val (d m : ℕ) (τ θ σsq : ℚ) : (acceptQM d m τ θ σsq).val = acceptQ d m τ θ σsq := by
  simp only [acceptQM, val_bind', castQ_v, mulQ_v, subQ_v, val_charge, divQ_v, leQ_v, pure_v,
    acceptQ]
  have e : ((θ - ((2 * (d + 1) : ℕ) : ℚ) * τ) / ((10 * (d + 1) * (2 * m + 1) ^ 2 : ℕ) : ℚ) - τ)
      = sigmaLimQ d m τ θ := by
    unfold sigmaLimQ; push_cast; ring
  rw [e, sq]

/-! ## The check system (3.10) -/

section Check

variable {N : ℕ}

/-- `coefB J x i j i' j'` (only `x i` is used). -/
def coefBM (J Nc : ℕ) (xi : ℚ) (i : Fin (d + 1)) (j : ℕ) (i' : Fin (d + 1)) (j' : ℕ) :
    TimeM ℚ := do
  let c ← ixM Nc (decide (i' = i ∧ j' = j ∧ ¬(j = 0 ∧ (i : ℕ) = 0)),
    decide (i' = i ∧ j' = j + 1 ∧ j + 1 < J),
    decide ((i : ℕ) < d ∧ Even j ∧ (i' : ℕ) = (i : ℕ) + 1 ∧ j' = 0))
  let b ← condM c.2.1 (do let jq ← castQ (j + 1); let z ← divQ xi jq; negQ z)
  let s ← addQ (if c.1 then 1 else 0) b
  addQ s (if c.2.2 then -1 else 0)

theorem coefBM_val (J Nc : ℕ) (x : Fin (d + 1) → ℚ) (i : Fin (d + 1)) (j : ℕ) (i' : Fin (d + 1))
    (j' : ℕ) : (coefBM J Nc (x i) i j i' j').val = Alg.coefB J x i j i' j' := by
  unfold coefBM Alg.coefB
  simp only [val_bind', ixM_val, addQ_v, condM_val, castQ_v, divQ_v, negQ_val, decide_eq_true_eq]
  push_cast
  rfl

/-- `constB J b₀ x i j` (only `x i` is used). -/
def constBM (J Nc : ℕ) (b0 xi : ℚ) (i : Fin (d + 1)) (j : ℕ) : TimeM ℚ := do
  let c ← ixM Nc (decide (j = 0 ∧ (i : ℕ) = 0), decide (j + 1 = J ∧ i = Fin.last d),
    decide ((i : ℕ) < d), decide (Even j))
  let b ← condM c.2.1 (do let jq ← castQ (j + 1); let z ← divQ xi jq; negQ z)
  let s ← addQ (if c.1 then b0 else 0) b
  subQ s (if c.2.2.1 then 0 else if c.2.2.2 then 0 else 1)

theorem constBM_val (J Nc : ℕ) (b0 : ℚ) (x : Fin (d + 1) → ℚ) (i : Fin (d + 1)) (j : ℕ) :
    (constBM J Nc b0 (x i) i j).val = Alg.constB J b0 x i j := by
  unfold constBM Alg.constB
  simp only [val_bind', ixM_val, addQ_v, subQ_v, condM_val, castQ_v, divQ_v, negQ_val,
    decide_eq_true_eq]
  push_cast
  rfl

/-- The block decomposition `v ↦ (i, j, k)` of an unknown of (3.10). -/
def blkM (J : ℕ) (v : Fin ((d + 1) * (J * N))) : TimeM (Fin (d + 1) × Fin J × Fin N) :=
  ixM ((d + 1) * (J * N)) (Alg.blkI v, Alg.blkJ v, Alg.blkK v)

/-- One summand `W_k X_{kijv} X_{kijv'}` of an entry of the matrix of (3.10). -/
def checkTermM (J : ℕ) (W : Fin N → ℚ) (Kl : Fin N → Fin N → ℚ) (x : Fin N → Fin (d + 1) → ℚ)
    (bv bv' : Fin (d + 1) × Fin J × Fin N) (k : Fin N) (i : Fin (d + 1)) (j : Fin J) :
    TimeM ℚ := do
  let w ← readF W k
  let xi ← readR x k i
  let cb ← coefBM J ((d + 1) * (J * N)) xi i j bv.1 bv.2.1
  let kk ← read2 Kl k bv.2.2
  let X ← mulQ cb kk
  let cb' ← coefBM J ((d + 1) * (J * N)) xi i j bv'.1 bv'.2.1
  let kk' ← read2 Kl k bv'.2.2
  let X' ← mulQ cb' kk'
  let XX ← mulQ X X'
  mulQ w XX

/-- An entry of the matrix of the normal equations of (3.10) (`c2l = 2^{-2l}`). -/
def checkEntryM (J : ℕ) (W : Fin N → ℚ) (Kl : Fin N → Fin N → ℚ)
    (x : Fin N → Fin (d + 1) → ℚ) (c2l : ℚ) (v v' : Fin ((d + 1) * (J * N))) : TimeM ℚ := do
  let bv ← blkM J v
  let bv' ← blkM J v'
  let S ← sumF fun k : Fin N => sumF fun i : Fin (d + 1) => sumF fun j : Fin J =>
    checkTermM J W Kl x bv bv' k i j
  let c ← ixM ((d + 1) * (J * N)) (decide (Alg.blkI v = Alg.blkI v' ∧
    Alg.blkJ v = Alg.blkJ v' ∧ ¬((Alg.blkJ v : ℕ) = 0 ∧ (Alg.blkI v : ℕ) = 0)))
  let kv ← condM c (read2 Kl bv.2.2 bv'.2.2)
  let pen ← mulQ c2l kv
  addQ S pen

theorem checkEntryM_val (J l : ℕ) (W : Fin N → ℚ) (Kl : Fin N → Fin N → ℚ)
    (x : Fin N → Fin (d + 1) → ℚ) (v v' : Fin ((d + 1) * (J * N))) :
    (checkEntryM J W Kl x ((2⁻¹ : ℚ) ^ (2 * l)) v v').val = Alg.checkMat J l W Kl x v v' := by
  unfold checkEntryM Alg.checkMat checkTermM blkM
  simp only [val_bind', ixM_val, sumF_val, readF, readR_val, read2_val, val_charge, mulQ_v,
    addQ_v, coefBM_val, Alg.checkX, condM_decide_val]

/-- One summand `W_k constB X_{kijv}` of the right-hand side of (3.10). -/
def checkRhsTermM (J : ℕ) (b0 : ℚ) (W : Fin N → ℚ) (Kl : Fin N → Fin N → ℚ)
    (x : Fin N → Fin (d + 1) → ℚ) (bv : Fin (d + 1) × Fin J × Fin N) (k : Fin N)
    (i : Fin (d + 1)) (j : Fin J) : TimeM ℚ := do
  let w ← readF W k
  let xi ← readR x k i
  let cb ← constBM J ((d + 1) * (J * N)) b0 xi i j
  let cx ← coefBM J ((d + 1) * (J * N)) xi i j bv.1 bv.2.1
  let kk ← read2 Kl k bv.2.2
  let X ← mulQ cx kk
  let CX ← mulQ cb X
  mulQ w CX

/-- An entry of the right-hand side of the normal equations of (3.10). -/
def checkRhsEntryM (J : ℕ) (b0 : ℚ) (W : Fin N → ℚ) (Kl : Fin N → Fin N → ℚ)
    (x : Fin N → Fin (d + 1) → ℚ) (v : Fin ((d + 1) * (J * N))) : TimeM ℚ := do
  let bv ← blkM J v
  let S ← sumF fun k : Fin N => sumF fun i : Fin (d + 1) => sumF fun j : Fin J =>
    checkRhsTermM J b0 W Kl x bv k i j
  negQ S

theorem checkRhsEntryM_val (J : ℕ) (b0 : ℚ) (W : Fin N → ℚ) (Kl : Fin N → Fin N → ℚ)
    (x : Fin N → Fin (d + 1) → ℚ) (v : Fin ((d + 1) * (J * N))) :
    (checkRhsEntryM J b0 W Kl x v).val = Alg.checkRhs J b0 W Kl x v := by
  unfold checkRhsEntryM Alg.checkRhs checkRhsTermM blkM
  simp only [val_bind', ixM_val, sumF_val, readF, readR_val, read2_val, val_charge, mulQ_v,
    negQ_val, coefBM_val, constBM_val, Alg.checkX]

/-- Reading `β_{ijk}` from the flattened solution. -/
def betaM (J : ℕ) (βf : Fin ((d + 1) * (J * N)) → ℚ) (i : Fin (d + 1)) (j : ℕ) (k : Fin N) :
    TimeM ℚ :=
  if hj : j < J then do
    let v ← ixM ((d + 1) * (J * N)) (finProdFinEquiv (i, finProdFinEquiv (⟨j, hj⟩, k)))
    readF βf v
  else ixM ((d + 1) * (J * N)) 0

theorem betaM_val (J : ℕ) (βf : Fin ((d + 1) * (J * N)) → ℚ) (i : Fin (d + 1)) (j : ℕ)
    (k : Fin N) : (betaM J βf i j k).val = betaF J βf i j k := by
  unfold betaM betaF
  split_ifs <;> rfl

/-- `u_{i,j}` at sample point `k` (`Alg.uQ` with `β = betaF J βf`). -/
def uQM (J : ℕ) (b0 : ℚ) (Kl : Fin N → Fin N → ℚ) (βf : Fin ((d + 1) * (J * N)) → ℚ)
    (k : Fin N) (i : Fin (d + 1)) (j : ℕ) : TimeM ℚ := do
  let c ← ixM ((d + 1) * (J * N)) (decide (j = 0), decide ((i : ℕ) = 0), decide (j = J),
    decide (i = Fin.last d))
  if c.1 then
    (if c.2.1 then pure b0 else sumF fun k' => do
      let bb ← betaM J βf i 0 k'
      let kk ← read2 Kl k k'
      mulQ bb kk)
  else if c.2.2.1 then pure (if c.2.2.2 then 1 else 0)
  else sumF fun k' => do
    let bb ← betaM J βf i j k'
    let kk ← read2 Kl k k'
    mulQ bb kk

theorem uQM_val (J : ℕ) (b0 : ℚ) (Kl : Fin N → Fin N → ℚ) (βf : Fin ((d + 1) * (J * N)) → ℚ)
    (k : Fin N) (i : Fin (d + 1)) (j : ℕ) :
    (uQM J b0 Kl βf k i j).val = Alg.uQ J b0 Kl (betaF J βf) k i j := by
  unfold uQM Alg.uQ
  simp only [val_bind', ixM_val, decide_eq_true_eq]
  split_ifs <;> simp only [pure_v, sumF_val, val_bind', betaM_val, read2_val, mulQ_v]

/-- The last term of `E_{i,j}` (given the two Boolean side conditions `i < d`, `Even j`). -/
def eqTailM (J : ℕ) (b0 : ℚ) (Kl : Fin N → Fin N → ℚ) (βf : Fin ((d + 1) * (J * N)) → ℚ)
    (k : Fin N) (i : Fin (d + 1)) (c : Bool × Bool) : TimeM ℚ :=
  if c.1 then
    (if c.2 then
      (if h : (i : ℕ) + 1 < d + 1 then uQM J b0 Kl βf k ⟨(i : ℕ) + 1, h⟩ 0 else pure 0)
    else pure 0)
  else pure (if c.2 then 0 else 1)

theorem eqTailM_val (J : ℕ) (b0 : ℚ) (Kl : Fin N → Fin N → ℚ) (βf : Fin ((d + 1) * (J * N)) → ℚ)
    (k : Fin N) (i : Fin (d + 1)) (j : ℕ) :
    (eqTailM J b0 Kl βf k i (decide ((i : ℕ) < d), decide (Even j))).val =
      if (i : ℕ) < d then
        (if Even j then (if h : (i : ℕ) + 1 < d + 1 then
          Alg.uQ J b0 Kl (betaF J βf) k ⟨(i : ℕ) + 1, h⟩ 0 else 0) else 0)
      else (if Even j then 0 else 1) := by
  unfold eqTailM
  simp only [decide_eq_true_eq]
  split_ifs <;> simp only [pure_v, uQM_val]

/-- The residual `E_{i,j}` at sample point `k` (`Alg.EQ`, with `xi = x k i`). -/
def EQM (J : ℕ) (b0 : ℚ) (Kl : Fin N → Fin N → ℚ) (βf : Fin ((d + 1) * (J * N)) → ℚ)
    (xi : ℚ) (k : Fin N) (i : Fin (d + 1)) (j : ℕ) : TimeM ℚ := do
  let u0 ← uQM J b0 Kl βf k i j
  let u1 ← uQM J b0 Kl βf k i (j + 1)
  let jq ← castQ (j + 1)
  let a ← divQ xi jq
  let b ← mulQ a u1
  let s ← subQ u0 b
  let c ← ixM ((d + 1) * (J * N)) (decide ((i : ℕ) < d), decide (Even j))
  let e ← eqTailM J b0 Kl βf k i c
  subQ s e

theorem EQM_val (J : ℕ) (b0 : ℚ) (Kl : Fin N → Fin N → ℚ) (βf : Fin ((d + 1) * (J * N)) → ℚ)
    (x : Fin N → Fin (d + 1) → ℚ) (k : Fin N) (i : Fin (d + 1)) (j : ℕ) :
    (EQM J b0 Kl βf (x k i) k i j).val = Alg.EQ J b0 Kl x (betaF J βf) k i j := by
  unfold EQM Alg.EQ
  simp only [val_bind', uQM_val, castQ_v, divQ_v, mulQ_v, subQ_v, ixM_val, eqTailM_val]
  push_cast
  rfl

/-- The objective (3.10) at the auxiliaries `betaF J βf` (`Alg.objQ`; `c2l = 2^{-2l}`). -/
def objQM (J : ℕ) (b0 : ℚ) (W : Fin N → ℚ) (Kl : Fin N → Fin N → ℚ)
    (x : Fin N → Fin (d + 1) → ℚ) (βf : Fin ((d + 1) * (J * N)) → ℚ) (c2l : ℚ) : TimeM ℚ := do
  let A ← sumF fun i : Fin (d + 1) => sumL (fun j => sumF fun k : Fin N => do
      let w ← readF W k
      let xi ← readR x k i
      let e ← EQM J b0 Kl βf xi k i j
      let e2 ← mulQ e e
      mulQ w e2) (List.range J)
  let B ← sumF fun i : Fin (d + 1) => sumL (fun j => do
      let c ← ixM ((d + 1) * (J * N)) (decide (j = 0 ∧ (i : ℕ) = 0))
      zeroIfM c <| sumF fun k : Fin N => sumF fun k' : Fin N => do
        let b1 ← betaM J βf i j k
        let b2 ← betaM J βf i j k'
        let kk ← read2 Kl k k'
        let bb ← mulQ b1 b2
        mulQ bb kk) (List.range J)
  let pB ← mulQ c2l B
  addQ A pB

theorem objQM_val (J l : ℕ) (b0 : ℚ) (W : Fin N → ℚ) (Kl : Fin N → Fin N → ℚ)
    (x : Fin N → Fin (d + 1) → ℚ) (βf : Fin ((d + 1) * (J * N)) → ℚ) :
    (objQM J b0 W Kl x βf ((2⁻¹ : ℚ) ^ (2 * l))).val = Alg.objQ J l b0 W Kl x (betaF J βf) := by
  unfold objQM Alg.objQ
  simp only [val_bind', sumF_val, sumL_val, readF, readR_val, val_charge, EQM_val, mulQ_v, addQ_v,
    ixM_val, sum_range_eq_list', sq, zeroIfM_decide_val, betaM_val, read2_val]

end Check

/-! ## One level -/

/-- The sample table: entry `k` of the list `out` (cost `k + 1`). -/
def outTabM {t : ℕ} (out : List (Word d t × ℚ)) : TimeM (Fin out.length → Word d t × ℚ) :=
  tabF fun k : Fin out.length => charge out[k] (k.val + 1)

/-- The check stage (changed sample): the order-`l` kernel, the normal equations of (3.10) and
their solve, the objective and the test (3.11). -/
def checkStageM (pp : Par) {t : ℕ} {N : ℕ} (pts : Fin N → Word d t) (W : Fin N → ℚ)
    (x : Fin N → Fin (d + 1) → ℚ) : TimeM Bool := do
  let KlT ← tabF fun k : Fin N => tabF fun k' : Fin N => kerEntryM P st pp.l (pts k) (pts k')
  let c2l ← powQ 2⁻¹ (2 * pp.l)
  let MC ← tabF fun v : Fin ((d + 1) * ((2 * pp.m + 1) * N)) => tabF fun v' =>
    checkEntryM (2 * pp.m + 1) W KlT x c2l v v'
  let yC ← tabF fun v : Fin ((d + 1) * ((2 * pp.m + 1) * N)) =>
    checkRhsEntryM (2 * pp.m + 1) pp.b0 W KlT x v
  let βf ← Solve.solveM _ MC yC
  let σ ← objQM (2 * pp.m + 1) pp.b0 W KlT x βf c2l
  acceptQM d pp.m pp.τ pp.θ σ

theorem checkStageM_val (pp : Par) {t : ℕ} {N : ℕ} (pts : Fin N → Word d t) (W : Fin N → ℚ)
    (x : Fin N → Fin (d + 1) → ℚ) :
    (checkStageM P st pp pts W x).val =
      acceptQ d pp.m pp.τ pp.θ (Alg.objQ (2 * pp.m + 1) pp.l pp.b0 W (Alg.kerMat P st pp.l pts) x
        (betaF (2 * pp.m + 1) (Solve.solve _
          (Alg.checkMat (2 * pp.m + 1) pp.l W (Alg.kerMat P st pp.l pts) x)
          (Alg.checkRhs (2 * pp.m + 1) pp.b0 W (Alg.kerMat P st pp.l pts) x)))) := by
  unfold checkStageM
  simp only [val_bind', tabF_val, kerEntryM_val, powQ_val, acceptQM_val, solveM_val_fn]
  have eK : (fun k k' : Fin N => (Bker pp.l (Sample.agreeC P st (pts k) (pts k')) : ℚ))
      = Alg.kerMat P st pp.l pts := rfl
  rw [eK]
  have eM : (fun v v' => (checkEntryM (2 * pp.m + 1) W (Alg.kerMat P st pp.l pts) x
      ((2⁻¹ : ℚ) ^ (2 * pp.l)) v v').val)
      = Alg.checkMat (2 * pp.m + 1) pp.l W (Alg.kerMat P st pp.l pts) x := by
    funext v v'; exact checkEntryM_val _ _ _ _ _ _ _
  have ey : (fun v => (checkRhsEntryM (2 * pp.m + 1) pp.b0 W (Alg.kerMat P st pp.l pts) x v).val)
      = Alg.checkRhs (2 * pp.m + 1) pp.b0 W (Alg.kerMat P st pp.l pts) x := by
    funext v; exact checkRhsEntryM_val _ _ _ _ _ _
  rw [eM, ey, objQM_val]

/-- **One level on a given sample** (mirror of `Alg.levelOn`). -/
def lvlOnM (pp : Par) {t : ℕ} (out : List (Word d t × ℚ)) (unchanged : Bool)
    (pn : Pred d (t + 1)) : TimeM (Option (Pred d t)) := do
  let e ← charge out.isEmpty 1
  if e then pure (some []) else do
  let T ← outTabM out
  let qT ← tabF fun k : Fin out.length => tabF fun i : Fin d => pullQM P st pp.h pn (T k).1 i
  let rT ← tabF fun k : Fin out.length => evalFM d pp.τ (qT k)
  let KhT ← tabF fun k : Fin out.length => tabF fun k' : Fin out.length =>
    kerEntryM P st pp.h (T k).1 (T k').1
  let c2h ← powQ 2⁻¹ (2 * pp.h)
  let A ← tabF fun k : Fin out.length => tabF fun k' : Fin out.length =>
    fitEntryM KhT (fun k => (T k).2) c2h k k'
  let b ← Solve.solveM out.length A rT
  let pT ← tabF fun k : Fin out.length => predM KhT b k
  let pr ← charge (List.ofFn fun k => ((T k).1, b k)) (out.length + 1)
  if unchanged then do
    let L ← lossM (fun k => (T k).2) pT rT
    let ok ← exactAcceptQM pp.τ pp.θ L
    pure (if ok then some pr else none)
  else do
    let ok ← checkStageM P st pp (fun k => (T k).1) (fun k => (T k).2) (Alg.xOf qT pT)
    pure (if ok then some pr else none)

theorem lvlOnM_val (pp : Par) {t : ℕ} (out : List (Word d t × ℚ)) (unchanged : Bool)
    (pn : Pred d (t + 1)) :
    (lvlOnM P st pp out unchanged pn).val = Alg.levelOn P st pp out unchanged pn := by
  rw [levelOn_eq_F]
  unfold lvlOnM levelOnF
  simp only [val_bind', val_charge]
  by_cases h0 : out.isEmpty = true
  · simp only [h0, if_true, pure_v]
  · simp only [h0, Bool.false_eq_true, if_false]
    rcases unchanged
    · simp only [Bool.false_eq_true, if_false, outTabM, val_bind', tabF_val, val_charge,
        pullQM_val, evalFM_val, kerEntryM_val, powQ_val, solveM_val_fn, fitEntryM_val, predM_val,
        checkStageM_val, pure_v, Alg.kerMat]
      rfl
    · simp only [if_true, outTabM, val_bind', tabF_val, val_charge, pullQM_val, evalFM_val,
        kerEntryM_val, powQ_val, solveM_val_fn, fitEntryM_val, predM_val, lossM_val,
        exactAcceptQM_val, pure_v, Alg.kerMat]
      rfl

/-- **One level step** (mirror of `Alg.levelStep`): the sample `ν_t` (HC-cost-pre's `sampleM`)
and `lvlOnM` on it. -/
def lvlStepM : LevelM V d := fun st pp t pn => do
  let smp ← sampleM P st t pp.l pp.H pp.M
  lvlOnM P st pp smp.1 smp.2 pn

theorem lvlStepM_val (pp : Par) (t : ℕ) (pn : Pred d (t + 1)) :
    (lvlStepM P st pp t pn).val = Alg.levelStep P st pp t pn := by
  unfold lvlStepM Alg.levelStep
  simp only [val_bind', sampleM_val, lvlOnM_val]

end CriticalCounting.Walks.Cost
