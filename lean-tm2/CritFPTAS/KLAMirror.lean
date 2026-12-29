import CritFPTAS.KLADefs

/-!
# K-LA: TimeM mirrors and value theorems

Obligation `klakit`; design log `formalization/reports/KLA-design.md`.

Every mirror `xM` below is written in the reflectable fragment C10 of
`reports/MILESTONE-A-STATEMENT.md` §4.3: only the priced primitives of the imported
`Ising/Cost/TimeM.lean` (`addQ subQ mulQ divQ ltQ eqN castQ readF mapL sumL`), the costed routines
and table primitives of the previous project (`Walks/SolveCost.lean`: `readM readV isZeroQ tabM
multM schurM subM consM dotM solveM`; `Walks/Cost/HCBase.lean`: `findL sumF floorQ castZ eqC`;
`Walks/Cost/HCPoly.lean`: `lowerSqrtM`), structural recursion on a natural number, `if` on a
`Bool` produced by a charged comparison, and `match` on a value bound by `←`.  No `charge`, `tick`
or `TimeM.mk` appears in this file (guard G2); none of `<$>`, `Functor.map`, `<*>`, `for`,
`let mut`, `while`, `Id.run`, `partial`, `Classical`, `Nat.find`, `.toList` (guard G3).  `pure` is
applied only to constant-size constructors of atoms (`LDLRes.psd L D`, `some (L, D)`, `0`, `1`).

Value theorems (all proved here): `ldlQM_val`, `solveQM_val`, `invQM_val`, `projRankOneM_val`,
`sqrtLoM_val`, `sqrtHiM_val`, `sqrtLoRelM_val`, `sqrtHiRelM_val` (v1), `gramDefectM_val`,
`contrCertOfLDLM_val`, `shrinkRoundM_val`, `aggQM_val`, `valQM_val`, `matM_val`, `valRepQM_val`.
Time bounds: `KLANodes.lean` (statements) and `KLA.lean` (targets); the one-line time lemmas of
the old primitives used here are in `KLAPrimTime.lean` (v1, statement review P3).

## Declared prices and undercharges (review items C7)

* `matM ce` compares keys with `eqC ce` (price `ce` per key comparison, a parameter): an honest
  instantiation needs `ce ≥` the cost of comparing two keys (`O(TKey.size)` times the price of one
  vertex comparison).
* Tables are stored as functions built by `tabM` (one structural step per cell); a row of a stored
  matrix is read by `readV` at cost `i + 1`, as in `solveM`.
-/

namespace CritFPTAS.KLA

open Matrix
open CriticalCounting.Ising.Cost
open CriticalCounting.Ising.Cost.TimeM
open CriticalCounting.Walks.Solve (readM readV isZeroQ tabM multM schurM subM consM dotM solveM
  readM_val readV_val isZeroQ_val tabM_val multM_val schurM_val subM_val consM_val dotM_val
  solveM_val)
open CriticalCounting.Walks.Cost (findL findL_val sumF sumF_val floorQ castZ eqC eqC_val
  lowerSqrtM lowerSqrtM_val)

/-! ## K-LDL -/

/-- The zero vector, stored. -/
def zeroVecM (n : ℕ) : TimeM (Fin n → ℚ) := tabM n (fun _ => pure 0) 0

theorem zeroVecM_val (n : ℕ) : (zeroVecM n).val = fun _ => 0 := by
  simp [zeroVecM, tabM_val]

/-- `consL m L`, stored row by row. -/
def consLM {n : ℕ} (m : Fin n → ℚ) (L : Matrix (Fin n) (Fin n) ℚ) :
    TimeM (Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ) := do
  let z ← zeroVecM n
  let r0 ← consM 1 z
  let rows ← tabM n (fun i => do
    let mi ← readV m i
    let Li ← readV L i
    consM mi Li) (fun _ => 0)
  tabM (n + 1) (fun i => readV (Fin.cons r0 rows : Fin (n + 1) → Fin (n + 1) → ℚ) i) (fun _ => 0)

theorem consLM_val {n : ℕ} (m : Fin n → ℚ) (L : Matrix (Fin n) (Fin n) ℚ) :
    (consLM m L).val = consL m L := by
  simp only [consLM, val_bind, zeroVecM_val, consM_val, tabM_val, readV_val]
  rfl

/-- The zero-pivot witness, computed. -/
def zeroWitM {n : ℕ} (S : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ) (j : Fin n) :
    TimeM (Fin (n + 1) → ℚ) := do
  let a ← readM S 0 j.succ
  let c ← readM S j.succ j.succ
  let a2 ← addQ a a
  let q ← divQ c a2
  let nq ← subQ 0 q
  let z ← subQ nq a
  let w ← tabM n (fun i => do
    let e ← eqN i.val j.val
    if e then pure 1 else pure 0) 0
  consM z w

theorem zeroWitM_val {n : ℕ} (S : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ) (j : Fin n) :
    (zeroWitM S j).val = zeroWit S j := by
  simp only [zeroWitM, val_bind, readM_val, addQ, divQ, subQ, val_charge, tabM_val, consM_val,
    eqN_val]
  unfold zeroWit
  congr 1
  funext i
  by_cases h : (i : ℕ) = j <;> simp [h]

/-- The test "the leading row has a nonzero entry at `j + 1`". -/
def rowNzM {n : ℕ} (S : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ) (j : Fin n) : TimeM Bool := do
  let a ← readM S 0 j.succ
  let b ← isZeroQ a
  pure (!b)

theorem rowNzM_val {n : ℕ} (S : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ) (j : Fin n) :
    (rowNzM S j).val = !decide (S 0 j.succ = 0) := by
  simp [rowNzM]

/-- **TimeM mirror of `ldlQ`.** -/
def ldlQM : (n : ℕ) → Matrix (Fin n) (Fin n) ℚ → TimeM (LDLRes n)
  | 0, _ => pure (.psd 0 0)
  | n + 1, S => do
    let p ← readM S 0 0
    let ng ← ltQ p 0
    if ng then do
      let z ← zeroVecM n
      let x ← consM 1 z
      pure (.neg x)
    else do
      let zp ← isZeroQ p
      if zp then do
        let jo ← findL (rowNzM S) (List.finRange n)
        match jo with
        | some j => do
          let x ← zeroWitM S j
          pure (.neg x)
        | none => do
          let S' ← subM S
          let r ← ldlQM n S'
          match r with
          | .psd L D => do
            let z ← zeroVecM n
            let L1 ← consLM z L
            let D1 ← consM 0 D
            pure (.psd L1 D1)
          | .neg x => do
            let x1 ← consM 0 x
            pure (.neg x1)
      else do
        let m ← multM S p
        let S' ← schurM S m
        let r ← ldlQM n S'
        match r with
        | .psd L D => do
          let L1 ← consLM m L
          let D1 ← consM p D
          pure (.psd L1 D1)
        | .neg x => do
          let dt ← dotM S x
          let s ← subQ 0 dt
          let x0 ← divQ s p
          let x1 ← consM x0 x
          pure (.neg x1)

/-- **Value theorem for `ldlQM`.** -/
theorem ldlQM_val : ∀ (n : ℕ) (S : Matrix (Fin n) (Fin n) ℚ), (ldlQM n S).val = ldlQ n S
  | 0, _ => rfl
  | n + 1, S => by
    have ih := ldlQM_val n
    by_cases hneg : S 0 0 < 0
    · have h1 : (ltQ (S 0 0) 0).val = true := by simp [hneg]
      simp only [ldlQM, ldlQ, val_bind, readM_val, h1, if_true, if_pos hneg, zeroVecM_val,
        consM_val, val_pure]
    · have h1 : (ltQ (S 0 0) 0).val = false := by simp [hneg]
      by_cases hz : S 0 0 = 0
      · have h2 : (isZeroQ (S 0 0)).val = true := by simp [hz]
        have hfind : (findL (rowNzM S) (List.finRange n)).val
            = (List.finRange n).find? (fun j => !decide (S 0 j.succ = 0)) := by
          rw [findL_val]; simp only [rowNzM_val]
        simp only [ldlQM, ldlQ, val_bind, readM_val, h1, Bool.false_eq_true, if_false, if_neg hneg,
          h2, if_true, if_pos hz, hfind]
        cases (List.finRange n).find? (fun j => !decide (S 0 j.succ = 0)) with
        | none =>
          simp only [val_bind, subM_val, ih]
          cases ldlQ n (S.submatrix Fin.succ Fin.succ) with
          | psd L D => simp only [val_bind, zeroVecM_val, consLM_val, consM_val, val_pure]
          | neg x => simp only [val_bind, consM_val, val_pure]
        | some j => simp only [val_bind, zeroWitM_val, val_pure]
      · have h2 : (isZeroQ (S 0 0)).val = false := by simp [hz]
        simp only [ldlQM, ldlQ, val_bind, readM_val, h1, Bool.false_eq_true, if_false, if_neg hneg,
          h2, if_neg hz, multM_val, schurM_val, ih]
        cases ldlQ n (CriticalCounting.Walks.Solve.schur S) with
        | psd L D => simp only [val_bind, consLM_val, consM_val, val_pure]
        | neg x => simp only [val_bind, dotM_val, subQ, divQ, val_charge, consM_val, val_pure]

/-! ## Solve and inverse -/

/-- Mirror of `solveQ`: the previous project's `solveM`, verbatim. -/
def solveQM (n : ℕ) (A : Matrix (Fin n) (Fin n) ℚ) (y : Fin n → ℚ) : TimeM (Fin n → ℚ) :=
  solveM n A y

theorem solveQM_val (n : ℕ) (A : Matrix (Fin n) (Fin n) ℚ) (y : Fin n → ℚ) :
    (solveQM n A y).val = solveQ n A y :=
  solveM_val n A y

/-- The `j`-th unit vector, stored. -/
def unitQM (n : ℕ) (j : Fin n) : TimeM (Fin n → ℚ) :=
  tabM n (fun k => do
    let b ← eqN k.val j.val
    if b then pure 1 else pure 0) 0

theorem unitQM_val (n : ℕ) (j : Fin n) : (unitQM n j).val = unitQ n j := by
  simp only [unitQM, tabM_val, val_bind, eqN_val]
  funext k
  by_cases h : (k : ℕ) = j <;> simp [h, unitQ]

/-- Mirror of `invQ`: `n` solves, then a transposed copy. -/
def invQM (n : ℕ) (A : Matrix (Fin n) (Fin n) ℚ) : TimeM (Matrix (Fin n) (Fin n) ℚ) := do
  let cols ← tabM n (fun j => do
    let e ← unitQM n j
    solveQM n A e) (fun _ => 0)
  tabM n (fun i => tabM n (fun j => do
    let cj ← readV cols j
    readV cj i) 0) (fun _ => 0)

theorem invQM_val (n : ℕ) (A : Matrix (Fin n) (Fin n) ℚ) : (invQM n A).val = invQ n A := by
  simp only [invQM, val_bind, tabM_val, readV_val, unitQM_val, solveQM_val]
  rfl

/-! ## K-PROJ -/

/-- Mirror of `projRankOne`. -/
def projRankOneM {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℚ) (b : Fin n → ℚ) :
    TimeM (Matrix (Fin n) (Fin n) ℚ) := do
  let nb ← sumF (fun k => do
    let bk ← readV b k
    mulQ bk bk)
  tabM n (fun i => tabM n (fun j => do
    let q ← readM Q i j
    let bi ← readV b i
    let bj ← readV b j
    let p ← mulQ bi bj
    let t ← divQ p nb
    subQ q t) 0) (fun _ => 0)

theorem projRankOneM_val {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℚ) (b : Fin n → ℚ) :
    (projRankOneM Q b).val = projRankOne Q b := by
  simp only [projRankOneM, val_bind, sumF_val, readV_val, mulQ, val_charge, tabM_val, readM_val,
    divQ, subQ]
  rfl

/-! ## K-SQRT -/

/-- Mirror of `sqrtLo` (the old `lowerSqrtM`). -/
def sqrtLoM (x τ : ℚ) : TimeM ℚ := lowerSqrtM x τ

theorem sqrtLoM_val (x τ : ℚ) : (sqrtLoM x τ).val = sqrtLo x τ := lowerSqrtM_val x τ

/-- Mirror of `sqrtHi`. -/
def sqrtHiM (x τ : ℚ) : TimeM ℚ := do
  let a ← lowerSqrtM x τ
  addQ a τ

theorem sqrtHiM_val (x τ : ℚ) : (sqrtHiM x τ).val = sqrtHi x τ := by
  simp [sqrtHiM, addQ, sqrtHi]

/-- Mirror of `sqrtLoRel`. -/
def sqrtLoRelM (x τ : ℚ) : TimeM ℚ := do
  let h ← divQ τ 2
  let hx ← mulQ h x
  let x1 ← addQ x 1
  let tol ← divQ hx x1
  lowerSqrtM x tol

theorem sqrtLoRelM_val (x τ : ℚ) : (sqrtLoRelM x τ).val = sqrtLoRel x τ := by
  simp [sqrtLoRelM, divQ, mulQ, addQ, sqrtLoRel]

/-- Mirror of `sqrtHiRel` (v1, statement review P6). -/
def sqrtHiRelM (x τ : ℚ) : TimeM ℚ := do
  let h ← divQ τ 2
  let hx ← mulQ h x
  let x1 ← addQ x 1
  let tol ← divQ hx x1
  sqrtHiM x tol

theorem sqrtHiRelM_val (x τ : ℚ) : (sqrtHiRelM x τ).val = sqrtHiRel x τ := by
  simp only [sqrtHiRelM, val_bind, divQ, mulQ, addQ, val_charge, sqrtHiM_val, sqrtHiRel]

/-! ## K-CERT -/

/-- Mirror of `gramDefect`. -/
def gramDefectM {r : ℕ} (A : Matrix (Fin r) (Fin r) ℚ) : TimeM (Matrix (Fin r) (Fin r) ℚ) :=
  tabM r (fun i => tabM r (fun j => do
    let e ← eqN i.val j.val
    let s ← sumF (fun k => do
      let a ← readM A k i
      let b ← readM A k j
      mulQ a b)
    if e then subQ 1 s else subQ 0 s) 0) (fun _ => 0)

theorem gramDefectM_val {r : ℕ} (A : Matrix (Fin r) (Fin r) ℚ) :
    (gramDefectM A).val = gramDefect A := by
  simp only [gramDefectM, tabM_val, val_bind, eqN_val, sumF_val, readM_val, mulQ, val_charge]
  funext i j
  by_cases h : (i : ℕ) = j <;> simp [h, subQ, gramDefect]

/-- Transposed copy of a stored matrix. -/
def transposeM {r : ℕ} (L : Matrix (Fin r) (Fin r) ℚ) : TimeM (Matrix (Fin r) (Fin r) ℚ) :=
  tabM r (fun i => tabM r (fun j => readM L j i) 0) (fun _ => 0)

theorem transposeM_val {r : ℕ} (L : Matrix (Fin r) (Fin r) ℚ) : (transposeM L).val = Lᵀ := by
  simp only [transposeM, tabM_val, readM_val]
  rfl

/-- Mirror of `contrCertOfLDL`. -/
def contrCertOfLDLM {r : ℕ} (A : Matrix (Fin r) (Fin r) ℚ) :
    TimeM (Option (Matrix (Fin r) (Fin r) ℚ × (Fin r → ℚ))) := do
  let S ← gramDefectM A
  let res ← ldlQM r S
  match res with
  | .psd L D => do
    let Lt ← transposeM L
    pure (some (Lt, D))
  | .neg _ => pure none

theorem contrCertOfLDLM_val {r : ℕ} (A : Matrix (Fin r) (Fin r) ℚ) :
    (contrCertOfLDLM A).val = contrCertOfLDL A := by
  simp only [contrCertOfLDLM, val_bind, gramDefectM_val, ldlQM_val, contrCertOfLDL]
  rcases ldlQ r (gramDefect A) with ⟨L, D⟩ | x
  · simp only [val_bind, transposeM_val, val_pure]
  · rfl

/-- Mirror of `shrinkRound`. -/
def shrinkRoundM {r : ℕ} (γ : ℚ) (N : ℕ) (A : Matrix (Fin r) (Fin r) ℚ) :
    TimeM (Matrix (Fin r) (Fin r) ℚ) := do
  let g ← subQ 1 γ
  let Nq ← castQ N
  tabM r (fun i => tabM r (fun j => do
    let a ← readM A i j
    let x ← mulQ g a
    let y ← mulQ x Nq
    let z ← floorQ y
    let zq ← castZ z
    divQ zq Nq) 0) (fun _ => 0)

theorem shrinkRoundM_val {r : ℕ} (γ : ℚ) (N : ℕ) (A : Matrix (Fin r) (Fin r) ℚ) :
    (shrinkRoundM γ N A).val = shrinkRound γ N A := by
  simp only [shrinkRoundM, val_bind, subQ, castQ, val_charge, tabM_val, readM_val, mulQ, floorQ,
    castZ, divQ]
  rfl

/-! ## K-EVAL -/

section Eval

variable {V : Type} [DecidableEq V] {d : ℕ}

/-- Matrix–vector product, stored. -/
def mulVecM {w : ℕ} (A : Matrix (Fin w) (Fin w) ℚ) (x : Fin w → ℚ) : TimeM (Fin w → ℚ) :=
  tabM w (fun k => sumF (fun l => do
    let a ← readM A k l
    let b ← readV x l
    mulQ a b)) 0

theorem mulVecM_val {w : ℕ} (A : Matrix (Fin w) (Fin w) ℚ) (x : Fin w → ℚ) :
    (mulVecM A x).val = A *ᵥ x := by
  simp only [mulVecM, tabM_val, sumF_val, val_bind, readM_val, readV_val, mulQ, val_charge]
  rfl

/-- One core entry: read entry `i` of the objective, compare its key time with `j`. -/
def coreEntryM (o : ObjRepT V d) (j : ℕ) (i : Fin o.ent.length) (p q : Fin o.r) : TimeM ℚ := do
  let e ← readF o.ent.get i
  let b ← eqN e.1.1 j
  if b then readM e.2 p q else pure 0

omit [DecidableEq V] in
theorem coreEntryM_val (o : ObjRepT V d) (j : ℕ) (i : Fin o.ent.length) (p q : Fin o.r) :
    (coreEntryM o j i p q).val = coreQ o j i p q := by
  simp only [coreEntryM, val_bind, readF, val_charge, eqN_val, coreQ]
  generalize o.ent.get i = e
  by_cases h : e.1.1 = j <;> simp [h]

/-- One layer of the rational aggregate. -/
def aggStepM (o : ObjRepT V d) {w : ℕ} (A : Fin o.ent.length → Matrix (Fin w) (Fin w) ℚ)
    (j : ℕ) (X : Fin o.r → Fin w → ℚ) : TimeM (Fin o.r → Fin w → ℚ) := do
  let Y ← tabM o.ent.length (fun i => tabM o.r (fun q => do
    let Ai ← readV A i
    let Xq ← readV X q
    mulVecM Ai Xq) (fun _ => 0)) (fun _ _ => 0)
  tabM o.r (fun p => tabM w (fun k => sumF (fun i => sumF (fun q => do
    let c ← coreEntryM o j i p q
    let Yi ← readV Y i
    let Yiq ← readV Yi q
    let y ← readV Yiq k
    mulQ c y))) 0) (fun _ => 0)

/-- Mirror of `aggQ` (all of layer `t`, stored). -/
def aggQM (o : ObjRepT V d) {w : ℕ} (A : Fin o.ent.length → Matrix (Fin w) (Fin w) ℚ)
    (u : Fin w → ℚ) : ℕ → TimeM (Fin o.r → Fin w → ℚ)
  | 0 => tabM o.r (fun p => tabM w (fun k => do
      let fp ← readV o.f p
      let uk ← readV u k
      mulQ fp uk) 0) (fun _ => 0)
  | j + 1 => do
    let X ← aggQM o A u j
    aggStepM o A j X

omit [DecidableEq V] in
theorem aggQM_val (o : ObjRepT V d) {w : ℕ} (A : Fin o.ent.length → Matrix (Fin w) (Fin w) ℚ)
    (u : Fin w → ℚ) : ∀ t, (aggQM o A u t).val = aggQ o A u t
  | 0 => by
    simp only [aggQM, tabM_val, val_bind, readV_val, mulQ, val_charge]
    rfl
  | j + 1 => by
    simp only [aggQM, val_bind, aggQM_val o A u j, aggStepM, tabM_val, readV_val, mulVecM_val,
      sumF_val, coreEntryM_val, mulQ, val_charge]
    rfl

/-- Mirror of `valQ`. -/
def valQM (o : ObjRepT V d) (t : ℕ) {w : ℕ} (A : Fin o.ent.length → Matrix (Fin w) (Fin w) ℚ)
    (u v : Fin w → ℚ) : TimeM ℚ := do
  let X ← aggQM o A u t
  sumF (fun k => do
    let vk ← readV v k
    let s ← sumF (fun p => do
      let ep ← readV o.e p
      let Xp ← readV X p
      let xk ← readV Xp k
      mulQ ep xk)
    mulQ vk s)

omit [DecidableEq V] in
theorem valQM_val (o : ObjRepT V d) (t : ℕ) {w : ℕ}
    (A : Fin o.ent.length → Matrix (Fin w) (Fin w) ℚ) (u v : Fin w → ℚ) :
    (valQM o t A u v).val = valQ o t A u v := by
  simp only [valQM, val_bind, aggQM_val, sumF_val, readV_val, mulQ, val_charge]
  rfl

/-- The zero matrix, stored. -/
def zeroMatM (r : ℕ) : TimeM (Matrix (Fin r) (Fin r) ℚ) :=
  tabM r (fun _ => tabM r (fun _ => pure 0) 0) (fun _ => 0)

theorem zeroMatM_val (r : ℕ) : (zeroMatM r).val = 0 := by
  simp only [zeroMatM, tabM_val, val_pure]
  rfl

/-- Mirror of `CPRepT.mat`: find the first entry with key `κ` (key comparisons priced `ce`). -/
def matM (ce : ℕ) (c : CPRepT V d) (κ : TKey V d) : TimeM (Matrix (Fin c.r) (Fin c.r) ℚ) := do
  let r ← findL (fun e => eqC ce e.key κ) c.ent
  match r with
  | some e => pure e.A
  | none => zeroMatM c.r

theorem matM_val (ce : ℕ) (c : CPRepT V d) (κ : TKey V d) : (matM ce c κ).val = c.mat κ := by
  simp only [matM, val_bind, findL_val, eqC_val, CPRepT.mat]
  cases c.ent.find? (fun e => decide (e.key = κ)) with
  | none => exact zeroMatM_val c.r
  | some e => rfl

/-- Mirror of `entMats`: one key lookup per objective entry, stored. -/
def entMatsM (ce : ℕ) (o : ObjRepT V d) (c : CPRepT V d) :
    TimeM (Fin o.ent.length → Matrix (Fin c.r) (Fin c.r) ℚ) :=
  tabM o.ent.length (fun i => do
    let e ← readF o.ent.get i
    matM ce c e.1) 0

theorem entMatsM_val (ce : ℕ) (o : ObjRepT V d) (c : CPRepT V d) :
    (entMatsM ce o c).val = entMats o c := by
  rw [entMatsM, tabM_val]
  funext i
  simp only [val_bind, readF, val_charge, matM_val, entMats]

/-- Mirror of `valRepQ`. -/
def valRepQM (ce : ℕ) (o : ObjRepT V d) (t : ℕ) (y : MixRepT V d) : TimeM ℚ :=
  sumF (fun j => do
    let cj ← readF y.coef j
    let c ← readF y.comp j
    let A ← entMatsM ce o c
    let x ← valQM o t A c.u c.v
    mulQ cj x)

theorem valRepQM_val (ce : ℕ) (o : ObjRepT V d) (t : ℕ) (y : MixRepT V d) :
    (valRepQM ce o t y).val = valRepQ o t y := by
  simp only [valRepQM, sumF_val, val_bind, readF, val_charge, entMatsM_val, valQM_val, mulQ]
  rfl

end Eval

end CritFPTAS.KLA
