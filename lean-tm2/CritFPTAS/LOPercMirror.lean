import CritFPTAS.CostfixControl
import CritFPTAS.LOPercDefs
import CritFPTAS.KLAMirror

/-!
# LO-PERC: the TimeM mirror `lmoPercM` (mirror definitions only)

Obligation `loperc`; design log `formalization/reports/LOPERC-design.md` §8 (guards).  Every
mirror `xM` follows the pure definition `x` of `LOPercDefs.lean` operation by operation.  It is
written in the reflectable fragment C10 of `reports/MILESTONE-A-STATEMENT.md` §4.3: the priced
primitives of the imported `Ising/Cost/TimeM.lean` (`addQ subQ mulQ divQ ltQ eqN ltN castQ ceilQ
clog2 readF mapL filterL`), the previous project's costed routines (`Walks/SolveCost.lean`:
`readM readV tabM`; `Walks/Cost/HCBase.lean`: `sumF eqC dedupL divN`; `Walks/Cost/HCPoly.lean`:
`bisectM`), the K-LA mirrors (`ldlQM`, `invQM`, `sqrtLoRelM`, `sqrtHiM`, `shrinkRoundM`,
`contrCertOfLDLM`, `coreEntryM`, `zeroVecM`), structural recursion on a natural number (`relaxQM`),
`if` on a `Bool` produced by a charged comparison, and `match` on a value bound by `←`.  Index
arithmetic on loop indices (`Fin.divNat`, `Fin.modNat`, `finProdFinEquiv`, `finSumFinEquiv`,
`Fin.castSucc`, `Fin.last`, `Fin.cases`) is constant-size and is a G4 review item (C1).  No
`charge`, `tick` or `TimeM.mk` appears (G2).

**Declared prices** (C7 review items): key comparisons in `mergeM` cost `ce` (`eqC ce`, as
`KLA.matM`); an honest instantiation needs `ce ≥` the cost of comparing two keys (consumer
obligation, report §12 P3).

**v1 (statement review, 2026-12-23).** `mkPrmM` computes the sanitized accuracy `1/⌈η₀⁻¹⌉₊` of
`mkPrm` (P1: `divQ 1 η₀`, `ceilQ`, `castQ`, `divQ 1`; the only operations that read `η₀`, so the
time bound carries `sizeQ η₀`, P2).  `mEntM` charges the comparison of the key time with `t` by
`ltN` and uses its certified bit to build the layer index (P3).

The value theorems (`lmoPercM_val` and its pieces) and the time bound are in `LOPercNodes.lean`
(statements) and `LOPercLemmas.lean` (proved pieces).
-/

set_option linter.unusedSectionVars false

namespace CritFPTAS.LOPerc

open Matrix
open CritFPTAS.KLA
open CriticalCounting.Ising.Cost
open CriticalCounting.Ising.Cost.TimeM
open CriticalCounting.Walks.Solve (readM readV tabM)
open CriticalCounting.Walks.Cost (sumF eqC dedupL bisectM)

section Mirror

variable {V : Type} [DecidableEq V] {d : ℕ}

/-! ## 1. Helpers -/

/-- Mirror of `maxQ`. -/
def maxQM (a b : ℚ) : TimeM ℚ := do
  let c ← ltQ a b
  if c then pure b else pure a

/-- Mirror of `minQ`. -/
def minQM (a b : ℚ) : TimeM ℚ := do
  let c ← ltQ a b
  if c then pure a else pure b

/-- Mirror of `symQ`. -/
def symQM {n : ℕ} (S : Matrix (Fin n) (Fin n) ℚ) : TimeM (Matrix (Fin n) (Fin n) ℚ) :=
  tabM n (fun a => tabM n (fun b => do
    let x ← readM S a b
    let y ← readM S b a
    let s ← addQ x y
    divQ s 2) 0) (fun _ => 0)

/-- Mirror of `outerQ`. -/
def outerQM {n : ℕ} (y : Fin n → ℚ) : TimeM (Matrix (Fin n) (Fin n) ℚ) :=
  tabM n (fun a => tabM n (fun b => do
    let x ← readV y a
    let z ← readV y b
    mulQ x z) 0) (fun _ => 0)

/-- Mirror of `negVec`. -/
def negVecM {n : ℕ} (res : LDLRes n) : TimeM (Fin n → ℚ) :=
  match res with
  | .psd _ _ => zeroVecM n
  | .neg x => pure x

/-- Mirror of `negInd`. -/
def negIndM {n : ℕ} (res : LDLRes n) : TimeM ℚ :=
  match res with
  | .psd _ _ => pure 0
  | .neg _ => pure 1

/-! ## 2. The program -/

/-- Mirror of `vmat` (one layer of stacked cores, stored). -/
def vmatM (o : ObjRepT V d) (j : ℕ) : TimeM (Matrix (Fin o.r) (Fin (nH o)) ℚ) :=
  tabM o.r (fun p => tabM (nH o) (fun a => coreEntryM o j a.divNat p a.modNat) 0) (fun _ => 0)

/-- The stacked cores of all layers `j < t`, stored. -/
def vsM (o : ObjRepT V d) (t : ℕ) : TimeM (Fin t → Matrix (Fin o.r) (Fin (nH o)) ℚ) :=
  tabM t (fun j => vmatM o j) (fun _ _ => 0)

/-- Mirror of `congrV` on the stored layer `Vj`. -/
def congrVM {r N : ℕ} (Vj : Matrix (Fin r) (Fin N) ℚ) (H : Matrix (Fin N) (Fin N) ℚ) :
    TimeM (Matrix (Fin r) (Fin r) ℚ) :=
  tabM r (fun p => tabM r (fun p' => sumF (fun a => do
    let v ← readM Vj p a
    let s ← sumF (fun b => do
      let h ← readM H a b
      let w ← readM Vj p' b
      mulQ h w)
    mulQ v s)) 0) (fun _ => 0)

/-- `G_0 = f fᵀ`, stored. -/
def g0M (o : ObjRepT V d) : TimeM (Matrix (Fin o.r) (Fin o.r) ℚ) :=
  tabM o.r (fun p => tabM o.r (fun p' => do
    let a ← readV o.f p
    let b ← readV o.f p'
    mulQ a b) 0) (fun _ => 0)

/-- The list `[G_0, G_1, …, G_t]` (read with `getL`, cost `j + 1`). -/
def gListM (o : ObjRepT V d) (t : ℕ) (Vs : Fin t → Matrix (Fin o.r) (Fin (nH o)) ℚ) (H : Pt o t) :
    TimeM (List (Matrix (Fin o.r) (Fin o.r) ℚ)) := do
  let G0 ← g0M o
  let Gs ← mapL (fun j => do
    let Vj ← readV Vs j
    let Hj ← readV H j
    congrVM Vj Hj) (List.finRange t)
  pure (G0 :: Gs)

/-- Mirror of `smat` on the stored `G_j`. -/
def sqM (o : ObjRepT V d) (ε : ℚ) (Gj : Matrix (Fin o.r) (Fin o.r) ℚ)
    (Hj : Matrix (Fin (nH o)) (Fin (nH o)) ℚ) (i : Fin o.ent.length) :
    TimeM (Matrix (Fin o.r) (Fin o.r) ℚ) :=
  tabM o.r (fun q => tabM o.r (fun q' => do
    let g ← readM Gj q q'
    let e ← eqN q.val q'.val
    let ev ← if e then pure ε else pure 0
    let ge ← addQ g ev
    let h ← readM Hj (finProdFinEquiv (i, q)) (finProdFinEquiv (i, q'))
    subQ ge h) 0) (fun _ => 0)

/-- Mirror of `valq` on the stored `G_t`. -/
def valqM (o : ObjRepT V d) (Gt : Matrix (Fin o.r) (Fin o.r) ℚ) : TimeM ℚ :=
  sumF (fun p => do
    let ep ← readV o.e p
    let s ← sumF (fun p' => do
      let g ← readM Gt p p'
      let ep' ← readV o.e p'
      mulQ g ep')
    mulQ ep s)

/-- Mirror of `vtq` on the stored layer `Vj`. -/
def vtqM {r N : ℕ} (Vj : Matrix (Fin r) (Fin N) ℚ) (y : Fin r → ℚ) : TimeM (Fin N → ℚ) :=
  tabM N (fun a => sumF (fun p => do
    let v ← readM Vj p a
    let yp ← readV y p
    mulQ v yp)) 0

/-- Mirror of `hsPt`. -/
def hsPtM (o : ObjRepT V d) (t : ℕ) (ε : ℚ) : TimeM (Pt o t) := do
  let h ← divQ ε 2
  tabM t (fun _ => tabM (nH o) (fun a => tabM (nH o) (fun b => do
    let e ← eqN a.val b.val
    if e then pure h else pure 0) 0) (fun _ => 0)) 0

/-! ## 3. Separation -/

/-- One entry `(j', x, y)` of the summed cut (mirror of the body of `sepQ`). -/
def cutEntM (o : ObjRepT V d) (t : ℕ) (yp : Fin t → Fin (nH o) → ℚ)
    (yb : Fin t → Fin o.ent.length → Fin o.r → ℚ)
    (vb : Fin t → Fin t → Fin o.ent.length → Fin (nH o) → ℚ) (ve : Fin t → Fin (nH o) → ℚ)
    (iv : ℚ) (j' : Fin t) (x y : Fin (nH o)) : TimeM ℚ := do
  let c1 ← sumF (fun j => do
    let e ← eqN j'.val j.val
    if e then do
      let yj ← readV yp j
      let u ← readV yj x
      let w ← readV yj y
      mulQ u w
    else pure 0)
  let c2 ← sumF (fun j => sumF (fun i => do
    let e1 ← eqN (j'.val + 1) j.val
    let t1 ← if e1 then do
        let vj ← readV vb j'
        let vji ← readV vj j
        let vjii ← readV vji i
        let u ← readV vjii x
        let w ← readV vjii y
        mulQ u w
      else pure 0
    let e2 ← eqN j'.val j.val
    let t2 ← if e2 then do
        let ix ← eqN x.divNat.val i.val
        let iy ← eqN y.divNat.val i.val
        if ix then
          if iy then do
            let yj ← readV yb j
            let yji ← readV yj i
            let u ← readV yji x.modNat
            let w ← readV yji y.modNat
            mulQ u w
          else pure 0
        else pure 0
      else pure 0
    subQ t1 t2))
  let e3 ← eqN (j'.val + 1) t
  let c3 ← if e3 then do
      let vj ← readV ve j'
      let u ← readV vj x
      let w ← readV vj y
      mulQ u w
    else pure 0
  let c12 ← addQ c1 c2
  let c3' ← mulQ iv c3
  addQ c12 c3'

/-- **Mirror of `sepQ`.** -/
def sepQM (o : ObjRepT V d) (t : ℕ) (ε θ' : ℚ) (Vs : Fin t → Matrix (Fin o.r) (Fin (nH o)) ℚ)
    (H : Pt o t) : TimeM (Option (Pt o t)) := do
  let Gl ← gListM o t Vs H
  let rp ← tabM t (fun j => do
    let Hj ← readV H j
    let S ← symQM Hj
    ldlQM (nH o) S) (.psd 0 0)
  let rb ← tabM t (fun j => tabM o.ent.length (fun i => do
    let Gj ← getL Gl j.val 0
    let Hj ← readV H j
    let S ← sqM o ε Gj Hj i
    let S' ← symQM S
    ldlQM o.r S') (.psd 0 0)) (fun _ => .psd 0 0)
  let Gt ← getL Gl t 0
  let v ← valqM o Gt
  let lt ← ltQ v θ'
  let iv ← if lt then pure (1 : ℚ) else pure 0
  let s1 ← sumF (fun j => do
    let x ← readV rp j
    negIndM x)
  let s2 ← sumF (fun j => sumF (fun i => do
    let rj ← readV rb j
    let x ← readV rj i
    negIndM x))
  let s12 ← addQ s1 s2
  let ind ← addQ s12 iv
  let pos ← ltQ 0 ind
  if pos then do
    let yp ← tabM t (fun j => do
      let x ← readV rp j
      negVecM x) (fun _ => 0)
    let yb ← tabM t (fun j => tabM o.ent.length (fun i => do
      let rj ← readV rb j
      let x ← readV rj i
      negVecM x) (fun _ => 0)) (fun _ _ => 0)
    let vb ← tabM t (fun j' => tabM t (fun j => tabM o.ent.length (fun i => do
      let Vj ← readV Vs j'
      let yj ← readV yb j
      let yji ← readV yj i
      vtqM Vj yji) (fun _ => 0)) (fun _ _ => 0)) (fun _ _ _ => 0)
    let ve ← tabM t (fun j' => do
      let Vj ← readV Vs j'
      vtqM Vj o.e) (fun _ => 0)
    let a ← tabM t (fun j' => tabM (nH o) (fun x => tabM (nH o) (fun y =>
      cutEntM o t yp yb vb ve iv j' x y) 0) (fun _ => 0)) 0
    pure (some a)
  else pure none

/-! ## 4. The relaxation method -/

/-- Mirror of `nrm2`. -/
def nrm2M (o : ObjRepT V d) (t : ℕ) (a : Pt o t) : TimeM ℚ :=
  sumF (fun j => sumF (fun x => sumF (fun y => do
    let aj ← readV a j
    let u ← readM aj x y
    mulQ u u)))

/-- Mirror of `stepQ`. -/
def stepQM (o : ObjRepT V d) (t : ℕ) (ρ : ℚ) (Ng : ℕ) (H a : Pt o t) : TimeM (Pt o t) := do
  let n2 ← nrm2M o t a
  let s ← sqrtLoRelM n2 (1 / 2)
  let κ ← divQ ρ s
  tabM t (fun j => do
    let Hj ← readV H j
    let aj ← readV a j
    let Y ← tabM (nH o) (fun x => tabM (nH o) (fun y => do
      let h ← readM Hj x y
      let b ← readM aj x y
      let kb ← mulQ κ b
      addQ h kb) 0) (fun _ => 0)
    shrinkRoundM 0 Ng Y) (fun _ => 0)

/-- **Mirror of `relaxQ`** (structural recursion on the step budget). -/
def relaxQM (o : ObjRepT V d) (t : ℕ) (ε θ' ρ : ℚ) (Ng : ℕ)
    (Vs : Fin t → Matrix (Fin o.r) (Fin (nH o)) ℚ) : ℕ → Pt o t → TimeM (Option (Pt o t))
  | 0, H => do
    let c ← sepQM o t ε θ' Vs H
    match c with
    | none => pure (some H)
    | some _ => pure none
  | k + 1, H => do
    let c ← sepQM o t ε θ' Vs H
    match c with
    | none => pure (some H)
    | some a => do
      let n2 ← nrm2M o t a
      let pos ← ltQ 0 n2
      if pos then do
        let H' ← stepQM o t ρ Ng H a
        relaxQM o t ε θ' ρ Ng Vs k H'
      else pure none

/-! ## 5. Parameters -/

/-- Mirror of `mkPrm`. -/
def mkPrmM (cn m r N t : ℕ) (η₀ : ℚ) : TimeM LPrm := do
  let iη ← divQ 1 η₀
  let cη ← ceilQ iη
  let cηq ← castQ cη
  let η ← divQ 1 cηq
  let c ← castQ cn
  let tq ← castQ t
  let rq ← castQ r
  let mq ← castQ m
  let Nq ← castQ N
  let t1 ← addQ tq 1
  let r1 ← addQ rq 1
  let m1 ← addQ mq 1
  let it ← divQ 1 t1
  let θ ← addQ 1 it
  let a1 ← mulQ 24 c
  let a2 ← mulQ a1 t1
  let a3 ← mulQ a2 r1
  let σ ← divQ η a3
  let ε ← mulQ σ σ
  let c2 ← mulQ c c
  let c4 ← mulQ c2 c2
  let B ← mulQ 18 c4
  let η2 ← mulQ η η
  let b64 ← mulQ 64 B
  let lam ← divQ η2 b64
  let le ← mulQ lam ε
  let θ2 ← mulQ θ θ
  let th1 ← addQ 1 θ2
  let th2 ← mulQ 2 th1
  let ρ ← divQ le th2
  let R1 ← mulQ 20 t1
  let R2 ← mulQ R1 m1
  let R3 ← mulQ R2 r1
  let R ← mulQ R3 c2
  let ρ2 ← mulQ ρ ρ
  let R16 ← mulQ 16 R
  let ζ ← divQ ρ2 R16
  let n1 ← mulQ tq Nq
  let n2 ← mulQ n1 Nq
  let n3 ← addQ n2 1
  let n4 ← divQ n3 ζ
  let Ng ← ceilQ n4
  let RR ← mulQ R R
  let R4 ← mulQ 4 RR
  let k1 ← divQ R4 ρ2
  let K ← ceilQ k1
  let δb ← divQ η2 64
  let h1 ← divQ B δb
  let h2 ← ceilQ h1
  let Hb ← addN h2 1
  let nb ← clog2 Hb
  let g1 ← addQ c2 1
  let Γ ← mulQ 9 g1
  let e1 ← divQ le 2
  let e2 ← mulQ e1 η2
  let Γ1 ← addQ Γ 1
  let d1 ← mulQ 512 B
  let d2 ← mulQ d1 Γ1
  let τ ← divQ e2 d2
  let τa ← divQ η 16
  pure ⟨η, c, θ, σ, ε, B, lam, ρ, R, ζ, Ng, K, δb, Hb, nb, τ, τa⟩

/-- Mirror of `cO`. -/
def cOM (o : ObjRepT V d) : TimeM ℕ := do
  let sf ← sumF (fun p => do
    let x ← readV o.f p
    mulQ x x)
  let se ← sumF (fun p => do
    let x ← readV o.e p
    mulQ x x)
  let hf ← sqrtHiM sf 1
  let he ← sqrtHiM se 1
  let m1 ← maxQM hf he
  let m2 ← maxQM 1 m1
  ceilQ m2

/-- Mirror of `prmOf`. -/
def prmOfM (o : ObjRepT V d) (t : ℕ) (η₀ : ℚ) : TimeM LPrm := do
  let c ← cOM o
  mkPrmM c o.ent.length o.r (nH o) t η₀

/-! ## 6. Value search and mixing -/

/-- Mirror of `bisTest`. -/
def bisTestM (o : ObjRepT V d) (t : ℕ) (P : LPrm) (Vs : Fin t → Matrix (Fin o.r) (Fin (nH o)) ℚ)
    (Hs : Pt o t) (k : ℕ) : TimeM Bool := do
  let kq ← castQ k
  let th ← mulQ kq P.δb
  let res ← relaxQM o t P.ε th P.ρ P.Ng Vs P.K Hs
  match res with
  | some _ => pure true
  | none => pure false

/-- Mirror of `hfPt` (bisection by the old `bisectM`, then the certified point). -/
def hfPtM (o : ObjRepT V d) (t : ℕ) (P : LPrm) (Vs : Fin t → Matrix (Fin o.r) (Fin (nH o)) ℚ)
    (Hs : Pt o t) : TimeM (Pt o t) := do
  let k ← bisectM (bisTestM o t P Vs Hs) P.nb 0 P.Hb
  let kq ← castQ k
  let th ← mulQ kq P.δb
  let res ← relaxQM o t P.ε th P.ρ P.Ng Vs P.K Hs
  match res with
  | some H => pure H
  | none => pure Hs

/-- Mirror of `hoPt`. -/
def hoPtM (o : ObjRepT V d) (t : ℕ) (P : LPrm) (Hs Hf : Pt o t) : TimeM (Pt o t) := do
  let l1 ← subQ 1 P.lam
  tabM t (fun j => tabM (nH o) (fun a => tabM (nH o) (fun b => do
    let Hfj ← readV Hf j
    let Hsj ← readV Hs j
    let x ← readM Hfj a b
    let y ← readM Hsj a b
    let u ← mulQ l1 x
    let w ← mulQ P.lam y
    addQ u w) 0) (fun _ => 0)) 0

/-! ## 7. Extraction -/

/-- Mirror of `facQ`. -/
def facQM {n : ℕ} (τ : ℚ) (H : Matrix (Fin n) (Fin n) ℚ) : TimeM (Matrix (Fin n) (Fin n) ℚ) := do
  let S ← symQM H
  let res ← ldlQM n S
  match res with
  | .psd L D => do
    let s ← tabM n (fun k => do
      let Dk ← readV D k
      sqrtLoRelM Dk τ) 0
    tabM n (fun k => tabM n (fun a => do
      let sk ← readV s k
      let l ← readM L a k
      mulQ sk l) 0) (fun _ => 0)
  | .neg _ => zeroMatM n

/-- Mirror of `facs`. -/
def facsM (o : ObjRepT V d) (t : ℕ) (P : LPrm) (Ho : Pt o t) :
    TimeM (Fin t → Matrix (Fin (nH o)) (Fin (nH o)) ℚ) :=
  tabM t (fun j => do
    let Hj ← readV Ho j
    facQM P.τ Hj) (fun _ => 0)

/-- The `Z` coordinates of all blocks, stored (mirror of `zcoord`). -/
def zcM (o : ObjRepT V d) (t : ℕ) (Vs : Fin t → Matrix (Fin o.r) (Fin (nH o)) ℚ)
    (F : Fin t → Matrix (Fin (nH o)) (Fin (nH o)) ℚ) :
    TimeM (Fin (t + 1) → Fin (nH o) → Fin o.r → ℚ) :=
  tabM (t + 1) (fun j => Fin.cases (motive := fun _ => TimeM (Fin (nH o) → Fin o.r → ℚ))
    (tabM (nH o) (fun _ => tabM o.r (fun _ => pure 0) 0) (fun _ => 0))
    (fun j' => tabM (nH o) (fun k => tabM o.r (fun q => sumF (fun a => do
      let Fj ← readV F j'
      let f ← readM Fj k a
      let Vj ← readV Vs j'
      let v ← readM Vj q a
      mulQ f v)) 0) (fun _ => 0)) j) (fun _ _ => 0)

/-- Mirror of `zvec` on the stored coordinates. -/
def zvecM (o : ObjRepT V d) (t : ℕ) (s : ℚ) (Zc : Fin (t + 1) → Fin (nH o) → Fin o.r → ℚ)
    (j : Fin (t + 1)) (q : Fin o.r) : TimeM (Fin (wdt o t) → ℚ) :=
  tabM (wdt o t) (fun α => do
    let b ← eqN (finProdFinEquiv.symm α).1.val j.val
    if b then
      match finSumFinEquiv.symm (finProdFinEquiv.symm α).2 with
      | .inl k => do
        let Zj ← readV Zc j
        let Zjk ← readV Zj k
        readV Zjk q
      | .inr q' => do
        let e1 ← eqN q'.val q.val
        if e1 then pure s else do
          let e2 ← eqN q'.val o.r
          if e2 then do
            let e3 ← eqN j.val 0
            if e3 then readV o.f q else pure 0
          else pure 0
    else pure 0) 0

/-- Mirror of `yvec`. -/
def yvecM (o : ObjRepT V d) (t : ℕ) (F : Fin t → Matrix (Fin (nH o)) (Fin (nH o)) ℚ)
    (j : Fin t) (a : Fin (nH o)) : TimeM (Fin (wdt o t) → ℚ) :=
  tabM (wdt o t) (fun α => do
    let b ← eqN (finProdFinEquiv.symm α).1.val (j.val + 1)
    if b then
      match finSumFinEquiv.symm (finProdFinEquiv.symm α).2 with
      | .inl k => do
        let Fj ← readV F j
        readM Fj k a
      | .inr _ => pure 0
    else pure 0) 0

/-- Mirror of `uvec`. -/
def uvecM (o : ObjRepT V d) (t : ℕ) : TimeM (Fin (wdt o t) → ℚ) :=
  tabM (wdt o t) (fun α => do
    let e ← eqN α.val (uIdx o t).val
    if e then pure 1 else pure 0) 0

/-- Mirror of `ghat` on the stored vectors `Ẑ_j`. -/
def ghatM {r W : ℕ} (Zh : Fin r → Fin W → ℚ) : TimeM (Matrix (Fin r) (Fin r) ℚ) :=
  tabM r (fun q => tabM r (fun q' => sumF (fun α => do
    let zq ← readV Zh q
    let zq' ← readV Zh q'
    let x ← readV zq α
    let y ← readV zq' α
    mulQ x y)) 0) (fun _ => 0)

/-- Mirror of `pmat` on the stored vectors `Ẑ_j`. -/
def pmatM {r W : ℕ} (Zh : Fin r → Fin W → ℚ) : TimeM (Fin r → Fin W → ℚ) := do
  let G ← ghatM Zh
  let Gi ← invQM r G
  tabM r (fun q => tabM W (fun β => sumF (fun q' => do
    let g ← readM Gi q q'
    let zq' ← readV Zh q'
    let z ← readV zq' β
    mulQ g z)) 0) (fun _ => 0)

/-- Mirror of `mEnt` on the stored images `Yv` (layer, coordinate) and the stored `P_j`. -/
def mEntM (o : ObjRepT V d) (t : ℕ) (Yv : Fin t → Fin (nH o) → Fin (wdt o t) → ℚ)
    (Pm : Fin (t + 1) → Fin o.r → Fin (wdt o t) → ℚ) (i : Fin o.ent.length) :
    TimeM (Matrix (Fin (wdt o t)) (Fin (wdt o t)) ℚ) := do
  let e ← readF o.ent.get i
  Costfix.checkedM (e.1.1 < t) (ltN e.1.1 t) (by simp [ltN_val]) (fun h =>
    tabM (wdt o t) (fun α => tabM (wdt o t) (fun β => sumF (fun q => do
      let Yj ← readV Yv ⟨e.1.1, h⟩
      let y ← readV Yj (finProdFinEquiv (i, q))
      let ya ← readV y α
      let Pj ← readV Pm (Fin.castSucc ⟨e.1.1, h⟩)
      let pq ← readV Pj q
      let pb ← readV pq β
      mulQ ya pb)) 0) (fun _ => 0))
    (fun _ => zeroMatM (wdt o t))

/-- Mirror of `certEnt`. -/
def certEntM {r : ℕ} (κ : TKey V d) (A : Matrix (Fin r) (Fin r) ℚ) : TimeM (CEntry V d r) := do
  let c ← contrCertOfLDLM A
  match c with
  | some (L, D) => pure ⟨κ, A, L, D⟩
  | none => do
    let Z ← zeroMatM r
    let I ← tabM r (fun a => tabM r (fun b => do
      let e ← eqN a.val b.val
      if e then pure 1 else pure 0) 0) (fun _ => 0)
    let D1 ← tabM r (fun _ => pure 1) 0
    pure ⟨κ, Z, I, D1⟩

/-- **Mirror of `outRepAt`.** -/
def outRepAtM (o : ObjRepT V d) (t : ℕ) (P : LPrm) (Vs : Fin t → Matrix (Fin o.r) (Fin (nH o)) ℚ)
    (Hs Hf : Pt o t) : TimeM (CPRepT V d) := do
  let Ho ← hoPtM o t P Hs Hf
  let F ← facsM o t P Ho
  let Zc ← zcM o t Vs F
  let Zh ← tabM (t + 1) (fun j => tabM o.r (fun q => zvecM o t P.σ Zc j q) (fun _ => 0))
    (fun _ _ => 0)
  let Z0 ← tabM o.r (fun q => zvecM o t 0 Zc (Fin.last t) q) (fun _ => 0)
  let Yv ← tabM t (fun j => tabM (nH o) (fun a => yvecM o t F j a) (fun _ => 0)) (fun _ _ => 0)
  let Pm ← tabM (t + 1) (fun j => do
    let Zj ← readV Zh j
    pmatM Zj) (fun _ _ => 0)
  let w ← tabM (wdt o t) (fun α => sumF (fun p => do
    let ep ← readV o.e p
    let zp ← readV Z0 p
    let z ← readV zp α
    mulQ ep z)) 0
  let n2 ← sumF (fun α => do
    let x ← readV w α
    mulQ x x)
  let nw ← sqrtHiM n2 P.τa
  let v ← tabM (wdt o t) (fun α => do
    let x ← readV w α
    divQ x nw) 0
  let u ← uvecM o t
  let es ← mapL (fun i => do
    let e ← readF o.ent.get i
    let A ← mEntM o t Yv Pm i
    certEntM e.1 A) (List.finRange o.ent.length)
  pure ⟨wdt o t, es, u, v⟩

/-! ## 8. Merge and the oracle -/

/-- Entrywise sum of the cores of a list of entries (mirror of `List.sum ∘ map Prod.snd`). -/
def sumCoresM {r : ℕ} (l : List (TKey V d × Matrix (Fin r) (Fin r) ℚ)) :
    TimeM (Matrix (Fin r) (Fin r) ℚ) :=
  tabM r (fun p => tabM r (fun q => sumL (fun e => readM e.2 p q) l) 0) (fun _ => 0)

/-- **Mirror of `LOT.ObjMerge.merge`** (key comparisons priced `ce`). -/
def mergeM (ce : ℕ) (o : ObjRepT V d) : TimeM (ObjRepT V d) := do
  let ks ← mapL (fun e => pure e.1) o.ent
  let kd ← dedupL ce ks
  let es ← mapL (fun κ => do
    let fl ← filterL (fun e => eqC ce e.1 κ) o.ent
    let S ← sumCoresM fl
    pure (κ, S)) kd
  pure ⟨o.r, es, o.f, o.e⟩

/-- **The TimeM mirror of `lmoPerc`** (COMPUTABLE-SIMPLIFIED §3 Step 4: "`lmoPercM_val`;
`lmoPercM_time_le`"), with key comparisons priced `ce`. -/
def lmoPercM (ce : ℕ) (V : Type) [Fintype V] [DecidableEq V] (o : ObjRepT V d) (t : ℕ) (η₀ : ℚ) :
    TimeM (MixRepT V d) := do
  let o' ← mergeM ce o
  let P ← prmOfM o' t η₀
  let Vs ← vsM o' t
  let Hs ← hsPtM o' t P.ε
  let Hf ← hfPtM o' t P Vs Hs
  let c ← outRepAtM o' t P Vs Hs Hf
  pure (MixRepT.single 1 c)

end Mirror

end CritFPTAS.LOPerc
