import Ising64.StageWork
import Ising64.Evaluate

/-! Track the powers of X = 2^s in the whole computation.
The extra address cost is polynomial in s. Its contribution, along
with all other factors polynomial in s, is absorbed in one power of X. -/
namespace FPTASBoth.Ising.Explicit
open CriticalCounting.Threshold.Spin.Fast CriticalCounting.Threshold.Spin.Fast.Meter

variable {n b c : ℕ → ℕ}

def multBitsWork (N : Work n) (B : Work b) :
    Work (fun s => multBits (n s) (b s)) := (N.mul B).add (Work.const 2)
def multWork (N : Work n) (B : Work b) (C : Work c) :
    Work (fun s => multCost (n s) (b s) (c s)) :=
  let t := Work.const 1
  let p := ((((N.add t).mul B).add (Work.const 3)).pow 2)
  ((N.mul (C.add t)).add t).add (N.mul p)

def insertionWork : Work insertionCost :=
  ((Work.const 8).mul ((labelsWork.add (Work.const 1)).pow 2)).add estimateWork
def normWork : Work normCost :=
  (((Work.const 2).mul labelsWork).add (Work.const 1)).add
    (multWork labelsWork estimateBitsWork insertionWork)
def normBitsWork : Work normBits := multBitsWork labelsWork estimateBitsWork

def degreeWork : Work degreeCost :=
  let t := Work.const 1
  let k := ((Work.const 2).mul slotsWork.size).add (Work.const 4)
  ((labelsWork.mul (Work.const (7+1))).add t).add (t.add (labelsWork.mul k))
def blockWork : Work blockCost :=
  let t := Work.const 1
  (((Work.const 2).mul Work.unit).add t).add
    (((Work.unit.mul (degreeWork.add t)).add t).add
    ((((Work.const 4).mul Work.unit).add t).add (Work.const 2)))
def lookupWork : Work lookupCost :=
  ((((slotsWork.mul (Work.const 9)).add slotsWork).add (Work.const 1))).add
    ((Work.const 4).add (Work.unit.add (Work.const 2)))
def rotateWork : Work rotateCost :=
  (((Work.const 6).mul labelsWork).add (Work.const 1)).add
    ((tabWork keysWork lookupWork).add (Work.const 2))
def ratesWork : Work ratesCost :=
  let a := scalarWork Work.bits
  tabWork labelsWork ((Work.const 2).add (a.add (a.add a)))

def powerBitsWork : Work powBits :=
  (Work.unit.mul (Work.const 3)).add (Work.const 2)
def powerWork : Work powCost :=
  let z := Work.const 3
  Work.unit.mul ((((Work.unit.add (Work.const 1)).mul z).add z).pow 2)
def factorBitsWork : Work factorBits := powerBitsWork.add (multBitsWork labelsWork rateWork)
def factorWork : Work factorCost :=
  let a := scalarWork Work.bits
  powerWork.add ((multWork labelsWork rateWork (a.add a)).add
    ((factorBitsWork.add (Work.const 1)).pow 2))

def builtWork : Work builtCost :=
  let p := ((Work.const 2).mul labelsWork).add (Work.const 1)
  (Work.const 21).add (p.add (rotateWork.add (ratesWork.add normWork)))
def resultWork : Work resultBits := factorBitsWork.add normBitsWork
def innerWork : Work innerCost :=
  blockWork.add (builtWork.add (factorWork.add ((resultWork.add (Work.const 1)).pow 2)))

def scaleWork : Work scaleCost :=
  let t := Work.const 1
  let u := Work.unit.add t
  let a := (Work.unit.add (Work.const 3)).add t
  let p := ((Work.const 4).mul u).mul u
  a.add ((u.add t).add (p.add (Work.bits.add t)))
def scanWork : Work scanCost := scaleWork.add (labelsWork.mul ((Work.const 4).mul Work.bits))

def decodeWork : Work decodeCost :=
  let k := ((Work.const 2).mul Work.bits).add (Work.const 14)
  let a := scalarWork Work.bits
  let z := Work.const 2
  let v := a.add (z.add (a.add z))
  k.add (k.add (k.add (a.add (a.add (a.add (a.add (v.add (Work.const 3))))))))
def decodeRowsWork : Work decodeRowsCost :=
  (labelsWork.mul (decodeWork.add (Work.const 1))).add (Work.const 1)
def finishWork : Work finishCost :=
  scaleWork.add (decodeRowsWork.add (innerWork.add (((Work.const 2).mul resultWork).add (Work.const 3))))

def capacityWork (T : Work c) : Work (fun s => capacity s (c s)) :=
  (((((T.add keysWork).add depthWork).add candidatesWork).add treeWork).add
    Work.unit).add (Work.const 16)
def tariffWork (T : Work c) : Work (fun s => tariff s (c s)) :=
  (T.add (Work.const 1)).mul (((capacityWork T).size.add (Work.const 1)).pow 2)
def totalWork : Work workBound := scanWork.add (tariffWork finishWork)

theorem work_degrees :
    normWork.degree = 63 ∧ resultWork.degree = 2 ∧
    finishWork.degree = 63 ∧ totalWork.degree = 63 := by
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem work_64 :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℕ, 1 ≤ s → (workBound s:ℝ) ≤ C * (unitSize s:ℝ)^64 :=
  totalWork.finish (d := 63) work_degrees.2.2.2.le

#print axioms work_64
end FPTASBoth.Ising.Explicit
