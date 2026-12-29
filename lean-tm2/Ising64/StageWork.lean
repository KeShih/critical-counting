import Ising64.MergeWork
import Ising64.Output

/-! Bookkeeping for the cost of a complete insertion. -/
namespace CriticalCounting.Threshold.Spin.Fast.Meter

variable {n m c z : ℕ → ℕ}

def flatWork (N : Work n) (M : Work m) (C : Work c) :
    Work (fun s => flatCost (n s) (m s) (c s)) :=
  (N.mul (C.add (M.add (Work.const 3)))).add (Work.const 1)
def putWork (N : Work n) : Work (fun s => putCost (n s)) :=
  (N.mul (Work.const (4+1))).add (Work.const 1)
def wordWork : Work wordBits := (Work.const 8).mul grainWork

def signedWork (N : Work n) (M : Work m) (Z : Work z) :
    Work (fun s => signedCost (n s) (m s) (z s)) :=
  let a := scalarWork Z
  let r := (M.mul ((a.add (((Work.const 4).mul N).add (Work.const 5))).add
    (Work.const 1))).add (Work.const 1)
  let k := M.add (Work.const 1)
  let p := ((k.mul (Work.const 3)).add k).add (Work.const 1)
  (sumWork M (Work.const 2) Z Z).add (a.add (a.add (r.add p)))

def cutWork : Work localCut :=
  let t := (Work.const 1)
  let m := breadthWork.add t
  let check := ((Work.const 4).mul slotsWork).add (Work.const 9)
  let v := (check.add ((signedWork labelsWork breadthWork wordWork).add t)).add
    ((putWork m).add t)
  let single := (labelsWork.add t).mul v
  flatWork spanWork m (single.add (timesWork m wordWork))

def trimWork : Work localTrim :=
  let k := (labelsWork.add labelsWork).add (Work.const 1)
  let r := (k.mul (((Work.const 2).mul k).add (Work.const 6))).add (Work.const 1)
  (candidatesWork.mul ((r.add (Work.const 2)).add (Work.const 1))).add (Work.const 1)

def passWork : Work passCost :=
  let a := scalarWork grainWork
  ((Work.const 10).add (a.add (a.add (a.add cutWork)))).add trimWork
def takeWork : Work takeCost :=
  let p := ((Work.const 10).mul ((slotsWork.add (Work.const 1)).pow 2)).add (Work.const 10)
  let v := signedWork (labelsWork.add labelsWork) candidatesWork wordWork
  (p.add ((scalarWork grainWork).add (cutWork.add
    (v.add (putWork candidatesWork))))).add trimWork

def marksWork : Work marksCost :=
  (Work.const 2).add (Work.unit.mul (((Work.const 4).mul slotsWork).add (Work.const 12)))

def poolWork : Work poolCost :=
  let n := (Work.const 2).mul breadthWork
  let f := flatWork Work.unit n ((Work.const 4).add (timesWork n grainWork))
  (scalarWork grainWork).add ((((Work.const 2).mul Work.unit).add (Work.const 1)).add f)

def chooseWork : Work chooseCost :=
  let a := scalarWork grainWork
  let b := timesWork breadthWork grainWork
  a.add (a.add (a.add (a.add (b.add (b.add (breadthWork.add (Work.const 3)))))))

def cycleWork (C : Work c) : Work (fun s => cycleCost s (c s)) :=
  (Work.const 1).add (roundsWork.mul (C.add (mergeWork.add (Work.const 3))))

def earlierWork : Work earlierCost := (Work.const 12).add passWork
def acrossWork : Work acrossCost :=
  (Work.const 12).add (poolWork.add (marksWork.add takeWork))

def stageWork : Work stageCost :=
  (cycleWork earlierWork).add ((cycleWork acrossWork).add chooseWork)
def backWork : Work backCost :=
  (tabWork keysWork (Work.const 2)).add (depthWork.mul (tabWork keysWork stageWork))

def outputWork : Work outputCost :=
  let r := ((Work.const 1).add (labelsWork.mul (slotsWork.add
    (Work.const 8)))).add (scalarWork grainWork)
  let z := (Work.const 3).mul grainWork
  backWork.add (poolWork.add (sumWork spanWork r z z))
def outputBitsWork : Work answerBits :=
  let z := (Work.const 3).mul grainWork
  (spanWork.size.add z).add z
def estimateBitsWork : Work estimateBits :=
  let r := (((Work.const 10).mul grainWork).add (Work.const 10)).add outputBitsWork
  ((Work.const 2).mul ((Work.const 2).add r)).add (Work.const 1)
def estimateWork : Work estimateCost :=
  let a := scalarWork estimateBitsWork
  outputWork.add ((Work.const 2).add (a.add (a.add a)))

theorem insertion_degrees :
    passWork.degree ≤ 33 ∧ takeWork.degree ≤ 33 ∧
    stageWork.degree = 55 ∧ backWork.degree = 61 ∧
    estimateBitsWork.degree = 0 ∧ estimateWork.degree = 61 := by
  exact ⟨by decide,by decide,rfl,rfl,rfl,rfl⟩

#print axioms estimateWork
end CriticalCounting.Threshold.Spin.Fast.Meter
