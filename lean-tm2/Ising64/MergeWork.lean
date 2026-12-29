import Ising64.Budget

/-! Degrees of the individual costs for greedy selection and compression. -/
namespace CriticalCounting.Threshold.Spin.Fast.Meter

variable {n m z c : ℕ → ℕ}

def tabWork (N : Work n) (C : Work c) : Work (fun s => tabCost (n s) (c s)) :=
  (Work.const 1).add (N.mul (C.add (Work.const 8)))

def scalarWork (Z : Work z) : Work (fun s => scalar (z s)) :=
  (((Work.const 2).mul (((Work.const 100).mul Z).add (Work.const 100))).add (Work.const 1)).pow 2

def timesWork (N : Work n) (Z : Work z) : Work (fun s => timesCost (n s) (z s)) :=
  (N.mul (((scalarWork Z).add (Work.const 3)).add (Work.const 1))).add (Work.const 1)

def centerWork (N : Work n) (Z : Work z) : Work (fun s => centerCost (n s) (z s)) :=
  let a := scalarWork Z
  let ia := (N.mul ((Work.const 4).add a)).add (N.mul a)
  let v := tabWork N ia
  let adj := a.add (a.add (a.add (Work.const 8)))
  v.add (v.add (ia.add (tabWork N (tabWork N adj))))

def greedyWork (N : Work n) (M : Work m) (Z : Work z) :
    Work (fun s => greedyCost (n s) (m s) (z s)) :=
  let a := scalarWork Z
  let r := tabWork N (a.add (a.add (Work.const 5)))
  let b := ((N.mul (a.add (Work.const 5))).add (Work.const 1)).add (r.add (Work.const 3))
  (centerWork N Z).add ((tabWork N (Work.const 3)).add ((M.mul b).add (Work.const 1)))

def shrinkWork (N : Work n) (M : Work m) (Z : Work z) (C : Work c) :
    Work (fun s => shrinkCost (n s) (m s) (z s) (c s)) :=
  let p := ((Work.const 2).mul N).add (Work.const 1)
  let a := tabWork N (tabWork N ((Work.const 4).add C))
  let e := (M.mul (Work.const (4+1))).add (Work.const 1)
  p.add ((tabWork N (Work.const 2)).add (a.add ((greedyWork N M Z).add ((scalarWork Z).add e))))

def reduceWork (N : Work n) (M : Work m) (Z : Work z) (C : Work c) :
    Work (fun s => reduceCost (n s) (m s) (z s) (c s)) :=
  let a := scalarWork Z
  let g := shrinkWork N M Z C
  (sumWork N (Work.const 2) Z Z).add
    (a.add (a.add ((timesWork N Z).add (g.add (timesWork M Z)))))

def breadthWork : Work breadth :=
  ((Work.const (2^84)).mul (Work.unit.pow 14)).mul (Work.bits.pow 2)
def roundsWork : Work rounds := (Work.const 80).mul Work.bits
def rateWork : Work rateBits := ((Work.const 32).mul Work.bits).add (Work.const 256)
def grainWork : Work grain :=
  ((Work.unit.size.add breadthWork.size).add rateWork).add (Work.const 4)
def budgetWork : Work budget :=
  (countWork.add matrixBitsWork).add ((Work.const 20).mul grainWork)
def spanWork : Work spanRows := ((Work.const 2).mul Work.unit).mul breadthWork
def candidatesWork : Work candidates :=
  (spanWork.mul (breadthWork.add (Work.const 1))).add (Work.const 1)
def treeWork : Work treeSize := ((Work.const 64).mul Work.unit).mul breadthWork

def batchWork : Work (fun s => nodeCost (candidates s) (breadth s) (budget s) (kernelCost s)) :=
  let a := ((Work.const 6).mul candidatesWork).add (Work.const 8)
  let n := (Work.const 2).mul breadthWork
  (a.add (breadthWork.add (Work.const 2))).add (reduceWork n breadthWork budgetWork kernelWork)

def mergeWork : Work mergeCost := treeWork.mul batchWork

theorem merge_degrees : breadthWork.degree = 14 ∧ candidatesWork.degree = 29 ∧
    batchWork.degree = 40 ∧ treeWork.degree = 15 ∧ mergeWork.degree = 55 :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

#print axioms mergeWork
#print axioms merge_degrees
end CriticalCounting.Threshold.Spin.Fast.Meter
