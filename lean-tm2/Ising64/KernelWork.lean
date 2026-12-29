import Ising64.Kernel

/-! The inner two scans range over at most X² entries each. An
elimination fills at most O(X²) layers of O(X⁴) cells, with an
O(X²) bit-length bound up to powers of the binary length. -/
namespace CriticalCounting.Threshold.Spin.Fast.Meter

def sumWork {n c b d : ℕ → ℕ} (N : Work n) (C : Work c) (B : Work b) (D : Work d) :
    Work (fun s => sumCost (n s) (c s) (b s) (d s)) :=
  (N.mul C).add (N.mul ((((Work.const 2).mul ((N.size.add B).add D)).add (Work.const 1)).pow 2))

def diffWork {z : ℕ → ℕ} (Z : Work z) : Work (fun s => diffCost (z s)) :=
  let Y := (Work.const 2).mul Z
  ((Y.add (Work.const 1)).pow 2).add
    ((((Work.const 2).mul Y).add (Work.const 1)).add (Work.const 3))

def termWork : Work termCost :=
  let m := labelsWork.add (Work.const 1)
  let k := (Work.const 4).mul m
  ((Work.const 2).add ((k.mul m).add (k.add
    (askWork.add (askWork.add (diffWork (countWork.add countWork))))))).add (Work.const 1)

def atomWork : Work atomBits := (countWork.add countWork).add (Work.const 1)
def lineBitsWork : Work lineBits := labelsWork.size.add atomWork
def matrixBitsWork : Work matrixBits := labelsWork.size.add lineBitsWork
def lineWork : Work lineCost := sumWork labelsWork termWork atomWork countWork
def prefixWork : Work prefixCost :=
  (Work.const 1).add (labelsWork.mul
    (((Work.const 4).mul (labelsWork.add (Work.const 1))).add (Work.const 2)))

def kernelWork : Work kernelCost :=
  totalWork.add (prefixWork.add (prefixWork.add
    (sumWork labelsWork lineWork lineBitsWork countWork)))

theorem kernel_degree : totalWork.degree = 8 ∧ matrixBitsWork.degree = 2 ∧
    kernelWork.degree = 12 := ⟨rfl,rfl,rfl⟩

#print axioms kernelWork
end CriticalCounting.Threshold.Spin.Fast.Meter
