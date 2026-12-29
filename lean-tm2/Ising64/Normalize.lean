import Ising64.Output
import Ising64.Multiply

/-! Multiplicative reconstruction over all edges. The inactive
labels form the complement of the strict insertion prefix. -/
namespace CriticalCounting.Threshold.Spin.Fast.Meter
open Finset CriticalCounting.Ising.Cost CriticalCounting.Ising.Cost.TimeM

variable {m d : ℕ} [NeZero d] (L : Layout (Fin m) d) (t : Fin m → ℚ) (s : ℕ)

def insertionM (e : Fin m) : TimeM ℚ := do
  let S ← TimeM.charge (before m e.val)ᶜ (8*(m+1)^2)
  estimateM L t s e S

def normalizedM : TimeM ℚ := do
  let es ← TimeM.charge (List.finRange m) (2*m+1)
  multiply (insertionM L t s) es

@[simp] theorem normalizedM_val :
    (normalizedM L t s).val = normalized L t s := by
  simp only [normalizedM,val_bind,val_charge,multiply_val,insertionM,estimateM_val,
    normalized,Fin.prod_univ_def]

def insertionCost (s : ℕ) := 8*(labels s+1)^2+estimateCost s
def normCost (s : ℕ) :=
  2*labels s+1 + multCost (labels s) (estimateBits s) (insertionCost s)
def normBits (s : ℕ) := multBits (labels s) (estimateBits s)

variable {s t}
theorem normalizedM_bound (f : Limits m d s) (ht : Bounded t d) (hr : Rates t s) :
    sizeQ (normalizedM L t s).val ≤ normBits s ∧
    (normalizedM L t s).time ≤ normCost s := by
  have hf : Limits (Fintype.card (Fin m)) d s := by simpa using f
  have hm := f.edges
  have h (e : Fin m) (_ : e ∈ List.finRange m) :
      sizeQ (insertionM L t s e).val ≤ estimateBits s ∧
      (insertionM L t s e).time ≤ insertionCost s := by
    have he := estimate_bound L hf ht hr e (before m e.val)ᶜ
    simp only [insertionM,time_bind,time_charge,val_bind,val_charge,insertionCost]
    exact ⟨he.1,Nat.add_le_add (by gcongr) he.2⟩
  obtain ⟨hb,hu⟩ := multiply_bound (f := insertionM L t s) (l := List.finRange m)
    (by simpa using hm : (List.finRange m).length ≤ labels s) h
  simp only [normalizedM,val_bind,val_charge,time_bind,time_charge,normCost]
  exact ⟨hb,Nat.add_le_add (by omega) hu⟩

#print axioms normalizedM_val
#print axioms normalizedM_bound
end CriticalCounting.Threshold.Spin.Fast.Meter
