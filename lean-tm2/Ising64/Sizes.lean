import Ising64.Work
import Ising64.Configure
import Ising64.Memory

/-! Dimensions and integer lengths shared by the bit-cost bounds. -/
namespace CriticalCounting.Threshold.Spin.Fast.Meter
open CriticalCounting.Ising.Cost

def labels (s : ℕ) := unitSize s ^ 2
def slots (s : ℕ) := 2 * labels s
def keys (s : ℕ) := slots s * unitSize s * unitSize s
def depth (s : ℕ) := 82 * labels s
def smallBits (s : ℕ) := 2*s+1
def countBits (s : ℕ) := depth s * smallBits s + 1

structure Limits (m d s : ℕ) : Prop where
  pos : 1 ≤ s
  edges : m ≤ labels s
  block : d ≤ unitSize s

variable {m d s h q : ℕ} {E : Type} [Fintype E]

theorem ofFits (f : Fits m d q s) : Limits m d s := ⟨f.positive,f.edges,f.block⟩

theorem slots_le (f : Limits (Fintype.card E) d s) : Fintype.card (Slot E) ≤ slots s := by
  rw [slot_count]
  exact Nat.mul_le_mul_left _ f.edges

theorem keys_le (f : Limits (Fintype.card E) d s) : Fintype.card (Key E d) ≤ keys s := by
  rw [key_count]
  exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 2 f.edges) f.block) f.block

theorem depth_le (f : Limits m d s) : height m d s + 1 ≤ depth s := height_le f.edges f.block

theorem bits_small (f : Limits m d s) : (d^2).size ≤ smallBits s := by
  have h := Nat.size_le_size (Nat.pow_le_pow_left f.block 2)
  rw [unitSize,← pow_mul,Nat.size_pow,Nat.mul_comm s] at h
  exact h

theorem bits_pow (f : Limits m d s) (hh : h ≤ depth s) :
    ((d^2)^h).size ≤ countBits s :=
  (size_pow_le (d^2) h).trans (Nat.add_le_add_right (Nat.mul_le_mul hh (bits_small f)) _)

theorem bits_num (f : Limits m d s) (hh : h+1 ≤ depth s)
    {a : ℕ} (ha : a ≤ (d^2)^(h+1)) : a.size ≤ countBits s :=
  (Nat.size_le_size ha).trans (bits_pow f hh)

omit [Fintype E] in
theorem bits_cell [NeZero d] (f : Limits m d s) (hh : h+1 ≤ depth s)
    {a : ℕ} {k : Key E d} (ha : a ≤ scaleAt k h) :
    a.size ≤ countBits s := by
  have hd : d ≤ d^2 := by rw [pow_two]; exact Nat.le_mul_of_pos_left _ (NeZero.pos _)
  apply bits_num f hh
  rw [pow_succ']
  exact ha.trans (Nat.mul_le_mul_right _ ((Nat.sub_le _ _).trans hd))

def labelsWork : Work labels := Work.unit.pow 2
def slotsWork : Work slots := (Work.const 2).mul labelsWork
def keysWork : Work keys := (slotsWork.mul Work.unit).mul Work.unit
def depthWork : Work depth := (Work.const 82).mul labelsWork
def smallWork : Work smallBits := ((Work.const 2).mul Work.bits).add (Work.const 1)
def countWork : Work countBits := (depthWork.mul smallWork).add (Work.const 1)

#print axioms bits_cell
end CriticalCounting.Threshold.Spin.Fast.Meter
