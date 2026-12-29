import Ising64.Dot

/-! Tabulating one normalized kernel, including a common denominator
and bounds for the integer parts of all its entries. -/
namespace CriticalCounting.Threshold.Spin.Fast.Meter
open Finset CriticalCounting.Ising.Cost CriticalCounting.Ising.Cost.TimeM
open CriticalCounting.Walks.Cost CriticalCounting.Walks.Ising CriticalCounting.Walks.Ising.Lists

variable {E : Type} [DecidableEq E] [Fintype E] [Address E] {d s : ℕ} [NeZero d]
  (L : Layout E d) (a : Slot E) (S : Finset E) (b : Key E d) (h : ℕ)

def kernel (x y : SList (Slot E)) : TimeM ℚ := do
  let T ← total L a b ∅ h
  let xs ← prefixItems ∅ x
  let ys ← prefixItems ∅ y
  sumL (fun l => sumL (term L a S b h T l) ys) xs

@[simp] theorem kernel_val (x y : SList (Slot E)) :
    (kernel L a S b h x y).val = oracle L a S h b x y := by
  simp only [kernel,val_bind,total_val,prefixItems_val,sumL_val,term_val,← query_dot,dotLists]

def prefixCost (s : ℕ) := 1+labels s*(4*(labels s+1)+2)
def atomBits (s : ℕ) := countBits s + countBits s + 1
def lineBits (s : ℕ) := (labels s).size + atomBits s
def matrixBits (s : ℕ) := (labels s).size + lineBits s
def lineCost (s : ℕ) := sumCost (labels s) (termCost s) (atomBits s) (countBits s)
def kernelCost (s : ℕ) :=
  totalCost s + (prefixCost s + (prefixCost s +
    sumCost (labels s) (lineCost s) (lineBits s) (countBits s)))

def kernelNum (d h s : ℕ) := labels s * (labels s * (quota d h + quota d h))

variable {h}

theorem kernel_bounds (f : Limits (Fintype.card E) d s) (hh : h+1 ≤ depth s)
    {x y : SList (Slot E)} (hx : x.length ≤ labels s) (hy : y.length ≤ labels s) :
    Wit (kernel L a S b h x y).val (baseDen (L.numerator a b ∅ h)) (kernelNum d h s) ∧
    (kernel L a S b h x y).time ≤ kernelCost s := by
  let T := L.numerator a b ∅ h
  have ht : T ≤ quota d h := L.numerator_le _ _ _ _
  have hd := bits_num f hh (baseDen_le ht)
  have hp : 0 < baseDen T := by unfold baseDen; omega
  have hw : (quota d h + quota d h).size ≤ atomBits s :=
    (size_add_le _ _).trans (Nat.add_le_add_right
      (Nat.add_le_add (bits_pow f hh) (bits_pow f hh)) 1)
  have hu : (labels s * (quota d h + quota d h)).size ≤ lineBits s :=
    (size_mul_le _ _).trans (Nat.add_le_add_left hw _)
  let xs := (prefixItems ∅ x).val
  let ys := (prefixItems ∅ y).val
  have hlx : xs.length ≤ labels s := (prefixItems_length _ _).le.trans hx
  have hly : ys.length ≤ labels s := (prefixItems_length _ _).le.trans hy
  have hline (l : Item E) :
      Wit (sumL (term L a S b h T l) ys).val (baseDen T)
        (labels s * (quota d h + quota d h)) ∧
      (sumL (term L a S b h T l) ys).time ≤ lineCost s :=
    sum_bounds hp hly hw hd (fun r _ =>
      ⟨term_wit L a S b h T l r,term_time L a S b l r f hh ht⟩)
  have hm := sum_bounds (f := fun l => sumL (term L a S b h T l) ys) hp hlx hu hd
    (fun l _ => hline l)
  have ph (z : SList (Slot E)) (hz : z.length ≤ labels s) :
      (prefixItems ∅ z).time ≤ prefixCost s :=
    (prefixItems_time _ f z).trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hz) _)
  simp only [kernel,val_bind,time_bind,total_val]
  exact ⟨hm.1,Nat.add_le_add (total_time L b ∅ f a hh)
    (Nat.add_le_add (ph _ hx) (Nat.add_le_add (ph _ hy) hm.2))⟩

omit [NeZero d] in
theorem kernel_bits {m : ℕ} (f : Limits m d s) (hh : h+1 ≤ depth s) :
    (kernelNum d h s).size ≤ matrixBits s := by
  have hu := bits_pow f hh
  refine (size_mul_le _ _).trans (Nat.add_le_add_left ((size_mul_le _ _).trans
    (Nat.add_le_add_left ((size_add_le _ _).trans ?_) _)) _)
  exact Nat.add_le_add_right (Nat.add_le_add hu hu) _

#print axioms kernel_val
#print axioms kernel_bounds
end CriticalCounting.Threshold.Spin.Fast.Meter
