import Ising64.Merge
import Ising64.Units
import Ising64.Widths
import Ising64.KernelWork

/-! The complete cost of the tree of reductions as a function
of one binary length. All numerical constants precede the input. -/
namespace CriticalCounting.Threshold.Spin.Fast.Meter
open CriticalCounting.Ising.Cost CriticalCounting.Ising.Cost.TimeM
open CriticalCounting.Walks.Ising CriticalCounting.Walks.Ising.Lists

def budget (s : ℕ) := countBits s + matrixBits s + 20*grain s
def mergeCost (s : ℕ) :=
  treeSize s * nodeCost (candidates s) (breadth s) (budget s) (kernelCost s)

variable {s d m h : ℕ}

theorem bitroom (s : ℕ) : 20*grain s ≤ budget s := Nat.le_add_left _ _
theorem width_room (s : ℕ) : (2*breadth s).size ≤ budget s := by
  have h := size_mul_le 2 (breadth s)
  have ht : Nat.size 2 = 2 := by decide
  apply le_trans _ (bitroom s)
  unfold grain
  omega

theorem tree_size (f : Limits m d s) (hd : 0 < d) :
    2^(levels d (breadth s)+1) ≤ treeSize s := by
  rw [pow_succ,treeSize]
  apply le_trans (Nat.mul_le_mul_right 2 (levels_upper hd (breadth_pos f.pos)))
  calc
    _ = 64*d*breadth s := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ f.block)

variable {E : Type} [DecidableEq E] [Fintype E] [Address E] [NeZero d]
  (L : Layout E d) (a : Slot E) (S : Finset E) (b : Key E d)

theorem tame_kernel (f : Limits (Fintype.card E) d s) (hh : h+1 ≤ depth s) :
    Tame (kernel L a S b h) (Fintype.card E) (budget s) (kernelCost s) := by
  let T := L.numerator a b ∅ h
  have ht : T ≤ quota d h := L.numerator_le _ _ _ _
  refine ⟨baseDen T,kernelNum d h s,by unfold baseDen; omega,
    (bits_num f hh (baseDen_le ht)).trans ?_,(kernel_bits f hh).trans ?_,?_⟩
  · unfold budget; omega
  · unfold budget; omega
  · exact fun _ _ hx hy => kernel_bounds L a S b f hh (hx.trans f.edges) (hy.trans f.edges)

omit [Address E] in
theorem merge_bound {D : ℕ} {g : Engine (Slot E)} {u : Mix (Slot E)}
    (f : Limits (Fintype.card E) d s)
    (ht : Tame g (Fintype.card E) (budget s) (kernelCost s))
    (p : Profile (Fintype.card E) (2*d*breadth s*(breadth s+1)+1) D u)
    (hD : D.size ≤ 10*grain s) :
    (batchM g (breadth s) (levels d (breadth s)) u).time ≤ mergeCost s := by
  have hm := breadth_pos f.pos
  have hw := p.width.trans (levels_capacity (NeZero.pos d) hm)
  have hu : u.length ≤ candidates s := p.width.trans (Nat.add_le_add_right
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 f.block))) _)
  have hd : (D*breadth s).size ≤ budget s := by
    refine (size_mul_le _ _).trans (le_trans ?_ (bitroom s))
    unfold grain at hD ⊢
    omega
  exact (Nat.le_add_right _ _).trans ((batchM_time ht hw hu p.short p.slice
    (width_room s) hd hm).trans (Nat.mul_le_mul_right _ (tree_size f (NeZero.pos d))))

#print axioms tame_kernel
#print axioms merge_bound
end CriticalCounting.Threshold.Spin.Fast.Meter
