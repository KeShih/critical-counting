import Ising64.Sizes

/-! Word lengths for rounded couplings and for all transient grids. -/
namespace CriticalCounting.Threshold.Spin.Fast.Meter
open CriticalCounting.Ising.Cost

def rateBits (s : ℕ) := 32*s+256
def grain (s : ℕ) := (unitSize s).size + (breadth s).size + rateBits s + 4
def spanRows (s : ℕ) := 2 * unitSize s * breadth s
def candidates (s : ℕ) := spanRows s * (breadth s + 1) + 1
def treeSize (s : ℕ) := 64 * unitSize s * breadth s
def actualRows (d M : ℕ) := 2*d*M*(M+1)+1

variable {m d s : ℕ} {E : Type}

def Rates (t : E → ℚ) (s : ℕ) := ∀ e, sizeQ (t e) ≤ rateBits s

theorem grain_pos (s : ℕ) : 4 ≤ grain s := Nat.le_add_left _ _
theorem breadth_bits (s : ℕ) : (breadth s).size ≤ grain s := by unfold grain; omega
theorem rate_bits (s : ℕ) : rateBits s ≤ grain s := by unfold grain; omega
theorem block_bits (f : Limits m d s) : d.size ≤ grain s :=
  (Nat.size_le_size f.block).trans (by unfold grain; omega)

theorem actual_limit (f : Limits m d s) : actualRows d (breadth s) ≤ candidates s :=
  Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
    (Nat.mul_le_mul_left _ f.block))) _

theorem actual_left (d M : ℕ) : 2*d*M ≤ actualRows d M :=
  (Nat.le_mul_of_pos_right _ (Nat.succ_pos M)).trans (Nat.le_succ _)

theorem actual_right {d M : ℕ} (hd : 0 < d) : 2*M ≤ 2*d*M :=
  Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ hd)

theorem nat_bits {a : ℕ} (f : Limits m d s) (ha : a ≤ d) :
    sizeQ (a:ℚ) ≤ grain s+1 := by
  rw [sizeQ_natCast]
  exact Nat.add_le_add_right ((Nat.size_le_size ha).trans (block_bits f)) _

theorem offset_bits (f : Limits m d s) (j : Fin d) :
    sizeQ ((d:ℚ)-j.val-1) ≤ 8*grain s+15 := by
  have ha := nat_bits f j.isLt.le
  have hd := nat_bits f (le_refl d)
  have h₁ := sizeQ_sub_le d j.val
  have h₂ := sizeQ_sub_le ((d:ℚ)-j.val) 1
  rw [sizeQ_one] at h₂
  omega

theorem pass_bits {t : E → ℚ} (f : Limits m d s) (ht : Rates t s)
    (j : Fin d) (e : E) : sizeQ (((d:ℚ)-j.val-1)*t e) ≤ 10*grain s+10 := by
  have hh := offset_bits f j
  have hr := ht e
  unfold grain at hh ⊢
  unfold rateBits at hh hr ⊢
  have hx := sizeQ_mul_le ((d:ℚ)-j.val-1) (t e)
  omega

theorem take_bits {t : E → ℚ} (f : Limits m d s) (ht : Rates t s)
    (e : E) : sizeQ ((d:ℚ)*t e) ≤ 10*grain s+10 := by
  have hh := nat_bits f (le_refl d)
  have hr := (ht e).trans (rate_bits s)
  exact (sizeQ_mul_le _ _).trans (by omega)

theorem denom_bits {t : E → ℚ} (ht : Rates t s) (e : E) :
    (t e).den.size ≤ grain s :=
  (Nat.le_add_left _ _).trans ((ht e).trans (rate_bits s))

#print axioms pass_bits
end CriticalCounting.Threshold.Spin.Fast.Meter
