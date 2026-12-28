import CritFPTAS.CITNM_coreM_time_le
import CritFPTAS.CITNM_whitenM_time
import CritFPTAS.CITNM_wNormM_bound
import CritFPTAS.CITNM_engCM_time
import CritFPTAS.CITNM_Xb_caps

/-! CN-M2, uniform power bounds and rational sums for CITNMDefs.lean:420–551.
The exponent is an index, so bind and table estimates compose before inputs are introduced.
Use the clearing-denominator estimates of HCLevelBase.lean:145–153 for unrelated entries. -/

set_option maxHeartbeats 400000
set_option linter.unusedSectionVars false

namespace CritFPTAS.CITNM.cx

open CriticalCounting.Ising.Cost CriticalCounting.Ising.Cost.TimeM CriticalCounting.Walks.Cost
open CriticalCounting.Walks.Solve (readM)
open CritFPTAS.EngA CritFPTAS.KLA CritFPTAS.KEnum CritFPTAS.CITN

variable {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}

variable {S x y a b : ℕ}

/-- Power bookkeeping for CITNM_whitenM_time.lean:25–41. -/
structure Bd (S x a : ℕ) : Prop where
  two : 2 ≤ S
  le : x ≤ S ^ a

theorem base (hS : 2 ≤ S) {n : ℕ} (hn : n ≤ S) : Bd S n 1 := ⟨hS, hn.trans WT.pw_one⟩
theorem num (hS : 2 ≤ S) (n : ℕ) : Bd S n n :=
  ⟨hS, Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hS n)⟩
theorem pwr (hS : 2 ≤ S) (e : ℕ) : Bd S (S ^ e) e := ⟨hS, le_rfl⟩

namespace Bd

theorem sub (hx : Bd S x a) (h : y ≤ x) : Bd S y a := ⟨hx.two, h.trans hx.le⟩
theorem up (hx : Bd S x a) (h : a ≤ b) : Bd S x b := ⟨hx.two, WT.pw_le hx.two hx.le h⟩
theorem add (hx : Bd S x a) (hy : Bd S y b) : Bd S (x + y) (a + b + 1) :=
  ⟨hx.two, WT.pw_add hx.two (hx.up (Nat.le_add_right a b)).le (hy.up (Nat.le_add_left b a)).le⟩
theorem mul (hx : Bd S x a) (hy : Bd S y b) : Bd S (x * y) (a + b) :=
  ⟨hx.two, WT.pw_mul hx.le hy.le⟩
theorem pow (hx : Bd S x a) (k : ℕ) : Bd S (x ^ k) (a * k) :=
  ⟨hx.two, WT.pw_pow k hx.le⟩
theorem plus (hx : Bd S x a) (k : ℕ) : Bd S (x + k) (a + k + 1) := hx.add (num hx.two k)
theorem times (hx : Bd S x a) (k : ℕ) : Bd S (k * x) (k + a) := (num hx.two k).mul hx
theorem bits (hx : Bd S x a) : Bd S (Nat.size x) a := hx.sub (size_le_self _)
theorem cast (hx : Bd S x a) : Bd S (sizeQ (x : ℚ)) (a + 1 + 1) :=
  (hx.bits.plus 1).sub (sizeQ_natCast _).le
theorem bmul (hx : Bd S (Nat.size x) a) (hy : Bd S (Nat.size y) b) :
    Bd S (Nat.size (x * y)) (a + b + 1) := (hx.add hy).sub (size_mul_le _ _)
theorem bpow (hx : Bd S (Nat.size x) a) (hy : Bd S y b) :
    Bd S (Nat.size (x ^ y)) (b + a + 1 + 1) := ((hy.mul hx).plus 1).sub (size_pow_le _ _)
theorem grid {z : ℚ} (hx : Bd S (Nat.size x) a) (hp : 0 < x) (hg : OnGrid x 1 z) :
    Bd S (sizeQ z) (a + a + 1) := by
  have h := hg.sizeQ_le hp
  simp only [gsz, one_mul] at h
  exact (hx.add hx).sub h

variable {u v : ℚ}
theorem qmul (hu : Bd S (sizeQ u) a) (hv : Bd S (sizeQ v) b) :
    Bd S (sizeQ (u * v)) (a + b + 1) := (hu.add hv).sub (sizeQ_mul_le _ _)
theorem qdiv (hu : Bd S (sizeQ u) a) (hv : Bd S (sizeQ v) b) :
    Bd S (sizeQ (u / v)) (a + b + 1) := (hu.add hv).sub (sizeQ_div_le _ _)
theorem qadd (hu : Bd S (sizeQ u) a) (hv : Bd S (sizeQ v) b) :
    Bd S (sizeQ (u + v)) (2 + (a + b + 1) + 1 + 1) :=
  (((hu.add hv).times 2).plus 1).sub (sizeQ_add_le _ _)
theorem qpow (hu : Bd S (sizeQ u) a) (hx : Bd S x b) :
    Bd S (sizeQ (u ^ x)) (b + a + 2 + 1) := ((hx.mul hu).plus 2).sub (sizeQ_pow_le _ _)
theorem arith (hu : Bd S (sizeQ u) a) (hv : Bd S (sizeQ v) b) :
    Bd S ((sizeQ u + sizeQ v + 1) ^ 2) ((a + b + 1 + 1 + 1) * 2) :=
  ((hu.add hv).plus 1).pow 2

theorem bind {α β : Type} {m : TimeM α} {f : α → TimeM β}
    (h : Bd S m.time a) (k : Bd S (f m.val).time b) :
    Bd S (m >>= f).time (a + b + 1) := by rw [time_bind]; exact h.add k

theorem tab {α : Type} {f : Fin x → TimeM α}
    (hx : Bd S x a) (hf : ∀ i, Bd S (f i).time b) :
    Bd S (tabF f).time (a + (b + 1 + 1) + 1 + 1) :=
  ((hx.mul ((pwr hx.two b).plus 1)).plus 1).sub (tabF_time_le f fun i => (hf i).le)

theorem read {α : Type} (hx : Bd S x a) (f : Fin x → α) (i : Fin x) :
    Bd S (readF f i).time a := hx.sub i.isLt

theorem mat (hx : Bd S x a) (hy : Bd S y b) (M : Matrix (Fin x) (Fin y) ℚ)
    (i : Fin x) (j : Fin y) : Bd S (readM M i j).time (a + b + 1) :=
  (hx.add hy).sub (show i.val + j.val + 2 ≤ x + y from by omega)

end Bd

theorem oneQ (hS : 2 ≤ S) : Bd S (sizeQ 1) 2 := (num hS 2).sub sizeQ_one.le
theorem zeroQ (hS : 2 ≤ S) : Bd S (sizeQ 0) 1 := (num hS 1).sub sizeQ_zero.le

/-- Time plus output size, for a rational-valued computation. -/
abbrev QB (S : ℕ) (m : TimeM ℚ) (a : ℕ) := Bd S (m.time + sizeQ m.val) a

theorem Bd.tm {m : TimeM ℚ} (h : QB S m a) : Bd S m.time a :=
  h.sub (Nat.le_add_right _ _)
theorem Bd.sz {m : TimeM ℚ} (h : QB S m a) : Bd S (sizeQ m.val) a :=
  h.sub (Nat.le_add_left _ _)
theorem Bd.qbind {α : Type} {m : TimeM α} {f : α → TimeM ℚ}
    (h : Bd S m.time a) (k : QB S (f m.val) b) :
    QB S (m >>= f) (a + b + 1) := by
  unfold QB
  rw [time_bind, val_bind, Nat.add_assoc]
  exact h.add k

theorem qzero (hS : 2 ≤ S) (e : ℕ) : QB S (pure 0) e := by
  unfold QB
  rw [time_pure, val_pure, zero_add, sizeQ_zero]
  exact ⟨hS, Nat.one_le_pow _ _ (by omega)⟩

theorem sum_bound (a b : ℕ) : ∃ e : ℕ, ∀ {S n : ℕ} {f : Fin n → TimeM ℚ},
    Bd S n a → (∀ i, QB S (f i) b) → QB S (sumF f) e := by
  apply Exists.intro
  intro S n f hn hf
  have hb := pwr hn.two b
  have hs := (((hn.mul hb).times 2).add hb |>.add hn.bits).plus 4
  have ht := hn.mul (hb.add (((hs.times 2).plus 1).pow 2))
  exact (ht.add hs).sub (Nat.add_le_add
    (sumF_time_sz f le_rfl (fun i => (hf i).tm.le) (fun i => (hf i).sz.le))
    (sizeQ_sumF_le f (fun i => (hf i).sz.le) le_rfl))

end CritFPTAS.CITNM.cx
