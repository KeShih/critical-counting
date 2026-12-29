import Ising64.Sizes

/-!
A counted elimination of the histories. At each layer, sum the d
possible rotations once per arrival, then look up the sum for every
state which restarts at that arrival. The layout is stored by key.
-/
namespace CriticalCounting.Threshold.Spin.Fast.Meter
open Finset CriticalCounting.Ising.Cost CriticalCounting.Ising.Cost.TimeM

variable {E : Type} {d s : ℕ} [NeZero d]

def gather (u : Counts E d) (a : Slot E) : TimeM ℕ := do
  let xs ← TimeM.charge (List.ofFn fun i => u (start a i)) (1+6*d)
  tally xs

@[simp] theorem gather_val (u : Counts E d) (a : Slot E) :
    (gather u a).val = (List.ofFn fun i => u (start a i)).sum := by
  simp [gather]

variable [DecidableEq E] (L : Layout E d)

/-- A forbidden-set lookup can use a linear scan of H. The forward
pointer, next arrival, and restart sum are direct lookups. -/
def cell (H : Finset E) (u : Counts E d) (R : Slot E → ℕ) (k : Key E d) : TimeM ℕ := do
  let p ← rect (d^2) (forward 0 u k)
  let v ← addN p (R (L.nextArrival k))
  TimeM.charge (if allowed (L.slot k) H then v else 0) (24+4*H.card)

variable [Fintype E] [Address E]

def counters (b : Key E d) (H : Finset E) : ℕ → TimeM (Counts E d)
  | 0 => tab (fun k => TimeM.charge (if k = b then space k else 0) 6)
  | h+1 => do
    let u ← counters b H h
    let R ← tab (gather u)
    tab (cell L H u R)

def total (a : Slot E) (b : Key E d) (H : Finset E) (h : ℕ) : TimeM ℕ := do
  let u ← counters L b H h
  gather u a

variable (b : Key E d) (H : Finset E)

@[simp] theorem counters_val (h : ℕ) :
    (counters L b H h).val = L.count b H h := by
  induction h with
  | zero => simp [counters,Layout.count]
  | succ h ih =>
    simp only [counters,val_bind,ih,tab_val,gather_val,Layout.count]
    funext k
    rfl

@[simp] theorem total_val (a : Slot E) (h : ℕ) :
    (total L a b H h).val = L.numerator a b H h := by
  simp [total,Layout.numerator]

def rowCost (s : ℕ) := 1+6*unitSize s + (1 + unitSize s * (2*countBits s+4))
def cellCost (s : ℕ) := 4*(smallBits s+1)*(countBits s+1) +
  (countBits s + countBits s + 1 + (24+4*labels s))
def layerCost (s : ℕ) :=
  (1+slots s*(rowCost s+8)) + (1+keys s*(cellCost s+8))
def setupCost (s : ℕ) := 1 + keys s*(6+8)
def totalCost (s : ℕ) := setupCost s + depth s*layerCost s + rowCost s

variable (f : Limits (Fintype.card E) d s) {h : ℕ}
include f
omit [Address E] in
theorem gather_time (a : Slot E) (hh : h+1 ≤ depth s) :
    (gather (L.count b H h) a).time ≤ rowCost s := by
  have ht := bits_num f hh (L.numerator_le a b H h)
  unfold Layout.numerator at ht
  have hv := tally_time ht
  rw [List.length_ofFn] at hv
  simp only [gather,time_bind,time_charge,val_charge]
  exact Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left _ f.block) _)
    (hv.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ f.block) _))

omit [Address E] in
theorem forward_bits (k : Key E d) (hh : h+1 ≤ depth s) :
    (forward 0 (L.count b H h) k).size ≤ countBits s := by
  unfold forward
  split
  · exact bits_cell f hh (L.count_le _ _ _ _)
  · simp

omit [Address E] in
theorem forward_scaled (k : Key E d) (hh : h+1+1 ≤ depth s) :
    (d^2 * forward 0 (L.count b H h) k).size ≤ countBits s := by
  unfold forward
  split
  next hj =>
    let k' : Key E d := (k.1,k.2.1,⟨k.2.2.val+1,hj⟩)
    apply bits_cell (k := k') f hh
    rw [scaleAt,pow_succ' (d^2) h,mul_left_comm (space k')]
    exact Nat.mul_le_mul_left _ (L.count_le b H h k')
  · simp

omit [Address E] in
theorem cell_time (k : Key E d) (hh : h+1+1 ≤ depth s) :
    (cell L H (L.count b H h) (fun a => L.numerator a b H h) k).time ≤ cellCost s := by
  have hh' : h+1 ≤ depth s := by omega
  have hR := bits_num f hh' (L.numerator_le (L.nextArrival k) b H h)
  have hP := forward_scaled L b H f k hh
  have hH := (card_le_univ H).trans f.edges
  have hU := forward_bits L b H f k hh'
  have hd := bits_small f
  simp only [cell,time_bind,rect_val,rect_time,addN,time_charge,sizeN,cellCost]
  gcongr

theorem counters_time (hh : h+1 ≤ depth s) :
    (counters L b H h).time ≤ setupCost s + h*layerCost s := by
  induction h with
  | zero =>
    rw [counters,zero_mul,add_zero]
    refine (tab_time (u := 6) (fun _ => le_rfl)).trans ?_
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (keys_le f)) _
  | succ h ih =>
    have hh' : h+1 ≤ depth s := by omega
    rw [counters,time_bind,counters_val,time_bind,tab_val]
    simp only [gather_val]
    have h₁ := tab_time (fun a => gather_time L b H f a hh')
    have h₂ := tab_time (fun k => cell_time L b H f k hh)
    rw [Nat.succ_mul,← add_assoc (setupCost s),layerCost]
    refine Nat.add_le_add (ih hh') (Nat.add_le_add (h₁.trans ?_) (h₂.trans ?_))
    · exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (slots_le f)) _
    · exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (keys_le f)) _

theorem total_time (a : Slot E) (hh : h+1 ≤ depth s) :
    (total L a b H h).time ≤ totalCost s := by
  rw [total,time_bind,counters_val]
  exact Nat.add_le_add ((counters_time L b H f hh).trans
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega : h ≤ depth s)) _))
    (gather_time L b H f a hh)

#print axioms total_val
#print axioms total_time
end CriticalCounting.Threshold.Spin.Fast.Meter
