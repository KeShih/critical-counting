import Ising64.Query
import Ising64.Sums

/-! Compute a conditional Gram entry. A pair of positions costs at
most two avoidance tables. Counting even the nonmatching pairs in this
upper bound avoids any assumption about duplicate labels. -/
namespace CriticalCounting.Threshold.Spin.Fast.Meter
open Finset CriticalCounting.Ising.Cost CriticalCounting.Ising.Cost.TimeM
open CriticalCounting.Walks.Cost CriticalCounting.Walks.Ising CriticalCounting.Walks.Ising.Lists

abbrev Item (E : Type) := Slot E × Bool × Finset E

variable {E : Type} [DecidableEq E] {d s : ℕ} [NeZero d]

def prefixItems (S : Finset E) : SList (Slot E) → TimeM (List (Item E))
  | [] => TimeM.charge [] 1
  | (a,b) :: l => do
    let H ← TimeM.charge (insert a.1 S) (4*(S.card+1))
    let xs ← prefixItems H l
    TimeM.charge ((a,b,S) :: xs) 2

@[simp] theorem prefixItems_val (S : Finset E) (x : SList (Slot E)) :
    (prefixItems S x).val = terms (network E) S x := by
  induction x generalizing S with
  | nil => rfl
  | cons p l ih =>
    rcases p with ⟨a,b⟩
    simp [prefixItems,ih,terms,network]

theorem prefixItems_length (S : Finset E) (x : SList (Slot E)) :
    (prefixItems S x).val.length = x.length := by
  rw [prefixItems_val]
  induction x generalizing S <;> simp [terms, *]

def signedDifference (a b : Bool) (x y : ℚ) : TimeM ℚ := do
  let z ← subQ x y
  TimeM.charge (sgnK a * sgnK b * z) (sizeQ z+3)

theorem signed_wit {B D : ℕ} {x y : ℚ} (hx : Wit x D B) (hy : Wit y D B) (a b : Bool) :
    Wit (signedDifference a b x y).val D (B+B) := by
  have h := hx.sub hy
  cases a <;> cases b <;> simp [signedDifference,sgnK,h,hy.sub hx]

def diffCost (z : ℕ) := (2*z+1)^2 + (2*(2*z)+1+3)

theorem signed_time {z : ℕ} {x y : ℚ} (hx : sizeQ x ≤ z) (hy : sizeQ y ≤ z) (a b : Bool) :
    (signedDifference a b x y).time ≤ diffCost z := by
  simp only [signedDifference,time_bind,subQ_time,subQ_val,time_charge,diffCost]
  have h := sizeQ_sub_le x y
  exact Nat.add_le_add (Nat.pow_le_pow_left (by omega) 2) (by omega)

variable [Fintype E] [Address E] (L : Layout E d) (a : Slot E) (S : Finset E) (b : Key E d)
  (h T : ℕ)

def term (l r : Item E) : TimeM ℚ := do
  let same ← TimeM.charge (decide (l.1 = r.1)) 2
  if same then
    let H ← TimeM.charge (l.2.2 ∪ r.2.2) (4*(l.2.2.card+1)*(r.2.2.card+1))
    let H' ← TimeM.charge (insert l.1.1 H) (4*(H.card+1))
    let x ← ask L a S b h T H
    let y ← ask L a S b h T H'
    signedDifference l.2.1 r.2.1 x y
  else TimeM.charge 0 1

@[simp] theorem term_val (l r : Item E) :
    (term L a S b h T l r).val = dotTerm (network E) (query L a S b h T) l r := by
  by_cases he : l.1 = r.1 <;>
    simp [term,dotTerm,signedDifference,he,network]

def baseDen (T : ℕ) := max T 1
def termCost (s : ℕ) := 2+(4*(labels s+1)*(labels s+1) +
  (4*(labels s+1) + (askCost s + (askCost s + diffCost (countBits s + countBits s))))) + 1

theorem term_wit (l r : Item E) :
    Wit (term L a S b h T l r).val (baseDen T) (quota d h + quota d h) := by
  rw [term,val_bind,val_charge]
  split
  · simp only [val_bind,val_charge,ask_val]
    exact signed_wit (query_wit _ _ _ _ _ _ _) (query_wit _ _ _ _ _ _ _) _ _
  · exact (Wit.zero (by unfold baseDen; omega)).mono (Nat.zero_le _)

variable {h T}

theorem baseDen_le (hT : T ≤ quota d h) : baseDen T ≤ quota d h := by
  have := NeZero.pos d
  exact max_le hT (by unfold quota; exact Nat.succ_le_of_lt (by positivity))

theorem term_time (l r : Item E) (f : Limits (Fintype.card E) d s)
    (hh : h+1 ≤ depth s) (hT : T ≤ quota d h) :
    (term L a S b h T l r).time ≤ termCost s := by
  have hc (x : Finset E) := (card_le_univ x).trans f.edges
  have hb := bits_pow f hh
  have hz := bits_num f hh (baseDen_le hT)
  have hu (x : Finset E) : sizeQ (ask L a S b h T x).val ≤ countBits s + countBits s := by
    rw [ask_val]
    exact (query_wit _ _ _ _ _ _ _).sizeQ_le.trans (Nat.add_le_add hb hz)
  have hs (x : Finset E) := ask_time L a S b h T x f hh hT
  rw [term,time_bind,time_charge,val_charge,termCost]
  split
  · simp only [time_bind,time_charge,val_charge]
    apply le_trans _ (Nat.le_add_right _ 1)
    refine Nat.add_le_add le_rfl (Nat.add_le_add ?_ (Nat.add_le_add ?_ (Nat.add_le_add
      (hs _) (Nat.add_le_add (hs _) (signed_time (hu _) (hu _) _ _)))))
    · exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.add_le_add_right (hc _) _))
        (Nat.add_le_add_right (hc _) _)
    · exact Nat.mul_le_mul_left _ (Nat.add_le_add_right (hc _) _)
  · rw [time_charge]
    exact Nat.add_le_add_right (Nat.le_add_right _ _) _

omit [NeZero d] [Address E] in
theorem prefixItems_time (f : Limits (Fintype.card E) d s) (x : SList (Slot E)) :
    (prefixItems S x).time ≤ 1 + x.length*(4*(labels s+1)+2) := by
  induction x generalizing S with
  | nil => simp [prefixItems]
  | cons p l ih =>
    rcases p with ⟨u,v⟩
    have hc := (card_le_univ S).trans f.edges
    have hu := ih (insert u.1 S)
    simp only [prefixItems,time_bind,val_charge,time_charge,List.length_cons]
    rw [Nat.succ_mul l.length]
    omega

#print axioms term_wit
#print axioms term_time
end CriticalCounting.Threshold.Spin.Fast.Meter
