import Ising64.Cut
import Ising64.Deck

/-! A branch computation uses one marked cut. The pass branch carries
the rate inside the cut. The take branch uses a unit rate inside and
multiplies once after the cut. -/
namespace CriticalCounting.Threshold.Spin.Fast.Meter
open Finset Slot CriticalCounting.Ising.Cost CriticalCounting.Ising.Cost.TimeM
open CriticalCounting.Walks.Cost
open CriticalCounting.Walks.Ising CriticalCounting.Walks.Ising.Lists Mixture

variable {E : Type} [DecidableEq E] {d s : ℕ}

def passM (t : E → ℚ) (j : Fin d) (slot : Option (Slot E)) (x m : Mix (Slot E)) :
    TimeM (Mix (Slot E)) := do
  let u ← match slot with
    | none => TimeM.charge x 2
    | some b => do
      let c ← TimeM.charge (both b,t b.1) 10
      let r ← subQ d j.val
      let a ← subQ r 1
      let w ← mulQ a c.2
      cutM c.1 true (opp b) w x m
  trimM u

def takeM (t : E → ℚ) (d : ℕ) (a : Slot E) (P : Finset (Slot E))
    (slot : Option (Slot E)) (x m : Mix (Slot E)) : TimeM (Mix (Slot E)) := do
  let u ← match slot with
    | none => TimeM.charge blank 2
    | some b => do
      let c ← TimeM.charge (P ∪ both b, t b.1) (10*(P.card+1)^2+10)
      let w ← mulQ d c.2
      let v ← cutM c.1 false a 1 x m
      let y ← signedM w v
      putM b true y
  trimM u

@[simp] theorem passM_val (t : E → ℚ) (j : Fin d) (slot : Option (Slot E)) (x m : Mix (Slot E)) :
    (passM t j slot x m).val = passUpdate t j slot x m := by
  cases slot <;> simp [passM,passUpdate]

@[simp] theorem takeM_val (t : E → ℚ) (d : ℕ) (a : Slot E) (P : Finset (Slot E))
    (slot : Option (Slot E)) (x m : Mix (Slot E)) :
    (takeM t d a P slot x m).val = takeUpdate t d a P slot x m := by
  cases slot <;> simp [takeM,takeUpdate]

def wordBits (s : ℕ) := 8*grain s
def localCut (s : ℕ) := cutCost (labels s) (spanRows s) (breadth s) (wordBits s)
def localTrim (s : ℕ) := trimCost (candidates s) (labels s+labels s+1)
def passCost (s : ℕ) :=
  let a := scalar (grain s)
  (10+(a+(a+(a+localCut s))))+localTrim s

def takeCost (s : ℕ) :=
  (10*(slots s+1)^2+10 + (scalar (grain s) + (localCut s +
    (signedCost (labels s+labels s) (candidates s) (wordBits s) +
      putCost (candidates s))))) + localTrim s

variable [Fintype E] {x m : Mix (Slot E)} {t : E → ℚ}
  (f : Limits (Fintype.card E) d s)

omit [DecidableEq E] in
theorem stock_bound {D : ℕ}
    (p : Profile (Fintype.card E) (2*d*breadth s) D x)
    (h : Limits (Fintype.card E) d s) :
    Profile (labels s) (spanRows s) D x :=
  p.increase h.edges (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h.block))

include f

omit [DecidableEq E] in
theorem marks_size (C : Finset (Slot E)) : C.card ≤ 2*labels s :=
  (card_le_univ _).trans (slots_le f)

theorem cut_bound {r : ℚ} {R : ℕ} (C : Finset (Slot E)) (keep : Bool) (a : Slot E)
    (hx : Stock s d x) (hm : Parcel s m)
    (hp : 0 < R) (hR : R.size ≤ grain s) (hg : Integral R r)
    (hs : |r| ≤ 1) (hr : sizeQ r ≤ 10*grain s+10) :
    (cutM C keep a r x m).time ≤ localCut s := by
  obtain ⟨D,hD,p⟩ := hx
  have hM := breadth_bits s
  have hd := size_mul_le (breadth s) R
  unfold localCut wordBits
  exact cutM_time keep a (stock_bound p f) (hm.increase f.edges le_rfl)
    (marks_size f C) (by omega) (by omega) hp hg (by omega) hs (by omega)

theorem cut_capacity (C : Finset (Slot E)) (keep : Bool) (a : Slot E) (r : ℚ)
    (hx : Stock s d x) (hm : Parcel s m) :
    (cut C keep a r x m).length+1 ≤ candidates s ∧
    Short (labels s+labels s) (cut C keep a r x m) := by
  obtain ⟨_,_,p⟩ := hx
  have h := stock_bound p f
  exact ⟨Nat.add_le_add_right ((cut_rows _ _ _ _ _ _).trans
    (Nat.mul_le_mul h.width (Nat.add_le_add_right hm.width _))) _,
    cut_short _ _ _ _ h.short (hm.short.enlarge f.edges)⟩

theorem passM_time (ht : Bounded t d) (hr : Rates t s) (j : Fin d) (slot : Option (Slot E))
    (hx : Stock s d x) (hm : Parcel s m) :
    (passM t j slot x m).time ≤ passCost s := by
  cases slot with
  | none =>
    obtain ⟨_,_,p⟩ := hx
    have hx' := (p.width.trans (actual_left _ _)).trans (actual_limit f)
    have hh := p.short.enlarge f.edges
    simp only [passM,time_bind,time_charge,val_charge,passCost]
    exact Nat.add_le_add (by omega) (trimM_time hx' (hh.enlarge (by omega)))
  | some b =>
    let r := ((d:ℚ)-j.val-1)*t b.1
    have hi : Integral (t b.1).den r := by
      have h := Integral.self (t b.1)
      unfold r
      rw [sub_mul,sub_mul,one_mul]
      exact ((h.mul_nat _).sub (h.mul_nat _)).sub h
    have hc := cut_bound f (both b) true (opp b) hx hm (Rat.den_pos _)
      (denom_bits hr _) hi (ht.pass j _) (pass_bits f hr j _)
    obtain ⟨hL,hs⟩ := cut_capacity f (both b) true (opp b) r hx hm
    have hT := trimM_time (Nat.le_of_succ_le hL)
      (hs.enlarge (Nat.le_succ _))
    have hd := nat_bits f (le_refl d)
    have hj := nat_bits f j.isLt.le
    have ha := sizeQ_sub_le d j.val
    have hb := offset_bits f j
    have hw := (hr b.1).trans (rate_bits s)
    have hu := sizeQ_one
    simp only [passM,passCost,time_bind,time_charge,val_charge,
      subQ_time,subQ_val,mulQ_time,mulQ_val,cutM_val]
    conv_rhs =>
      rw [add_assoc,add_assoc (scalar _),add_assoc (scalar _),add_assoc (scalar _)]
    exact Nat.add_le_add le_rfl
      (Nat.add_le_add (arithmetic (by omega) (by omega))
      (Nat.add_le_add (arithmetic (by omega) (by omega))
      (Nat.add_le_add (arithmetic (by omega) (by omega)) (Nat.add_le_add hc hT))))

#print axioms passM_val
#print axioms passM_time
end CriticalCounting.Threshold.Spin.Fast.Meter
