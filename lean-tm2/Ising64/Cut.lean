import Ising64.Signed
import Ising64.Streams
import Ising64.Widths

/-! Stop the scan of an input row at the first marked slot.
The right input is used at most once in this recursion. -/
namespace CriticalCounting.Threshold.Spin.Fast.Meter
open Finset CriticalCounting.Ising.Cost CriticalCounting.Ising.Cost.TimeM
open CriticalCounting.Walks.Cost
open CriticalCounting.Walks.Ising CriticalCounting.Walks.Ising.Lists Mixture

variable {A : Type} [DecidableEq A] {n W X D F R z : ℕ} {x m : Mix A} {r : ℚ}

def retryM (a b : A) (σ : Bool) (r : ℚ) (m : Mix A) : TimeM (Mix A) :=
  if b = a then signedM (signedRate σ r) m else TimeM.charge blank 1

@[simp] theorem retryM_val (a b : A) (σ : Bool) (r : ℚ) (m : Mix A) :
    (retryM a b σ r m).val = retryMix a b σ r m := by
  unfold retryM retryMix
  split <;> simp

theorem retry_rows (a b : A) (σ : Bool) (r : ℚ) (m : Mix A) :
    (retryMix a b σ r m).length ≤ m.length + 1 := by
  unfold retryMix
  split
  · exact signed_rows _ _
  · simp [blank]

def singleM (C : Finset A) (keep : Bool) (a : A) (r : ℚ) (m : Mix A) :
    SList A → TimeM (Mix A)
  | [] => TimeM.charge blank 1
  | (b,σ)::l => do
    let seen ← TimeM.charge (decide (b ∈ C)) (4*C.card+9)
    if seen then
      let u ← retryM a b σ r m
      if keep then putM b σ u else TimeM.charge u 1
    else
      let u ← singleM C keep a r m l
      putM b σ u

@[simp] theorem singleM_val (C : Finset A) (keep : Bool) (a : A) (r : ℚ) (m : Mix A)
    (l : SList A) : (singleM C keep a r m l).val = cutOne C keep a r m l := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    obtain ⟨b,σ⟩ := p
    cases keep <;> by_cases h : b ∈ C <;> simp [singleM,h,cutOne,ih]

def scanCost (n W z : ℕ) := (4*(2*n)+9)+(signedCost n W z+1)+(putCost (W+1)+1)
def singleCost (n W z : ℕ) := (n+1)*scanCost n W z

theorem singleM_time {C : Finset A} (keep : Bool) (a : A)
    (h : Profile n W F m) (hc : C.card ≤ 2*n) (hd : F.size ≤ z)
    (hr : sizeQ r ≤ 10*z+10) (l : SList A) :
    (singleM C keep a r m l).time ≤ (l.length+1)*scanCost n W z := by
  induction l with
  | nil => simp only [singleM,time_charge,List.length_nil,zero_add,one_mul,scanCost]; omega
  | cons p l ih =>
    obtain ⟨b,σ⟩ := p
    have ht : (retryM a b σ r m).time ≤ signedCost n W z + 1 := by
      rw [retryM]
      split
      · refine (signedM_time h.slice h.short h.width hd ?_).trans (Nat.le_succ _)
        unfold signedRate; split
        · rwa [sizeQ_neg]
        · exact hr
      · rw [time_charge]; omega
    have hu : (retryMix a b σ r m).length ≤ W+1 :=
      (retry_rows _ _ _ _ _).trans (Nat.add_le_add_right h.width _)
    have hv := putM_time (a := b) (b := σ) hu
    have hx := putM_time (a := b) (b := σ) ((single_rows C keep a r m l).trans
      (Nat.add_le_add_right h.width 1))
    rw [singleM,time_bind,time_charge,List.length_cons,Nat.succ_mul (l.length+1)]
    split
    · rw [time_bind,retryM_val]
      split
      · unfold scanCost; omega
      · rw [time_charge]; unfold scanCost; omega
    · rw [time_bind,singleM_val]
      unfold scanCost at ih ⊢
      omega

def cutM (C : Finset A) (keep : Bool) (a : A) (r : ℚ) (x m : Mix A) : TimeM (Mix A) :=
  flatM (fun p => do
    let u ← singleM C keep a r m p.2
    timesM p.1 u) x

@[simp] theorem cutM_val (C : Finset A) (keep : Bool) (a : A) (r : ℚ) (x m : Mix A) :
    (cutM C keep a r x m).val = cut C keep a r x m := by
  simp only [cutM,flatM_val,val_bind,singleM_val,timesM_val,cut,Mixture.bind]

def cutCost (n X W z : ℕ) :=
  flatCost X (W+1) (singleCost n W z + timesCost (W+1) z)

theorem cutM_time {C : Finset A} (keep : Bool) (a : A)
    (hx : Profile n X D x) (hm : Profile n W F m) (hc : C.card ≤ 2*n)
    (hd : D.size ≤ z) (hf : F.size ≤ z) (hp : 0 < R) (hg : Integral R r)
    (hfR : (F*R).size ≤ z) (hs : |r| ≤ 1) (hr : sizeQ r ≤ 10*z+10) :
    (cutM C keep a r x m).time ≤ cutCost n X W z := by
  unfold cutM cutCost
  refine flatM_time hx.width ?_
  intro p hy
  have hw := hx.slice.width hd p hy
  have hl := (single_rows C keep a r m p.2).trans (Nat.add_le_add_right hm.width 1)
  have hu := cutOne_prob C keep a hs hm.law p.2
  have hv : Slice (F*R) (cutOne C keep a r m p.2) :=
    ⟨Nat.mul_pos hm.den hp,Grid.one_cut C keep a hg hm.grid _,hu.1,hu.2.le⟩
  simp only [time_bind,val_bind,singleM_val,timesM_val,times,List.length_map]
  exact ⟨Nat.add_le_add ((singleM_time keep a hm hc hf hr p.2).trans
    (Nat.mul_le_mul_right _ (Nat.add_le_add_right (hx.short _ hy) _)))
    (hv.scale_time (by omega) hfR hl),hl⟩

#print axioms cutM_val
#print axioms cutM_time
end CriticalCounting.Threshold.Spin.Fast.Meter
