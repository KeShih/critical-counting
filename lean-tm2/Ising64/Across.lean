import Ising64.Branch

/-! Accounting for the branch which restarts at a selected slot. -/
namespace CriticalCounting.Threshold.Spin.Fast.Meter
open Finset Slot CriticalCounting.Ising.Cost CriticalCounting.Ising.Cost.TimeM
open CriticalCounting.Walks.Cost
open CriticalCounting.Walks.Ising CriticalCounting.Walks.Ising.Lists Mixture

variable {E : Type} [DecidableEq E] [Fintype E] {d s : ℕ} [NeZero d]
  {x m : Mix (Slot E)} {t : E → ℚ}
  (f : Limits (Fintype.card E) d s)

include f

omit [NeZero d] f in
theorem unit_cut (C : Finset (Slot E)) (a : Slot E)
    (hx : Stock s d x) (hm : Parcel s m) :
    ∃ F, Slice F (cut C false a 1 x m) ∧ F.size ≤ wordBits s := by
  obtain ⟨D,hD,p⟩ := hx
  have hg := Grid.cut C false a (Integral.one 1) p.grid hm.grid
  rw [mul_one] at hg
  have hp := cut_prob C false a (s := 1) (by norm_num) p.law hm.law
  have hh := size_mul_le D (breadth s)
  have hu := breadth_bits s
  exact ⟨D*breadth s,⟨Nat.mul_pos p.den hm.den,hg,hp.1,hp.2.le⟩,by unfold wordBits; omega⟩

omit [NeZero d] in
theorem takeM_time (hr : Rates t s) (a : Slot E) (P : Finset (Slot E))
    (slot : Option (Slot E)) (hx : Stock s d x) (hm : Parcel s m) :
    (takeM t d a P slot x m).time ≤ takeCost s := by
  cases slot with
  | none =>
    simp only [takeM,time_bind,time_charge,val_charge,takeCost]
    refine Nat.add_le_add (by omega) (trimM_time ?_ (Short.blank _))
    simp [blank,candidates]
  | some b =>
    let C := P ∪ both b
    let r := (d:ℚ)*t b.1
    let v := cut C false a 1 x m
    have hc := cut_bound f C false a hx hm one_pos
      (by rw [size_one]; exact le_trans (by decide) (grain_pos s))
      (Integral.one 1) (by norm_num) (by rw [sizeQ_one]; omega)
    obtain ⟨hL,hs⟩ := cut_capacity f C false a 1 hx hm
    obtain ⟨F,hF,hz⟩ := unit_cut C a hx hm
    have hr' := take_bits f hr b.1
    have hy := signedM_time hF hs (Nat.le_of_succ_le hL) hz
      (r := r) (by unfold r wordBits; omega)
    have hl : (mulR r v).length ≤ candidates s := (signed_rows _ _).trans hL
    have hput := putM_time (a := b) (b := true) hl
    have hp' : (put b true (mulR r v)).length ≤ candidates s := by
      rw [put,List.length_map]; exact hl
    have ht := trimM_time hp' ((signed_short r hs).put b true)
    have hp : P.card ≤ slots s := marks_size f P
    have hd := nat_bits f (le_refl d)
    have hw := (hr b.1).trans (rate_bits s)
    simp only [takeM,takeCost,time_bind,time_charge,val_charge,
      mulQ_time,mulQ_val,cutM_val,signedM_val,putM_val]
    conv_rhs =>
      rw [add_assoc,add_assoc (scalar _),add_assoc (localCut _),add_assoc (signedCost _ _ _)]
    exact Nat.add_le_add (by gcongr)
      (Nat.add_le_add (arithmetic (by omega) (by omega))
      (Nat.add_le_add hc (Nat.add_le_add hy (Nat.add_le_add hput ht))))

#print axioms takeM_val
#print axioms takeM_time
end CriticalCounting.Threshold.Spin.Fast.Meter
