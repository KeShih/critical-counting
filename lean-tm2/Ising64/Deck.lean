import Ising64.Average

/-! Invariants of a stored table, its two input distributions, and the
list about to be compressed. The row denominator depends on the offset
only, so restart pools do not accumulate d different denominators. -/
namespace CriticalCounting.Threshold.Spin.Fast.Meter
open Finset CriticalCounting.Ising.Cost
open CriticalCounting.Walks.Ising CriticalCounting.Walks.Ising.Lists Mixture

variable {E : Type} [Fintype E] {d s : ℕ} {v : Deck E d} {u : Mix (Slot E)}

def Stored (s : ℕ) (v : Deck E d) :=
  ∀ k, Profile (Fintype.card E) (2*breadth s) (space k*breadth s) (v k)

def Stock (s d : ℕ) (x : Mix (Slot E)) :=
  ∃ D, D.size ≤ 3*grain s ∧ Profile (Fintype.card E) (2*d*breadth s) D x

def Result (s d : ℕ) (x : Mix (Slot E)) :=
  ∃ D, D.size ≤ 10*grain s ∧ Profile (Fintype.card E) (actualRows d (breadth s)) D x

abbrev Parcel (s : ℕ) (x : Mix (Slot E)) :=
  Profile (Fintype.card E) (breadth s) (breadth s) x

omit [Fintype E] in
theorem space_pos (k : Key E d) : 0 < space k := Nat.sub_pos_of_lt k.2.2.isLt

theorem stored_base (hs : 1 ≤ s) :
    Stored s (E := E) (d := d) (fun _ => blank) := by
  have hm := breadth_pos hs
  exact fun k => blank_profile _ (by omega) (Nat.mul_pos (space_pos k) hm)

theorem stored_choice (k : Key E d) {x y : Mix (Slot E)} (hx : Parcel s x) (hy : Parcel s y) :
    Profile (Fintype.card E) (2*breadth s) (space k*breadth s) (Mixture.choose k.2.2 x y) := by
  refine ⟨Nat.mul_pos (space_pos k) hx.den,choose_prob _ hx.law hy.law,
    choice_grid _ hx.grid hy.grid,?_,(hx.short.times _).append (hy.short.times _)⟩
  rw [Mixture.choose,combine,List.length_append,times,times,List.length_map,List.length_map,two_mul]
  exact Nat.add_le_add hx.width hy.width

variable [NeZero d]

omit [NeZero d] in
theorem stored_bits (f : Limits (Fintype.card E) d s) (k : Key E d) :
    (space k*breadth s).size ≤ grain s :=
  (size_mul_le _ _).trans ((Nat.add_le_add_right
    (Nat.size_le_size ((Nat.sub_le _ _).trans f.block)) _).trans (by unfold grain; omega))

theorem Stored.left (hv : Stored s v) (f : Limits (Fintype.card E) d s) (k : Key E d) :
    Stock s d (leftChild v k) := by
  rw [leftChild,forward]
  have hn := actual_right (M := breadth s) (NeZero.pos d)
  split
  next h =>
    let b : Key E d := (k.1,k.2.1,⟨k.2.2.val+1,h⟩)
    exact ⟨_,(stored_bits f b).trans (by omega),(hv b).increase le_rfl hn⟩
  · have ht := breadth_pos f.pos
    exact ⟨_,(breadth_bits s).trans (by omega),blank_profile _ (by omega) ht⟩

theorem Stored.at_start (hv : Stored s v) (a : Slot E) (i : Fin d) :
    Profile (Fintype.card E) (2*breadth s) (d*breadth s) (v (start a i)) := by
  simpa only [space,start,Fin.val_zero,tsub_zero] using hv (start a i)

theorem Stored.pool (hv : Stored s v) (f : Limits (Fintype.card E) d s) (a : Slot E) :
    Stock s d (rootMix v a) := by
  have hd := NeZero.pos d
  have hb := block_bits f
  have hm := breadth_bits s
  have hs := (size_mul_le d (d*breadth s)).trans
    (Nat.add_le_add_left (size_mul_le d (breadth s)) _)
  have hp := hv.at_start a
  refine ⟨d*(d*breadth s),by omega, Nat.mul_pos hd (Nat.mul_pos hd (breadth_pos f.pos)),
    pool_prob hd (fun i => (hp i).law),pool_grid _ (fun i => (hp i).grid),?_,
    pool_short _ (fun i => (hp i).short)⟩
  exact (pool_rows _ (fun i => (hp i).width)).trans_eq (by ring)

variable [DecidableEq E] {t : E → ℚ} {x : Mix (Slot E)}

omit [Fintype E] [DecidableEq E] in
theorem rateDen_size (ht : Rates t s) (slot : Option (Slot E)) :
    (rateDen t slot).size ≤ grain s := by
  cases slot with
  | none => change Nat.size 1 ≤ _; rw [size_one]; exact le_trans (by decide) (grain_pos s)
  | some b => exact denom_bits ht _

omit [NeZero d] in
theorem pass_result (ht : Bounded t d) (hr : Rates t s) (j : Fin d) (slot : Option (Slot E))
    (hx : Stock s d x) (hu : Parcel s u) : Result s d (passUpdate t j slot x u) := by
  obtain ⟨D,hD,p⟩ := hx
  have hd := size_mul_le D (breadth s * rateDen t slot)
  have he := size_mul_le (breadth s) (rateDen t slot)
  have hh := rateDen_size hr slot
  have hm := breadth_bits s
  refine ⟨D*(breadth s*rateDen t slot),by omega,Nat.mul_pos p.den
    (Nat.mul_pos hu.den (rateDen_pos _ _)),pass_prob ht j slot p.law hu.law,
    pass_grid _ _ p.grid hu.grid,?_,trim_short _⟩
  rw [passUpdate.eq_def,trim,List.length_map]
  cases slot with
  | none => exact p.width.trans (actual_left _ _)
  | some b =>
    exact (cut_rows _ _ _ _ x u).trans ((Nat.mul_le_mul p.width
      (Nat.add_le_add_right hu.width _)).trans (Nat.le_succ _))

theorem take_result (ht : Bounded t d) (hr : Rates t s) (a : Slot E)
    (P : Finset (Slot E)) (slot : Option (Slot E)) (hx : Stock s d x) (hu : Parcel s u) :
    Result s d (takeUpdate t d a P slot x u) := by
  obtain ⟨D,hD,p⟩ := hx
  have hd := size_mul_le (D*breadth s) (rateDen t slot)
  have he := size_mul_le D (breadth s)
  have hh := rateDen_size hr slot
  have hm := breadth_bits s
  refine ⟨D*breadth s*rateDen t slot,by omega,
    Nat.mul_pos (Nat.mul_pos p.den hu.den) (rateDen_pos _ _),
    take_prob ht (NeZero.pos d) a P slot p.law hu.law,take_grid _ _ _ _ p.grid hu.grid,
    ?_,trim_short _⟩
  rw [takeUpdate.eq_def,trim,List.length_map]
  cases slot with
  | none => exact Nat.le_add_left _ _
  | some b =>
    simp only [put,List.length_map]
    exact (signed_rows _ _).trans (Nat.add_le_add_right
      ((cut_rows _ _ _ _ x u).trans (Nat.mul_le_mul p.width
        (Nat.add_le_add_right hu.width _))) _)

#print axioms Stored.pool
#print axioms pass_result
#print axioms take_result
end CriticalCounting.Threshold.Spin.Fast.Meter
