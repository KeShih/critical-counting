import FPTASBoth.Ising.Avoid
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Rat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size

/-! A uniform bit bound even for ragged matrices of arbitrary signed rationals.
The common denominator and the numerator bound are proof objects only. -/

open Turing.MultiTapeTM
open CriticalCounting.Ising.Cost CriticalCounting.Walks.Cost

namespace FPTASBoth.Ising.Avoid

abbrev encVec := encList encRat
abbrev encMat := encList encVec

def bits (M : Mat) := (encMat M).length

/-- Product over all entries, counting repetitions, including unused entries. -/
def denom (M : Mat) : ℕ := (M.flatten.map Rat.den).prod

theorem denom_pos (M : Mat) : 0 < denom M := by
  unfold denom
  exact List.prod_pos fun _ ha => by
    obtain ⟨q,_,rfl⟩ := List.mem_map.mp ha
    exact q.den_pos

private theorem product_size (v : Vec) :
    Nat.size (v.map Rat.den).prod ≤ (encVec v).length + 1 := by
  induction v with
  | nil => simp [encVec]
  | cons q v ih =>
    rw [List.map_cons,List.prod_cons]
    have hd : Nat.size q.den ≤ (encRat q).length := by rw [length_encRat]; omega
    have hh := size_mul_le q.den (v.map Rat.den).prod
    change Nat.size (q.den * (v.map Rat.den).prod) ≤ (encList encRat (q::v)).length + 1
    rw [encList_cons,List.length_append,length_delimit]
    change Nat.size (v.map Rat.den).prod ≤ (encList encRat v).length + 1 at ih
    omega

theorem denom_size (M : Mat) : Nat.size (denom M) ≤ bits M + 1 :=
  (product_size M.flatten).trans (Nat.add_le_add_right (length_encList_flatten_le encRat M) 1)

/-- An upper bound on each absolute numerator when written over denom M. -/
def weight (M : Mat) : ℕ := 2 ^ bits M * denom M

theorem entry_wit {M : Mat} {q : ℚ} (hq : q ∈ M.flatten) :
    Wit q (denom M) (weight M) := by
  have hdiv : q.den ∣ denom M := List.dvd_prod (List.mem_map.mpr ⟨q,hq,rfl⟩)
  have hlen : (encRat q).length ≤ bits M :=
    (SizedListEncoding.length_elem_le (encA := encRat) (encL := encList encRat)
      M.flatten q hq).trans (length_encList_flatten_le encRat M)
  have hn : q.num.natAbs ≤ 2 ^ bits M := (num_den_le_of_length_encRat_le hlen).1
  exact ((Wit.self q).dvd hdiv (denom_pos M)).mono (Nat.mul_le_mul hn (Nat.div_le_self _ _))

def factor (M : Mat) := M.length * weight M

theorem factor_size (M : Mat) : Nat.size (factor M) ≤ M.length + 2 * bits M + 2 := by
  have h := (size_mul_le M.length (weight M)).trans
    (Nat.add_le_add (size_le_self _) (size_mul_le (2 ^ bits M) (denom M)))
  rw [Nat.size_pow] at h
  have := denom_size M
  unfold factor
  omega

/-- At stage i every coordinate has the same possible denominator D^i.
The zip with the previous vector gives the bound on the number of terms,
including when a raw row or mask is longer than the matrix height. -/
theorem table_wit (p : Masked) (i : ℕ) :
    ∀ y ∈ table p i, Wit y (denom p.1 ^ i) (factor p.1 ^ i) := by
  induction i with
  | zero =>
    intro y hy
    change y ∈ p.1.map (fun _ => (1 : ℚ)) at hy
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hy
    simpa only [pow_zero] using Wit.one
  | succ i ih =>
    intro y hy
    rw [table_succ,step] at hy
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hy
    let terms := (r.zip (p.2.zip (table p i))).map term
    have hl : terms.length ≤ p.1.length := by
      simp only [terms,List.length_map,List.length_zip,table_length]
      exact (min_le_right _ _).trans (min_le_right _ _)
    have hw : ∀ t ∈ terms, Wit t (denom p.1 * denom p.1 ^ i) (weight p.1 * factor p.1 ^ i) := by
      intro t ht
      obtain ⟨⟨q,u,v⟩,hp,rfl⟩ := List.mem_map.mp ht
      have hq : q ∈ p.1.flatten :=
        List.mem_flatten.mpr ⟨r,hr,(List.of_mem_zip hp).1⟩
      have hv : v ∈ table p i := (List.of_mem_zip (List.of_mem_zip hp).2).2
      change Wit (q * (if u then 0 else v)) _ _
      refine (entry_wit hq).mul ?_
      split
      · exact (Wit.zero (pow_pos (denom_pos p.1) i)).mono (Nat.zero_le _)
      · exact ih v hv
    have hz := Wit.list_sum (Nat.mul_pos (denom_pos p.1) (pow_pos (denom_pos p.1) i)) hw
    rw [pow_succ',pow_succ']
    refine hz.mono ?_
    change terms.length * (weight p.1 * factor p.1 ^ i) ≤
      (p.1.length * weight p.1) * factor p.1 ^ i
    rw [mul_assoc]
    exact Nat.mul_le_mul_right _ hl

/-- Uniform encoded length for one entry, up to the requested number of steps. -/
def cellCap (n L k : ℕ) := 2 * (k * (n + 3 * L + 3) + 2) + 3

theorem cell_length (p : Masked) {i k : ℕ} (hi : i ≤ k) {q : ℚ} (hq : q ∈ table p i) :
    (encRat q).length ≤ cellCap p.1.length (bits p.1) k := by
  have hq' := (table_wit p i q hq).sizeQ_le
  have hb := (size_pow_le (factor p.1) i).trans
    (Nat.add_le_add_right (Nat.mul_le_mul hi (factor_size p.1)) 1)
  have hd := (size_pow_le (denom p.1) i).trans
    (Nat.add_le_add_right (Nat.mul_le_mul hi (denom_size p.1)) 1)
  have he : p.1.length + 3 * bits p.1 + 3 =
      (p.1.length + 2 * bits p.1 + 2) + (bits p.1 + 1) := by omega
  rw [length_encRat,cellCap,he,Nat.mul_add k]
  unfold sizeQ at hq'
  omega

def cap (M : Mat) (k : ℕ) := M.length * (2 * cellCap M.length (bits M) k + 1)

theorem table_length_bound (p : Masked) {i k : ℕ} (hi : i ≤ k) :
    (encVec (table p i)).length ≤ cap p.1 k := by
  have ht := length_encList_le encRat (table p i)
    (b := cellCap p.1.length (bits p.1) k) (fun _ hq => cell_length p hi hq)
  rw [table_length] at ht
  exact ht

#print axioms table_wit
#print axioms table_length_bound
end FPTASBoth.Ising.Avoid
