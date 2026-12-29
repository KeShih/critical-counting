import FPTASBoth.BitLength
import FPTASBoth.Ising.Budget

/-! Explicit storage bounds for the prefactor, the list of clipped insertion
ratios and the complete Ising estimate. The output degree in the input
length is at most two for each fixed degree bound. -/

open CriticalCounting.Ising.Cost CriticalCounting.Walks.Cost.IsingRun
open Turing.MultiTapeTM
namespace FPTASBoth.Ising

variable {Δ : ℕ}

private theorem two_size : sizeQ 2 = 3 := by decide

theorem factor_entry_size (r : Row) :
    sizeQ ((r.2.2 + 1) / 2) ≤ 2 * (encRow r).length := by
  have hr := (BitLength.bounds r.2.2).1
  have ha := sizeQ_add_le r.2.2 1
  rw [sizeQ_one] at ha
  apply (sizeQ_div_le _ _).trans
  simp only [two_size, encRow, length_encProd]
  omega

theorem factor_list_size (l : List Row) :
    sizeQ (l.map fun r => (r.2.2 + 1) / 2).prod ≤
      2 * (l.map fun r => (encRow r).length).sum + 2 := by
  induction l with
  | nil => simp
  | cons r l ih =>
    rw [List.map_cons, List.prod_cons, List.map_cons, List.sum_cons]
    have := factor_entry_size r
    exact (sizeQ_mul_le _ _).trans (by omega)

theorem factor_size (x : Input) : sizeQ (factor x) ≤ 2 * (encInput x).length := by
  rw [factor, encInput_length]
  apply (sizeQ_mul_le _ _).trans
  have hp := sizeQ_pow_le 2 x.1
  rw [two_size] at hp
  have := factor_list_size x.2.1
  omega

def insertWidth (Δ L : ℕ) : ℕ := Zb Δ (2*L+1) + 2*(Δ-1) + 11

theorem clipped_size_le (hΔ : 3 ≤ Δ) (x : Checked Δ) (k : ℕ) :
    sizeQ (clipped hΔ (x,k)) ≤ insertWidth Δ (encInput x.val).length := by
  have hx : costInput x ≤ 2 * (encInput x.val).length + 1 := costInput_bound x
  have hz : Zb Δ (costInput x) ≤ Zb Δ (2 * (encInput x.val).length + 1) := by
    unfold Zb
    exact Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.add_le_add_right hx _) _)
  have hi : sizeQ (rawInsert hΔ (x,k)) ≤ Zb Δ (2 * (encInput x.val).length + 1) :=
    (rawInsert_size hΔ (x,k)).trans hz
  exact (sizeQ_clip_le (Δ - 1) (rawInsert hΔ (x,k))).trans
    (Nat.add_le_add_right (Nat.add_le_add_right hi (2 * (Δ - 1))) 11)

private theorem row_count_le (x : Input) : x.2.1.length ≤ (encInput x).length := by
  rw [encInput_length]
  omega

theorem clipped_list_length (hΔ : 3 ≤ Δ) (x : Checked Δ) :
    (encList encRat ((List.range x.val.2.1.length).map fun k => clipped hΔ (x,k))).length ≤
      (encInput x.val).length * (4 * insertWidth Δ (encInput x.val).length + 5) := by
  apply BitLength.vector
  · rw [List.length_map, List.length_range]
    exact row_count_le x.val
  · intro q hq
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp hq
    exact clipped_size_le hΔ x k

theorem normalized_size (hΔ : 3 ≤ Δ) (x : Checked Δ) :
    sizeQ (normalized Δ x) ≤
      (encInput x.val).length * insertWidth Δ (encInput x.val).length + 2 := by
  rw [normalized_eq hΔ]
  refine (BitLength.map_prod (List.range x.val.2.1.length) (fun k => clipped hΔ (x,k))
    (b := insertWidth Δ (encInput x.val).length)
    (fun k _ => clipped_size_le hΔ x k)).trans ?_
  rw [List.length_range]
  exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (row_count_le x.val)) 2

/-- Uniform bound on all raw inputs, including rejection and zero precision. -/
theorem algorithm_size (hΔ : 3 ≤ Δ) (x : Input) :
    sizeQ (algorithm Δ x) ≤ 2 * (encInput x).length +
      ((encInput x).length * insertWidth Δ (encInput x).length + 2) := by
  by_cases h : accepts Δ x = true
  · rw [algorithm, if_pos h, sanitize, dif_pos h]
    exact (sizeQ_mul_le _ _).trans
      (Nat.add_le_add (factor_size x) (normalized_size hΔ ⟨x,h⟩))
  · rw [algorithm, if_neg h, sizeQ_zero]
    omega

theorem algorithm_encoding_bound (hΔ : 3 ≤ Δ) (x : Input) :
    (encRat (algorithm Δ x)).length ≤ 2 * (2 * (encInput x).length +
      ((encInput x).length * insertWidth Δ (encInput x).length + 2)) + 2 :=
  BitLength.of_size (algorithm_size hΔ x)

theorem algorithm_encoding_poly (hΔ : 3 ≤ Δ) :
    PolyBounded (fun x : Input => (encInput x).length)
      (fun x => (encRat (algorithm Δ x)).length) := by
  let L := fun x : Input => (encInput x).length
  have hl : PolyBounded L L := .self
  have h₂ := (PolyBounded.const 2).mul hl
  have hz := (PolyBounded.const (5000 * (Δ+1)^3)).mul
    (((h₂.add (.const 1)).add (.const Δ)).add (.const 10))
  have hi := (hz.add (.const (2 * (Δ-1)))).add (.const 11)
  exact BitLength.rational_poly (q := algorithm Δ)
    (h₂.add ((hl.mul hi).add (.const 2))) (algorithm_size hΔ)

#print axioms algorithm_encoding_bound
#print axioms algorithm_encoding_poly
end FPTASBoth.Ising

