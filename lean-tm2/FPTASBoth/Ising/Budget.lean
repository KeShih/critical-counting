import FPTASBoth.Ising.Insert
import CriticalCounting.Walks.Cost.IsingPoly

/-! Relate the published rational bit budgets to the actual framed strings.
No assertion about TM2 cost follows just from the TimeM mirror.
-/

open Turing.MultiTapeTM
open CriticalCounting.Ising.Cost
open CriticalCounting.Walks.Ising CriticalCounting.Walks.Ising.Final
open CriticalCounting.Walks.Cost.IsingRun

namespace FPTASBoth.Ising

theorem sizeQ_encRat (q : ℚ) : sizeQ q + 3 ≤ (encRat q).length ∧
    (encRat q).length ≤ 2 * sizeQ q + 3 := by
  rw [length_encRat, sizeQ]
  omega

theorem coupling_size (q : ℚ) : sizeQ (Paper.coupling q) ≤ 4 * (encRat q).length := by
  have h₁ := sizeQ_sub_le q 1
  have h₂ := sizeQ_add_le q 1
  have h₃ := (sizeQ_encRat q).1
  rw [sizeQ_one] at h₁ h₂
  unfold Paper.coupling
  exact (sizeQ_div_le _ _).trans (by omega)

theorem row_size (r : Row) : sizeQ (Paper.coupling r.2.2) ≤ 4 * (encRow r).length := by
  have h₁ := length_le_encProd_right encNat encRat r.2
  have h₂ := length_le_encProd_right encNat (encProd encNat encRat) r
  exact (coupling_size _).trans (Nat.mul_le_mul_left _ (h₁.trans h₂))

theorem table_size (l : List Row) :
    (l.map fun r => sizeQ (Paper.coupling r.2.2)).sum ≤
      4 * (l.map fun r => (encRow r).length).sum := by
  induction l with
  | nil => simp
  | cons r l ih =>
    rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons]
    have := row_size r
    omega

theorem eps_size (m : ℕ) : sizeQ (eps m) ≤ m + 2 := by
  rw [eps, one_div]
  apply (sizeQ_inv_le _).trans
  rw [sizeQ_natCast]
  have := size_le_self (m + 1)
  omega

theorem eps_ceil (m : ℕ) : ⌈1 / eps m⌉₊ = m + 1 := by
  rw [eps, one_div, one_div, inv_inv, Nat.ceil_natCast]

theorem encInput_length (x : Input) :
    (encInput x).length = 2 * x.1 + 1 +
      (2 * (2 * (x.2.1.map fun r => (encRow r).length).sum + x.2.1.length) + 1 + x.2.2) := by
  simp only [encInput, length_encProd, encUnary_apply, List.length_replicate,
    Cslib.Encoding.length_encList]

variable {Δ : ℕ}

/-- This is exactly the argument passed to Rb, Ub, Zb by budget_holds. -/
def costInput (x : Checked Δ) : ℕ :=
  inputSize (graph x) (eps x.val.2.2) + ⌈1 / eps x.val.2.2⌉₊ + 2

theorem costInput_bound (x : Checked Δ) :
    costInput x ≤ 2 * (encChecked Δ x).length + 1 := by
  change costInput x ≤ 2 * (encInput x.val).length + 1
  have he : (∑ k, sizeQ ((graph x).t k)) =
      (x.val.2.1.map fun r => sizeQ (Paper.coupling r.2.2)).sum :=
    Fin.sum_univ_fun_getElem x.val.2.1 (fun r => sizeQ (Paper.coupling r.2.2))
  rw [costInput, inputSize, he, eps_ceil, encInput_length]
  have := table_size x.val.2.1
  have := eps_size x.val.2.2
  omega

theorem checked_budget (hΔ : 3 ≤ Δ) (x : Checked Δ) :
    Budget x.val.1 x.val.2.1.length Δ (costInput x) (eps x.val.2.2) (tDen (graph x))
      (Rb Δ (costInput x)) (Ub Δ (costInput x)) (Zb Δ (costInput x)) :=
  budget_holds (graph x) hΔ (eps_pos _)

theorem rawInsert_size (hΔ : 3 ≤ Δ) (p : Query Δ) :
    sizeQ (rawInsert hΔ p) ≤ Zb Δ (costInput p.1) := by
  have hb := checked_budget hΔ p.1
  unfold rawInsert
  split
  · rename_i hk
    let k : Fin p.1.val.2.1.length := ⟨p.2,hk⟩
    have hn : 1 ≤ p.1.val.1 := Nat.zero_lt_of_lt (row_ok p.1 k).1
    have hm : 1 ≤ countM Δ p.1 := Mpar_pos hn hΔ (eps_pos _)
    have hi := sizeQ_insHat_le (graph p.1) (fits p.1) hΔ (coupling_bound hΔ p.1)
        hm (countJ Δ p.1) k
    exact hi.trans ((Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans hb.zIns))
  · rw [sizeQ_zero]
    exact (show 1 ≤ 2 by decide).trans hb.two_Z

theorem rawInsert_encoding_bound (hΔ : 3 ≤ Δ) (p : Query Δ) :
    (encRat (rawInsert hΔ p)).length ≤
      2 * Zb Δ (2 * (encQuery Δ p).length + 1) + 3 := by
  have hq := length_le_encProd_left (encChecked Δ) encUnary p
  have hy : costInput p.1 ≤ 2 * (encQuery Δ p).length + 1 :=
    (costInput_bound p.1).trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ hq) _)
  have hz : Zb Δ (costInput p.1) ≤ Zb Δ (2 * (encQuery Δ p).length + 1) := by
    unfold Zb
    exact Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.add_le_add_right hy _) _)
  exact (sizeQ_encRat _).2.trans (Nat.add_le_add_right
    (Nat.mul_le_mul_left _ ((rawInsert_size hΔ p).trans hz)) _)

end FPTASBoth.Ising

