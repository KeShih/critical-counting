import FPTASBoth.Ising.Read
import FPTASBoth.Ising.Budget
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size

/-! A uniform polynomial size bound for the materialized result of one query. -/

open Turing.MultiTapeTM
open CriticalCounting.Walks.Ising CriticalCounting.Walks.Ising.Final
open CriticalCounting.Walks.Ising.Lists CriticalCounting.Walks.Ising.Table
open CriticalCounting.Ising.Cost CriticalCounting.Walks.Cost.IsingRun

namespace FPTASBoth.Ising

theorem marker_length (s : Marker) : (encMarker s).length = 7 := by
  simp only [encMarker, length_encProd, encBool_apply, List.length_cons, List.length_nil] <;> rfl

theorem markedRow_length (q : ℚ) (l : List Marker) {Z R : ℕ}
    (hq : sizeQ q ≤ Z) (hl : l.length ≤ R) :
    (encMarkedRow (q,l)).length ≤ 4 * Z + 7 + 15 * R := by
  have hm := length_encList_le encMarker l (b := 7) (fun s _ => (marker_length s).le)
  have := (sizeQ_encRat q).2
  simp only [encMarkedRow, length_encProd]
  omega

theorem markMix_length {V D : Type} [DecidableEq V] [DecidableEq D]
    (N : TurnNet V D ℚ) (x : V) (a : D) (m : Mix D) {A Z R : ℕ}
    (hm : m.length ≤ A) (hq : ∀ p ∈ m, sizeQ p.1 ≤ Z)
    (hl : ∀ p ∈ m, p.2.length ≤ R) :
    (encMarkedMix (markMix N x a m)).length ≤ A * (2 * (4 * Z + 7 + 15 * R) + 1) := by
  refine (length_encList_le encMarkedRow (markMix N x a m)
    (b := 4 * Z + 7 + 15 * R) ?_).trans (Nat.mul_le_mul_right _ ?_)
  · intro p hp
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hp
    exact markedRow_length _ _ (hq r hr) (by simpa only [markList, List.length_map] using hl r hr)
  · simpa only [markMix, List.length_map] using hm

def markedBound (Δ y : ℕ) : ℕ :=
  ((Δ - 1) * Ub Δ y + 2) * (2 * (4 * Zb Δ y + 7 + 15 * Rb Δ y) + 1)

variable {Δ : ℕ}

theorem markedTable_length (hΔ : 3 ≤ Δ) (p : Query Δ) :
    (encMarkedMix (markedTable hΔ p)).length ≤ markedBound Δ (costInput p.1) := by
  by_cases h : p.2 < p.1.val.2.1.length
  · let k : Fin p.1.val.2.1.length := ⟨p.2,h⟩
    have hn : 1 ≤ p.1.val.1 := Nat.zero_lt_of_lt (row_ok p.1 k).1
    have hm : 1 ≤ countM Δ p.1 := Mpar_pos hn hΔ (eps_pos _)
    have hb := checked_budget hΔ p.1
    obtain ⟨hcount,hw,hl⟩ := run_F_props (graph p.1) (fits p.1) hΔ
      (coupling_bound hΔ p.1) hm (countJ Δ p.1) k
    rw [markedTable, dif_pos h]
    unfold markedBound
    refine markMix_length _ _ _ _ ?_ ?_ ?_
    · exact hcount.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ hb.hM) _)
    · intro r hr
      exact (hw r hr).sizeQ_le.trans ((Nat.le_add_right _ 3).trans hb.zF)
    · intro r hr
      exact (hl r hr).trans hb.hnV
  · rw [markedTable, dif_neg h]
    exact Nat.zero_le _

theorem query_cost_poly (Δ : ℕ) :
    PolyBounded (fun p : Query Δ => (encQuery Δ p).length)
      (fun p => costInput p.1) := by
  have hl : PolyBounded (fun p : Query Δ => (encQuery Δ p).length)
      (fun p => 2 * (encQuery Δ p).length + 1) :=
    ((PolyBounded.const 2).mul .self).add (.const 1)
  refine hl.mono fun p => (costInput_bound p.1).trans ?_
  exact Nat.add_le_add_right
    (Nat.mul_le_mul_left 2 (length_le_encProd_left (encChecked Δ) encUnary p)) 1

theorem markedTable_length_poly (hΔ : 3 ≤ Δ) :
    PolyBounded (fun p : Query Δ => (encQuery Δ p).length)
      (fun p => (encMarkedMix (markedTable hΔ p)).length) := by
  have hy := query_cost_poly Δ
  have hr := (PolyBounded.const (5000 * (Δ + 1) ^ 2)).mul
    (((hy.add (.const Δ)).add (.const 4)).pow 2)
  have hu := (PolyBounded.const (8 * Δ ^ 3 * (64 * Δ ^ 5) ^ Δ)).mul
    (hy.pow (5 * Δ + 1))
  have hz := (PolyBounded.const (5000 * (Δ + 1) ^ 3)).mul
    ((hy.add (.const Δ)).add (.const 10))
  have ha := ((PolyBounded.const (Δ - 1)).mul hu).add (.const 2)
  have hw := (((PolyBounded.const 4).mul hz).add (.const 7)).add ((PolyBounded.const 15).mul hr)
  have hb := ha.mul (((PolyBounded.const 2).mul hw).add (.const 1))
  exact hb.mono (markedTable_length hΔ)

end FPTASBoth.Ising

