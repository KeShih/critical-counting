import FPTASBoth.Ising.DP.Setup
import FPTASBoth.Ising.ReadBudget

/-! Uniform encoded size of every stored level, including repeated weights,
every signed dart and the association-list keys. The bit witnesses apply to
all heights, not just the departure entry of level one. -/

open Turing.MultiTapeTM
open CriticalCounting.Walks.Ising CriticalCounting.Walks.Ising.Final
open CriticalCounting.Walks.Ising.Lists CriticalCounting.Walks.Ising.Table
open CriticalCounting.Ising.Cost CriticalCounting.Walks.Cost CriticalCounting.Walks.Cost.IsingRun

namespace FPTASBoth.Ising.DP

abbrev State := ℕ × Level
abbrev encState : State ↪ List Bool := encProd encUnary encLevel

def dartBits (R : ℕ) : ℕ := 6 * R + 10
def listBits (R : ℕ) : ℕ := R * (2 * (2 * dartBits R + 2) + 1)
def termBits (R Z : ℕ) : ℕ := 4 * Z + 7 + listBits R
def mixBits (R Z A : ℕ) : ℕ := A * (2 * termBits R Z + 1)
def levelBits (R Z A : ℕ) : ℕ := R * (2 * (2 * dartBits R + 1 + mixBits R Z A) + 1)

def stateBits (Δ y : ℕ) : ℕ :=
  2 * Rb Δ y + 1 + levelBits (Rb Δ y) (Zb Δ y) ((Δ - 1) * Ub Δ y + 2)

variable {n m Δ R Z A : ℕ}

theorem dart_length (hw : n + m + Δ + 2 ≤ R) (a : D n m Δ) :
    (encDart (packDart a)).length ≤ dartBits R := by
  obtain ⟨p | i,s⟩ := a
  · have hv := (size_le_self p.1.val).trans p.1.isLt.le
    have hi := p.2.isLt
    simp only [encDart, packDart, encEdge, packEdge, encPort, length_encProd,
      encNat_apply, Nat.size_eq_bits_len, encUnary_apply, List.length_replicate,
      encBool_apply, List.length_cons, List.length_nil, dartBits]
    omega
  · have hi := i.isLt
    have hz := size_le_self 0
    simp only [encDart, packDart, encEdge, packEdge, encPort, length_encProd,
      encNat_apply, Nat.size_eq_bits_len, encUnary_apply, List.length_replicate,
      encBool_apply, List.length_cons, List.length_nil, dartBits]
    omega

theorem signedList_length (hw : n + m + Δ + 2 ≤ R) (l : SList (D n m Δ)) (hl : l.length ≤ R) :
    (encList encSigned (packList l)).length ≤ listBits R := by
  refine (length_encList_le encSigned (packList l)
    (b := 2 * dartBits R + 2) ?_).trans (Nat.mul_le_mul_right _ ?_)
  · intro p hp
    obtain ⟨q,_,rfl⟩ := List.mem_map.mp hp
    have := dart_length hw q.1
    rw [encSigned, length_encProd]
    simp only [encBool_apply, List.length_cons, List.length_nil]
    omega
  · simpa only [packList, List.length_map] using hl

theorem mix_length (hw : n + m + Δ + 2 ≤ R) (u : Mix (D n m Δ))
    (hc : u.length ≤ A) (hq : ∀ p ∈ u, sizeQ p.1 ≤ Z) (hl : ∀ p ∈ u, p.2.length ≤ R) :
    (encMix (packMix u)).length ≤ mixBits R Z A := by
  refine (length_encList_le encTerm (packMix u) (b := termBits R Z) ?_).trans
    (Nat.mul_le_mul_right _ ?_)
  · intro p hp
    obtain ⟨q,hq',rfl⟩ := List.mem_map.mp hp
    have hh := signedList_length hw q.2 (hl q hq')
    have ht := (sizeQ_encRat q.1).2
    have hs := hq q hq'
    simp only [encTerm, length_encProd, termBits]
    omega
  · simpa only [packMix, List.length_map] using hc

variable (hΔ : 3 ≤ Δ)

include hΔ in
theorem job_M_pos (j : Job Δ) : 1 ≤ countM Δ j.val.1 :=
  Mpar_pos (Nat.zero_lt_of_lt (row_ok j.val.1 (key j)).1) hΔ (eps_pos _)

theorem entry_length (j : Job Δ) (h : ℕ) (a : Actual j) :
    (encMix (packMix (entry hΔ j h a))).length ≤
      mixBits (Rb Δ (costInput j.val.1)) (Zb Δ (costInput j.val.1))
        ((Δ - 1) * Ub Δ (costInput j.val.1) + 2) := by
  have hb := checked_budget hΔ j.val.1
  have hm := job_M_pos hΔ j
  have ht := coupling_bound hΔ j.val.1
  have hk := rawNet_departures_le (graph j.val.1) (fits j.val.1) hΔ ht (key j)
  have hd : ∀ b, b ∈ actualList j := fun b => mem_dartList b
  apply mix_length hb.hW
  · exact (length_tblF_le_KM hk (pivot hΔ j) (dep hΔ j) hm (countJ Δ j.val.1)
      hd h a).trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ hb.hM) _)
  · intro p hp
    have hw := wit_tblF (rawNet_netBits (graph j.val.1) (fits j.val.1) (by omega) (key j))
      (wit_r_tDen (graph j.val.1) (fits j.val.1) hΔ ht (key j))
      (pivot hΔ j) (dep hΔ j) hm (countJ Δ j.val.1) (actualList j) h a p hp
    rw [actualList, length_dartList] at hw
    exact hw.sizeQ_le.trans ((Nat.le_add_right _ 3).trans hb.zF)
  · intro p hp
    have hl := length_le_card_tblF (actualNet j) (pivot hΔ j) (dep hΔ j)
      (countM Δ j.val.1) (countJ Δ j.val.1) (actualList j) h a p hp
    exact le_trans (by simpa [ActualPort] using hl : p.2.length ≤ nV j) hb.hnV

theorem level_length (j : Job Δ) (h : ℕ) :
    (encLevel (level hΔ j h)).length ≤
      levelBits (Rb Δ (costInput j.val.1)) (Zb Δ (costInput j.val.1))
        ((Δ - 1) * Ub Δ (costInput j.val.1) + 2) := by
  have hb := checked_budget hΔ j.val.1
  let r := Rb Δ (costInput j.val.1)
  let z := Zb Δ (costInput j.val.1)
  let c := (Δ - 1) * Ub Δ (costInput j.val.1) + 2
  refine (length_encList_le (encProd encDart encMix) (level hΔ j h)
    (b := 2 * dartBits r + 1 + mixBits r z c) ?_).trans (Nat.mul_le_mul_right _ ?_)
  · intro p hp
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hp
    rw [length_encProd]
    exact Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (dart_length hb.hW a)) 1)
      (entry_length hΔ j h a)
  · simpa only [level, List.length_map, actualList, length_dartList] using hb.hD

def state (j : Job Δ) (i : ℕ) : State := (nV j - i,level hΔ j (nV j - i))

theorem state_length (j : Job Δ) (i : ℕ) :
    (encState (state hΔ j i)).length ≤ stateBits Δ (costInput j.val.1) := by
  have hn : nV j - i ≤ Rb Δ (costInput j.val.1) :=
    (Nat.sub_le _ _).trans (checked_budget hΔ j.val.1).hnV
  simp only [state, encState, length_encProd, encUnary_apply, List.length_replicate, stateBits]
  exact Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hn) 1)
    (level_length hΔ j _)

theorem stateBits_poly (Δ : ℕ) :
    PolyBounded (fun p : Query Δ => (encQuery Δ p).length)
      (fun p => stateBits Δ (costInput p.1)) := by
  have hy := query_cost_poly Δ
  have hr := (PolyBounded.const (5000 * (Δ + 1) ^ 2)).mul
    (((hy.add (.const Δ)).add (.const 4)).pow 2)
  have hu := (PolyBounded.const (8 * Δ ^ 3 * (64 * Δ ^ 5) ^ Δ)).mul
    (hy.pow (5 * Δ + 1))
  have hz := (PolyBounded.const (5000 * (Δ + 1) ^ 3)).mul
    ((hy.add (.const Δ)).add (.const 10))
  have ha := ((PolyBounded.const (Δ - 1)).mul hu).add (.const 2)
  have hd := ((PolyBounded.const 6).mul hr).add (.const 10)
  have hs := ((PolyBounded.const 2).mul hd).add (.const 2)
  have hl := hr.mul (((PolyBounded.const 2).mul hs).add (.const 1))
  have ht := (((PolyBounded.const 4).mul hz).add (.const 7)).add hl
  have hm := ha.mul (((PolyBounded.const 2).mul ht).add (.const 1))
  have he := (((PolyBounded.const 2).mul hd).add (.const 1)).add hm
  have hT := hr.mul (((PolyBounded.const 2).mul he).add (.const 1))
  exact (((PolyBounded.const 2).mul hr).add (.const 1)).add hT

end FPTASBoth.Ising.DP
