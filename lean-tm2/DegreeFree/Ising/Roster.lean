import DegreeFree.Ising.Slots
import DegreeFree.Cyclic
import Mathlib.Data.List.ProdSigma

/-!
Construct the scan by listing both slots of every edge. Each row of the
layout holds the slots with the same site as the arriving one, excluding
the arrival. A cyclic shift and padding determine every lookup.
-/

namespace CriticalCounting.Threshold.Spin
open Finset Slot

variable {m d : ℕ}

def allSlots (m : ℕ) : List (Slot (Fin m)) :=
  List.finRange m ×ˢ [true,false]

def roster (s : Slot (Fin m) → ℕ) (a : Slot (Fin m)) :=
  (allSlots m).filter fun b => decide (b ≠ a ∧ s b = s a)

theorem roster_distinct (s : Slot (Fin m) → ℕ) (a : Slot (Fin m)) :
    (roster s a).Nodup :=
  ((List.nodup_finRange m).product (by simp : ([true,false] : List Bool).Nodup)).filter _

theorem mem_roster (s : Slot (Fin m) → ℕ) (a b : Slot (Fin m)) :
    b ∈ roster s a ↔ b ≠ a ∧ s b = s a := by
  rcases b with ⟨i,_|_⟩ <;> simp [roster,allSlots,List.mem_product,List.mem_finRange]

variable {V : Type} [DecidableEq V] {edge : Fin m → V × V}
    {s : Slot (Fin m) → ℕ}

theorem roster_length (hf : Feasible univ edge d)
    (hs : ∀ a b, s b = s a ↔ site edge b = site edge a) (a : Slot (Fin m)) :
    (roster s a).length ≤ d := by
  let X := insert a (roster s a).toFinset
  have hX (b) (hb : b ∈ X) : site edge b = site edge a := by
    unfold X at hb
    rw [mem_insert,List.mem_toFinset,mem_roster] at hb
    exact hb.elim (fun h => congrArg _ h) (fun h => (hs a b).mp h.2)
  have hle : X.card ≤ degree univ edge (site edge a) := by
    refine card_le_card_of_injOn Prod.fst ?_ ?_
    · intro b hb
      change b.1 ∈ star univ edge (site edge a)
      rw [star,mem_filter,← hX b hb]
      exact ⟨mem_univ _,(ends edge b).incident⟩
    · intro b hb c hc he
      have he' : b.1 = c.1 := he
      have eq : site edge b = site edge c := (hX b hb).trans (hX c hc).symm
      have hu := at_unique (edge := edge) (b := b) (hf.simple _ (mem_univ _))
      rw [eq,he',at_unique (hf.simple _ (mem_univ _))] at hu
      exact hu.symm
  have hr := hle.trans (hf.bound _)
  have ha : a ∉ (roster s a).toFinset := by simp [mem_roster]
  rw [show X = insert a _ from rfl,card_insert_of_notMem ha,
    List.toFinset_card_of_nodup (roster_distinct _ _)] at hr
  exact Nat.le_of_succ_le_succ hr

variable [NeZero d]

def rotating (s : Slot (Fin m) → ℕ) (d : ℕ) [NeZero d] : Layout (Fin m) d :=
  ⟨fun a i j => (roster s a)[(j-i).val]?⟩

def rotation (d : ℕ) [NeZero d] (v : List (Slot (Fin m))) (b : Slot (Fin m)) : Equiv.Perm (Fin d) :=
  Order.shift (if h : v.idxOf b < d then ⟨v.idxOf b,h⟩ else 0)

theorem rotation_iff (v : List (Slot (Fin m))) (hv : v.Nodup) (hl : v.length ≤ d)
    (b : Slot (Fin m)) (i j : Fin d) :
    v[(j-i).val]? = some b ↔ b ∈ v ∧ rotation d v b i = j := by
  have ht (hb : b ∈ v) : rotation d v b i = j ↔ v.idxOf b = (j-i).val := by
    have hh := (List.idxOf_lt_length_of_mem hb).trans_le hl
    rw [rotation,dite_eq_left hh]
    change i + (⟨v.idxOf b,hh⟩:Fin d) = j ↔ _
    rw [add_comm,← eq_sub_iff_add_eq,Fin.ext_iff]
  constructor
  · intro he
    obtain ⟨hl',rfl⟩ := List.getElem?_eq_some_iff.mp he
    have hm := List.getElem_mem hl'
    exact ⟨hm,(ht hm).mpr (hv.idxOf_getElem _ _)⟩
  · rintro ⟨hb,he⟩
    rw [← (ht hb).mp he]
    exact List.getElem?_idxOf hb

def rotating_fits (hf : Feasible univ edge d)
    (hs : ∀ a b, s b = s a ↔ site edge b = site edge a) : (rotating s d).Fits edge where
  simple e := hf.simple e (mem_univ _)
  pos a b := rotation d (roster s a) b
  read a i j b := by
    simp only [rotating,rotation_iff _ (roster_distinct s a) (roster_length hf hs a),
      mem_roster,hs,and_assoc]

#print axioms rotating_fits
end CriticalCounting.Threshold.Spin
