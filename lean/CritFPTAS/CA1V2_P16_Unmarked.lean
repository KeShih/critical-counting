import CritFPTAS.CA1V2_P16_Fibre

/-!
# P16. The optional signed coefficient sees only the physical slots

The unmarked test is made on all owner lists at once. It removes
the pin dependence even if a permanent departure has several
uncentred factors. The calculation concerns the whole list with
multiplicities and arbitrary complex interpolation arguments.
-/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.Fibre
open Finset AH AH.N.RD8S SCB25 ReadoutAsm CA2 ReplayScale Copies
set_option maxHeartbeats 850000
set_option maxRecDepth 4096
variable {d m t : ℕ}

def unmarked (L : Plan d) (p : Par) (c : List (Part d t)) : Prop :=
  ∀ j, Copies.keep (owners L p c j) = []

def constants (Q : Quadrature d m) (L : Plan d) (p : Par) (c : List (Part d t)) :=
  ∏ j : Fin t, Copies.fixed Q (owners L p c (Fin.rev j))

section Pins
variable {V : Type} [Fintype V] [DecidableEq V] (Q : Quadrature d m)
    (L : Plan d) (p : Par) (P : DirectedProblem V d) (w : Word d t)

lemma scalar_unmarked (θ : Fin t → Fin m) (c : List (Part d t)) (hc : unmarked L p c) :
    Copies.scalar Q L p P w θ c = constants Q L p c := by
  refine prod_congr rfl fun j _ => ?_
  split
  · rw [split_labels,hc _]
    simp [Copies.marked]
  rfl

end Pins
variable (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par) (x : Instc d)
    (w : Word d x.t)
local notation "L₀" => (plan hd Q ε h)
local notation "P₀" => (permBare x.P w)
local notation "C₀" => (D8.placements L₀ p x w)
local notation "S₀" => (signature hd Q ε h p x w)
local notation "k₀" => (label hd Q ε h p x w)

lemma unmarked_iff (i : Fin (C₀).length) :
    unmarked L₀ p ((C₀).get i) ↔ k₀ i = blank d x.t ∧ S₀ i = empty P₀ := by
  constructor
  · intro hu
    unfold unmarked at hu
    constructor
    · funext j
      simp only [label,Copies.key,hu,ite_self,blank]
    · apply Subtype.ext
      ext j
      simp only [signature,hu]
      simp [empty]
  rintro ⟨hk,hs⟩ j
  by_cases hj : j.val ∈ P₀
  · by_contra hn
    have hj' : j.val ∈ (S₀ i).val := mem_filter.mpr ⟨hj,by rw [dif_pos j.isLt]; exact hn⟩
    rw [hs] at hj'
    exact notMem_empty _ hj'
  have he := congrFun hk (Fin.rev j)
  simpa only [label,Copies.key,Fin.rev_rev,if_neg hj,blank] using he

variable (η : D6.Sample (plan hd Q ε h) p x) (a : D7.Cover (plan hd Q ε h) p x)
    (u : U3) (z v : ℂ)

open Classical in
def contribution (S : Finset (Fin (x.t+1))) (c : List (Part d x.t)) : ℂ :=
  if unmarked L₀ p c ∧ quiet x c ∧ footprint L₀ c ⊆ S then
    direct L₀ p x (fun y => (c.map fun I => stripped L₀ p x w y I u z v).prod) η a *
      constants Q L₀ p c
  else 0

def gas (S : Finset (Fin (x.t+1))) :=
  ((C₀).map (contribution hd Q ε h p x w η a u z v S)).sum

theorem gas_eq (θ : Fin x.t → Fin m) :
    gas hd Q ε h p x w η a u z v = optional hd Q ε h p x w η a u z v θ := by
  classical
  funext S
  rw [gas,sum_idx,optional]
  simp only [sum_filter,contribution,unmarked_iff]
  refine sum_congr rfl fun i _ => ?_
  by_cases hu : k₀ i = blank d x.t
  · by_cases hs : S₀ i = empty P₀
    · have hc := (unmarked_iff hd Q ε h p x w i).mpr ⟨hu,hs⟩
      simp only [if_pos hu,if_pos hs,hu,hs,true_and,and_self,raw,P16.core,
        scalar_unmarked Q L₀ p x.P w θ _ hc]
      by_cases hq : quiet x ((C₀).get i) <;> simp only [hq,true_and,not_false_eq_true,
        false_and,if_false,if_true]
      all_goals split_ifs <;> first | rfl | tauto
    simp [hs]
  simp [hu]

theorem gas_slots {w' : Word d x.t} (hs : ∀ j, slotL (w j) = slotL (w' j)) :
    gas hd Q ε h p x w η a u z v = gas hd Q ε h p x w' η a u z v := by
  funext S
  rw [gas,gas,Slots.placements L₀ p x hs]
  refine congrArg List.sum (List.map_congr_left fun c _ => ?_)
  simp only [Fibre.contribution,Slots.stripped L₀ p x hs]

end CritFPTAS.CA1V2J.P16.Fibre
end
