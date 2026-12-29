import DegreeFree.Row
import DegreeFree.Threshold.Moment
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Fintype.EquivFin

/-!
Each unordered pair is represented twice with half the weight in each
order. Both copies pay at the earlier of the two positions. Diagonal
pairs pay nothing.
-/

namespace CriticalCounting.Threshold.Spin.Order
open Finset
noncomputable section
variable {V E : Type} [Fintype V] [DecidableEq V] [DecidableEq E]
    {A : Finset E} {edge : E → V × V} {v : V} {d : ℕ}

def halfWeight (A : Finset E) (edge : E → V × V) (d : ℕ) (v : V) (e f : E) :=
  if e = f then 0 else pairWeight A edge d v e f / 2

variable (p : Order (star A edge v) d)

def term (i j : Fin d) (e f : E) :=
  if p.pos e i = j ∧ j.val < (p.pos f i).val then pairWeight A edge d v e f else 0

theorem expand_cost (i j : Fin d) : p.cost i j.val =
    ∑ e ∈ star A edge v, ∑ f ∈ star A edge v, p.term i j e f := by
  unfold cost
  cases h : p.read i j.val with
  | none =>
    symm
    apply sum_eq_zero
    intro e he
    have hn : p.pos e i ≠ j := by
      intro hj
      have := (p.find i j.val e).mpr ⟨he,congrArg Fin.val hj⟩
      simp [h] at this
    simp [term,hn]
  | some a =>
    obtain ⟨ha,hpos⟩ := (p.find i j.val a).mp h
    rw [sum_eq_single_of_mem a ha]
    · simp only [remaining, sum_filter, term, Fin.ext hpos, true_and, Nat.succ_le_iff]
    · intro e he hne
      have hn : p.pos e i ≠ j :=
        fun hij => hne (p.inj i he ha ((congrArg Fin.val hij).trans hpos.symm))
      simp [term,hn]

private theorem first_of_lt {a b : Fin d} (h : a.val < b.val) : earlier a b = a := by
  have hh : rank a ≤ rank b := add_le_add_left (by exact_mod_cast h.le : (a.val:ℝ) ≤ b.val) _
  exact ite_eq_left hh

private theorem first_of_gt {a b : Fin d} (h : b.val < a.val) : earlier a b = b := by
  have hh : rank b < rank a := add_lt_add_left (by exact_mod_cast h : (b.val:ℝ) < a.val) _
  exact ite_eq_right hh.not_ge

theorem pair_split (i j : Fin d) {e f : E} (he : e ∈ star A edge v) (hf : f ∈ star A edge v) :
    (if earlier (p.pos e i) (p.pos f i) = j then halfWeight A edge d v e f else 0) =
      (p.term i j e f + p.term i j f e) / 2 := by
  by_cases h : e = f
  · subst f
    by_cases h' : p.pos e i = j <;> simp [halfWeight,term,h']
  have hn : (p.pos e i).val ≠ (p.pos f i).val := fun hh => h (p.inj i he hf hh)
  unfold halfWeight term
  rw [ite_eq_right h, weight_sym A edge d v f e]
  rcases lt_or_gt_of_ne hn with hl|hl
  · rw [first_of_lt hl]
    have hc : ¬ (p.pos f i = j ∧ j.val < (p.pos e i).val) :=
      fun ⟨h1,h2⟩ => hl.not_gt (h1.symm ▸ h2)
    rw [ite_eq_right hc]
    by_cases hh : p.pos e i = j
    · subst j
      simp [hl]
    · simp [hh]
  · rw [first_of_gt hl]
    have hc : ¬ (p.pos e i = j ∧ j.val < (p.pos f i).val) :=
      fun ⟨h1,h2⟩ => hl.not_gt (h1.symm ▸ h2)
    rw [ite_eq_right hc]
    by_cases hh : p.pos f i = j
    · subst j
      simp [hl]
    · simp [hh]

theorem cost_split (i j : Fin d) : p.cost i j.val =
    ∑ b ∈ (star A edge v) ×ˢ (star A edge v),
      if earlier (p.pos b.1 i) (p.pos b.2 i) = j then halfWeight A edge d v b.1 b.2 else 0 := by
  rw [sum_product]
  symm
  calc
    _ = ∑ e ∈ star A edge v, ∑ f ∈ star A edge v, (p.term i j e f + p.term i j f e) / 2 :=
      sum_congr rfl fun e he => sum_congr rfl fun f hf => p.pair_split i j he hf
    _ = _ := by
      simp only [← sum_div, sum_add_distrib]
      rw [sum_comm (f := fun e f => p.term i j f e), p.expand_cost]
      ring

def pairSet (A : Finset E) (edge : E → V × V) (v : V) :=
  (star A edge v) ×ˢ (star A edge v)

def block (hd : 2 ≤ d) (hf : Feasible A edge d) : Block d :=
  let idx := (Fintype.equivFin ↥(pairSet A edge v)).symm
  { row := p.row hd hf
    initial := B A edge d v 0
    start := fun i => by change B (p.graph i 0) edge d v 0 = _; rw [p.graph_start]
    pairs := Fintype.card ↥(pairSet A edge v)
    weight := fun b => halfWeight A edge d v (idx b).val.1 (idx b).val.2
    nonneg := fun b => by
      unfold halfWeight
      split
      · exact le_rfl
      · exact div_nonneg (weight_nonneg hd _ _ _ _ _) (by norm_num)
    left := fun b => p.pos (idx b).val.1
    right := fun b => p.pos (idx b).val.2
    split := fun i j => by
      let g := fun b : E × E => if earlier (p.pos b.1 i) (p.pos b.2 i) = j then
        halfWeight A edge d v b.1 b.2 else 0
      exact (p.cost_split i j).trans ((sum_coe_sort (pairSet A edge v) g).symm.trans
        (idx.sum_comp (fun b => g b.val)).symm) }

theorem potential (hd : 2 ≤ d) (hf : Feasible A edge d) :
    (∑ i, ∑ j : Fin d, (K - p.exitMass i j.val) / denom (p.coeff i) (j.val+1)) / (d:ℝ)^2 ≤
      K - B A edge d v 0 := (p.block hd hf).potential hd

#print axioms potential
end
end CriticalCounting.Threshold.Spin.Order
