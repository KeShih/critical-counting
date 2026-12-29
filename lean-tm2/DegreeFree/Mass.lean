import DegreeFree.Vacancy

/-!
After one arrival and j passes there are d - j places left. The marked
coordinates all have correlation one with the current spin. At the end
of a scan the vertex is isolated, so division by zero in the definition
of the normalized mass has no effect on the identity.
-/

namespace CriticalCounting.Threshold.Spin
open Finset
noncomputable section
variable {V E : Type} [Fintype V] [DecidableEq V]
variable {A : Finset E} {edge : E → V × V} {d j : ℕ} {v y : V} {e : E}

def B (A : Finset E) (edge : E → V × V) (d : ℕ) (v : V) (j : ℕ) : ℝ :=
  (total A edge d v - (j + 1 : ℝ)) / ((d : ℝ) - j)

theorem total_marked (hd : 2 ≤ d) (h : Feasible A edge d) (ha : degree A edge v + j ≤ d) :
    (j : ℝ) + 1 ≤ total A edge d v := (vacancy_marked ha).trans (vacancy_le_total hd h _)

theorem B_bound (hd : 2 ≤ d) (h : Feasible A edge d) (ha : degree A edge v + j ≤ d) :
    0 ≤ B A edge d v j ∧ B A edge d v j ≤ 1 := by
  have hl : (j : ℝ) ≤ d := by exact_mod_cast (by omega : j ≤ d)
  have h0 := total_marked hd h ha
  classical
  have h1 := total_le hd h v
  refine ⟨div_nonneg (sub_nonneg.mpr h0) (sub_nonneg.mpr hl), ?_⟩
  rcases hl.eq_or_lt with he|he
  · simp [B,he]
  · rw [B,div_le_iff₀ (sub_pos.mpr he)]
    linarith

theorem B_eq (hd : 2 ≤ d) (_h : Feasible A edge d) (ha : degree A edge v + j ≤ d) :
    ((d : ℝ) - j) * B A edge d v j = total A edge d v - ((j : ℝ) + 1) := by
  rcases (show j ≤ d by omega).eq_or_lt with he|he
  · subst j
    have hx := total_iso hd (isolated_zero (show degree A edge v = 0 by omega))
    simp [hx]
  · exact mul_div_cancel₀ _ (sub_ne_zero.mpr (by exact_mod_cast he.ne'))

theorem B_conclude (hd : 2 ≤ d) (h : Isolated A edge v) : B A edge d v 0 = 1 := by
  have hd' : (d:ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  simp [B,total_iso hd h,div_self hd']

theorem B_next (hd : 2 ≤ d) (h : Feasible A edge d) (ha : degree A edge v + (j+1) ≤ d) :
    ((d : ℝ)-j-1) * B A edge d v (j+1) = total A edge d v - (j+1+1 : ℝ) := by
  simpa only [Nat.cast_add, Nat.cast_one, ← sub_sub] using B_eq hd h ha

theorem B_frozen (hd : 2 ≤ d) (h : Feasible A edge d) (ha : degree A edge v + (j+1) ≤ d) :
    ((d : ℝ)-j-1) * B A edge d v (j+1) + 1 = ((d : ℝ)-j) * B A edge d v j := by
  rw [B_next hd h ha, B_eq hd h (by omega : degree A edge v + j ≤ d)]
  ring

theorem B_active [DecidableEq E] (hd : 2 ≤ d) (he : e ∉ A)
    (h : Feasible (insert e A) edge d) (hb : Ends (edge e) v y)
    (ha : degree (insert e A) edge v + j ≤ d) :
    let a := Cplus A edge d v y / (d : ℝ)
    ((d : ℝ)-j-1) * B A edge d v (j+1) + B A edge d y 0 =
      ((d : ℝ)-j) * (1 + a) * B (insert e A) edge d v j +
        ((d : ℝ) + 1 + (j + 1 : ℝ)) * a := by
  intro a
  have hd' : (d:ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  have h' := h.mono (subset_insert e A)
  have hy := h.bound y
  rw [degree_insert_ends he hb.symm] at hy
  have hm := total_insert hd he hb (hb.ne (h.simple _ (mem_insert_self _ _)))
  have hh := degree_insert_ends he hb
  rw [B_next hd h' (by omega : degree A edge v + (j+1) ≤ d), mul_right_comm _ (1+a),
    B_eq hd h ha]
  change _ + (total A edge d y - ((0:ℕ) + 1 : ℝ)) / ((d:ℝ) - (0:ℕ)) = _
  simp only [Nat.cast_zero,zero_add,sub_zero,a,crit] at *
  field_simp at hm ⊢
  linarith only [hm]

#print axioms B_active
end
end CriticalCounting.Threshold.Spin
