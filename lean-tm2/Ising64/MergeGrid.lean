import Ising64.Grid

/-! Bounds for all leaves and all internal nodes. The denominator for
the weights of two siblings is D M at every depth. On normalizing a
batch we can take a positive denominator no larger than that value. -/
namespace CriticalCounting.Threshold.Spin.Fast.Meter
open CriticalCounting.Walks.Cost CriticalCounting.Ising.Cost
open CriticalCounting.Walks.Ising CriticalCounting.Walks.Ising.Lists Mixture

variable {A : Type} {m : Mix A} {n D M : ℕ}

theorem normalize_grid (hm : Slice D m) (hn : mass m ≠ 0) :
    ∃ R : ℕ, 0 < R ∧ R ≤ D ∧ Grid R (normalize m) := by
  obtain ⟨hd,z,hz,hl⟩ := hm.weight
  have hp : 0 < mass m := lt_of_le_of_ne hm.pos.mass_nonneg hn.symm
  have hz' : (0:ℚ) < z := hz ▸ mul_pos hp (by exact_mod_cast hd : (0:ℚ) < D)
  have he : (z.natAbs:ℚ) = mass m * D := by rw [Nat.cast_natAbs,Int.cast_abs,abs_of_pos hz',hz]
  refine ⟨z.natAbs,?_,hl,?_⟩
  · have hu : 0 < (z.natAbs:ℚ) := by rw [he]; positivity
    exact_mod_cast hu
  intro p h
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp h
  obtain ⟨a,ha⟩ := hm.grid _ hq
  refine ⟨a,?_⟩
  dsimp only
  rw [he,← ha]
  field_simp

theorem short_reduce (g : Gram A) (M : ℕ) (h : Short n m) :
    Short n (reduce g M m) := by
  rw [reduce]
  split
  · simp [Short]
  apply Short.times
  intro p hp
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hp
  exact (h.times (mass m)⁻¹) ((normalize m)[i]) (List.getElem_mem i.isLt)

theorem short_batch (g : Gram A) (M k : ℕ) (h : Short n m) :
    Short n (batch g M k m) := by
  induction k generalizing m with
  | zero => exact short_reduce g M h
  | succ k ih =>
    rw [batch]
    refine short_reduce g M ((ih (fun _ hx => h _ (List.mem_of_mem_take hx))).append
      (ih (fun _ hx => h _ (List.mem_of_mem_drop hx))))

theorem grid_reduce (g : Gram A) (hM : 1 ≤ M) (h : Integral D (mass m)) :
    Grid (D*M) (reduce g M m) := by
  rw [reduce]
  split
  · simp [Grid]
  apply Grid.times h
  intro p hp
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hp
  exact Integral.inv hM

variable [Fintype A] [DecidableEq A]

theorem mass_join (g : Gram A) (k : ℕ) (hM : 1 ≤ M) (hp : Positive m) (i : ℕ) :
    mass (batch g M k (m.take i) ++ batch g M k (m.drop i)) = mass m := by
  rw [mass_append,(batched g hM (hp.take i) k).2,(batched g hM (hp.drop i) k).2,
    ← mass_append,List.take_append_drop]

theorem grid_batch (g : Gram A) (k : ℕ) (hM : 1 ≤ M) (hp : Positive m) (h : Grid D m) :
    Grid (D*M) (batch g M k m) := by
  cases k with
  | zero => exact grid_reduce g hM h.mass
  | succ k =>
    rw [batch]
    apply grid_reduce _ hM
    rw [mass_join g k hM hp]
    exact h.mass

theorem join_slice (g : Gram A) (k : ℕ) (hM : 1 ≤ M) (h : Slice D m) (i : ℕ) :
    Slice (D*M) (batch g M k (m.take i) ++ batch g M k (m.drop i)) := by
  have hl := h.take i
  have hr := h.drop i
  refine ⟨Nat.mul_pos h.den hM,(grid_batch g k hM hl.pos hl.grid).append
    (grid_batch g k hM hr.pos hr.grid),
    (batched g hM hl.pos k).1.append (batched g hM hr.pos k).1,?_⟩
  rw [mass_join g k hM h.pos]
  exact h.sub

theorem grid_prob_batch (g : Gram A) (k : ℕ) (hM : 1 ≤ M) (hp : IsProb m) :
    Grid M (batch g M k m) := by
  have hh : Integral 1 (mass m) := by rw [hp.2]; exact Integral.one 1
  simpa only [one_mul] using (show Grid (1*M) (batch g M k m) from by
    cases k with
    | zero => exact grid_reduce g hM hh
    | succ k =>
      rw [batch]
      apply grid_reduce _ hM
      rw [mass_join g k hM hp.1]
      exact hh)

#print axioms normalize_grid
#print axioms grid_prob_batch
end CriticalCounting.Threshold.Spin.Fast.Meter
