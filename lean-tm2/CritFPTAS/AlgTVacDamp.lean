import CritFPTAS.AlgTVac

/-!
# Algorithm layer v2, part 5b: the zero damping procedure is refuted (a triangle)

`DampSpecT` asks `cycleSum ≤ D⁺ ≤ min(1, cycleSum + 1/(n+1))` (and polynomial bit length).  The constant `D⁺ = 1` is refuted in
`AlgTVac.not_dampSpecT_one`.  Here the constant `D⁺ = 0` is refuted on the triangle with `d = 2`:
the path `1 → 2 → 0` has length `2`, so `greenTail G[S] 2 2 1 0 ≥ 1/4` and `cycleSum G[S] 2 0 > 0`.
-/

set_option linter.unusedSectionVars false

namespace CritFPTAS

namespace AlgTVacTri

/-- The directed edges of the triangle on `Fin 3`. -/
def edges : List (Fin 3 × Fin 3) := [(0, 1), (1, 0), (0, 2), (2, 0), (1, 2), (2, 1)]

/-- The triangle. -/
def G : SimpleGraph (Fin 3) where
  Adj a b := (a, b) ∈ edges
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

instance : DecidableRel G.Adj := fun a b => inferInstanceAs (Decidable ((a, b) ∈ edges))

/-- Slots: the neighbours of `v` other than the arrival vertex `p`, in increasing order. -/
def slots (v : Fin 3) (p : Option (Fin 3)) (j : Fin 2) : Option (Fin 3) :=
  (((List.finRange 3).filter fun u => decide ((v, u) ∈ edges)).filter
    fun u => decide (p ≠ some u))[j.val]?

theorem slot_adj : ∀ v p j u, slots v p j = some u → G.Adj v u ∧ p ≠ some u := by decide

theorem slot_inj : ∀ v p j k u, slots v p j = some u → slots v p k = some u → j = k := by decide

theorem slot_cover : ∀ v p u, u ∈ (Finset.univ : Finset (Fin 3)) → G.Adj v u → p ≠ some u →
    (p = none → v = 0) → (∀ x, p = some x → G.Adj v x) → ∃ j, slots v p j = some u := by decide

/-- The triangle as a directed problem (`d = 2`, `S` = all vertices, root `0`). -/
def P : DirectedProblem (Fin 3) 2 where
  G := G
  decAdj := inferInstance
  S := Finset.univ
  root := 0
  root_mem := Finset.mem_univ _
  slots := slots
  slot_adj := slot_adj
  slot_inj := slot_inj
  slot_cover := slot_cover

theorem GS_adj {a b : Fin 3} (h : (a, b) ∈ edges) : P.GS.Adj a b :=
  ⟨h, Finset.mem_univ _, Finset.mem_univ _⟩

/-- The path `1 → 2 → 0` in `G[S]`. -/
def path120 : P.GS.Path 1 0 :=
  ⟨.cons (GS_adj (by decide : ((1 : Fin 3), (2 : Fin 3)) ∈ edges))
    (.cons (GS_adj (by decide : ((2 : Fin 3), (0 : Fin 3)) ∈ edges)) .nil), by
    rw [SimpleGraph.Walk.isPath_def]
    decide⟩

theorem greenTail_pos : (1 / 4 : ℝ) ≤ Walks.greenTail P.GS 2 2 1 0 := by
  unfold Walks.greenTail
  have hmem : path120 ∈ (Finset.univ : Finset (P.GS.Path 1 0)).filter
      (fun p => 2 ≤ p.1.length) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    decide
  have h := Finset.single_le_sum (f := fun p : P.GS.Path 1 0 => (((2 : ℕ) : ℝ)⁻¹) ^ p.1.length)
    (fun p _ => by positivity) hmem
  have hlen : path120.1.length = 2 := rfl
  simp only [hlen] at h
  norm_num at h ⊢
  exact h

theorem greenTail_nonneg (u : Fin 3) : 0 ≤ Walks.greenTail P.GS 2 2 u 0 := by
  unfold Walks.greenTail
  exact Finset.sum_nonneg fun p _ => by positivity

theorem cycleSum_pos : 0 < cycleSum P.GS 2 0 := by
  unfold cycleSum
  have hmem : (1 : Fin 3) ∈ Finset.univ.filter (P.GS.Adj 0) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact GS_adj (by decide)
  have h := Finset.single_le_sum (f := fun u => ((2 : ℕ) : ℝ)⁻¹ * Walks.greenTail P.GS 2 2 u 0)
    (fun u _ => mul_nonneg (by positivity) (greenTail_nonneg u)) hmem
  have h1 := greenTail_pos
  have : 0 < ((2 : ℕ) : ℝ)⁻¹ * Walks.greenTail P.GS 2 2 1 0 := by
    apply mul_pos (by positivity); linarith
  have hpos : 0 < ∑ u ∈ Finset.univ.filter (P.GS.Adj 0),
      ((2 : ℕ) : ℝ)⁻¹ * Walks.greenTail P.GS 2 2 u 0 := lt_of_lt_of_le this h
  exact mul_pos (by norm_num) hpos

/-- **The constant `D⁺ = 0` is not a damping procedure** (`d = 2`). -/
theorem not_dampSpecT_zero : ¬ DampSpecT (d := 2) (fun _ _ _ _ _ _ => 0) := by
  rintro ⟨C, h⟩
  have h1 := ((h (Fin 3) P 3 (by simp [P])).1 0).1
  have h2 := cycleSum_pos
  simp only [Rat.cast_zero] at h1
  linarith

end AlgTVacTri

end CritFPTAS
