import CriticalCounting.Fourier.SwitchDecoder

namespace CriticalCounting.Fourier.Switch

noncomputable def firstOpen {n : ℕ} (r : Partial n) (F : Formula n) : Option (Clause n) := by
  classical
  exact F.find? fun c => decide (¬ ClauseTrue r c)

theorem firstOpen_none {n : ℕ} (r : Partial n) (F : Formula n)
    (h : firstOpen r F = none) : ∀ c ∈ F, ClauseTrue r c := by
  classical
  induction F with
  | nil => simp
  | cons x xs ih =>
    by_cases hx : ClauseTrue r x
    · have ht : firstOpen r xs = none := by
        simpa [firstOpen, List.find?_cons, hx] using h
      intro c hc
      rcases List.mem_cons.mp hc with rfl | hm
      · exact hx
      · exact ih ht c hm
    · simp [firstOpen, hx] at h

theorem firstOpen_some {n : ℕ} (r : Partial n) (F : Formula n) (c : Clause n)
    (h : firstOpen r F = some c) :
    ∃ pre post : Formula n, F = pre ++ c :: post ∧
      (∀ d ∈ pre, ClauseTrue r d) ∧ ¬ ClauseTrue r c := by
  classical
  induction F generalizing c with
  | nil => simp [firstOpen] at h
  | cons x xs ih =>
    by_cases hx : ClauseTrue r x
    · have ht : firstOpen r xs = some c := by
        simpa [firstOpen, List.find?_cons, hx] using h
      obtain ⟨pre, post, he, hp, hn⟩ := ih c ht
      refine ⟨x :: pre, post, ?_, ?_, hn⟩
      · simpa only [List.cons_append] using congrArg (List.cons x) he
      · intro d hd
        rcases List.mem_cons.mp hd with rfl | hm
        · exact hx
        · exact hp d hm
    · have eq : x = c := by simpa [firstOpen, List.find?_cons, hx] using h
      subst c
      exact ⟨[], xs, rfl, by simp, hx⟩

theorem filled_literal_iff_of_assigned {n : ℕ} (r : Partial n)
    (x : Cube n) (i : Fin n) (b : Bool) (h : r i ≠ none) :
    (r i).getD (x i) = b ↔ r i = some b := by
  cases hi : r i with
  | none => exact (h hi).elim
  | some a => simp

theorem open_without_free_is_false {n : ℕ} (r : Partial n) (c : Clause n)
    (hopen : ¬ ClauseTrue r c) (hfixed : ∀ l ∈ c, r l.1 ≠ none) :
    ClauseFalse r c := by
  intro l hl
  cases hr : r l.1 with
  | none => exact (hfixed l hl hr).elim
  | some b =>
    have hb : b ≠ l.2 := fun eq => hopen ⟨l, hl, by rw [hr, eq]⟩
    cases b <;> cases e : l.2 <;> simp_all

end CriticalCounting.Fourier.Switch
