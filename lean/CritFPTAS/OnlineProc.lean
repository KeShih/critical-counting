import CritFPTAS.OnlineDefs
import CritFPTAS.OnlineRank

/-!
# The process `runOnline`: locality, symmetry, and the two values of a fresh bit

`stepMat σ k ω j` is the `k × k` view of the matrix revealed after step `j` (zero if the process
has stopped); `OrdAt σ ω j` says that step `j` is reached and ordinary. These depend only on the
coins `ω i` for `i ≤ j` (resp. `i < j`). At an ordinary step the two values of the coin `ω j` give
matrices that differ only at the diagonal entry `(j, j)`, equal to `0` resp. `1`.
-/

namespace CritFPTAS.Online

open Matrix Finset CritFPTAS.IntersectionBound

variable (σ : Strategy)

/-- The matrix after a step: column `col` and diagonal entry `d` at index `j`. -/
private def upd (A : ℕ → ℕ → ZMod 2) (j : ℕ) (col : ℕ → ZMod 2) (d : ZMod 2) :
    ℕ → ℕ → ZMod 2 := fun a b =>
  if a = j ∧ b = j then d
  else if a = j ∧ b < j then col b
  else if b = j ∧ a < j then col a
  else A a b

private theorem run_succ {ω : ℕ → Bool} {j : ℕ} {A : ℕ → ℕ → ZMod 2} {ex : ℕ}
    {col : ℕ → ZMod 2} {exc : Bool} {val : ZMod 2}
    (h : runOnline σ ω j = some (A, ex)) (h' : σ j A = some (col, exc, val)) :
    runOnline σ ω (j + 1) =
      some (upd A j col (if exc then val else (if ω j then 1 else 0)),
        ex + if exc then 1 else 0) := by
  simp only [runOnline, h, h']
  rfl

private theorem run_succ_inv {ω : ℕ → Bool} {j : ℕ} {B : ℕ → ℕ → ZMod 2} {e : ℕ}
    (h : runOnline σ ω (j + 1) = some (B, e)) :
    ∃ A ex col exc val, runOnline σ ω j = some (A, ex) ∧ σ j A = some (col, exc, val) ∧
      B = upd A j col (if exc then val else (if ω j then 1 else 0)) ∧
      e = ex + if exc then 1 else 0 := by
  rcases h0 : runOnline σ ω j with _ | ⟨A, ex⟩
  · simp [runOnline, h0] at h
  rcases h1 : σ j A with _ | ⟨col, exc, val⟩
  · simp [runOnline, h0, h1] at h
  rw [run_succ σ h0 h1] at h
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  exact ⟨A, ex, col, exc, val, rfl, h1, h.1.symm, h.2.symm⟩

theorem runOnline_congr {ω ω' : ℕ → Bool} {j : ℕ} (h : ∀ i < j, ω i = ω' i) :
    runOnline σ ω j = runOnline σ ω' j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    simp only [runOnline]
    rw [ih (fun i hi => h i (by omega)), h j (by omega)]

theorem runOnline_symm {ω : ℕ → Bool} {j : ℕ} {A : ℕ → ℕ → ZMod 2} {ex : ℕ}
    (h : runOnline σ ω j = some (A, ex)) : ∀ a b, A a b = A b a := by
  induction j generalizing A ex with
  | zero =>
    simp only [runOnline, Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.1]
    intro a b; rfl
  | succ j ih =>
    obtain ⟨A0, ex0, col, exc, val, h0, -, rfl, -⟩ := run_succ_inv σ h
    have hs := ih h0
    intro a b
    simp only [upd]
    split_ifs <;> first | rfl | omega | exact hs a b

/-- The `k × k` view of the matrix revealed after step `j`. -/
def stepMat (k : ℕ) (ω : ℕ → Bool) (j : ℕ) : Matrix (Fin k) (Fin k) (ZMod 2) :=
  match runOnline σ ω (j + 1) with
  | some (A, _) => toMat A k
  | none => 0

/-- Step `j` is reached and ordinary. -/
def OrdAt (ω : ℕ → Bool) (j : ℕ) : Prop :=
  ∃ A ex col val, runOnline σ ω j = some (A, ex) ∧ σ j A = some (col, false, val)

private theorem stepMat_eq {k : ℕ} {ω : ℕ → Bool} {j : ℕ} {B : ℕ → ℕ → ZMod 2} {e : ℕ}
    (h : runOnline σ ω (j + 1) = some (B, e)) : stepMat σ k ω j = toMat B k := by
  unfold stepMat
  rw [h]

theorem ordAt_congr {ω ω' : ℕ → Bool} {j : ℕ} (h : ∀ i < j, ω i = ω' i) :
    OrdAt σ ω j ↔ OrdAt σ ω' j := by
  unfold OrdAt
  rw [runOnline_congr σ h]

theorem stepMat_congr {k : ℕ} {ω ω' : ℕ → Bool} {j : ℕ} (h : ∀ i ≤ j, ω i = ω' i) :
    stepMat σ k ω j = stepMat σ k ω' j := by
  unfold stepMat
  rw [runOnline_congr σ (fun i hi => h i (by omega))]

theorem stepMat_symm (k : ℕ) (ω : ℕ → Bool) (j : ℕ) : (stepMat σ k ω j).IsSymm := by
  rcases h : runOnline σ ω (j + 1) with _ | ⟨B, e⟩
  · unfold stepMat
    rw [h]
    exact Matrix.isSymm_zero
  · rw [stepMat_eq σ h]
    apply Matrix.IsSymm.ext
    intro a b
    exact runOnline_symm σ h b a

/-- At an ordinary step the two values of the coin give matrices differing only at `(j, j)`. -/
theorem stepMat_flip {k : ℕ} (ω : ℕ → Bool) (j : Fin k) (hord : OrdAt σ ω j) :
    (∀ a b : Fin k, (a ≠ j ∨ b ≠ j) →
      stepMat σ k (Function.update ω j false) j a b = stepMat σ k (Function.update ω j true) j a b) ∧
    stepMat σ k (Function.update ω j false) j j j = 0 ∧
    stepMat σ k (Function.update ω j true) j j j = 1 := by
  obtain ⟨A, ex, col, val, h0, h1⟩ := hord
  have key : ∀ c : Bool, stepMat σ k (Function.update ω j c) j =
      toMat (upd A j col (if c then 1 else 0)) k := by
    intro c
    have hc : runOnline σ (Function.update ω j c) j = some (A, ex) := by
      rw [← h0]
      exact runOnline_congr σ (fun i hi => Function.update_of_ne (by omega) _ _)
    rw [stepMat_eq σ (run_succ σ hc h1)]
    simp
  refine ⟨?_, ?_, ?_⟩
  · intro a b hab
    rw [key, key]
    simp only [toMat, upd]
    have : ¬ ((a : ℕ) = j ∧ (b : ℕ) = j) := by
      rintro ⟨h1, h2⟩
      rcases hab with hab | hab
      · exact hab (Fin.ext h1)
      · exact hab (Fin.ext h2)
    simp only [this, if_false]
  · rw [key]; simp [toMat, upd]
  · rw [key]; simp [toMat, upd]

private theorem run_mono {ω : ℕ → Bool} {m : ℕ} {A : ℕ → ℕ → ZMod 2} {ex : ℕ}
    (h : runOnline σ ω m = some (A, ex)) {n : ℕ} (hn : n ≤ m) :
    ∃ A' ex', runOnline σ ω n = some (A', ex') ∧ ex' ≤ ex ∧
      ∀ a b, a < n → b < n → A' a b = A a b := by
  induction m generalizing A ex with
  | zero =>
    obtain rfl : n = 0 := by omega
    exact ⟨A, ex, h, le_rfl, fun _ _ _ _ => rfl⟩
  | succ m ih =>
    rcases Nat.lt_or_ge n (m + 1) with hn' | hn'
    · obtain ⟨A0, ex0, col, exc, val, h0, -, rfl, rfl⟩ := run_succ_inv σ h
      obtain ⟨A', ex', h', hle, hag⟩ := ih h0 (by omega)
      refine ⟨A', ex', h', by omega, fun a b ha hb => ?_⟩
      rw [hag a b ha hb]
      simp only [upd]
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    · obtain rfl : n = m + 1 := by omega
      exact ⟨A, ex, h, le_rfl, fun _ _ _ _ => rfl⟩

/-- A run reaching size `k`: the matrix after step `j` agrees with the final one on `[j + 1]`. -/
theorem reach_agree {ω : ℕ → Bool} {k : ℕ} {A : ℕ → ℕ → ZMod 2} {ex : ℕ}
    (h : runOnline σ ω k = some (A, ex)) (j : Fin k) :
    AgreeOn (j.val + 1) (stepMat σ k ω j) (toMat A k) := by
  obtain ⟨A', ex', h', -, hag⟩ := run_mono σ h (n := j.val + 1) (by omega)
  rw [stepMat_eq σ h']
  intro a b ha hb
  exact hag a b ha hb

theorem reach_symm {ω : ℕ → Bool} {k : ℕ} {A : ℕ → ℕ → ZMod 2} {ex : ℕ}
    (h : runOnline σ ω k = some (A, ex)) : (toMat A k).IsSymm := by
  apply Matrix.IsSymm.ext
  intro a b
  exact runOnline_symm σ h b a

open Classical in
private theorem run_card {ω : ℕ → Bool} {n : ℕ} {A : ℕ → ℕ → ZMod 2} {ex : ℕ}
    (h : runOnline σ ω n = some (A, ex)) :
    ((range n).filter (fun j => ¬ OrdAt σ ω j)).card = ex := by
  induction n generalizing A ex with
  | zero =>
    simp only [runOnline, Option.some.injEq, Prod.mk.injEq] at h
    simp [← h.2]
  | succ n ih =>
    obtain ⟨A0, ex0, col, exc, val, h0, h1, -, rfl⟩ := run_succ_inv σ h
    have hord : OrdAt σ ω n ↔ exc = false := by
      constructor
      · rintro ⟨A', ex', col', val', h0', h1'⟩
        rw [h0] at h0'
        simp only [Option.some.injEq, Prod.mk.injEq] at h0'
        rw [← h0'.1, h1] at h1'
        simp only [Option.some.injEq, Prod.mk.injEq] at h1'
        exact h1'.2.1
      · rintro rfl
        exact ⟨A0, ex0, col, val, h0, h1⟩
    rw [range_add_one, filter_insert]
    cases exc with
    | false =>
      rw [if_neg (by simp [hord])]
      simp [ih h0]
    | true =>
      rw [if_pos (by simp [hord]), card_insert_of_notMem (by simp), ih h0]
      simp

open Classical in
/-- A run reaching size `k`: the non-ordinary steps are exactly the `ex` exceptional ones. -/
theorem reach_card_not_ord {ω : ℕ → Bool} {k : ℕ} {A : ℕ → ℕ → ZMod 2} {ex : ℕ}
    (h : runOnline σ ω k = some (A, ex)) :
    (univ.filter (fun j : Fin k => ¬ OrdAt σ ω j)).card = ex := by
  rw [← run_card σ h]
  apply Finset.card_bij (fun a _ => a.val)
  · intro a ha
    simp only [mem_filter, mem_univ, true_and] at ha
    simp [ha]
  · intro a _ b _ hab
    exact Fin.ext hab
  · intro b hb
    simp only [mem_filter, mem_range] at hb
    exact ⟨⟨b, hb.1⟩, by simp [hb.2], rfl⟩

end CritFPTAS.Online
