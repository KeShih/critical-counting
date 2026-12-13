import CriticalCounting.HardCore.Geometry.StoppedG5

/-!
# Every contiguous subword inherits the literal G4 bounds

No conditional distribution is used. Translating by a fixed offset
preserves each ordered lag test, including ties. The result therefore
covers all cuts simultaneously even if the cuts are chosen from data.

Integration notes (review 2026-12-13, accept). The composite with `stopped_windows_of_G4`, which supplies the heat and bubble bounds for d ≥ 2, is not written.

Contributed through the Dot helper handoff resumed-forecast-20261213/hc-guard-cut (sha256 695e8c8f...); rechecked here.
-/

noncomputable section
namespace CriticalCounting.HardCore.Geometry.Bare
open Finset Real CriticalCounting.HardCore.Walk
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
  [DecidableRel G.Adj] (d : ℕ)

omit [Fintype V] [DecidableEq V] in
private lemma offset_subset (w : List V) (a : ℕ) :
    (range (w.drop a).length).image (fun i => a+i) ⊆ range w.length := by
  intro i hi
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
  rw [mem_range, List.length_drop] at hj
  rw [mem_range]
  omega

private lemma nbAt_drop (w : List V) (a i : ℕ) :
    nbAt G (w.drop a) i = nbAt G w (a+i) := by
  rw [nbAt, nbAt, List.getElem?_drop]

theorem profile_drop (w : List V) (a : ℕ) (y : V) :
    profile G d (w.drop a) y ≤ profile G d w y := by
  unfold profile
  calc
    _ = ∑ i ∈ (range (w.drop a).length).image (fun i => a+i), greenN G d y (nbAt G w i) := by
      rw [sum_image (by intro i _ j _ h; exact Nat.add_left_cancel h)]
      exact sum_congr rfl fun i _ => by rw [nbAt_drop]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (offset_subset w a) fun _ _ _ =>
      sum_nonneg fun _ _ => green_nonneg _ _

theorem pair_drop (b R : ℕ) (w : List V) (a : ℕ) :
    pairSum G d b R (w.drop a) ≤ pairSum G d b R w := by
  rw [pairSum_eq_pairI, pairSum_eq_pairI]
  refine le_trans ?_ (pairI_mono_set w b R (offset_subset w a))
  apply le_of_eq
  unfold pairI
  have inj : Set.InjOn (fun i : ℕ => a+i) (↑(range (w.drop a).length) : Set ℕ) :=
    fun _ _ _ _ h => Nat.add_left_cancel h
  rw [sum_image inj]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_image inj]
  refine sum_congr rfl fun j _ => ?_
  have he : Far b (a+i) (a+j) ↔ Far b i j := by unfold Far; omega
  simp only [he, nbAt_drop]

/-- Exactly the two alternatives in Geometry.G4Claim. -/
def breach (b : ℕ) (P : ℝ) (w : List V) : Prop :=
  (∃ y, P < profile G d w y) ∨
    ∃ k ∈ range (Fintype.card V + 3), 2 ^ k ≤ 4 * Fintype.card V ∧
      P * 2 ^ k < pairSum G d b (4 * 2 ^ k) w

variable {G d} {b : ℕ} {P : ℝ} {w : List V}

theorem breach_segment {a m : ℕ} (h : breach G d b P ((w.drop a).take m)) :
    breach G d b P w := by
  rcases h with ⟨y,hy⟩ | ⟨k,hk,ht,hu⟩
  · exact Or.inl ⟨y,hy.trans_le
      ((profile_take_le G d _ _ _).trans (profile_drop G d w a y))⟩
  · exact Or.inr ⟨k,hk,ht,hu.trans_le
      ((pairSum_take_le G d _ _ _ _).trans (pair_drop G d _ _ w a))⟩

theorem breach_append (h : breach G d b P w) (x : V) :
    breach G d b P (w ++ [x]) := by
  apply breach_segment (a := 0) (m := w.length)
  simpa using h

theorem windows_segment (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d+1)
    {H β : ℝ} (hH : 0 < H) (hβ : 0 < β) (hP : 0 ≤ P)
    (hpt : ∀ r x y, greenJ G d r x y ≤ H / ((r:ℝ)+1)^2)
    (hrow : ∀ x, ∑ y, green G d x y ^ 2 ≤ β)
    (h : ¬breach G d b P w) (a m : ℕ) :
    WindowReady G d b H β P ((w.drop a).take m) := by
  refine windows_of_tests hd hdeg hH hβ hP hpt hrow ?_ ?_ m
  · exact fun y => (profile_drop G d w a y).trans
      (le_of_not_gt fun hg => h (Or.inl ⟨y,hg⟩))
  · exact fun k hk ht => (pair_drop G d b _ w a).trans
      (le_of_not_gt fun hg => h (Or.inr ⟨k,hk,ht,hg⟩))

end CriticalCounting.HardCore.Geometry.Bare
