import CriticalCounting.Threshold.Rotations
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Card

/-!
# Counting surviving orientations

Fix the path and an unoriented order in each block. A repeated departure
vertex forces the orientation at its previous visit. The proof encodes a
surviving sequence by one bit per vertex, namely the order at its last visit.
-/

namespace CriticalCounting.Threshold
open Finset
variable {n T : ℕ}

/-- The order at the last visit, or false for an unvisited vertex. -/
noncomputable def lastBit (v : Fin T → Fin n) (b : Fin T → Bool) (x : Fin n) : Bool := by
  classical
  exact decide (∃ i, v i = x ∧ (∀ j, v j = x → j ≤ i) ∧ b i = true)

lemma lastBit_eq (v : Fin T → Fin n) (b : Fin T → Bool) (i : Fin T)
    (hlast : ∀ j, v j = v i → j ≤ i) :
    lastBit v b (v i) = b i := by
  classical
  unfold lastBit
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq]
  constructor
  · rintro ⟨j, hj, hmax, hjb⟩
    have he : i = j := le_antisymm (hmax i rfl) (hlast j hj)
    exact he.symm ▸ hjb
  · exact fun h => ⟨i, rfl, hlast, h⟩

/-- For each repeated vertex the order at the prior departure must place
the next return after the departure slot. Reversing the order flips that
comparison. The hypothesis records only the necessary comparison at the
next visit, allowing additional reasons for failure. -/
theorem surviving_orders (v : Fin T → Fin n) (live : Finset (Fin T → Bool))
    (forced : ∀ i j, i < j → v i = v j →
      (∀ k, i < k → k < j → v k ≠ v i) →
      ∀ b ∈ live, ∀ c ∈ live, b i = c i) :
    live.card ≤ 2^n := by
  classical
  have inj : Set.InjOn (lastBit v) (live : Set (Fin T → Bool)) := by
    intro b hb c hc hbc
    funext i
    by_cases hl : ∀ j, v j = v i → j ≤ i
    · rw [← lastBit_eq v b i hl, ← lastBit_eq v c i hl, hbc]
    push Not at hl
    let tail := univ.filter fun j => v j = v i ∧ i < j
    have hex : tail.Nonempty := by
      obtain ⟨j, hv, hij⟩ := hl
      exact ⟨j, mem_filter.mpr ⟨mem_univ _, hv, hij⟩⟩
    let j := tail.min' hex
    obtain ⟨hv,hij⟩ := (mem_filter.mp (tail.min'_mem hex)).2
    apply forced i j hij hv.symm _ b hb c hc
    intro k hik hkj hki
    exact (not_le.mpr hkj) (tail.min'_le k (mem_filter.mpr ⟨mem_univ _, hki, hik⟩))
  have hc := card_le_univ (live.image (lastBit v))
  rw [card_image_of_injOn inj] at hc
  simpa using hc

theorem survival_probability (v : Fin T → Fin n) (live : Finset (Fin T → Bool))
    (forced : ∀ i j, i < j → v i = v j →
      (∀ k, i < k → k < j → v k ≠ v i) →
      ∀ b ∈ live, ∀ c ∈ live, b i = c i) :
    (live.card : ℝ) / 2^T ≤ (2 : ℝ)^n / 2^T := by
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast surviving_orders v live forced

end CriticalCounting.Threshold
