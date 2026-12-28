import CritFPTAS.SCGenNBWordDefs

/-!
# SCGEN node `nb_join_fiber` (NB-WORD, merge M-22): fiberwise reinsertion identity

Obligation `sngen`, generic shared node **NB-WORD** = merge M-22, node **NB-FIBER**
(template `SCGenNBWord.lean:72`, design log `reports/SCGEN-design.md` §12.3).

## Sources (quoted, from the template docstring)

* `proof/transport.md` (Q7) proof: "In this product reduce a closed concatenation of nonreversing
  words of lengths l,m,l by immediate cancellations at the first joint and then the second. Let
  p,q,s count canceled pairs … For a given reduced walk and p,q,s the middle length and the three
  surviving lengths are determined. Each deleted run of j pairs costs at most Cd^{-j} upon
  reinsertion since there are at most Cd^j choices."
* `proof/overlap.md` (D1) proof: "Concatenate the leaf path with the reverse of the other path and
  cancel immediate reversals at their joint. … Reinsertions cost at most C d^{-j} since there are at
  most C d^j choices each with two weights."

## Statement and proof

`N.nb_join_fiber` is the frozen statement of `SCGen.nb_join_fiber` (verbatim, copied from the
`namespace CritFPTAS.SCGen.N` part of `PlanSigs.lean`) with the one `may_assume` hypothesis
`H_nbJoin_decomp` (the frozen statement of `SCGen.nbJoin_decomp`, verbatim).
`N.nb_join_fiber_proof` is the same theorem under the name requested by the round-1 task.

Proof: the joined pairs with `j` cancellations form `P ⊆ NB(l₁) × NB(l₂)`; the map
`φ (w₁, w₂) = ⟨(nbJoin w₁ w₂).1, w₁.drop (l₁ − j)⟩` sends `P` into the sigma set
`Σ_{ρ ∈ NB(l₁+l₂−2j)} ext(ρ_{l₁−j}, j)` and is injective on `P` (inverse
`w₁ = ρ.take (l₁−j) ++ x :: c`, `w₂ = c.reverse ++ ρ.drop (l₁−j)`), and the weight of a pair is
`wt(ρ) F(ρ) wt(x :: c)²` (`wtW_append_reverse`).  Then `Finset.sum_image` and
`Finset.sum_le_sum_of_subset_of_nonneg`.

Reused: `wtW_append_reverse`, `wtW_nonneg` (`SCGenNBWordDefs`); Mathlib `Finset.sum_filter`,
`Finset.sum_product`, `Finset.sum_sigma`, `Finset.mul_sum`, `Finset.sum_image`,
`Finset.sum_le_sum_of_subset_of_nonneg`, `List.take_append_drop`, `List.drop_left`,
`List.take_left`.  No hypotheses besides `H_nbJoin_decomp`.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.SCGen.N

open Finset CritFPTAS.IntersectionBound

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Per-pair facts for the fiber map of `nb_join_fiber` (from the decomposition hypothesis). -/
private theorem nb_join_fiber_pair (s : V → V → ℝ) (hsym : ∀ x y, s x y = s y x)
    (F : List V → ℝ) {l₁ l₂ j : ℕ} {w₁ w₂ : List V}
    (H_nbJoin_decomp : ∀ {l₁ l₂ : ℕ} {w₁ w₂ : List V} (h₁ : w₁ ∈ nbw G l₁) (h₂ : w₂ ∈ nbw G l₂) (hj
      : w₁.getLast? = w₂.head?), ∃ a b c : List V, ∃ x : V, (nbJoin w₁ w₂).1 = a ++ x :: b ∧ w₁ = a
      ++ x :: c ∧ w₂ = c.reverse ++ x :: b ∧ c.length = (nbJoin w₁ w₂).2 ∧ a.length + (nbJoin w₁
      w₂).2 = l₁ ∧ b.length + (nbJoin w₁ w₂).2 = l₂ ∧ (nbJoin w₁ w₂).1 ∈ nbw G (l₁ + l₂ - 2 *
      (nbJoin w₁ w₂).2) ∧ x :: c ∈ nbExt G (some x) c.length)
    (h₁ : w₁ ∈ nbw G l₁) (h₂ : w₂ ∈ nbw G l₂) (hj : w₁.getLast? = w₂.head?)
    (hjj : (nbJoin w₁ w₂).2 = j) :
    (nbJoin w₁ w₂).1 ∈ nbw G (l₁ + l₂ - 2 * j) ∧
      w₁.drop (l₁ - j) ∈ nbExt G (nbJoin w₁ w₂).1[l₁ - j]? j ∧
      wtW s w₁ * wtW s w₂ * F (nbJoin w₁ w₂).1 =
        wtW s (nbJoin w₁ w₂).1 * F (nbJoin w₁ w₂).1 * wtW s (w₁.drop (l₁ - j)) ^ 2 ∧
      w₁ = (nbJoin w₁ w₂).1.take (l₁ - j) ++ w₁.drop (l₁ - j) ∧
      w₂ = (w₁.drop (l₁ - j)).tail.reverse ++ (nbJoin w₁ w₂).1.drop (l₁ - j) := by
  obtain ⟨a, b, c, x, hρ, hw₁, hw₂, hc, ha, -, hρmem, hxc⟩ := H_nbJoin_decomp h₁ h₂ hj
  rw [hjj] at hc ha hρmem
  rw [hρ] at hρmem
  have hk : l₁ - j = a.length := by omega
  have hdrop : w₁.drop (l₁ - j) = x :: c := by rw [hk, hw₁, List.drop_left]
  rw [hdrop, hρ, hk]
  refine ⟨hρmem, ?_, ?_, ?_, ?_⟩
  · have hget : (a ++ x :: b)[a.length]? = some x := by simp
    rw [hget, ← hc]
    exact hxc
  · rw [hw₁, hw₂, wtW_append_reverse s hsym a b c x]
    ring
  · rw [List.take_left, hw₁]
  · rw [List.drop_left, hw₂, List.tail_cons]

/-- **NB-FIBER** "Each deleted run of j pairs costs … upon reinsertion": the `F`-weighted pair
mass with `j` cancellations is at most `Σ_ρ F(ρ) wt(ρ) Σ_{c ∈ ext(ρ_{l₁−j}, j)} wt(c)²`. -/
theorem nb_join_fiber (s : V → V → ℝ) (hs0 : ∀ x y, 0 ≤ s x y) (hsym : ∀ x y, s x y = s y x)
    (F : List V → ℝ) (hF : ∀ ρ, 0 ≤ F ρ) (l₁ l₂ j : ℕ)
    (H_nbJoin_decomp : ∀ {l₁ l₂ : ℕ} {w₁ w₂ : List V} (h₁ : w₁ ∈ nbw G l₁) (h₂ : w₂ ∈ nbw G l₂) (hj
      : w₁.getLast? = w₂.head?), ∃ a b c : List V, ∃ x : V, (nbJoin w₁ w₂).1 = a ++ x :: b ∧ w₁ = a
      ++ x :: c ∧ w₂ = c.reverse ++ x :: b ∧ c.length = (nbJoin w₁ w₂).2 ∧ a.length + (nbJoin w₁
      w₂).2 = l₁ ∧ b.length + (nbJoin w₁ w₂).2 = l₂ ∧ (nbJoin w₁ w₂).1 ∈ nbw G (l₁ + l₂ - 2 *
      (nbJoin w₁ w₂).2) ∧ x :: c ∈ nbExt G (some x) c.length) :
    (∑ w₁ ∈ nbw G l₁, ∑ w₂ ∈ nbw G l₂,
      if w₁.getLast? = w₂.head? ∧ (nbJoin w₁ w₂).2 = j then
        wtW s w₁ * wtW s w₂ * F (nbJoin w₁ w₂).1 else 0) ≤
    ∑ ρ ∈ nbw G (l₁ + l₂ - 2 * j), wtW s ρ * F ρ *
      ∑ c ∈ nbExt G ρ[l₁ - j]? j, wtW s c ^ 2 := by
  -- the joined pairs with `j` cancellations
  set P : Finset (List V × List V) := (nbw G l₁ ×ˢ nbw G l₂).filter
    (fun p => p.1.getLast? = p.2.head? ∧ (nbJoin p.1 p.2).2 = j) with hP
  -- the reduced walks with their reinsertion candidates
  set S : Finset (Σ _ : List V, List V) :=
    (nbw G (l₁ + l₂ - 2 * j)).sigma (fun ρ => nbExt G ρ[l₁ - j]? j) with hS
  set φ : List V × List V → (Σ _ : List V, List V) :=
    fun p => ⟨(nbJoin p.1 p.2).1, p.1.drop (l₁ - j)⟩ with hφ
  set h : (Σ _ : List V, List V) → ℝ := fun σ => wtW s σ.1 * F σ.1 * wtW s σ.2 ^ 2 with hh
  have hL : (∑ w₁ ∈ nbw G l₁, ∑ w₂ ∈ nbw G l₂,
      if w₁.getLast? = w₂.head? ∧ (nbJoin w₁ w₂).2 = j then
        wtW s w₁ * wtW s w₂ * F (nbJoin w₁ w₂).1 else 0) =
      ∑ p ∈ P, wtW s p.1 * wtW s p.2 * F (nbJoin p.1 p.2).1 := by
    rw [hP, Finset.sum_filter, Finset.sum_product]
  have hR : (∑ ρ ∈ nbw G (l₁ + l₂ - 2 * j), wtW s ρ * F ρ *
      ∑ c ∈ nbExt G ρ[l₁ - j]? j, wtW s c ^ 2) = ∑ σ ∈ S, h σ := by
    rw [hS, Finset.sum_sigma]
    refine Finset.sum_congr rfl fun ρ _ => ?_
    rw [Finset.mul_sum]
  have key : ∀ p ∈ P, φ p ∈ S ∧
      wtW s p.1 * wtW s p.2 * F (nbJoin p.1 p.2).1 = h (φ p) ∧
      p.1 = (φ p).1.take (l₁ - j) ++ (φ p).2 ∧
      p.2 = (φ p).2.tail.reverse ++ (φ p).1.drop (l₁ - j) := by
    rintro ⟨w₁, w₂⟩ hp
    rw [hP, Finset.mem_filter, Finset.mem_product] at hp
    obtain ⟨⟨h₁, h₂⟩, hj, hjj⟩ := hp
    obtain ⟨hm, hx, hwt, he₁, he₂⟩ :=
      nb_join_fiber_pair s hsym F H_nbJoin_decomp h₁ h₂ hj hjj
    exact ⟨Finset.mem_sigma.2 ⟨hm, hx⟩, hwt, he₁, he₂⟩
  have hinj : Set.InjOn φ P := by
    intro p hp p' hp' he
    obtain ⟨-, -, h1, h2⟩ := key p hp
    obtain ⟨-, -, h1', h2'⟩ := key p' hp'
    exact Prod.ext (by rw [h1, h1', he]) (by rw [h2, h2', he])
  rw [hL, hR]
  calc ∑ p ∈ P, wtW s p.1 * wtW s p.2 * F (nbJoin p.1 p.2).1
      = ∑ p ∈ P, h (φ p) := Finset.sum_congr rfl fun p hp => (key p hp).2.1
    _ = ∑ σ ∈ P.image φ, h σ := (Finset.sum_image hinj).symm
    _ ≤ ∑ σ ∈ S, h σ := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
        · intro σ hσ
          obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hσ
          exact (key p hp).1
        · intro σ _ _
          exact mul_nonneg (mul_nonneg (wtW_nonneg s hs0 _) (hF _)) (sq_nonneg _)

/-- `nb_join_fiber` under the name requested by the round-1 task (same type, verbatim). -/
theorem nb_join_fiber_proof (s : V → V → ℝ) (hs0 : ∀ x y, 0 ≤ s x y)
    (hsym : ∀ x y, s x y = s y x)
    (F : List V → ℝ) (hF : ∀ ρ, 0 ≤ F ρ) (l₁ l₂ j : ℕ)
    (H_nbJoin_decomp : ∀ {l₁ l₂ : ℕ} {w₁ w₂ : List V} (h₁ : w₁ ∈ nbw G l₁) (h₂ : w₂ ∈ nbw G l₂) (hj
      : w₁.getLast? = w₂.head?), ∃ a b c : List V, ∃ x : V, (nbJoin w₁ w₂).1 = a ++ x :: b ∧ w₁ = a
      ++ x :: c ∧ w₂ = c.reverse ++ x :: b ∧ c.length = (nbJoin w₁ w₂).2 ∧ a.length + (nbJoin w₁
      w₂).2 = l₁ ∧ b.length + (nbJoin w₁ w₂).2 = l₂ ∧ (nbJoin w₁ w₂).1 ∈ nbw G (l₁ + l₂ - 2 *
      (nbJoin w₁ w₂).2) ∧ x :: c ∈ nbExt G (some x) c.length) :
    (∑ w₁ ∈ nbw G l₁, ∑ w₂ ∈ nbw G l₂,
      if w₁.getLast? = w₂.head? ∧ (nbJoin w₁ w₂).2 = j then
        wtW s w₁ * wtW s w₂ * F (nbJoin w₁ w₂).1 else 0) ≤
    ∑ ρ ∈ nbw G (l₁ + l₂ - 2 * j), wtW s ρ * F ρ *
      ∑ c ∈ nbExt G ρ[l₁ - j]? j, wtW s c ^ 2 :=
  nb_join_fiber s hs0 hsym F hF l₁ l₂ j H_nbJoin_decomp

end CritFPTAS.SCGen.N
