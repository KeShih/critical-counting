import CritFPTAS.SCGenNBWordDefs

/-!
# SCGEN node NB-COUNT (`nbExt_sum_sq_le`): the reinsertion count of NB-WORD (merge M-22)

Obligation `sngen`, generic shared node **NB-WORD** = merge M-22, open node `nbExt_sum_sq_le`
(template `SCGenNBWord.lean:83`, frozen v1). Design log: `reports/SCGEN-design.md` (§12.3).

## Sources (quoted)

* `proof/transport.md` (Q7) proof: "Each deleted run of j pairs costs at most Cd^{-j} upon
  reinsertion since there are at most Cd^j choices."
* `proof/overlap.md` (D1) proof: "Reinsertions cost at most C d^{-j} since there are at most C d^j
  choices each with two weights."

## Statement and proof

On a graph of maximum degree `≤ d+1` with edge weights `0 ≤ s ≤ σ`, the squared weights of the
non-backtracking walks with `j` steps from a fixed vertex sum to at most
`κ_j` (`κ_0 = 1`, `κ_{j+1} = (d+1) d^j σ^{2(j+1)}`).  Proof: `o = none` gives the empty set; for
`j = 0` the only candidate is `[x]` of weight `1`; for `j+1` every candidate has weight
`≤ σ^{j+1}` and there are at most `(d+1) d^j` of them (fiber over the second vertex, a neighbour
of `x`; each fiber is counted by the main-line `card_nbw_le`).

Reused: `CritFPTAS.IntersectionBound.card_nbw_le`, `isNBW_adj`, `isNBW_tail` (`InterWalk`);
`CritFPTAS.SCGen.wtW_nonneg`, `nbKappa_nonneg` (`SCGenNBWordDefs`); Mathlib
`Finset.card_eq_sum_card_fiberwise`, `SimpleGraph.card_neighborFinset_eq_degree`,
`pow_le_pow_left₀`, `Finset.sum_le_sum_of_subset_of_nonneg`.
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace CritFPTAS.SCGen.N

open Finset CritFPTAS.IntersectionBound

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Membership in `nbExt`: length `j + 1`, non-backtracking, head `o`. -/
theorem nbExt_sum_sq_le_mem {o : Option V} {j : ℕ} {c : List V} (hc : c ∈ nbExt G o j) :
    c.length = j + 1 ∧ IsNBW G c ∧ c.head? = o := by
  unfold nbExt nbw at hc
  simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and] at hc
  obtain ⟨⟨⟨f, rfl⟩, hnb⟩, ho⟩ := hc
  exact ⟨by simp, hnb, ho⟩

/-- Along a non-backtracking walk with edge weights `0 ≤ s ≤ σ` on edges, `wt(c) ≤ σ^{|c|-1}`. -/
theorem nbExt_sum_sq_le_wt (s : V → V → ℝ) {σ : ℝ} (hs0 : ∀ x y, 0 ≤ s x y)
    (hsσ : ∀ x y, G.Adj x y → s x y ≤ σ) :
    ∀ c : List V, IsNBW G c → wtW s c ≤ σ ^ (c.length - 1)
  | [], h => by simp [IsNBW] at h
  | [_], _ => by simp [wtW]
  | a :: b :: l, h => by
      have hab := isNBW_adj h
      have ih := nbExt_sum_sq_le_wt s hs0 hsσ (b :: l) (isNBW_tail h)
      have hσ : 0 ≤ σ := (hs0 a b).trans (hsσ a b hab)
      simp only [wtW, List.length_cons, Nat.add_sub_cancel] at ih ⊢
      calc s a b * wtW s (b :: l) ≤ σ * σ ^ l.length :=
            mul_le_mul (hsσ a b hab) ih (wtW_nonneg s hs0 _) hσ
        _ = σ ^ (l.length + 1) := (pow_succ' σ _).symm

/-- **NB-COUNT** "there are at most Cd^j choices": on a graph of maximum degree `≤ d+1` with edge
weights `0 ≤ s ≤ σ`, `Σ_{c ∈ ext(x,j)} wt(c)² ≤ κ_j`. -/
theorem nbExt_sum_sq_le {d : ℕ} (hdeg : ∀ v, G.degree v ≤ d + 1) (s : V → V → ℝ) {σ : ℝ}
    (hs0 : ∀ x y, 0 ≤ s x y) (hsσ : ∀ x y, G.Adj x y → s x y ≤ σ) (o : Option V) (j : ℕ) :
    ∑ c ∈ nbExt G o j, wtW s c ^ 2 ≤ nbKappa d σ j := by
  rcases o with _ | x
  · -- `o = none`: no walk has an empty head.
    have hemp : nbExt G none j = ∅ := by
      refine Finset.eq_empty_of_forall_notMem fun c hc => ?_
      obtain ⟨hl, -, hh⟩ := nbExt_sum_sq_le_mem hc
      rcases c with _ | ⟨a, l⟩
      · simp at hl
      · simp at hh
    rw [hemp, Finset.sum_empty]
    exact nbKappa_nonneg d σ j
  cases j with
  | zero =>
    -- `j = 0`: the only candidate is `[x]`, of weight `1 = κ_0`.
    have hsub : nbExt G (some x) 0 ⊆ {[x]} := by
      intro c hc
      obtain ⟨hl, -, hh⟩ := nbExt_sum_sq_le_mem hc
      rcases c with _ | ⟨a, _ | ⟨b, l⟩⟩
      · simp at hl
      · simp only [List.head?_cons, Option.some.injEq] at hh
        simp [hh]
      · simp at hl
    calc ∑ c ∈ nbExt G (some x) 0, wtW s c ^ 2
        ≤ ∑ c ∈ ({[x]} : Finset (List V)), wtW s c ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)
      _ = nbKappa d σ 0 := by simp [wtW, nbKappa]
  | succ j =>
    set S := nbExt G (some x) (j + 1) with hS
    -- every candidate has squared weight `≤ σ^{2(j+1)}`
    have hw : ∀ c ∈ S, wtW s c ^ 2 ≤ σ ^ (2 * (j + 1)) := by
      intro c hc
      obtain ⟨hl, hnb, -⟩ := nbExt_sum_sq_le_mem hc
      have h1 := nbExt_sum_sq_le_wt s hs0 hsσ c hnb
      rw [hl, Nat.add_sub_cancel] at h1
      rw [pow_mul']
      exact pow_le_pow_left₀ (wtW_nonneg s hs0 c) h1 2
    -- there are at most `(d+1) d^j` candidates
    have hcard : (S.card : ℝ) ≤ ((d : ℝ) + 1) * (d : ℝ) ^ j := by
      have hmap : (S : Set (List V)).MapsTo (fun c => c.getD 1 x) (G.neighborFinset x) := by
        intro c hc
        obtain ⟨hl, hnb, hh⟩ := nbExt_sum_sq_le_mem (Finset.mem_coe.1 hc)
        rcases c with _ | ⟨a, _ | ⟨b, r⟩⟩
        · simp at hl
        · simp at hl
        · simp only [List.head?_cons, Option.some.injEq] at hh
          subst hh
          simpa [SimpleGraph.mem_neighborFinset] using isNBW_adj hnb
      rw [Finset.card_eq_sum_card_fiberwise hmap]
      push_cast
      calc ∑ y ∈ G.neighborFinset x, (({c ∈ S | c.getD 1 x = y}).card : ℝ)
          ≤ ∑ _y ∈ G.neighborFinset x, (d : ℝ) ^ j := by
            refine Finset.sum_le_sum fun y _ => card_nbw_le hdeg j x y _ ?_
            intro c hc
            rw [Finset.mem_filter] at hc
            obtain ⟨hcS, hcy⟩ := hc
            obtain ⟨hl, hnb, hh⟩ := nbExt_sum_sq_le_mem hcS
            rcases c with _ | ⟨a, _ | ⟨b, r⟩⟩
            · simp at hl
            · simp at hl
            · simp only [List.head?_cons, Option.some.injEq] at hh
              simp only [List.getD_cons_succ, List.getD_cons_zero] at hcy
              subst hh hcy
              exact ⟨hnb, by simpa using hl, by simp⟩
        _ = ((G.neighborFinset x).card : ℝ) * (d : ℝ) ^ j := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((d : ℝ) + 1) * (d : ℝ) ^ j := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            rw [G.card_neighborFinset_eq_degree]
            exact_mod_cast hdeg x
    have hσ2 : 0 ≤ σ ^ (2 * (j + 1)) := by rw [pow_mul]; positivity
    calc ∑ c ∈ S, wtW s c ^ 2 ≤ ∑ _c ∈ S, σ ^ (2 * (j + 1)) := Finset.sum_le_sum hw
      _ = (S.card : ℝ) * σ ^ (2 * (j + 1)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((d : ℝ) + 1) * (d : ℝ) ^ j * σ ^ (2 * (j + 1)) :=
          mul_le_mul_of_nonneg_right hcard hσ2
      _ = nbKappa d σ (j + 1) := rfl

/-- The frozen statement of `nbExt_sum_sq_le` under the name requested by the node task. -/
theorem nbExt_sum_sq_le_proof {d : ℕ} (hdeg : ∀ v, G.degree v ≤ d + 1) (s : V → V → ℝ) {σ : ℝ}
    (hs0 : ∀ x y, 0 ≤ s x y) (hsσ : ∀ x y, G.Adj x y → s x y ≤ σ) (o : Option V) (j : ℕ) :
    ∑ c ∈ nbExt G o j, wtW s c ^ 2 ≤ nbKappa d σ j :=
  nbExt_sum_sq_le hdeg s hs0 hsσ o j

end CritFPTAS.SCGen.N
