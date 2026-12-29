import CritFPTAS.SCHeatDefs

/-!
# SC-HEAT node `h3` — proof (node file)

Obligation `scheat`; design log `formalization/reports/SCHEAT-design.md` (§11.2 convention, §11.3
plan). This file proves the frozen statement `CritFPTAS.SCHeat.h3` of `SCHeatNodes.lean`
(restated verbatim below as `CritFPTAS.SCHeat.N.h3`, with the alias
`CritFPTAS.SCHeat.h3_proof`) from its single `may_assume` entry `tree_rec`, taken as the explicit
hypothesis `H_tree_rec` (verbatim the frozen statement of `tree_rec`, at universe `u`). It does
**not** import `SCHeatNodes`.

heat.md §1, (H3): "relative to the independent product of the child observation laws the density
of the data under the parent law is `H_v^{-1}=q_v+p_v∏_iH_i`."

Proof.
* `h3_occMsg_le_one`: every message is at most one (a Gibbs average of an indicator; weights are
  nonnegative). With `tree_rec` this gives `h3_occMsg_lt_one`: `p_u < 1`, so `q_u > 0`.
* `h3_post_rec`: the posterior recursion `p*_v = parOcc λ_v (p*_{vi})_i` for a free site `v` above
  the observation level. For `|v| + 1 < l` this is `tree_rec` on `truncPin S l β` (`v` is not a
  parent of a level-`l` site). At `|v| + 1 = l` the children are on the level, `p*_{vi} = σ_{vi}`;
  if `v ∈ truncPin`, no child is in `β` and the children are not in `truncPin` (both sides use
  zeros); if `v ∉ truncPin`, a child is occupied, the product `∏(1 − σ_{vi})` vanishes, and both
  sides are `0`.
* `h3_alg`: with `X = λ∏(1−p_i)` and `X* = λ∏(1−p*_i)`, `1 − parOcc λ p = 1/(1+X)`, so
  `H_v = (1+X)/(1+X*) = 1/(q_v + p_v ∏ H_i)`, using `∏(1−p_i) > 0`.

Reused: `SCRP.parOcc` (definition), `SCAn.Poisson.mem_indepSets_iff`, the `SCHeatDefs`
definitions; Mathlib `Finset.prod_div_distrib`, `Finset.prod_eq_zero`, `List.dropLast_append_getLast`,
`div_le_one_of_le₀`. No new definitions.
-/

noncomputable section

open Finset

universe u

namespace CritFPTAS.SCHeat.N

open CritFPTAS CritFPTAS.SCAng CritFPTAS.SCRP CritFPTAS.SCAn.Poisson

section Helpers

variable {α : Type u} [Fintype α] [DecidableEq α]

/-- Every message is at most one when the activities are nonnegative on the free sites. -/
lemma h3_occMsg_le_one (R : Finset (List α)) (lam : List α → ℝ) (hlam : ∀ v ∈ R, 0 ≤ lam v)
    (u : List α) : occMsg R lam u ≤ 1 := by
  unfold occMsg marg hcE hcZ
  have hw : ∀ I : Cfg (subtree R u), 0 ≤ wt (subtree R u) lam I := fun I => by
    unfold wt hcWt
    exact prod_nonneg fun x hx =>
      hlam x (mem_filter.1 (((mem_indepSets_iff (treeG α)).1 I.2).1 hx)).1
  refine div_le_one_of_le₀ (sum_le_sum fun I _ => ?_) (sum_nonneg fun I _ => hw I)
  unfold ind
  split_ifs
  · simp
  · simp [hw I]

omit [DecidableEq α] in
/-- `parOcc λ p < 1` when `λ ≥ 0` and every child input is at most one. -/
lemma h3_parOcc_lt_one {lam0 : ℝ} (hl : 0 ≤ lam0) (p : α → ℝ) (hp : ∀ i, p i ≤ 1) :
    parOcc lam0 p < 1 := by
  unfold parOcc
  have hP : 0 ≤ lam0 * ∏ i, (1 - p i) :=
    mul_nonneg hl (prod_nonneg fun i _ => by linarith [hp i])
  rw [div_lt_one (by linarith)]
  linarith

/-- With the vacancy chain rule (`tree_rec`), every message is strictly below one. -/
lemma h3_occMsg_lt_one
    (htr : ∀ (R : Finset (List α)) (lam : List α → ℝ), (∀ v ∈ R, 0 ≤ lam v) → ∀ v : List α,
      occMsg R lam v = if v ∈ R then parOcc (lam v) (fun i => occMsg R lam (v ++ [i])) else 0)
    (R : Finset (List α)) (lam : List α → ℝ) (hlam : ∀ v ∈ R, 0 ≤ lam v) (u : List α) :
    occMsg R lam u < 1 := by
  rw [htr R lam hlam u]
  split_ifs with hu
  · exact h3_parOcc_lt_one (hlam u hu) _ fun i => h3_occMsg_le_one R lam hlam _
  · exact one_pos

/-- Posterior messages are at most one. -/
lemma h3_postMsg_le_one (S : Finset (List α)) (lam : List α → ℝ) (hlam : ∀ v ∈ S, 0 ≤ lam v)
    (l : ℕ) (β : Finset (List α)) (u : List α) : postMsg S lam l β u ≤ 1 := by
  unfold postMsg
  split_ifs
  · unfold ind; split_ifs <;> norm_num
  · exact h3_occMsg_le_one _ lam (fun x hx => hlam x (mem_filter.1 (mem_filter.1 hx).1).1) u

/-- **The posterior recursion** `p*_v = parOcc λ_v (p*_{vi})_i` for a free site `v` above the
observation level `l` (heat.md (H2)/(H3)). -/
lemma h3_post_rec
    (htr : ∀ (R : Finset (List α)) (lam : List α → ℝ), (∀ v ∈ R, 0 ≤ lam v) → ∀ v : List α,
      occMsg R lam v = if v ∈ R then parOcc (lam v) (fun i => occMsg R lam (v ++ [i])) else 0)
    (S : Finset (List α)) (lam : List α → ℝ) (hlam : ∀ v ∈ S, 0 ≤ lam v) (l : ℕ)
    (β : Finset (List α)) (hβ : β ⊆ level S l) (v : List α) (hv : v ∈ S) (hvl : v.length < l) :
    postMsg S lam l β v = parOcc (lam v) (fun i => postMsg S lam l β (v ++ [i])) := by
  have hT : ∀ x ∈ truncPin S l β, 0 ≤ lam x := fun x hx =>
    hlam x (mem_filter.1 (mem_filter.1 hx).1).1
  have hβl : ∀ s ∈ β, s.length = l := fun s hs => (mem_filter.1 (hβ hs)).2
  rw [postMsg, if_neg hvl.ne, htr _ lam hT v]
  by_cases hlt : v.length + 1 < l
  · -- strictly above the last level: `v` is free in `truncPin` and so are the child slots' values
    have hvT : v ∈ truncPin S l β := by
      simp only [truncPin, mem_filter]
      refine ⟨⟨hv, hvl⟩, fun s hs h => ?_⟩
      have := congrArg List.length h
      rw [List.length_dropLast, hβl s hs] at this
      omega
    rw [if_pos hvT]
    congr 1
    funext i
    rw [postMsg, if_neg (by simp; omega)]
  · -- the last level above the observations: the children are the observed spins
    have hl1 : v.length + 1 = l := by omega
    have hchild : ∀ i, postMsg S lam l β (v ++ [i]) = ind (v ++ [i]) β := fun i => by
      rw [postMsg, if_pos (by simp; omega)]
    simp only [hchild]
    by_cases hvT : v ∈ truncPin S l β
    · rw [if_pos hvT]
      congr 1
      funext i
      have hcT : v ++ [i] ∉ truncPin S l β := fun h => by
        have := (mem_filter.1 (mem_filter.1 h).1).2
        simp at this
        omega
      rw [htr _ lam hT (v ++ [i]), if_neg hcT]
      have hnb : v ++ [i] ∉ β := fun h => (mem_filter.1 hvT).2 _ h (by simp)
      simp [ind, hnb]
    · rw [if_neg hvT]
      obtain ⟨s, hs, hsv⟩ : ∃ s ∈ β, s.dropLast = v := by
        by_contra hne
        exact hvT (by
          simp only [truncPin, mem_filter]
          exact ⟨⟨hv, hvl⟩, fun s hs h => hne ⟨s, hs, h⟩⟩)
      have hsne : s ≠ [] := by
        intro h
        have := hβl s hs
        rw [h] at this
        simp at this
        omega
      have hs' : v ++ [s.getLast hsne] = s := by
        rw [← hsv]
        exact List.dropLast_append_getLast hsne
      have h0 : ∏ i, (1 - ind (v ++ [i]) β) = 0 :=
        prod_eq_zero (mem_univ (s.getLast hsne)) (by rw [hs']; simp [ind, hs])
      unfold parOcc
      rw [h0]
      simp

omit [DecidableEq α] in
/-- The (H3) algebra: `(1 − parOcc λ q)/(1 − parOcc λ p) = 1/(q + p ∏ (1−qᵢ)/(1−pᵢ))`, with
`p = parOcc λ p`, `q = 1 − p`, when `λ ≥ 0`, `pᵢ < 1`, `qᵢ ≤ 1`. -/
lemma h3_alg (lam0 : ℝ) (hl : 0 ≤ lam0) (p q : α → ℝ) (hp : ∀ i, p i < 1)
    (hq : ∀ i, q i ≤ 1) :
    (1 - parOcc lam0 q) / (1 - parOcc lam0 p) =
      1 / (1 - parOcc lam0 p + parOcc lam0 p * ∏ i, (1 - q i) / (1 - p i)) := by
  have hP : 0 < ∏ i, (1 - p i) := prod_pos fun i _ => by linarith [hp i]
  have hQ : 0 ≤ ∏ i, (1 - q i) := prod_nonneg fun i _ => by linarith [hq i]
  rw [prod_div_distrib]
  unfold parOcc
  set P := ∏ i, (1 - p i) with hPdef
  set Q := ∏ i, (1 - q i) with hQdef
  have h1 : 0 < 1 + lam0 * P := by have := mul_nonneg hl hP.le; linarith
  have h2 : 0 < 1 + lam0 * Q := by have := mul_nonneg hl hQ; linarith
  have e1 : 1 - lam0 * P / (1 + lam0 * P) = 1 / (1 + lam0 * P) := by
    rw [eq_div_iff h1.ne', sub_mul, div_mul_cancel₀ _ h1.ne']
    ring
  have e2 : 1 - lam0 * Q / (1 + lam0 * Q) = 1 / (1 + lam0 * Q) := by
    rw [eq_div_iff h2.ne', sub_mul, div_mul_cancel₀ _ h2.ne']
    ring
  have e3 : 1 / (1 + lam0 * P) + lam0 * P / (1 + lam0 * P) * (Q / P) =
      (1 + lam0 * Q) / (1 + lam0 * P) := by
    field_simp
  rw [e1, e2, e3]
  field_simp

end Helpers

/-- **(H3)** (node `h3`; verbatim restatement of the frozen statement), from the frozen statement
`tree_rec` (hypothesis `H_tree_rec`). heat.md §1: "relative to the independent product of the
child observation laws the density of the data under the parent law is `H_v^{-1}=q_v+p_v∏_iH_i`."
For a free site `v` above the observation level `l` and level data `β`,
`H_v = 1/(q_v + p_v ∏ᵢ H_{vi})` with `H_u = (1−p*_u)/q_u` (`Hrat`). -/
theorem h3
    (H_tree_rec : ∀ {α : Type u} [Fintype α] [DecidableEq α] (S : Finset (List α))
      (lam : List α → ℝ), (∀ v ∈ S, 0 ≤ lam v) → ∀ (v : List α),
      occMsg S lam v = if v ∈ S then parOcc (lam v) (fun i => occMsg S lam (v ++ [i])) else 0)
    {α : Type u} [Fintype α] [DecidableEq α] (S : Finset (List α)) (lam : List α → ℝ)
    (hlam : ∀ v ∈ S, 0 ≤ lam v) (l : ℕ) (β : Finset (List α)) (hβ : β ⊆ level S l)
    (v : List α) (hv : v ∈ S) (hvl : v.length < l) :
    Hrat S lam l β v =
      1 / (1 - occMsg S lam v + occMsg S lam v * ∏ i, Hrat S lam l β (v ++ [i])) := by
  have htr : ∀ (R : Finset (List α)) (lam : List α → ℝ), (∀ v ∈ R, 0 ≤ lam v) → ∀ v : List α,
      occMsg R lam v = if v ∈ R then parOcc (lam v) (fun i => occMsg R lam (v ++ [i])) else 0 :=
    fun R lam h v => H_tree_rec R lam h v
  unfold Hrat
  rw [h3_post_rec htr S lam hlam l β hβ v hv hvl, htr S lam hlam v, if_pos hv]
  exact h3_alg (lam v) (hlam v hv) _ _ (fun i => h3_occMsg_lt_one htr S lam hlam _)
    (fun i => h3_postMsg_le_one S lam hlam l β _)

end CritFPTAS.SCHeat.N

namespace CritFPTAS.SCHeat

open CritFPTAS CritFPTAS.SCAng CritFPTAS.SCRP CritFPTAS.SCAn.Poisson

/-- **(H3)**, the name requested by the planning workflow: the same statement as `N.h3`
(the implication from the frozen `tree_rec` to the frozen `h3`). -/
theorem h3_proof
    (H_tree_rec : ∀ {α : Type u} [Fintype α] [DecidableEq α] (S : Finset (List α))
      (lam : List α → ℝ), (∀ v ∈ S, 0 ≤ lam v) → ∀ (v : List α),
      occMsg S lam v = if v ∈ S then parOcc (lam v) (fun i => occMsg S lam (v ++ [i])) else 0)
    {α : Type u} [Fintype α] [DecidableEq α] (S : Finset (List α)) (lam : List α → ℝ)
    (hlam : ∀ v ∈ S, 0 ≤ lam v) (l : ℕ) (β : Finset (List α)) (hβ : β ⊆ level S l)
    (v : List α) (hv : v ∈ S) (hvl : v.length < l) :
    Hrat S lam l β v =
      1 / (1 - occMsg S lam v + occMsg S lam v * ∏ i, Hrat S lam l β (v ++ [i])) :=
  N.h3 H_tree_rec S lam hlam l β hβ v hv hvl

end CritFPTAS.SCHeat
