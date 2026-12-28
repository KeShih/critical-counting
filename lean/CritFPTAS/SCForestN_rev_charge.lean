import CritFPTAS.SCForestDefsNodes

/-!
# SC-FOREST node [REV-CHARGE] `rev_charge` (obligation `scforest`, leaf helper)

Frozen statement: `lean/CritFPTAS/SCForestNodes.lean`, theorem `rev_charge` (v1, unchanged in
v2). Proved here as
`rev_charge_proof` with the verbatim type.

Source (forest.md §1): "All estimates can be applied in reverse to every simple prefix. … In reverse
it has this mass up to a constant using an initial forbidden slot chosen among boundedly many
possibilities. Sum the exponential estimates over lengths `t ≤ n` and the `O_d(n)` reversed starts."

## Proof

Apply [T-REV] `rev_mass_le` (SC-GREEN, proved) to `Φ(m) = exp(c · revPsi P Ψ m.reverse)`. On a live
path `σ` of `Q = revProblem P (v,u)` the root is `u`, so `(σ ++ [v]).reverse = v :: u :: rest` and
`revPsi` returns `Ψ Q σ`: each reversed start costs at most `K`. The reversed starts are the
`G[S]`-edges `v → u`, at most `(d+1)|S|` of them (`GS_degree_le`; vertices outside `S` are isolated
in `G[S]`).
-/

set_option linter.unusedSectionVars false

namespace CritFPTAS
namespace SCForest

open Finset Walks SimpleGraph SCGreen

variable {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}

/-- On a bare-live word the chronological path starts at the root. -/
lemma revc_reverse_cons (Q : DirectedProblem V d) {t : ℕ} (w : Word d t)
    (hw : (Q.bareRun w).isSome = true) : ∃ rest, (barePath Q w).reverse = Q.root :: rest := by
  obtain ⟨bs, hbs⟩ := Option.isSome_iff_exists.1 hw
  obtain ⟨hlive, -⟩ := bare_path_mass_spec Q w bs hbs
  have h1 := hlive.1
  rw [← List.head?_reverse] at h1
  cases h : (barePath Q w).reverse with
  | nil => rw [h] at h1; simp at h1
  | cons a rest =>
    rw [h] at h1
    simp only [List.head?_cons, Option.some.injEq] at h1
    exact ⟨rest, by rw [h1]⟩

/-- The number of ordered `G[S]`-edges is at most `(d+1)|S|`. -/
lemma revc_count (P : DirectedProblem V d) {K : ℝ} (hK : 0 ≤ K) :
    ∑ v, ∑ u, (if P.GS.Adj v u then K else 0) ≤ (((d : ℝ) + 1) * P.S.card) * K := by
  have hrow : ∀ v, ∑ u, (if P.GS.Adj v u then K else 0) ≤ (if v ∈ P.S then ((d : ℝ) + 1) else 0) * K := by
    intro v
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ hK
    have hc : (univ.filter (P.GS.Adj v)).card = P.GS.degree v := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]; congr 1; ext u; simp
    rw [hc]
    by_cases hv : v ∈ P.S
    · rw [if_pos hv]; exact_mod_cast P.GS_degree_le v
    · rw [if_neg hv]
      have : P.GS.degree v = 0 := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_eq_zero]
        ext u
        simp only [SimpleGraph.mem_neighborFinset, Finset.notMem_empty, iff_false]
        exact fun h => hv h.2.1
      rw [this]; simp
  refine (Finset.sum_le_sum fun v _ => hrow v).trans (le_of_eq ?_)
  rw [← Finset.sum_mul, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
    Finset.filter_mem_eq_inter, Finset.univ_inter]
  ring

/-- **[REV-CHARGE]**, proved (verbatim type of `SCForestNodes.rev_charge`; v2: this file
imports only the sorry-free `SCForestDefsNodes`, where `revPsi` and `SlotMeas` now live). -/
theorem rev_charge_proof (P : DirectedProblem V d) (hd : 2 ≤ d)
    (Ψ : DirectedProblem V d → List V → ℝ) {c K : ℝ}
    (hK : ∀ (Q : DirectedProblem V d) (t : ℕ), ∑ w : Word d t,
      (if (Q.bareRun w).isSome then mass d t * Real.exp (c * Ψ Q (barePath Q w)) else 0) ≤ K)
    (t : ℕ) :
    ∑ w : Word d (t + 1), (if (P.bareRun w).isSome then
        mass d (t + 1) * Real.exp (c * revPsi P Ψ (barePath P w)) else 0) ≤
      (d : ℝ)⁻¹ * (((d : ℝ) + 1) * P.S.card) * K := by
  set Φ : List V → ℝ := fun m => Real.exp (c * revPsi P Ψ m.reverse) with hΦ
  have hΦ0 : ∀ m, 0 ≤ Φ m := fun m => (Real.exp_pos _).le
  have hm0 : ∀ s, (0 : ℝ) ≤ mass d s := fun s => by unfold mass; positivity
  have hK0 : 0 ≤ K := by
    refine le_trans (Finset.sum_nonneg fun w _ => ?_) (hK P 0)
    split_ifs
    · exact mul_nonneg (hm0 0) (Real.exp_pos _).le
    · exact le_rfl
  have hL : ∑ w : Word d (t + 1), (if (P.bareRun w).isSome then
        mass d (t + 1) * Real.exp (c * revPsi P Ψ (barePath P w)) else 0) =
      ∑ w : Word d (t + 1), (if (P.bareRun w).isSome then
        mass d (t + 1) * Φ (barePath P w).reverse else 0) := by
    refine Finset.sum_congr rfl fun w _ => ?_
    simp only [hΦ, List.reverse_reverse]
  rw [hL]
  refine (rev_mass_le P hd Φ hΦ0 t).trans ?_
  have hterm : ∀ v u, (if h : P.GS.Adj v u then
      ∑ w : Word d t, (if ((revProblem P ⟨h.1, h.2.2⟩).bareRun w).isSome then
        mass d t * Φ (barePath (revProblem P ⟨h.1, h.2.2⟩) w ++ [v]) else 0) else 0) ≤
      (if P.GS.Adj v u then K else 0) := by
    intro v u
    by_cases h : P.GS.Adj v u
    · rw [dif_pos h, if_pos h]
      refine le_trans (le_of_eq (Finset.sum_congr rfl fun w _ => ?_))
        (hK (revProblem P ⟨h.1, h.2.2⟩) t)
      by_cases hw : ((revProblem P ⟨h.1, h.2.2⟩).bareRun w).isSome = true
      · rw [if_pos hw, if_pos hw]
        congr 1
        obtain ⟨rest, hrest⟩ := revc_reverse_cons (revProblem P ⟨h.1, h.2.2⟩) w hw
        have hroot : (revProblem P ⟨h.1, h.2.2⟩).root = u := rfl
        rw [hroot] at hrest
        have e1 : (barePath (revProblem P ⟨h.1, h.2.2⟩) w ++ [v]).reverse = v :: u :: rest := by
          rw [List.reverse_append, hrest]; rfl
        have e2 : (v :: u :: rest).reverse.dropLast = barePath (revProblem P ⟨h.1, h.2.2⟩) w := by
          rw [← e1, List.reverse_reverse, List.dropLast_concat]
        simp only [hΦ, e1, revPsi, dif_pos h, e2]
      · rw [if_neg hw, if_neg hw]
    · rw [dif_neg h, if_neg h]
  have hsum := Finset.sum_le_sum fun v (_ : v ∈ univ) => Finset.sum_le_sum fun u (_ : u ∈ univ) =>
    hterm v u
  have hdi : (0 : ℝ) ≤ (d : ℝ)⁻¹ := inv_nonneg.2 (Nat.cast_nonneg _)
  calc (d : ℝ)⁻¹ * ∑ v, ∑ u, (if h : P.GS.Adj v u then
        ∑ w : Word d t, (if ((revProblem P ⟨h.1, h.2.2⟩).bareRun w).isSome then
          mass d t * Φ (barePath (revProblem P ⟨h.1, h.2.2⟩) w ++ [v]) else 0) else 0)
      ≤ (d : ℝ)⁻¹ * ((((d : ℝ) + 1) * P.S.card) * K) :=
        mul_le_mul_of_nonneg_left (hsum.trans (revc_count P hK0)) hdi
    _ = (d : ℝ)⁻¹ * (((d : ℝ) + 1) * P.S.card) * K := by ring

end SCForest
end CritFPTAS
