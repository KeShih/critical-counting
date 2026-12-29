import Ising64.Round
import Ising64.Schedule

/-! Relative perturbations of the equal-spin weights. The comparison
is made for each configuration before summing, so it does not require
any cancellation or a lower bound on the normalized partition function. -/
namespace FPTASBoth.Ising.Explicit
open Finset CriticalCounting.Threshold.Spin CriticalCounting.Walks.Ising

theorem sum_rel {ι : Type} [Fintype ι] [Nonempty ι] (f g : ι → ℝ) {r : ℝ}
    (hp : ∀ i, 0 < g i) (h : ∀ i, |f i / g i - 1| ≤ r) :
    0 < ∑ i, g i ∧ |(∑ i, f i) / (∑ i, g i) - 1| ≤ r := by
  have hg : 0 < ∑ i, g i := sum_pos (fun i _ => hp i) univ_nonempty
  refine ⟨hg,?_⟩
  rw [div_sub_one hg.ne',abs_div,abs_of_pos hg,div_le_iff₀ hg,← sum_sub_distrib,mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  have hi := h i
  rwa [div_sub_one (hp i).ne',abs_div,abs_of_pos (hp i),div_le_iff₀ (hp i)] at hi

variable {n Δ : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (β : Sym2 (Fin n) → ℚ) (q : ℕ)

theorem perturbation (hΔ : 3 ≤ Δ)
    (hb : ∀ e ∈ G.edgeSet, ((Δ:ℚ)-2) / Δ ≤ β e ∧ β e ≤ (Δ:ℚ) / (Δ-2))
    (hq : 1 ≤ q) :
    0 < Paper.partition G β ∧
    |Paper.partition G (rounded (scale n q) ∘ β) / Paper.partition G β - 1| ≤ 1 / q := by
  have hu := (graph_size G β q).total
  rw [edge_count] at hu
  unfold Paper.partition
  refine sum_rel _ _ (fun σ => prod_pos fun e he => ?_) fun σ => ?_
  · have hp := (Paper.coupling_bound hΔ (hb e (SimpleGraph.mem_edgeFinset.mp he))).1
    split
    · exact_mod_cast hp
    · exact zero_lt_one
  · rw [← prod_div_distrib]
    have hm := cumulative G.edgeFinset.card q hq
    refine (Final.prod_rel_err _ _ (by positivity) ?_ hm.1).trans hm.2
    intro e he
    dsimp only [Function.comp_apply]
    split
    · have h := rounded_error hu (band_bounds hΔ (hb e (SimpleGraph.mem_edgeFinset.mp he)))
      have hv := (Rat.cast_le (K := ℝ)).mpr h
      push_cast at hv
      exact hv
    · simp
      positivity

theorem compose {a b c r : ℝ} (hb : 0 < b) (hr : r ≤ 1)
    (ha : |a / b - 1| ≤ r) (hc : |b / c - 1| ≤ r) :
    |a / c - 1| ≤ 3*r := by
  have hx : a / c - 1 = (a/b-1) * (b/c-1) + ((a/b-1) + (b/c-1)) := by
    calc
      _ = (a/b) * (b/c) - 1 := by rw [← mul_div_assoc,div_mul_cancel₀ _ hb.ne']
      _ = _ := by ring
  rw [hx]
  have hu := mul_le_mul ha hc (abs_nonneg _) ((abs_nonneg _).trans ha)
  rw [← abs_mul] at hu
  refine (abs_add_le _ _).trans ((add_le_add hu ((abs_add_le _ _).trans
    (add_le_add ha hc))).trans ?_)
  nlinarith [(abs_nonneg _).trans ha]

#print axioms perturbation
end FPTASBoth.Ising.Explicit
