import CriticalCounting.Walks.Ising.FinalSimple

/-!
# The equal-spin convention of the paper

The algorithm takes rational couplings t. The paper gives a weight β to an edge
whose spins agree and weight 1 to an edge whose spins differ. This file converts
the interval, the partition function and the relative error between conventions.
The time bound for the normalized algorithm is in Walks.Cost.IsingPoly.
-/

open Finset CriticalCounting.Ising CriticalCounting.Walks.Ising.Final

namespace CriticalCounting.Walks.Ising.Paper

variable {n Δ : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
  (β : Sym2 (Fin n) → ℚ)

def coupling (b : ℚ) : ℚ := (b - 1) / (b + 1)

/-- Both endpoints of the uniqueness interval are allowed. -/
theorem coupling_bound (hΔ : 3 ≤ Δ) {b : ℚ}
    (hb : ((Δ : ℚ) - 2) / Δ ≤ b ∧ b ≤ (Δ : ℚ) / (Δ - 2)) :
    0 < b ∧ |coupling b| ≤ 1 / ((Δ - 1 : ℕ) : ℚ) := by
  have h3 : (3 : ℚ) ≤ Δ := by exact_mod_cast hΔ
  have h₁ := (div_le_iff₀ (by linarith : (0 : ℚ) < Δ)).1 hb.1
  have h₂ := (le_div_iff₀ (by linarith : (0 : ℚ) < Δ - 2)).1 hb.2
  have hp : 0 < b := lt_of_lt_of_le (div_pos (by linarith) (by linarith)) hb.1
  refine ⟨hp, ?_⟩
  rw [coupling, Nat.cast_sub (show 1 ≤ Δ by omega), Nat.cast_one, abs_le, ← neg_div]
  constructor <;> rw [div_le_div_iff₀ (by linarith) (by linarith)] <;> nlinarith

/-- Sum over spin configurations, with a factor β on each monochromatic edge. -/
noncomputable def partition : ℝ :=
  ∑ σ : Fin n → Bool, ∏ e ∈ G.edgeFinset,
    if σ e.out.1 = σ e.out.2 then (β e : ℝ) else 1

def prefactor : ℚ :=
  2 ^ n * ∏ e ∈ G.edgeFinset, (β e + 1) / 2

private theorem edge_identity (a b : Bool) {w : ℚ} (hw : 0 < w) :
    (if a = b then (w : ℝ) else 1) =
      ((w : ℝ) + 1) / 2 * (1 + (coupling w : ℝ) * (spin a * spin b)) := by
  have hw' : (w : ℝ) + 1 ≠ 0 := by positivity
  cases a <;> cases b <;> simp [coupling, spin] <;> field_simp <;> ring

/-- The normalization at the beginning of Section 2. -/
theorem partition_eq (hp : ∀ e ∈ G.edgeSet, 0 < β e) :
    partition G β = (prefactor G β : ℝ) * ZSimple G (fun e => (coupling (β e) : ℝ)) := by
  unfold partition prefactor ZSimple
  rw [Fintype.card_fin, Rat.cast_mul, Rat.cast_pow, Rat.cast_ofNat, Rat.cast_prod,
    ← mul_assoc, mul_right_comm ((2 : ℝ) ^ n), mul_inv_cancel₀ (by positivity), one_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun e he => ?_
  rw [pairSpin_eq_out, Rat.cast_div, Rat.cast_add, Rat.cast_one, Rat.cast_ofNat]
  exact edge_identity _ _ (hp e (SimpleGraph.mem_edgeFinset.mp he))

def estimate (Δ : ℕ) (ε : ℚ) : ℚ :=
  prefactor G β * isingSimple G (coupling ∘ β) Δ ε

/-- Relative accuracy in the notation of Theorem 1, including mixed interactions. -/
theorem estimate_correct (hΔ : 3 ≤ Δ) (hdeg : G.maxDegree ≤ Δ)
    (hb : ∀ e ∈ G.edgeSet, ((Δ : ℚ) - 2) / Δ ≤ β e ∧ β e ≤ (Δ : ℚ) / (Δ - 2))
    {ε : ℚ} (hε₀ : 0 < ε) (hε₁ : ε < 1) :
    0 < partition G β ∧ |(estimate G β Δ ε : ℝ) / partition G β - 1| ≤ ε := by
  have hp : ∀ e ∈ G.edgeSet, 0 < β e := fun e he => (coupling_bound hΔ (hb e he)).1
  have hf : 0 < prefactor G β := by
    apply mul_pos (by positivity)
    exact Finset.prod_pos fun e he => div_pos
      (add_pos (hp e (SimpleGraph.mem_edgeFinset.mp he)) zero_lt_one) (by norm_num)
  have hf' : (0 : ℝ) < prefactor G β := by exact_mod_cast hf
  obtain ⟨hz, ha⟩ := isingSimple_correct_of_maxDegree G (coupling ∘ β) hΔ hdeg
    (fun e he => (coupling_bound hΔ (hb e he)).2) hε₀ hε₁
  rw [partition_eq G β hp, estimate, Rat.cast_mul, mul_div_mul_left _ _ hf'.ne']
  exact ⟨mul_pos hf' hz, ha⟩

end CriticalCounting.Walks.Ising.Paper
