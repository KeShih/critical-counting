import DegreeFree.StarBound
import DegreeFree.StarLower

/-! The two-sided comparison needed for the credit of each unordered pair. -/

open Finset
namespace CriticalCounting.Threshold.Spin
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [DecidableEq E]

theorem star_lower {A U : Finset E} {edge : E → V × V} {t : E → ℝ}
    {v : V} (y : V) {z : E → V} (hv : Isolated A edge v) (hu : Spokes U edge v z)
    (hn : ∀ e ∈ U, z e ≠ v) (hd : Disjoint U A)
    (ht : ∀ e ∈ U ∪ A, 0 ≤ t e) (hlt : ∀ e ∈ U ∪ A, |t e| < 1)
    (hs : ∑ e ∈ U, |t e| ≤ 1) :
    5/8 * (∑ e ∈ U, t e * corr A edge t (y,z e)) ≤ corr (U ∪ A) edge t (v,y) := by
  have hp := Z_pos (U ∪ A) edge t hlt
  have hq := Z_pos A edge t (fun e he => hlt e (mem_union_right _ he))
  have hb := star_partition hv hu hn hd hlt hs
  have h0 := num_nonneg (U ∪ A) edge t ht (pair_char (v,y))
  have hh := star_lower_unscaled y hu hd ht
  simp only [corr, ← mul_div_assoc, ← sum_div]
  rw [div_le_div_iff₀ hq hp]
  calc
    _ ≤ (5/8 * num (U ∪ A) edge t (pair (v,y))) * Z (U ∪ A) edge t :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh (by norm_num)) hp.le
    _ ≤ (5/8 * num (U ∪ A) edge t (pair (v,y))) * (8/5 * Z A edge t) :=
      mul_le_mul_of_nonneg_left hb (by positivity)
    _ = _ := by ring

omit [DecidableEq E] in
theorem corr_sym (A : Finset E) (edge : E → V × V) (t : E → ℝ) (u v : V) :
    corr A edge t (u,v) = corr A edge t (v,u) := by
  simp only [corr, pair_sym u v]

omit [DecidableEq E] in
theorem corr_self (A : Finset E) (edge : E → V × V) (t : E → ℝ)
    (ht : ∀ a ∈ A, |t a| < 1) (v : V) : corr A edge t (v,v) = 1 := by
  unfold corr num
  simp only [pair_self, one_mul]
  exact div_self (Z_pos _ _ _ ht).ne'

omit [DecidableEq E] in
theorem corr_eq_zero_of_isolated {A : Finset E} {edge : E → V × V}
    {v y : V} (hv : Isolated A edge v) (hvy : v ≠ y) (t : E → ℝ) :
    corr A edge t (v,y) = 0 := by
  have hm : pair (v,y) (flipAt v) = -1 := pair_flip (by simp [flipAt,Ne.symm hvy])
  have h := Equiv.sum_comp (translate (flipAt v)) (fun x => pair (v,y) x * weight A edge t x)
  simp only [(pair_char _).1, hm, one_mul, weight_flip hv, neg_mul, sum_neg_distrib] at h
  have hn : num A edge t (pair (v,y)) = 0 := by unfold num; linarith only [h]
  rw [corr, hn, zero_div]

theorem star_pair {A U : Finset E} {edge : E → V × V} {v y : V} {z : E → V}
    (hv : Isolated A edge v) (hvy : v ≠ y) (hu : Spokes U edge v z)
    (hn : ∀ e ∈ U, z e ≠ v) (hd : Disjoint U A) {d : ℕ} (hd2 : 2 ≤ d) (hc : U.card < d) :
    let t : E → ℝ := fun _ => 1 / (d : ℝ)
    let w := ∑ e ∈ U, corr A edge t (y,z e) / (d : ℝ)^2
    let a := corr (U ∪ A) edge t (v,y) / (d : ℝ)
    0 ≤ w ∧ 5/8 * w ≤ a ∧ a ≤ w ∧ ((d : ℝ)+1) * w ≤ 1 := by
  intro t w a
  have hr : (2:ℝ) ≤ d := by exact_mod_cast hd2
  have hp : (0:ℝ) < d := by linarith
  have ht (e : E) : 0 ≤ t e := by dsimp [t]; positivity
  have hl (e : E) : |t e| < 1 := by
    rw [abs_of_nonneg (ht e)]
    exact (div_lt_one hp).mpr (by linarith)
  have hcard : (U.card : ℝ)+1 ≤ d := by exact_mod_cast hc
  have hs : ∑ e ∈ U, |t e| ≤ 1 := by
    simp only [sum_const, nsmul_eq_mul, t, abs_of_pos (by positivity : 0 < 1 / (d:ℝ))]
    rw [← mul_div_assoc, div_le_iff₀ hp]
    linarith
  have hw : w = (∑ e ∈ U, t e * corr A edge t (y,z e)) / (d : ℝ) := by
    rw [sum_div]
    apply sum_congr rfl
    intro e he
    dsimp [t]
    field_simp
  refine ⟨sum_nonneg fun i _ => div_nonneg
    ((abs_nonneg _).trans (comparison A edge t t
      (fun i _ => (le_abs_self _).trans_lt (hl i)) (fun i _ => (abs_of_nonneg (ht i)).le) _))
    (sq_nonneg _), ?_, ?_, ?_⟩
  · rw [hw, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right
      (star_lower y hv hu hn hd (fun i _ => ht i) (fun i _ => hl i) hs) hp.le
  · rw [hw]
    exact div_le_div_of_nonneg_right
      (star_upper hv hvy hu hd (fun i _ => ht i) (fun i _ => hl i)) hp.le
  · have h₁ : w ≤ ∑ _e ∈ U, 1 / (d : ℝ)^2 :=
      sum_le_sum fun i _ => div_le_div_of_nonneg_right
        ((le_abs_self _).trans (corr_le_one A edge t (fun i _ => hl i) _ _)) (sq_nonneg _)
    refine (mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ (d : ℝ)+1)).trans ?_
    rw [sum_const, nsmul_eq_mul, ← mul_div_assoc, ← mul_div_assoc, div_le_iff₀ (by positivity)]
    nlinarith

#print axioms star_pair
end
end CriticalCounting.Threshold.Spin
