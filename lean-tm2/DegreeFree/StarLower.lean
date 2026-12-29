import DegreeFree.Switch
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
A star of total coupling at most one multiplies the partition function by
at most 8/5. The estimate follows pointwise after flipping the centre.
The numerator dominates the singleton terms of the star expansion.
-/

open Finset
namespace CriticalCounting.Threshold.Spin
noncomputable section
variable {V E : Type}

theorem exp_even {x : ℝ} (hx : |x| ≤ 1) : Real.exp x + Real.exp (-x) ≤ 16/5 := by
  have h1 : Real.exp x ≤ 11/4 :=
    (Real.exp_le_exp.mpr (abs_le.mp hx).2).trans (by linarith [Real.exp_one_lt_d9])
  have h2 : Real.exp (-x) ≤ 11/4 :=
    (Real.exp_le_exp.mpr (show -x ≤ 1 by linarith [(abs_le.mp hx).1])).trans
      (by linarith [Real.exp_one_lt_d9])
  have h := mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2)
  have hone : Real.exp x * Real.exp (-x) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  linarith only [h,hone]

theorem signed_prod_exp (U : Finset E) (f : E → ℝ) (hf : ∀ e ∈ U, |f e| ≤ 1) :
    ∏ e ∈ U, (1 + f e) ≤ Real.exp (∑ e ∈ U, f e) := by
  rw [Real.exp_sum]
  refine prod_le_prod₀ (fun e he => by linarith [(abs_le.mp (hf e he)).1]) ?_
  exact fun i _ => (add_comm 1 _).le.trans (Real.add_one_le_exp _)

theorem signed_prod_even (U : Finset E) (f : E → ℝ) (hf : ∀ e ∈ U, |f e| ≤ 1)
    (hs : ∑ e ∈ U, |f e| ≤ 1) :
    (∏ e ∈ U, (1 + f e)) + (∏ e ∈ U, (1 + -f e)) ≤ 16/5 := by
  have h₁ := signed_prod_exp _ _ hf
  have h₂ := signed_prod_exp U (fun e => -f e) (fun e he => by rw [abs_neg]; exact hf e he)
  rw [sum_neg_distrib] at h₂
  exact (add_le_add h₁ h₂).trans (exp_even ((abs_sum_le_sum_abs _ _).trans hs))

variable [Fintype V] [DecidableEq V] [DecidableEq E]

def flipAt (v : V) : Config V := fun x => decide (x = v)

omit [Fintype V] in
theorem off_flip {e : V × V} {v : V} (hv : e.1 ≠ v ∧ e.2 ≠ v) :
    pair e (flipAt v) = 1 :=
  pair_eq_one (by simp [flipAt, hv.1, hv.2])

omit [DecidableEq E] [Fintype V] in
theorem weight_flip {A : Finset E} {edge : E → V × V} {v : V} (hv : Isolated A edge v)
    (t : E → ℝ) (x : Config V) :
    weight A edge t (translate (flipAt v) x) = weight A edge t x := by
  refine prod_congr rfl ?_
  intro e he
  rw [(pair_char _).1, off_flip (hv e he), one_mul]

omit [Fintype V] [DecidableEq E] in
theorem even_weight {U : Finset E} {edge : E → V × V} {v : V} {z : E → V} {t : E → ℝ}
    (hu : Spokes U edge v z) (hn : ∀ e ∈ U, z e ≠ v)
    (hlt : ∀ e ∈ U, |t e| < 1) (hs : ∑ e ∈ U, |t e| ≤ 1) (x : Config V) :
    weight U edge t x + weight U edge t (translate (flipAt v) x) ≤ 16/5 := by
  let f := fun e => t e * pair (edge e) x
  have hab (e : E) : |f e| = |t e| := by
    rcases (pair_char (edge e)).2 x with h|h <;> simp [f,h]
  have ht := signed_prod_even U f (fun e he => (hab e).trans_le (hlt e he).le)
    (by simpa only [hab] using hs)
  have heq : weight U edge t (translate (flipAt v) x) = ∏ e ∈ U, (1 + -f e) := by
    apply prod_congr rfl
    intro e he
    have hm : pair (edge e) (flipAt v) = -1 := by
      rw [hu e he]
      exact pair_flip (by simp [flipAt,hn e he])
    unfold f
    rw [(pair_char _).1, hm]
    ring
  rw [heq]
  exact ht

theorem star_partition {A U : Finset E} {edge : E → V × V} {t : E → ℝ}
    {v : V} {z : E → V} (hv : Isolated A edge v) (hu : Spokes U edge v z)
    (hn : ∀ e ∈ U, z e ≠ v) (hd : Disjoint U A)
    (hlt : ∀ e ∈ U ∪ A, |t e| < 1) (hs : ∑ e ∈ U, |t e| ≤ 1) :
    Z (U ∪ A) edge t ≤ 8/5 * Z A edge t := by
  have hw (x : Config V) : weight (U ∪ A) edge t x +
      weight (U ∪ A) edge t (translate (flipAt v) x) ≤ 16/5 * weight A edge t x := by
    have he (u : Config V) : weight (U ∪ A) edge t u = weight U edge t u * weight A edge t u :=
      prod_union hd
    rw [he, he, weight_flip hv, ← add_mul]
    exact mul_le_mul_of_nonneg_right
      (even_weight hu hn (fun e he => hlt e (mem_union_left _ he)) hs x)
      (weight_pos _ _ _ (fun e he => hlt e (mem_union_right _ he)) x).le
  have h := sum_le_sum (s := univ) (fun x _ => hw x)
  rw [sum_add_distrib, Equiv.sum_comp (translate (flipAt v)) (weight (U ∪ A) edge t),
    ← mul_sum] at h
  unfold Z
  linarith only [h]

omit [DecidableEq E] in
theorem num_nonneg (A : Finset E) (edge : E → V × V) (t : E → ℝ)
    (ht : ∀ e ∈ A, 0 ≤ t e) {f : Config V → ℝ} (hf : Character f) : 0 ≤ num A edge t f :=
  expansion_nonneg A edge (fun _ => 1) t (fun _ _ => zero_le_one) ht f hf

theorem num_insert (A : Finset E) (edge : E → V × V) (t : E → ℝ)
    {e : E} (he : e ∉ A) (f : Config V → ℝ) :
    num (insert e A) edge t f = num A edge t f +
      t e * num A edge t (fun x => f x * pair (edge e) x) := by
  unfold num weight
  rw [mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  rw [prod_insert he]
  ring

theorem num_mono {A U : Finset E} (edge : E → V × V) (t : E → ℝ)
    (hs : A ⊆ U) (ht : ∀ e ∈ U, 0 ≤ t e) {f : Config V → ℝ} (hf : Character f) :
    num A edge t f ≤ num U edge t f := by
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    by_cases hx : U ⊆ A
    · rw [Subset.antisymm hs hx]
    obtain ⟨e,he,ha⟩ := ssubset_iff_exists_subset_erase.mp (show A ⊂ U from ⟨hs,hx⟩)
    have ht' : ∀ a ∈ U.erase e, 0 ≤ t a := fun a h => ht _ (mem_of_mem_erase h)
    have hi := num_insert (U.erase e) edge t (notMem_erase e U) f
    rw [insert_erase he] at hi
    rw [hi]
    exact (ih _ (erase_ssubset he) ha ht').trans (le_add_of_nonneg_right
      (mul_nonneg (ht _ he) (num_nonneg _ _ _ ht' (hf.mul (pair_char _)))))

theorem star_lower_unscaled {A U : Finset E} {edge : E → V × V} {t : E → ℝ}
    {v : V} (y : V) {z : E → V} (hu : Spokes U edge v z) (hd : Disjoint U A)
    (ht : ∀ e ∈ U ∪ A, 0 ≤ t e) :
    ∑ e ∈ U, t e * num A edge t (pair (y,z e)) ≤ num (U ∪ A) edge t (pair (v,y)) := by
  induction U using Finset.induction_on with
  | empty => simpa using num_nonneg (∅ ∪ A) edge t ht (pair_char (v,y))
  | @insert e U he ih =>
    rw [insert_union] at ht ⊢
    obtain ⟨ha,hd'⟩ := disjoint_insert_left.mp hd
    have hu' : Spokes U edge v z := fun a h => hu a (mem_insert_of_mem h)
    have ht' : ∀ a ∈ U ∪ A, 0 ≤ t a := fun a h => ht _ (mem_insert_of_mem h)
    have he' : e ∉ U ∪ A := by simp [he,ha]
    have heq : (fun x => pair (v,y) x * pair (edge e) x) = pair (y,z e) := by
      funext x
      rw [hu e (mem_insert_self _ _), mul_comm, cancel_spin]
    rw [num_insert _ _ _ he', heq, sum_insert he, add_comm (t e * _)]
    exact add_le_add (ih hu' hd' ht') (mul_le_mul_of_nonneg_left
      (num_mono _ _ (subset_union_right) ht' (pair_char (y,z e))) (ht _ (mem_insert_self _ _)))

end
end CriticalCounting.Threshold.Spin
