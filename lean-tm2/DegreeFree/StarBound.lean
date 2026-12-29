import DegreeFree.Switch
import Mathlib.Algebra.BigOperators.Field

/-! The upper pair estimate for a star with arbitrary ferromagnetic couplings. -/

open Finset
namespace CriticalCounting.Threshold.Spin
noncomputable section
variable {V E : Type} [Fintype V] [DecidableEq V] [DecidableEq E]

omit [Fintype V] [DecidableEq V] [DecidableEq E] in
theorem addStar_add (B C : Kernel V) (U : Finset E) (edge : E → V × V) (t : E → ℝ) :
    addStar (fun x y => B x y + C x y) U edge t =
      fun x y => addStar B U edge t x y + addStar C U edge t x y := by
  funext x y
  exact mul_add _ _ _

omit [Fintype V] [DecidableEq V] in
theorem addStar_weight {A U : Finset E} (hd : Disjoint U A)
    (edge : E → V × V) (t : E → ℝ) :
    addStar (fun x y => weight A edge t x * weight A edge t y) U edge t =
      fun x y => weight (U ∪ A) edge t x * weight A edge t y := by
  funext x y
  simp only [addStar, weight, prod_union hd, mul_assoc]

theorem star_upper_unscaled {A U : Finset E} {edge : E → V × V} {t : E → ℝ}
    {v y : V} {z : E → V} (hv : Isolated A edge v) (hvy : v ≠ y)
    (hu : Spokes U edge v z) (hd : Disjoint U A)
    (ht : ∀ e ∈ U ∪ A, 0 ≤ t e) :
    num (U ∪ A) edge t (pair (v,y)) * Z A edge t ≤
      ∑ e ∈ U, t e * (Z (U ∪ A) edge t * num A edge t (pair (y,z e))) := by
  let P := fun B : Kernel V =>
    moment₂ (addStar B U edge t) (pair (v,y)) unitChar ≤
      ∑ e ∈ U, t e * moment₂ (addStar B U edge t) unitChar (pair (y,z e))
  have hh : P (fun x y => weight A edge t x * weight A edge t y) := by
    apply replica_induction A edge t (fun e he => ht _ (mem_union_right _ he))
    · intro B C hb hc
      unfold P at *
      simp only [addStar_add, moment₂_add, mul_add, sum_add_distrib]
      exact add_le_add hb hc
    · intro D hD B hb
      exact hb.star_bound (fun e he => hv e (hD he)) hvy t hu
        (fun e he => ht _ (mem_union_left _ he))
  unfold P at hh
  simpa only [addStar_weight hd, moment₂_sep, unitChar, one_mul, num, Z] using hh

theorem star_upper {A U : Finset E} {edge : E → V × V} {t : E → ℝ}
    {v y : V} {z : E → V} (hv : Isolated A edge v) (hvy : v ≠ y)
    (hu : Spokes U edge v z) (hd : Disjoint U A)
    (ht : ∀ e ∈ U ∪ A, 0 ≤ t e) (hlt : ∀ e ∈ U ∪ A, |t e| < 1) :
    corr (U ∪ A) edge t (v,y) ≤ ∑ e ∈ U, t e * corr A edge t (y,z e) := by
  have hp := Z_pos (U ∪ A) edge t hlt
  have hq := Z_pos A edge t (fun e he => hlt e (mem_union_right _ he))
  simp only [corr, ← mul_div_assoc, ← sum_div]
  rw [div_le_div_iff₀ hp hq, sum_mul]
  refine (star_upper_unscaled hv hvy hu hd ht).trans_eq ?_
  apply sum_congr rfl
  intro e _
  ring

#print axioms star_upper
end
end CriticalCounting.Threshold.Spin
