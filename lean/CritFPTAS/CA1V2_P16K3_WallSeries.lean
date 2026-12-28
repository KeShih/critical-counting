import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Summing the degree and the two duration indices of a wall

Group the finite family by the degree minus one and the two durations.
Each degree contributes a factor of the radius before the geometric sum.
-/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.ReqWall

open Finset
set_option autoImplicit false
set_option maxHeartbeats 500000

theorem series {X : Type*} (A : Finset X) (k T G : X → ℕ) (W : X → ℝ)
    {C r P s : ℝ} (hC : 0 ≤ C) (hr : 0 ≤ r) (hP : 0 ≤ P) (hs : 0 < s)
    (hsmall : C*r ≤ 1/2) (hk : ∀ y ∈ A, 1 ≤ k y)
    (hb : ∀ j u v : ℕ, 1 ≤ j →
      (∑ y ∈ A.filter (fun y => k y = j ∧ T y = u ∧ G y = v), W y) ≤
        P * (C*r)^j * Real.exp (-(s/16)*((u:ℝ)+v))) :
    (∑ y ∈ A, W y) ≤ 2 * P * (C*r) * ((1-Real.exp (-(s/16)))⁻¹)^2 := by
  let a := C*r
  let q := Real.exp (-(s/16))
  let J := A.image fun y => k y - 1
  let U := A.image T
  let V := A.image G
  let key := fun y => (k y - 1,T y,G y)
  have hpart : (∑ y ∈ A, W y) =
      ∑ j ∈ J, ∑ u ∈ U, ∑ v ∈ V,
        ∑ y ∈ A.filter (fun y => k y = j+1 ∧ T y = u ∧ G y = v), W y := by
    have hfib := sum_fiberwise_of_maps_to (s := A) (t := J ×ˢ (U ×ˢ V))
      (g := key) (f := W) (fun y hy => mem_product.mpr
        ⟨mem_image_of_mem (fun z => k z - 1) hy,
          mem_product.mpr ⟨mem_image_of_mem T hy,mem_image_of_mem G hy⟩⟩)
    rw [← hfib,sum_product]
    refine sum_congr rfl fun j _ => ?_
    rw [sum_product]
    refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
    refine sum_congr ?_ fun _ _ => rfl
    ext y
    simp only [mem_filter,key,Prod.mk.injEq]
    constructor
    · rintro ⟨hy,hj,hu,hv⟩
      have := hk y hy
      exact ⟨hy,by omega,hu,hv⟩
    · rintro ⟨hy,hj,hu,hv⟩
      exact ⟨hy,by omega,hu,hv⟩
  have geom {b : ℝ} (h : 0 ≤ b) (h' : b < 1) (B : Finset ℕ) :
      ∑ n ∈ B, b^n ≤ (1-b)⁻¹ :=
    ((summable_geometric_of_lt_one h h').sum_le_tsum B
      (fun _ _ => pow_nonneg h _)).trans (tsum_geometric_of_lt_one h h').le
  have ha : 0 ≤ a := mul_nonneg hC hr
  have hq : 0 ≤ q := (Real.exp_pos _).le
  have hq' : q < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos (by positivity))
  have hq₀ : 0 ≤ (1-q)⁻¹ := inv_nonneg.mpr (sub_nonneg.mpr hq'.le)
  have hJ : ∑ j ∈ J, a^j ≤ 2 := by
    refine (sum_le_sum (s := J) (fun j _ => pow_le_pow_left₀ ha hsmall j)).trans ?_
    exact (geom (b := 1/2) (by norm_num) (by norm_num) J).trans (by norm_num)
  rw [hpart]
  calc
    _ ≤ ∑ j ∈ J, ∑ u ∈ U, ∑ v ∈ V, P*a*a^j*q^u*q^v := by
      refine sum_le_sum fun j _ => sum_le_sum fun u _ => sum_le_sum fun v _ => ?_
      refine (hb (j+1) u v (Nat.succ_pos _)).trans_eq ?_
      unfold q a
      rw [mul_add,Real.exp_add,mul_comm (-(s/16)) (u:ℝ),mul_comm (-(s/16)) (v:ℝ),
        Real.exp_nat_mul,Real.exp_nat_mul,pow_succ]
      ring
    _ = P*a * (∑ j ∈ J, a^j) * (∑ u ∈ U, q^u) * (∑ v ∈ V, q^v) := by
      rw [mul_sum J,sum_mul_sum J U,sum_mul J]
      refine sum_congr rfl fun j _ => ?_
      rw [sum_mul_sum U V]
    _ ≤ P*a*2 * (1-q)⁻¹ * (1-q)⁻¹ := by
      have hpa : 0 ≤ P*a*2 := mul_nonneg (mul_nonneg hP ha) (by norm_num)
      exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hJ (mul_nonneg hP ha))
        (geom hq hq' U) (sum_nonneg fun _ _ => pow_nonneg hq _) hpa)
        (geom hq hq' V) (sum_nonneg fun _ _ => pow_nonneg hq _) (mul_nonneg hpa hq₀)
    _ = _ := by unfold a q; ring


end CritFPTAS.CA1V2J.P16.P16K3.ReqWall
end
