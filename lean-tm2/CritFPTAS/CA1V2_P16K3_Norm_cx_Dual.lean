import CritFPTAS.CA1V2I
import CritFPTAS.SCProbDV
import CritFPTAS.SCClkHardN_b10

/-!
# Finite site normalization

One nonnegative log discount per site is shared by all rows. Each row is
a sum of monomials, including a constant term one. A site can occur twice
when the two marked copies both use that site.

The dual price is minus the weighted relative entropy against the original
activities, under one capacity constraint per site. We use the finite Gibbs
inequality and tilted identity from SCProbDV and the compact-box argument
of SCPositiveN_f8_bar.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.NormCX.Dual
open Finset SCProb
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 380000

variable {I J C : Type} [Fintype I] [Fintype J] [Fintype C]

structure Gas (I J C : Type) where
  mult : J → C → I → ℝ
  wt : J → C → ℝ
  rate : J → ℝ
  cap : ℝ
  wt_nn : ∀ j c, 0 ≤ wt j c
  rate_nn : ∀ j, 0 ≤ rate j
  cap_pos : 0 < cap
  empty : ∀ j, ∃ c, wt j c = 1 ∧ ∀ i, mult j c i = 0

namespace Gas

variable (G : Gas I J C) (X : I → ℝ) (P : J → C → ℝ)

def field (j : J) (c : C) : ℝ := -(∑ i, G.mult j c i * X i)

def Z (j : J) : ℝ := ∑ c, G.wt j c * Real.exp (G.field X j c)

def price : ℝ := G.cap * (∑ i, X i) + ∑ j, G.rate j * Real.log (G.Z X j)

def law (j : J) := tilt (G.wt j) (G.field X j)

def load (i : I) : ℝ := ∑ j, G.rate j * ∑ c, P j c * G.mult j c i

def value : ℝ := ∑ j, G.rate j * (-kl (P j) (G.wt j))

structure Feasible : Prop where
  nn : ∀ j c, 0 ≤ P j c
  prob : ∀ j, ∑ c, P j c = 1
  ac : ∀ j c, G.wt j c = 0 → P j c = 0
  site : ∀ i, G.load P i ≤ G.cap

omit [Fintype J] in
lemma Z_ge (j : J) : 1 ≤ G.Z X j := by
  obtain ⟨c,hc,hm⟩ := G.empty j
  refine le_trans ?_ (single_le_sum (f := fun a => G.wt j a * Real.exp (G.field X j a))
    (fun a _ => mul_nonneg (G.wt_nn j a) (Real.exp_pos _).le) (mem_univ c))
  simp [field,hc,hm]

omit [Fintype J] in
lemma Z_pos (j : J) : 0 < G.Z X j := zero_lt_one.trans_le (G.Z_ge X j)

lemma load_eq : ∑ i, G.load P i * X i =
    ∑ j, G.rate j * (-(∑ c, P j c * G.field X j c)) := by
  simp only [load, field, mul_neg, sum_neg_distrib, neg_neg]
  simp only [sum_mul, mul_sum, mul_assoc]
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_comm

theorem upper (hX : ∀ i, 0 ≤ X i) (hP : G.Feasible P) :
    G.value P ≤ G.price X := by
  have hload : ∑ i, G.load P i * X i ≤ G.cap * ∑ i, X i := by
    rw [mul_sum]
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hP.site i) (hX i)
  unfold price value
  refine le_trans ?_ (add_le_add_left hload _)
  rw [G.load_eq, ← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (by
    have h := dv_gibbs (P j) (G.wt j) (G.field X j)
      (hP.nn j) (hP.prob j) (G.wt_nn j) (hP.ac j)
    unfold Z
    linarith only [h]) (G.rate_nn j)

theorem attained (h : ∀ i, (G.cap - G.load (G.law X) i) * X i = 0) :
    G.value (G.law X) = G.price X := by
  have he : G.cap * ∑ i, X i = ∑ i, G.load (G.law X) i * X i := by
    rw [mul_sum]
    exact sum_congr rfl fun i _ => sub_eq_zero.mp (by rw [← sub_mul]; exact h i)
  rw [price, he, G.load_eq, ← sum_add_distrib, value]
  refine sum_congr rfl fun j _ => ?_
  rw [← mul_add, law, kl_tilt_eq _ _ (G.wt_nn j) (G.Z_pos X j)]
  unfold Z
  ring

lemma coord_le (hX : ∀ i, 0 ≤ X i) (i : I) : G.cap * X i ≤ G.price X :=
  le_add_of_le_of_nonneg
    (mul_le_mul_of_nonneg_left (single_le_sum (f := X) (fun a _ => hX a) (mem_univ i))
      G.cap_pos.le)
    (sum_nonneg fun j _ => mul_nonneg (G.rate_nn j) (Real.log_nonneg (G.Z_ge X j)))

lemma minimum : ∃ X, (∀ i, 0 ≤ X i) ∧ ∀ Y, (∀ i, 0 ≤ Y i) → G.price X ≤ G.price Y := by
  let R := G.price 0 / G.cap
  have hR : 0 ≤ R := by
    apply div_nonneg _ G.cap_pos.le
    simp only [price, Pi.zero_apply, sum_const_zero, mul_zero, zero_add]
    exact sum_nonneg fun j _ => mul_nonneg (G.rate_nn j) (Real.log_nonneg (G.Z_ge 0 j))
  have hc : Continuous G.price := by
    unfold price
    have hcap : Continuous (fun X : I → ℝ => G.cap * (∑ i, X i)) := by fun_prop
    refine Continuous.add hcap (continuous_finsetSum _ fun j _ =>
      continuous_const.mul (Continuous.log ?_ fun Y => (G.Z_pos Y j).ne'))
    unfold Z field
    fun_prop
  have hz : (0 : I → ℝ) ∈ Set.Icc 0 (fun _ => R) := ⟨le_rfl,fun _ => hR⟩
  obtain ⟨X,hX,hmin⟩ := isCompact_Icc.exists_isMinOn ⟨_,hz⟩ hc.continuousOn
  refine ⟨X,hX.1,fun Y hY => ?_⟩
  rcases le_total (G.price 0) (G.price Y) with h | h
  · exact (hmin hz).trans h
  exact hmin ⟨hY, fun i => (le_div_iff₀ G.cap_pos).mpr (by
    rw [mul_comm]
    exact (G.coord_le Y hY i).trans h)⟩

/-- Differentiate along one coordinate. The derivative is the unused capacity. -/
lemma deriv (i : I) :
    HasDerivAt (fun t : ℝ => G.price (fun a => X a + if a = i then t else 0))
      (G.cap - G.load (G.law X) i) 0 := by
  let L (t : ℝ) (a : I) := X a + if a = i then t else 0
  have hL : L 0 = X := by funext a; simp [L]
  have hs : HasDerivAt (fun t => ∑ a, L t a) 1 0 := by
    simp only [L, sum_add_distrib, sum_ite_eq', mem_univ, ite_true]
    exact (hasDerivAt_id' _).const_add _
  have hf (j : J) (c : C) :
      HasDerivAt (fun t => G.field (L t) j c) (-(G.mult j c i)) 0 := by
    simp only [field, L, mul_add, mul_ite, mul_zero, sum_add_distrib, sum_ite_eq',
      mem_univ, ite_true]
    simpa only [mul_one] using! (((hasDerivAt_id' (0:ℝ)).const_mul (G.mult j c i)).const_add
      (∑ a, G.mult j c a * X a)).neg
  have hz (j : J) :
      HasDerivAt (fun t => Real.log (G.Z (L t) j))
        (-(∑ c, G.law X j c * G.mult j c i)) 0 := by
    have hd := HasDerivAt.fun_sum (u := (univ : Finset C))
      fun c _ => (hf j c).exp.const_mul (G.wt j c)
    have he := hd.log (show G.Z (L 0) j ≠ 0 from (G.Z_pos _ _).ne')
    rw [hL] at he
    have eq : -(∑ c, G.law X j c * G.mult j c i) =
        (∑ c, G.wt j c * (Real.exp (G.field X j c) * -G.mult j c i)) / G.Z X j := by
      rw [sum_div, ← sum_neg_distrib]
      apply sum_congr rfl
      intro c _
      unfold law tilt Z
      ring
    rw [eq]
    exact he
  have h := (hs.const_mul G.cap).add (HasDerivAt.fun_sum (u := univ)
    fun j _ => (hz j).const_mul (G.rate j))
  simpa only [load, price, mul_one, mul_neg, sum_neg_distrib, sub_eq_add_neg] using! h

lemma stationarity (hX : ∀ i, 0 ≤ X i)
    (hmin : ∀ Y, (∀ i, 0 ≤ Y i) → G.price X ≤ G.price Y) (i : I) :
    G.load (G.law X) i ≤ G.cap ∧ (G.cap - G.load (G.law X) i) * X i = 0 := by
  let g (t : ℝ) := G.price (fun a => X a + if a = i then t else 0)
  have h0 : g 0 = G.price X := by simp [g]
  have hge (t : ℝ) (ht : -X i ≤ t) : g 0 ≤ g t := by
    rw [h0]
    apply hmin
    intro a
    by_cases ha : a = i
    · subst a
      rw [if_pos rfl]
      linarith only [ht]
    simp only [if_neg ha, add_zero]; exact hX a
  have hd : HasDerivAt g _ 0 := G.deriv X i
  constructor
  · have hn := SCScores.N.b10_deriv_nonpos_of_max hd.neg
      (fun t ht => neg_le_neg (hge t ((neg_nonpos.mpr (hX i)).trans ht.1)))
    linarith only [hn]
  rcases (hX i).eq_or_lt with h | h
  · rw [← h,mul_zero]
  have hm : IsLocalMin g 0 := Filter.eventually_of_mem
    (le_mem_nhds (neg_neg_of_pos h)) fun t ht => hge t ht
  rw [hm.hasDerivAt_eq_zero hd, zero_mul]

theorem optimum : ∃ X, (∀ i, 0 ≤ X i) ∧ G.Feasible (G.law X) ∧
    G.value (G.law X) = G.price X := by
  obtain ⟨Y,hY,hm⟩ := G.minimum
  have h := G.stationarity Y hY hm
  refine ⟨Y,hY,⟨?_,?_,?_,fun i => (h i).1⟩,G.attained Y (fun i => (h i).2)⟩
  · exact fun j c => div_nonneg (mul_nonneg (G.wt_nn j c) (Real.exp_pos _).le)
      (G.Z_pos Y j).le
  · intro j
    unfold law tilt
    rw [← sum_div]
    exact div_self (G.Z_pos Y j).ne'
  · intro j c hc
    simp [law,tilt,hc]

theorem budget_iff (B : ℝ) :
    (∃ X, (∀ i, 0 ≤ X i) ∧ G.price X ≤ B) ↔
      ∀ P, G.Feasible P → G.value P ≤ B := by
  constructor
  · rintro ⟨Y,hY,he⟩ R hR
    exact (G.upper Y R hY hR).trans he
  intro h
  obtain ⟨Y,hY,hP,he⟩ := G.optimum
  exact ⟨Y,hY,he ▸ h _ hP⟩

end Gas
end CritFPTAS.CA1V2J.P16.P16K3.NormCX.Dual
end
