import CriticalCounting.Threshold.Rotations
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-!
# Signed Ising correlations

On a finite vertex type the two replicas can be compared without logarithms.
Write the second spin configuration as the first times their pointwise
agreement. For fixed agreement the product of weights has an expansion with
nonnegative coefficients. This works edge by edge, including opposite signs.
-/

namespace CriticalCounting.Threshold.Spin
open Finset
noncomputable section
variable {V E : Type}

abbrev Config (V : Type) := V → Bool

def sign (x : Bool) : ℝ := if x then -1 else 1

def pair (a : V × V) (x : Config V) : ℝ := sign (x a.1) * sign (x a.2)

def translate (x : Config V) : Equiv.Perm (Config V) where
  toFun y v := xor (x v) (y v)
  invFun y v := xor (x v) (y v)
  left_inv y := by
    funext v
    change xor (x v) (xor (x v) (y v)) = y v
    cases x v <;> cases y v <;> rfl
  right_inv y := by
    funext v
    change xor (x v) (xor (x v) (y v)) = y v
    cases x v <;> cases y v <;> rfl

def Character (f : Config V → ℝ) : Prop :=
  (∀ x y, f (translate x y) = f x * f y) ∧ ∀ x, f x = 1 ∨ f x = -1

lemma Character.mul {f g : Config V → ℝ} (hf : Character f) (hg : Character g) :
    Character (fun x => f x * g x) := by
  constructor
  · intro x y
    dsimp only
    rw [hf.1, hg.1]
    ring
  · intro x
    rcases hf.2 x with h|h <;> rcases hg.2 x with k|k <;> norm_num [h,k]

lemma sign_char (v : V) : Character (fun x => sign (x v)) := by
  constructor
  · intro x y
    change sign (xor (x v) (y v)) = sign (x v) * sign (y v)
    cases x v <;> cases y v <;> norm_num [sign]
  · intro x
    change sign (x v) = 1 ∨ sign (x v) = -1
    cases x v <;> simp [sign]

lemma pair_char (a : V × V) : Character (pair a) :=
  (sign_char a.1).mul (sign_char a.2)

variable [Fintype V] [DecidableEq V]

lemma Character.total {f : Config V → ℝ} (hf : Character f) : 0 ≤ ∑ x, f x := by
  by_cases h : ∀ x, f x = 1
  · apply sum_nonneg
    intro x _
    rw [h x]
    norm_num
  push Not at h
  obtain ⟨x,hx⟩ := h
  have hsum := Equiv.sum_comp (translate x) f
  simp_rw [hf.1, (hf.2 x).resolve_left hx, neg_one_mul, sum_neg_distrib] at hsum
  linarith

lemma expansion_nonneg (A : Finset E) (edge : E → V × V) (u v : E → ℝ)
    (hu : ∀ e ∈ A, 0 ≤ u e) (hv : ∀ e ∈ A, 0 ≤ v e)
    (f : Config V → ℝ) (hf : Character f) :
    0 ≤ ∑ x, f x * ∏ e ∈ A, (u e + v e * pair (edge e) x) := by
  classical
  induction A using Finset.induction_on generalizing f with
  | empty => simpa using hf.total
  | @insert e A he ih =>
    have hu' : ∀ a ∈ A, 0 ≤ u a := fun a ha => hu a (mem_insert_of_mem ha)
    have hv' : ∀ a ∈ A, 0 ≤ v a := fun a ha => hv a (mem_insert_of_mem ha)
    have h₁ := mul_nonneg (hu e (mem_insert_self _ _)) (ih hu' hv' f hf)
    have h₂ := mul_nonneg (hv e (mem_insert_self _ _))
      (ih hu' hv' _ (hf.mul (pair_char (edge e))))
    refine (add_nonneg h₁ h₂).trans_eq ?_
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro x _
    rw [prod_insert he]
    ring

def weight (A : Finset E) (edge : E → V × V) (t : E → ℝ) (x : Config V) : ℝ :=
  ∏ e ∈ A, (1 + t e * pair (edge e) x)

def Z (A : Finset E) (edge : E → V × V) (t : E → ℝ) := ∑ x, weight A edge t x

def num (A : Finset E) (edge : E → V × V) (t : E → ℝ) (f : Config V → ℝ) :=
  ∑ x, f x * weight A edge t x

def corr (A : Finset E) (edge : E → V × V) (t : E → ℝ) (a : V × V) :=
  num A edge t (pair a) / Z A edge t

omit [Fintype V] [DecidableEq V] in
lemma weight_pos (A : Finset E) (edge : E → V × V) (t : E → ℝ)
    (ht : ∀ e ∈ A, |t e| < 1) (x : Config V) : 0 < weight A edge t x := by
  apply prod_pos
  intro e he
  rcases (pair_char (edge e)).2 x with h|h <;> rw [h] <;> linarith [(abs_lt.mp (ht e he)).1,
    (abs_lt.mp (ht e he)).2]

lemma Z_pos (A : Finset E) (edge : E → V × V) (t : E → ℝ)
    (ht : ∀ e ∈ A, |t e| < 1) : 0 < Z A edge t :=
  sum_pos (fun x _ => weight_pos A edge t ht x) univ_nonempty

/-- The ratio for inserting an actual interaction, before restoring the prefactor. -/
theorem insert_ratio [DecidableEq E] (A : Finset E) (edge : E → V × V) (t : E → ℝ)
    (ht : ∀ e ∈ A, |t e| < 1) {e : E} (he : e ∉ A) :
    Z (insert e A) edge t / Z A edge t = 1 + t e * corr A edge t (edge e) := by
  have hz := (Z_pos A edge t ht).ne'
  unfold corr
  rw [← mul_div_assoc, ← div_self hz, ← add_div]
  congr 1
  unfold Z num
  rw [mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  unfold weight
  rw [prod_insert he]
  ring

omit [Fintype V] [DecidableEq V] in
lemma cancel_spin (v y z : V) (x : Config V) :
    pair (v,z) x * pair (v,y) x = pair (y,z) x := by
  unfold pair
  dsimp only
  cases x v <;> simp [sign, mul_comm]

/-- Edge deletion for the exact correlation at any visible slot. -/
theorem corr_insert [DecidableEq E] (A : Finset E) (edge : E → V × V) (t : E → ℝ)
    {e : E} (he : e ∉ A) (ht : ∀ a ∈ insert e A, |t a| < 1)
    (v y z : V) (hedge : edge e = (v,y)) :
    (1 + t e * corr A edge t (v,y)) * corr (insert e A) edge t (v,z) =
      corr A edge t (v,z) + t e * corr A edge t (y,z) := by
  have hn : num (insert e A) edge t (pair (v,z)) =
      num A edge t (pair (v,z)) + t e * num A edge t (pair (y,z)) := by
    unfold num weight
    rw [mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro x _
    rw [prod_insert he, hedge, ← cancel_spin v y z x]
    ring
  have h₀ : ∀ a ∈ A, |t a| < 1 := fun a ha => ht a (mem_insert_of_mem ha)
  have hz := (Z_pos A edge t h₀).ne'
  have hz' := (Z_pos (insert e A) edge t ht).ne'
  have hi := insert_ratio A edge t h₀ he
  rw [hedge] at hi
  rw [← hi]
  unfold corr
  rw [hn]
  field_simp

/-- The exact scalar in the branch recursion has absolute value at most
the magnitude of the coupling. -/
theorem corr_le_one (A : Finset E) (edge : E → V × V) (t : E → ℝ)
    (ht : ∀ a ∈ A, |t a| < 1) (v y : V) :
    |corr A edge t (v,y)| ≤ 1 := by
  have hp := Z_pos A edge t ht
  rw [corr, abs_div, abs_of_pos hp, div_le_iff₀ hp, one_mul]
  unfold num Z
  apply le_trans (abs_sum_le_sum_abs _ _)
  apply sum_le_sum
  intro x _
  rw [abs_mul, abs_of_pos (weight_pos A edge t ht x)]
  rcases (pair_char (v,y)).2 x with h|h <;> simp [h]

private lemma coupled_nonneg (A : Finset E) (edge : E → V × V) (u t : E → ℝ)
    (hu : ∀ e ∈ A, u e < 1) (ht : ∀ e ∈ A, |t e| ≤ u e)
    (f : Config V → ℝ) (hf : Character f) (ξ : Config V) :
    0 ≤ ∑ x, f x * (weight A edge u x * weight A edge t (translate x ξ)) := by
  let a := fun e => 1 + u e * (t e * pair (edge e) ξ)
  let b := fun e => u e + t e * pair (edge e) ξ
  have hb (e : E) (he : e ∈ A) : 0 ≤ b e := by
    unfold b
    rcases (pair_char (edge e)).2 ξ with h|h <;> rw [h] <;>
      linarith [(abs_le.mp (ht e he)).1, (abs_le.mp (ht e he)).2]
  have ha (e : E) (he : e ∈ A) : 0 ≤ a e := by
    have hu0 := (abs_nonneg _).trans (ht e he)
    have h₁ := mul_nonneg hu0 (hb e he)
    unfold b at h₁
    unfold a
    nlinarith [hu e he]
  refine (expansion_nonneg A edge a b ha hb f hf).trans_eq ?_
  apply sum_congr rfl
  intro x _
  unfold weight
  rw [← prod_mul_distrib]
  congr 1
  apply prod_congr rfl
  intro e _
  rw [(pair_char (edge e)).1]
  unfold a b
  rcases (pair_char (edge e)).2 x with h|h <;> rw [h] <;> ring

lemma compare_sign (A : Finset E) (edge : E → V × V) (u t : E → ℝ)
    (hu : ∀ e ∈ A, u e < 1) (ht : ∀ e ∈ A, |t e| ≤ u e)
    (f : Config V → ℝ) (hf : Character f) (c : ℝ) (hc : |c| ≤ 1) :
    0 ≤ num A edge u f * Z A edge t + c * (num A edge t f * Z A edge u) := by
  let g (x y : Config V) := (f x + c * f y) * (weight A edge u x * weight A edge t y)
  have h : 0 ≤ ∑ ξ, ∑ x, g x (translate x ξ) := by
    apply sum_nonneg
    intro ξ _
    have hξ : 0 ≤ 1 + c * f ξ := by
      rcases hf.2 ξ with h|h <;> rw [h] <;> linarith [(abs_le.mp hc).1,(abs_le.mp hc).2]
    refine (mul_nonneg hξ (coupled_nonneg A edge u t hu ht f hf ξ)).trans_eq ?_
    rw [mul_sum]
    apply sum_congr rfl
    intro x _
    unfold g
    rw [hf.1]
    ring
  rw [sum_comm] at h
  have shift (x : Config V) : (∑ ξ, g x (translate x ξ)) = ∑ y, g x y :=
    Equiv.sum_comp (translate x) (g x)
  simp_rw [shift] at h
  refine h.trans_eq ?_
  unfold num Z
  rw [mul_comm (∑ x, f x * weight A edge t x) (∑ x, weight A edge u x)]
  rw [sum_mul, sum_mul, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro y _
  unfold g
  ring

/-- Absolute domination for the two-point function on any finite graph. -/
theorem comparison (A : Finset E) (edge : E → V × V) (u t : E → ℝ)
    (hu : ∀ e ∈ A, u e < 1) (ht : ∀ e ∈ A, |t e| ≤ u e) (a : V × V) :
    |corr A edge t a| ≤ corr A edge u a := by
  have hz := Z_pos A edge t (fun e he => (ht e he).trans_lt (hu e he))
  have hz' := Z_pos A edge u (fun e he => by
    rw [abs_of_nonneg ((abs_nonneg _).trans (ht e he))]; exact hu e he)
  have h₁ := compare_sign A edge u t hu ht _ (pair_char a) 1 (by norm_num)
  have h₂ := compare_sign A edge u t hu ht _ (pair_char a) (-1) (by norm_num)
  unfold corr
  rw [abs_le, ← neg_div]
  constructor
  · rw [div_le_div_iff₀ hz' hz]
    linarith
  · rw [div_le_div_iff₀ hz hz']
    linarith

end
end CriticalCounting.Threshold.Spin
