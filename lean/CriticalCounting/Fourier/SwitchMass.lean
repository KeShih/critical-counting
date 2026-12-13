import CriticalCounting.Fourier.BooleanTail
import Mathlib.Algebra.Order.Field.GeomSum

open scoped BigOperators
open Finset

namespace CriticalCounting.Fourier

abbrev Restriction (n : ℕ) := Fin n → Option Bool

def packRestriction {n : ℕ} (M y : Cube n) : Restriction n :=
  fun i => if M i then none else some (y i)

def realize {n : ℕ} (r : Restriction n) (x : Cube n) : Cube n :=
  fun i => (r i).getD (x i)

theorem realize_pack {n : ℕ} (M y x : Cube n) :
    realize (packRestriction M y) x = fill M x y := by
  funext i
  cases h : M i <;> simp [realize, packRestriction, fill, h]

noncomputable def atom (p : ℝ) : Option Bool → ℝ
  | none => p
  | some _ => (1-p)/2

noncomputable def restrictionMass {n : ℕ} (p : ℝ) (r : Restriction n) : ℝ :=
  ∏ i, atom p (r i)

private def packBit (b : Bool × Bool) : Option Bool :=
  if b.1 then none else some b.2

private noncomputable def bitMass (p : ℝ) (b : Bool × Bool) : ℝ :=
  (if b.1 then p else 1-p)/2

private theorem sum_bit_fiber (p : ℝ) (u : Option Bool) :
    (∑ b : Bool × Bool, if packBit b = u then bitMass p b else 0) = atom p u := by
  rw [Fintype.sum_prod_type]
  cases u with
  | none => simp [atom, packBit, bitMass]
  | some b => cases b <;> simp [atom, packBit, bitMass]

private def packWord {n : ℕ} (x : Fin n → Bool × Bool) : Restriction n :=
  fun i => packBit (x i)

private theorem word_fiber {n : ℕ} (p : ℝ) (r : Restriction n) :
    (∑ z : Fin n → Bool × Bool, if packWord z = r then ∏ i, bitMass p (z i) else 0) =
      restrictionMass p r := by
  classical
  calc
    _ = ∑ z : Fin n → Bool × Bool, ∏ i,
        if packBit (z i) = r i then bitMass p (z i) else 0 := by
      apply Finset.sum_congr rfl
      intro z _
      by_cases h : packWord z = r
      · rw [if_pos h]
        apply Finset.prod_congr rfl
        intro i _
        have hi : packBit (z i) = r i := congrFun h i
        rw [if_pos hi]
      · rw [if_neg h]
        have hex : ∃ i, packBit (z i) ≠ r i := by
          by_contra hn
          push Not at hn
          exact h (funext hn)
        obtain ⟨i, hi⟩ := hex
        exact (Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)).symm
    _ = _ := by
      rw [← Fintype.prod_sum (κ := fun _ : Fin n => Bool × Bool)
        (fun i b => if packBit b = r i then bitMass p b else 0)]
      simp only [sum_bit_fiber, restrictionMass]

private def wordEquiv (n : ℕ) : (Fin n → Bool × Bool) ≃ Cube n × Cube n where
  toFun z := (fun i => (z i).1, fun i => (z i).2)
  invFun z := fun i => (z.1 i, z.2 i)
  left_inv z := by funext i; exact Prod.eta _
  right_inv z := rfl

theorem restriction_mass_bridge {n : ℕ} (p : ℝ) (g : Restriction n → ℝ) :
    (∑ r : Restriction n, restrictionMass p r * g r) =
      ((2 : ℝ)^n)⁻¹ * ∑ M : Cube n, maskWeight p M * ∑ y : Cube n, g (packRestriction M y) := by
  classical
  calc
    _ = ∑ z : Fin n → Bool × Bool, (∏ i, bitMass p (z i)) * g (packWord z) := by
      simp only [← word_fiber, Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro z _
      simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    _ = _ := by
      let h (z : Cube n × Cube n) :=
        (∏ i : Fin n, bitMass p (z.1 i, z.2 i)) * g (packRestriction z.1 z.2)
      change (∑ z : Fin n → Bool × Bool, h (wordEquiv n z)) = _
      rw [Equiv.sum_comp, Fintype.sum_prod_type]
      simp only [h, bitMass, maskWeight, div_eq_mul_inv, Finset.prod_mul_distrib,
        Finset.prod_const, Finset.card_univ, Fintype.card_fin, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro M _
      apply Finset.sum_congr rfl
      intro y _
      simp [mul_comm, mul_left_comm]

theorem atom_nonneg {p : ℝ} (hp : 0 ≤ p) (hp₁ : p ≤ 1) (a : Option Bool) :
    0 ≤ atom p a := by
  cases a
  · exact hp
  · exact div_nonneg (sub_nonneg.mpr hp₁) (by norm_num)

theorem mass_nonneg {n : ℕ} {p : ℝ} (hp : 0 ≤ p) (hp₁ : p ≤ 1) (r : Restriction n) :
    0 ≤ restrictionMass p r :=
  Finset.prod_nonneg fun i _ => atom_nonneg hp hp₁ (r i)

theorem mass_sum_one {n : ℕ} (p : ℝ) :
    (∑ r : Restriction n, restrictionMass p r) = 1 := by
  classical
  have hs : (∑ b : Option Bool, atom p b) = 1 := by
    rw [Fintype.sum_option]
    simp [atom]
    ring
  unfold restrictionMass
  rw [← Fintype.prod_sum (κ := fun _ : Fin n => Option Bool) (fun _ b => atom p b)]
  simp [hs]

end CriticalCounting.Fourier
