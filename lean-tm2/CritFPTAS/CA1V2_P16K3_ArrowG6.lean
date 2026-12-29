import CritFPTAS.CA1V2_P16K3_ArrowRing

/-! # G6 and G7 from one retained contact on a spine -/

noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.ArrowForest
open Finset CritFPTAS.SCGen CritFPTAS.SCGeom
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096
variable {k : ℕ} {Λ J : Type*} [Fintype Λ] [DecidableEq Λ] [Fintype J] [DecidableEq J]

def Retained (D : Diagram (Fin (k+1)) Λ) (r : Fin (k+1)) (F : Λ → ℝ) : Prop :=
  if r = Fin.last k then F = fun x => D.A r x x
  else F = outTest D r ∨ F = inTest D

theorem g6_pin (D : Diagram (Fin (k+1)) Λ) (hD : D.Pos) (ℓ₀ : Λ)
    (r : Fin (k+1)) (hπ : D.π = step r)
    {L γ C : ℝ} (hL : 0 ≤ L) (hγ : 0 ≤ γ) (hC : 1 ≤ C)
    (m s t : Fin (k+1) → ℝ)
    (hs : ∀ i ∈ cycle r, 0 ≤ s i) (ht : ∀ i ∈ cycle r, 0 ≤ t i)
    (hm : ∀ i ∈ cycle r, m i ≤ s i + t i)
    (hf : ∀ i ∈ cycle r, D.FwdBd i (C * dneg L (γ * s i)))
    (hb : ∀ i ∈ cycle r, ∀ x, outTest D i x ≤ C * dneg L (γ * t (D.π i)))
    (hA : ∀ i ∈ cycle r, ∀ x y, D.A i x y ≤ C) (F : Λ → ℝ) (hF : Retained D r F) (x : Λ) :
    (D.pin r x).massOn ℓ₀ (cycle r) ≤ C^(k+2) * F x ∧
    (D.pin r x).massOn ℓ₀ (cycle r) ≤
      C^(k+2) * dneg L (γ / 2 * ∑ i ∈ (cycle r).erase r, m i) := by
  have hC0 := zero_le_one.trans hC
  unfold Retained at hF
  split at hF
  next hr =>
    subst r F
    have hlast : cycle (Fin.last k) = {Fin.last k} := by
      ext i
      simp only [cycle,mem_filter,mem_univ,true_and,mem_singleton]
      exact ⟨fun h => le_antisymm (Fin.le_last _) h,fun h => h.ge⟩
    have he : D.π (Fin.last k) = Fin.last k := by simp [hπ,step]
    rw [hlast,pin_massOn_loop D ℓ₀ he]
    refine ⟨le_mul_of_one_le_left (hD.2 _ _ _) (one_le_pow₀ hC),?_⟩
    simp only [erase_singleton,sum_empty,mul_zero,dneg,zero_mul,neg_zero,Real.exp_zero,mul_one]
    exact (hA _ (by rw [hlast]; simp) _ _).trans (le_self_pow₀ hC (show k+2 ≠ 0 by omega))
  next hr =>
    let T := (cycle r).erase r
    let a := fun i => C * dneg L (γ * s i)
    let b := fun i => C * dneg L (γ * t i)
    obtain ⟨h1,h2,h3,h4⟩ := cuts D hD ℓ₀ r hπ hr a b hC
      (fun i hi => mul_le_of_le_one_right hC0 (dneg_le_one hL (mul_nonneg hγ (hs i hi))))
      (fun i hi => mul_le_of_le_one_right hC0 (dneg_le_one hL (mul_nonneg hγ (ht i hi))))
      hf hb hA x
    refine ⟨by rcases hF with rfl | rfl; exact h3; exact h4,?_⟩
    have hgain (g : Fin (k+1) → ℝ)
        (hg : (D.pin r x).massOn ℓ₀ (cycle r) ≤ C * ∏ i ∈ T, C * dneg L (γ * g i))
        (hh : (∑ i ∈ T, m i) ≤ 2 * ∑ i ∈ T, g i) :
        (D.pin r x).massOn ℓ₀ (cycle r) ≤
          C^(k+2) * dneg L (γ / 2 * ∑ i ∈ T, m i) := by
      rw [prod_mul_distrib,prod_const,prod_dneg,← mul_sum,← mul_assoc,mul_comm C,← pow_succ] at hg
      have hcard : T.card ≤ k+1 := by simpa only [Fintype.card_fin] using card_le_univ T
      have hp := pow_le_pow_right₀ hC (show T.card + 1 ≤ k+2 by omega)
      exact hg.trans (mul_le_mul hp (dneg_anti hL (by nlinarith [mul_le_mul_of_nonneg_left hh hγ]))
        (dneg_pos _ _).le (pow_nonneg hC0 _))
    have hsum : (∑ i ∈ T, m i) ≤ (∑ i ∈ T, s i) + ∑ i ∈ T, t i := by
      rw [← sum_add_distrib]
      exact sum_le_sum fun i hi => hm _ (mem_erase.mp hi).2
    rcases le_total (∑ i ∈ T, s i) (∑ i ∈ T, t i) with hh|hh
    · exact hgain t h2 (by linarith)
    · exact hgain s h1 (by linarith)

end CritFPTAS.CA1V2J.P16.P16K3.ArrowForest
