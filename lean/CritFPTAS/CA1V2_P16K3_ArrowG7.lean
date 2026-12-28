import CritFPTAS.CA1V2_P16K3_ArrowG6

/-! # Recover the cycle estimates used in the chain propagation
The retained pair controls the pivot square sum when the marked label is
long, and the pin bound controls it otherwise. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.ArrowForest
open Finset CritFPTAS.SCGen CritFPTAS.SCGeom
set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option maxRecDepth 4096
variable {k : ℕ} {Λ J : Type*} [Fintype Λ] [DecidableEq Λ] [Fintype J] [DecidableEq J]

theorem g7_of_pair (D : Diagram (Fin (k+1)) Λ) (hD : D.Pos) (ℓ₀ : Λ)
    (r : Fin (k+1)) (piv : Λ → J)
    {L γ δ B P Q K Z : ℝ} (hL : 0 ≤ L) (hδ : 0 ≤ δ) (hγ : 4 * δ ≤ γ)
    (hB : 0 ≤ B) (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hK : 0 ≤ K) (hZ : 0 ≤ Z)
    (m : Fin (k+1) → ℝ) (hm : ∀ i, 0 ≤ m i)
    (F : Λ → ℝ)
    (hpin : ∀ x, (D.pin r x).massOn ℓ₀ (cycle r) ≤ B * F x ∧
      (D.pin r x).massOn ℓ₀ (cycle r) ≤
        B * dneg L (γ / 2 * ∑ i ∈ (cycle r).erase r, m i))
    (hpiv : ∀ j, ∑ x ∈ univ.filter (fun x => piv x = j), D.μ r x ≤ K)
    (htot : ∑ x, D.μ r x * F x ≤ P * Z)
    (hpair : ∑ j, (∑ x ∈ univ.filter (fun x => piv x = j), D.μ r x * F x)^2 ≤
      Q * dneg L (2 * δ * m r) * Z) :
    D.massOn ℓ₀ (cycle r) ≤ B * P * Z ∧
    ∑ j, (∑ x ∈ univ.filter (fun x => piv x = j),
      D.μ r x * (D.pin r x).massOn ℓ₀ (cycle r)) ^ 2 ≤
      B^2 * (Q + K * P) * dneg L (δ * ∑ i ∈ cycle r, m i) * Z := by
  let H := fun x => (D.pin r x).massOn ℓ₀ (cycle r)
  have hH x : 0 ≤ H x := massOn_nonneg _ (pin_pos D hD r x) ℓ₀ _
  have hr : r ∈ cycle r := mem_filter.mpr ⟨mem_univ _,le_rfl⟩
  have hdom (S : Finset Λ) : ∑ x ∈ S, D.μ r x * H x ≤ B * ∑ x ∈ S, D.μ r x * F x := by
    rw [mul_sum]
    exact sum_le_sum fun x _ => (mul_le_mul_of_nonneg_left (hpin x).1 (hD.1 r x)).trans_eq
      (mul_left_comm _ _ _)
  have hmass : ∑ x, D.μ r x * H x ≤ B * P * Z :=
    (hdom univ).trans ((mul_le_mul_of_nonneg_left htot hB).trans_eq (mul_assoc _ _ _).symm)
  refine ⟨by rw [massOn_eq_sum_pin D ℓ₀ hr]; exact hmass,?_⟩
  let A := m r
  let U := ∑ i ∈ (cycle r).erase r, m i
  have he : (∑ i ∈ cycle r, m i) = A + U := (add_sum_erase _ m hr).symm
  have hd0 := (dneg_pos L (δ * ∑ i ∈ cycle r, m i)).le
  rcases le_total U A with hlong|hshort
  · have hgain : dneg L (2 * δ * m r) ≤ dneg L (δ * ∑ i ∈ cycle r, m i) := by
      rw [he]
      change dneg L (2 * δ * A) ≤ _
      exact dneg_anti hL (by nlinarith)
    refine le_trans (b := B^2 * (∑ j, (∑ x ∈ univ.filter (fun x => piv x = j),
      D.μ r x * F x)^2)) ?_ ?_
    · rw [mul_sum]
      refine sum_le_sum fun j _ => ?_
      rw [← mul_pow]
      exact pow_le_pow_left₀ (sum_nonneg fun x _ => mul_nonneg (hD.1 _ _) (hH x)) (hdom _) _
    · rw [mul_assoc (B^2 * (Q + K * P)),mul_assoc (B^2) (Q + K * P),← mul_assoc (Q+K*P)]
      exact mul_le_mul_of_nonneg_left
        (hpair.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul (show Q ≤ Q + K*P from le_add_of_nonneg_right (mul_nonneg hK hP)) hgain
            (dneg_pos _ _).le (add_nonneg hQ (mul_nonneg hK hP))) hZ)) (sq_nonneg _)
  · have hU : 0 ≤ U := sum_nonneg fun i _ => hm i
    have hgain : dneg L (γ / 2 * U) ≤ dneg L (δ * ∑ i ∈ cycle r, m i) := by
      rw [he]
      exact dneg_anti hL (by nlinarith)
    let M := B * dneg L (δ * ∑ i ∈ cycle r, m i)
    have hM : 0 ≤ M := mul_nonneg hB hd0
    have hsup (x) : H x ≤ M := (hpin x).2.trans (mul_le_mul_of_nonneg_left hgain hB)
    refine (g5_pivot (D.μ r) H (hD.1 r) piv hK hpiv).trans ?_
    have hsq : (∑ x, D.μ r x * H x ^ 2) ≤ M * (B * P * Z) := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left hmass hM)
      rw [mul_sum]
      refine sum_le_sum fun x _ => ?_
      rw [mul_left_comm M, sq]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hsup x) (hH x)) (hD.1 _ _)
    refine (mul_le_mul_of_nonneg_left hsq hK).trans ?_
    calc
      _ = B^2 * (K*P) * dneg L (δ * ∑ i ∈ cycle r, m i) * Z := by unfold M; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hQ) (sq_nonneg B)) hd0) hZ

end CritFPTAS.CA1V2J.P16.P16K3.ArrowForest
