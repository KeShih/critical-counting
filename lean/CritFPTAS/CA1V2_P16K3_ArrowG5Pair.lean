import CritFPTAS.CA1V2_P16K3_ArrowG7

/-! # A single retained contact suffices for the squared pivot price
for every ordered non-forecast spine. The cycle can be a self-loop.
The final power of the common constant is written per position. -/

noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.ArrowForest
open Finset CritFPTAS.SCGen CritFPTAS.SCGeom
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 4096
variable {k : ℕ} {Λ J : Type*} [Fintype Λ] [DecidableEq Λ] [Fintype J] [DecidableEq J]

theorem cycle_constant (k : ℕ) {C P Q Z z : ℝ} (hC : 2 ≤ C) (hP : 0 ≤ P)
    (hQ : 0 ≤ Q) (hZ : 0 ≤ Z) (hz : 0 ≤ z) :
    max 1 C * ((C ^ 2 * C) ^ (k+1) *
      (C^(k+2) * (C^(k+2) * P) + (C^(k+2))^2 * (Q + C * P)) * Z * z) ≤
      ((C^5)^(k+1))^2 * (P+Q) * z * Z := by
  have hC1 : 1 ≤ C := by linarith
  have hC0 : 0 ≤ C := zero_le_one.trans hC1
  have hp : P + (Q + C * P) ≤ C^2 * (P+Q) := by
    have hc : 1+C ≤ C^2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right hc hP, mul_le_mul_of_nonneg_right
      (one_le_pow₀ hC1 (n := 2)) hQ]
  rw [max_eq_right hC1]
  calc
    _ = C * (C ^ 2 * C) ^ (k+1) * (C^(k+2))^2 * (P + (Q + C * P)) * z * Z := by ring
    _ ≤ C * (C ^ 2 * C) ^ (k+1) * (C^(k+2))^2 * (C^2 * (P+Q)) * z * Z :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hp (by positivity)) hz) hZ
    _ = C^(5*(k+1)+5) * (P+Q) * z * Z := by
      ring
    _ ≤ _ := by
      rw [← pow_mul (C^5),← pow_mul C]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hC1 (by omega)) (by positivity)) hz) hZ

theorem g5_of_pair (D : Diagram (Fin (k+1)) Λ) (hD : D.Pos) (ℓ₀ : Λ)
    (r : Fin (k+1)) (hπ : D.π = step r) (piv : Λ → J)
    {L γ δ C P Q Z : ℝ} (hL : 0 ≤ L) (hγ : 0 < γ) (hγ1 : γ ≤ 1)
    (hδ : 0 < δ) (hδγ : 4 * δ ≤ γ)
    (hC : 2 ≤ C) (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hZ : 0 ≤ Z)
    (m t s o : Fin (k+1) → ℝ) (hm : ∀ i, 0 ≤ m i)
    (ht : ∀ i < r, 0 ≤ t i)
    (hfwd : ∀ i < r, D.FwdBd i (C * dneg L (γ * m i)))
    (hbwd : ∀ i < r, ∀ y, outTest D i y ≤ C * dneg L (γ * t i))
    (hA1 : ∀ i < r, D.π i = r → ∀ x y, D.A i x y ≤ 1)
    (S : Λ → Finset J)
    (hS : ∀ i < r, D.π i = r → ∀ x y, 0 < D.μ i x → 0 < D.μ r y →
      0 < D.A i x y → piv y ∈ S x)
    (hcard : ∀ i < r, D.π i = r → ∀ x, ((S x).card : ℝ) * dneg L (t i) ≤ C)
    (hs : ∀ i ∈ cycle r, 0 ≤ s i) (ho : ∀ i ∈ cycle r, 0 ≤ o i)
    (hjoint : ∀ i ∈ cycle r, m i ≤ s i + o i)
    (hf : ∀ i ∈ cycle r, D.FwdBd i (C * dneg L (γ * s i)))
    (hb : ∀ i ∈ cycle r, ∀ x, outTest D i x ≤ C * dneg L (γ * o (D.π i)))
    (hA : ∀ i ∈ cycle r, ∀ x y, D.A i x y ≤ C)
    (hpiv : ∀ i, ∀ j, ∑ x ∈ univ.filter (fun x => piv x = j), D.μ i x ≤ C)
    (F : Λ → ℝ) (hF : Retained D r F)
    (htot : ∑ x, D.μ r x * F x ≤ P * Z)
    (hpair : ∑ j, (∑ x ∈ univ.filter (fun x => piv x = j), D.μ r x * F x)^2 ≤
      Q * dneg L (2 * δ * m r) * Z) :
    ∑ j, (∑ ℓ ∈ univ.filter (fun ℓ => piv ℓ = j),
        D.μ 0 ℓ * (D.pin 0 ℓ).massOn ℓ₀ univ) ^ 2 ≤
      ((C^5)^(k+1))^2 * (P+Q) * dneg L (γ * δ / 2 * ∑ i, m i) * Z := by
  have hC1 : 1 ≤ C := by linarith
  have hC0 : 0 ≤ C := zero_le_one.trans hC1
  have hpin := g6_pin D hD ℓ₀ r hπ hL hγ.le hC1 m s o hs ho hjoint hf hb hA F hF
  obtain ⟨hL1,hG7⟩ := g7_of_pair D hD ℓ₀ r piv hL hδ.le hδγ (pow_nonneg hC0 (k+2))
    hP hQ hC0 hZ m hm F hpin (hpiv r) htot hpair
  refine le_trans ?_ (cycle_constant k hC hP hQ hZ (dneg_pos _ _).le)
  exact g5_spine (Cpc := C^(k+2)*P) (Csf := C^(k+2)) (Cq7 := (C^(k+2))^2*(Q+C*P)) hγ hγ1 hδ (by linarith) hL hC1 hC1 (by positivity) (by positivity)
    (by positivity) hC0 hZ D hD ℓ₀ r hπ piv m t hm ht hfwd hbwd hL1 (fun x => (hpin x).2)
    hG7 hA1 S hS hcard (hpiv 0)

end CritFPTAS.CA1V2J.P16.P16K3.ArrowForest
