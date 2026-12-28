import CritFPTAS.WalksLowerD

/-!
# The core inequality of `lem:lowerflow`

For one graph, slot labelling and start, with parameters `K₀, D₀, α` and `ε = 8(2α+1)`:
`(3/2)‖g‖² - 2L - 2C₄ - 96 D₀ (d+1) ≤ ε Φ + ε η (d+1) B + ‖g‖²/4 + 2(d+1)(e^{3-2^{α+1}} + 2e^{-α}) B`
where `L ≥ ⟨g - Σ_R g̃_R, g⟩` (lost flow), `C₄ ≥ ‖g - Jg‖²` ((T4)) and `η` bounds the (T3)
errors as in `exists_D0`.
-/

namespace CritFPTAS
namespace Walks

open Finset Matrix

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {d : ℕ} (σ : SlotLabel G d) (a : V)

/-- The (T3) error of `Q_R`. -/
noncomputable def deltaQ (d D₀ k : ℕ) : ℝ :=
  (1 / (rr D₀ k : ℝ)) * ∑ j ∈ Finset.Ico (rr D₀ k) (2 * rr D₀ k), evenErr d (j - 1)

lemma evenErr_nonneg (d j : ℕ) : 0 ≤ evenErr d j := by unfold evenErr; positivity

lemma deltaQ_bounds {D₀ : ℕ} {η : ℝ} (hη0 : 0 ≤ η)
    (hD : ∀ k j, rr D₀ k ≤ j → evenErr d (j - 1) * Real.exp (2 * 2 ^ k) ≤ η) (k : ℕ) :
    0 ≤ deltaQ d D₀ k ∧ deltaQ d D₀ k * Real.exp (2 * 2 ^ k) ≤ η := by
  have h0 : 0 ≤ deltaQ d D₀ k := by
    unfold deltaQ; exact mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ => evenErr_nonneg _ _)
  refine ⟨h0, ?_⟩
  unfold deltaQ
  rw [mul_assoc, Finset.sum_mul]
  have : ∑ j ∈ Finset.Ico (rr D₀ k) (2 * rr D₀ k), evenErr d (j - 1) * Real.exp (2 * 2 ^ k) ≤
      ∑ _j ∈ Finset.Ico (rr D₀ k) (2 * rr D₀ k), η :=
    Finset.sum_le_sum fun j hj => hD k j (Finset.mem_Ico.1 hj).1
  rw [Finset.sum_const, Nat.card_Ico, show 2 * rr D₀ k - rr D₀ k = rr D₀ k by omega,
    nsmul_eq_mul] at this
  by_cases hr : (rr D₀ k : ℝ) = 0
  · rw [hr]; simp [hη0]
  · calc 1 / (rr D₀ k : ℝ) * ∑ j ∈ Finset.Ico (rr D₀ k) (2 * rr D₀ k),
          evenErr d (j - 1) * Real.exp (2 * 2 ^ k)
        ≤ 1 / (rr D₀ k : ℝ) * ((rr D₀ k : ℝ) * η) := by gcongr
      _ = η := by field_simp

lemma lower_core (hd2 : 2 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) (K₀ : ℝ) (D₀ α : ℕ)
    (hD₀ : 1 ≤ D₀) (hα : 1 ≤ α) {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (hD : ∀ k j, rr D₀ k ≤ j → evenErr d (j - 1) * Real.exp (2 * 2 ^ k) ≤ η) {L C₄ : ℝ}
    (hL : (gvec σ a - fun q => ∑ k ∈ scaleSet G d a, gtil σ a K₀ D₀ k q) ⬝ᵥ gvec σ a ≤ L)
    (hT4 : (gvec σ a - σ.Jm *ᵥ gvec σ a) ⬝ᵥ (gvec σ a - σ.Jm *ᵥ gvec σ a) ≤ C₄) :
    3 / 2 * (gvec σ a ⬝ᵥ gvec σ a) - 2 * L - 2 * C₄ - 96 * D₀ * ((d : ℝ) + 1) ≤
      8 * (2 * α + 1) * Phi σ a K₀ D₀ +
      8 * (2 * α + 1) * η * ((d : ℝ) + 1) * ∑ v, visit G d a v ^ 2 +
      1 / 4 * (gvec σ a ⬝ᵥ gvec σ a) +
      2 * ((d : ℝ) + 1) * (Real.exp (3 - 2 ^ (α + 1)) + 2 * Real.exp (-α)) *
        ∑ v, visit G d a v ^ 2 := by
  have hd : 1 ≤ d := by omega
  set S := scaleSet G d a
  set g := gvec σ a
  set B := ∑ v, visit G d a v ^ 2
  set ε : ℝ := 8 * (2 * α + 1) with hε
  have hε0 : 0 < ε := by positivity
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun v _ => sq_nonneg _
  set gt : ℕ → V × Fin (d + 1) → ℝ := fun k => gtil σ a K₀ D₀ k
  set gb : ℕ → V × Fin (d + 1) → ℝ := fun k => gband σ a α k
  set Φk : ℕ → ℝ := fun k => ∑ l ∈ liveSet G a, disp G d l *
    (bP σ a K₀ D₀ k l ⬝ᵥ (Qop σ D₀ k *ᵥ bP σ a K₀ D₀ k l))
  have hΦ : Phi σ a K₀ D₀ = ∑ k ∈ S, Φk k := rfl
  -- per-class inequality
  have hper : ∀ k ∈ S, 2 * (gt k ⬝ᵥ (σ.Jm *ᵥ g)) - 8 * (rr D₀ k : ℝ) * ((d : ℝ) + 1) *
        Real.exp (1 - 2 ^ k) ≤
      ε * (Φk k + deltaQ d D₀ k * (((d : ℝ) + 1) * Real.exp (2 * 2 ^ k) * Bk G d a k)) +
      ε⁻¹ * ((1 + deltaQ d D₀ k) * (gb k ⬝ᵥ gb k)) +
      2 * (((d : ℝ) + 1) * Real.exp (3 - 2 ^ (α + 1)) * Bk G d a k +
        (if α < k then ((d : ℝ) + 1) * Real.exp (1 - k) * B else 0)) := by
    intro k _
    have hr : 1 ≤ rr D₀ k := by unfold rr; exact Nat.one_le_iff_ne_zero.2 (by positivity)
    have hA := pair_Qop_ge σ a hd D₀ k hr (gt k) (Real.exp (1 - 2 ^ k)) (Real.exp_pos _).le
      (gtil_nonneg σ a hd hdeg K₀ D₀ k) (gtil_le_exp σ a hd hdeg K₀ D₀ k)
    have hsplit : gt k ⬝ᵥ (Qop σ D₀ k *ᵥ g) = gt k ⬝ᵥ (Qop σ D₀ k *ᵥ gb k) +
        gt k ⬝ᵥ (Qop σ D₀ k *ᵥ (g - gb k)) := by
      rw [← dotProduct_add, ← Matrix.mulVec_add]; congr 2; abel
    have hloss := band_loss σ a hd hdeg K₀ D₀ α k hα
    obtain ⟨hδ0, -⟩ := deltaQ_bounds hη0 hD k
    have hJ := jensen_step σ a hd hdeg K₀ D₀ α k hδ0
      (fun y => by have := Qop_lower σ hd2 D₀ k y; unfold deltaQ; linarith) hε0
    simp only [gt, gb] at hA hsplit hJ ⊢
    linarith
  have hsum := Finset.sum_le_sum hper
  -- the left side
  have hJg : ∑ k ∈ S, gt k ⬝ᵥ (σ.Jm *ᵥ g) =
      (fun q => ∑ k ∈ S, gt k q) ⬝ᵥ (σ.Jm *ᵥ g) := by
    rw [← sum_dotProduct]; congr 1; funext q; simp [Finset.sum_apply]
  set gs : V × Fin (d + 1) → ℝ := fun q => ∑ k ∈ S, gt k q
  have hgs0 : ∀ q, 0 ≤ gs q := fun q => Finset.sum_nonneg fun k _ => gtil_nonneg σ a hd hdeg K₀ D₀ k q
  have hgsg : ∀ q, gs q ≤ g q := fun q => sum_gtil_le σ a hd hdeg K₀ D₀ S q
  have hgs2 : gs ⬝ᵥ gs ≤ g ⬝ᵥ g := Finset.sum_le_sum fun q _ =>
    mul_le_mul (hgsg q) (hgsg q) (hgs0 q) (gvec_nonneg σ a q)
  have hlow : g ⬝ᵥ g - L - 1 / 4 * (g ⬝ᵥ g) - C₄ ≤ gs ⬝ᵥ (σ.Jm *ᵥ g) := by
    have e1 : gs ⬝ᵥ (σ.Jm *ᵥ g) = g ⬝ᵥ g - (g - gs) ⬝ᵥ g - gs ⬝ᵥ (g - σ.Jm *ᵥ g) := by
      simp only [sub_dotProduct, dotProduct_sub]; rw [dotProduct_comm gs g]; ring
    have e2 : gs ⬝ᵥ (g - σ.Jm *ᵥ g) ≤ 1 / 4 * (gs ⬝ᵥ gs) +
        (g - σ.Jm *ᵥ g) ⬝ᵥ (g - σ.Jm *ᵥ g) := by
      have := Finset.sum_nonneg fun q (_ : q ∈ (Finset.univ : Finset (V × Fin (d + 1)))) =>
        sq_nonneg (gs q / 2 - (g - σ.Jm *ᵥ g) q)
      simp only [dotProduct]
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun q _ => ?_
      nlinarith [sq_nonneg (gs q / 2 - (g - σ.Jm *ᵥ g) q)]
    have hL' : (g - gs) ⬝ᵥ g ≤ L := hL
    rw [e1]; nlinarith
  -- the right side
  have hδsum : ∑ k ∈ S, deltaQ d D₀ k * (((d : ℝ) + 1) * Real.exp (2 * 2 ^ k) * Bk G d a k) ≤
      η * ((d : ℝ) + 1) * B := by
    calc ∑ k ∈ S, deltaQ d D₀ k * (((d : ℝ) + 1) * Real.exp (2 * 2 ^ k) * Bk G d a k)
        ≤ ∑ k ∈ S, η * ((d : ℝ) + 1) * Bk G d a k := by
          refine Finset.sum_le_sum fun k _ => ?_
          have := (deltaQ_bounds hη0 hD k).2
          have hBk : 0 ≤ Bk G d a k := Finset.sum_nonneg fun v _ => sq_nonneg _
          nlinarith [mul_le_mul_of_nonneg_right this (mul_nonneg (by positivity : (0:ℝ) ≤ d + 1) hBk)]
      _ = η * ((d : ℝ) + 1) * ∑ k ∈ S, Bk G d a k := by rw [Finset.mul_sum]
      _ ≤ η * ((d : ℝ) + 1) * B := by gcongr; exact sum_Bk_le a hd hdeg S
  have hgbsum : ∑ k ∈ S, ε⁻¹ * ((1 + deltaQ d D₀ k) * (gb k ⬝ᵥ gb k)) ≤
      ε⁻¹ * (2 * ((2 * α + 1) * (g ⬝ᵥ g))) := by
    rw [← Finset.mul_sum]
    gcongr
    calc ∑ k ∈ S, (1 + deltaQ d D₀ k) * (gb k ⬝ᵥ gb k) ≤ ∑ k ∈ S, 2 * (gb k ⬝ᵥ gb k) := by
          refine Finset.sum_le_sum fun k _ => ?_
          have h1 := (deltaQ_bounds hη0 hD k).2
          have h2 : deltaQ d D₀ k ≤ 1 := by
            have : 1 ≤ Real.exp (2 * 2 ^ k) := Real.one_le_exp (by positivity)
            nlinarith [(deltaQ_bounds hη0 hD k).1]
          have : 0 ≤ gb k ⬝ᵥ gb k := Finset.sum_nonneg fun q _ => mul_self_nonneg _
          nlinarith
      _ = 2 * ∑ k ∈ S, gb k ⬝ᵥ gb k := by rw [Finset.mul_sum]
      _ ≤ 2 * ((2 * α + 1) * (g ⬝ᵥ g)) := by gcongr; exact sum_gband_sq σ a hd hdeg α S
  have hlosssum : ∑ k ∈ S, 2 * (((d : ℝ) + 1) * Real.exp (3 - 2 ^ (α + 1)) * Bk G d a k +
        (if α < k then ((d : ℝ) + 1) * Real.exp (1 - k) * B else 0)) ≤
      2 * ((d : ℝ) + 1) * (Real.exp (3 - 2 ^ (α + 1)) + 2 * Real.exp (-α)) * B := by
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
    have h1 := sum_Bk_le a hd hdeg S
    have h2 : ∑ k ∈ S, (if α < k then ((d : ℝ) + 1) * Real.exp (1 - k) * B else 0) ≤
        ((d : ℝ) + 1) * (2 * Real.exp (-α)) * B := by
      have := sum_exp_tail S α
      calc ∑ k ∈ S, (if α < k then ((d : ℝ) + 1) * Real.exp (1 - k) * B else 0)
          = ((d : ℝ) + 1) * B * ∑ k ∈ S, (if α < k then Real.exp (1 - k) else 0) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => ?_; split_ifs <;> ring
        _ ≤ ((d : ℝ) + 1) * B * (2 * Real.exp (-α)) := by gcongr
        _ = _ := by ring
    have hd1 : (0 : ℝ) ≤ (d : ℝ) + 1 := by positivity
    have he : 0 ≤ Real.exp (3 - 2 ^ (α + 1)) := (Real.exp_pos _).le
    nlinarith [mul_le_mul_of_nonneg_left h1 (mul_nonneg hd1 he)]
  have hEsum : ∑ k ∈ S, 8 * (rr D₀ k : ℝ) * ((d : ℝ) + 1) * Real.exp (1 - 2 ^ k) ≤
      96 * D₀ * ((d : ℝ) + 1) := by
    have := sum_two_pow_exp S
    calc ∑ k ∈ S, 8 * (rr D₀ k : ℝ) * ((d : ℝ) + 1) * Real.exp (1 - 2 ^ k)
        = 8 * D₀ * ((d : ℝ) + 1) * ∑ k ∈ S, (2 : ℝ) ^ k * Real.exp (1 - 2 ^ k) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => ?_; unfold rr; push_cast; ring
      _ ≤ 8 * D₀ * ((d : ℝ) + 1) * 12 := by gcongr
      _ = 96 * D₀ * ((d : ℝ) + 1) := by ring
  -- assemble
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hJg] at hsum
  have eA : ∑ k ∈ S, ε * (Φk k + deltaQ d D₀ k * (((d : ℝ) + 1) * Real.exp (2 * 2 ^ k) *
      Bk G d a k)) = ε * Phi σ a K₀ D₀ + ε * ∑ k ∈ S, deltaQ d D₀ k *
      (((d : ℝ) + 1) * Real.exp (2 * 2 ^ k) * Bk G d a k) := by
    rw [← Finset.mul_sum, Finset.sum_add_distrib, hΦ]; ring
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, eA] at hsum
  have hεinv : ε⁻¹ * (2 * ((2 * α + 1) * (g ⬝ᵥ g))) = 1 / 4 * (g ⬝ᵥ g) := by
    rw [hε]; field_simp; ring
  rw [hεinv] at hgbsum
  nlinarith [hsum, hlow, hδsum, hgbsum, hlosssum, hEsum, mul_le_mul_of_nonneg_left hδsum hε0.le]

end Walks
end CritFPTAS
