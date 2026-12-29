import CritFPTAS.CA1V2_P16K3_TimeBridge

/-! G10 at an entering edge. For a one-vertex branch we use its slope
bound. A longer branch only needs its last two vertices. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.ArrowForest
open Finset CritFPTAS.SCGen CritFPTAS.SCGeom
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 880000
set_option maxRecDepth 4096

private theorem charge101 (k : ℕ) {C P Q : ℝ} (hC : 2 ≤ C) (hP : 0 ≤ P) (hQ : 0 ≤ Q) :
    C^(k+1) * (C^(k+2) * C * (C * P) + C^(k+2) * P +
      Real.sqrt ((C^(k+2))^2 * (Q + C * P) * (C * C) * (C * P)) +
      P * C * C^(k+2)) ≤ ((C^5)^(k+1))^2 * (P + Q) := by
  have hc : 1 ≤ C := by linarith
  have hc₀ := zero_le_one.trans hc
  have hp : P ≤ P+Q := le_add_of_nonneg_right hQ
  have hq : Q + C * P ≤ C * (P+Q) := by
    rw [mul_add,add_comm Q]
    exact add_le_add le_rfl (le_mul_of_one_le_left hQ hc)
  have hb : 0 ≤ P+Q := add_nonneg hP hQ
  let R := C^(k+2) * C^2 * (P+Q)
  have hs : Real.sqrt ((C^(k+2))^2 * (Q + C * P) * (C * C) * (C * P)) ≤ R := by
    have hr : 0 ≤ R := by unfold R; positivity
    refine (Real.sqrt_le_sqrt ?_).trans (Real.sqrt_sq hr).le
    calc
      _ ≤ (C^(k+2))^2 * (C * (P+Q)) * (C * C) * (C * (P+Q)) := by
        gcongr
      _ = R^2 := by unfold R; ring
  have h1 : C^(k+2) * C * (C * P) ≤ R := by
    rw [show C^(k+2) * C * (C * P) = C^(k+2) * C^2 * P by ring]
    exact mul_le_mul_of_nonneg_left hp (by positivity)
  have h2 : C^(k+2) * P ≤ R := by
    unfold R
    exact mul_le_mul (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hc))
      hp hP (by positivity)
  have h3 : P * C * C^(k+2) ≤ R := by
    unfold R
    rw [show P * C * C^(k+2) = C^(k+2) * C * P by ring]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (le_self_pow₀ hc (by decide)) (by positivity))
      hp hP (by positivity)
  have h4 : 4 ≤ C^2 := by nlinarith
  calc
    _ ≤ C^(k+1) * (4 * R) :=
      mul_le_mul_of_nonneg_left (by linarith only [h1,h2,h3,hs]) (by positivity)
    _ ≤ C^(k+1) * (C^2 * R) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h4 (by unfold R; positivity))
        (by positivity)
    _ = C^(2*k+7) * (P+Q) := by unfold R; ring
    _ ≤ _ := by
      rw [← pow_mul,← pow_mul]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hc (by omega)) hb

variable {k : ℕ} {Λ I Lbl : Type} [Fintype Λ] [DecidableEq Λ]
  [Fintype I] [DecidableEq I] [Fintype Lbl] [DecidableEq Lbl]
  {D : Diagram (Fin (k+1)) Λ} {r u w : Fin (k+1)}
  {γ δ L S K₉ C P Q Z : ℝ}

private theorem branch_last (hD : D.Pos) (ℓ₀ : Λ) (hw : w ≠ r) (hwπ : D.π w = r)
    (huπ : u ≠ w → D.π u = w) (hC : 1 ≤ C)
    (hf : D.FwdBd u C) (y : Λ) :
    branchMass D ℓ₀ r {u,w} y ≤ C * ∑ x, D.μ w x * D.A w x y := by
  by_cases he : u = w
  · subst u
    rw [insert_eq_of_mem (mem_singleton_self w)]
    unfold branchMass
    simp only [prod_singleton,hwπ,Function.update_self]
    rw [N.sum_labelsOn_one ℓ₀ w (fun x => D.μ w x * D.A w x y)]
    exact le_mul_of_one_le_left (sum_nonneg fun _ _ => mul_nonneg (hD.1 _ _) (hD.2 _ _ _)) hC
  rw [branchMass_pair D ℓ₀ he hw (huπ he) hwπ, sum_comm, mul_sum]
  refine sum_le_sum fun x _ => ?_
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right (hf x) (mul_nonneg (hD.1 _ _) (hD.2 _ _ _))

/-- The full G10 bound with a nonempty path entering the cycle. The only
slope bound required is at the initial vertex if its target is cyclic. -/
theorem g10_enter (hγ : 0 < γ) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hS : 1 ≤ S) (hSγ : 2*γ ≤ S) (hK : 0 ≤ K₉) (hL : 0 ≤ L)
    (hC : 2 ≤ C) (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hZ : 0 ≤ Z)
    (hD : D.Pos) (ℓ₀ : Λ) (hπ : D.π = step r)
    (m : Fin (k+1) → ℝ) (hm : ∀ i, 0 ≤ m i) {t : ℝ} (ht : 0 ≤ t)
    (hu : u < r) (hw : w < r) (hwπ : D.π w = r) (huπ : u ≠ w → D.π u = w)
    (h9 : u = w → t ≤ S * (m w + K₉))
    (hf : ∀ i < r, D.FwdBd i (C * dneg L (γ * m i)))
    (hb : ∀ x, ∑ y, D.A w x y * D.μ r y ≤ C * dneg L (γ * t))
    (huw : ∀ i, D.π i = w → ∑ x, ∑ y, D.μ i x * D.A i x y * D.μ w y ≤ P * Z)
    (hL1 : D.massOn ℓ₀ (cycle r) ≤ C^(k+2) * P * Z)
    (hSF : ∀ y, (D.pin r y).massOn ℓ₀ (cycle r) ≤ C^(k+2) *
      dneg L (γ / 2 * ∑ i ∈ (cycle r).erase r, m i))
    (p : Λ → I)
    (hG7 : ∑ j, (∑ y ∈ univ.filter (fun y => p y = j),
        D.μ r y * (D.pin r y).massOn ℓ₀ (cycle r)) ^ 2 ≤
      (C^(k+2))^2 * (Q + C * P) * dneg L (δ * ∑ i ∈ cycle r, m i) * Z)
    (pref : Λ → Lbl) (piv : Lbl → I) (G : Lbl → ℝ)
    (hp : ∀ y, piv (pref y) = p y)
    (hn : ∀ b, 0 ≤ G b) (hdom : ∀ y, ∑ x, D.μ w x * D.A w x y ≤ G (pref y))
    (hsup : ∀ b, G b ≤ C) (havg : ∑ b, dneg L t * G b ≤ P * Z)
    (hext : ∀ b, ∑ y ∈ univ.filter (fun y => pref y = b), D.μ r y ≤ C * dneg L t) :
    D.massOn ℓ₀ univ ≤ ((C^5)^(k+1))^2 * (P+Q) * Real.exp (γ * K₉ * L) *
      Z * dneg L (γ * δ / (6*S) * ∑ i, m i) := by
  have hc : 1 ≤ C := by linarith
  have hc₀ := zero_le_one.trans hc
  have hr : r ∈ cycle r := mem_filter.mpr ⟨mem_univ _,le_rfl⟩
  have hdis : Disjoint (cycle r) ({u,w} : Finset (Fin (k+1))) := by
    refine disjoint_left.mpr fun i h₁ h₂ => ?_
    have hri := (mem_filter.mp h₁).2
    simp only [mem_insert,mem_singleton] at h₂
    rcases h₂ with rfl|rfl <;> omega
  have hb' (i) (hi : i ∈ ({u,w} : Finset (Fin (k+1)))) (hne : i ≠ w) :
      D.π i ∈ ({u,w} : Finset (Fin (k+1))) := by
    have hiu := (mem_insert.mp hi).resolve_right (fun h => hne (mem_singleton.mp h))
    subst i
    rw [huπ hne]; simp
  have hf' : D.FwdBd u C := fun x => (hf u hu x).trans
    (mul_le_of_le_one_right hc₀ (dneg_le_one hL (mul_nonneg hγ.le (hm _))))
  have he := h101_shape (Cpc := C^(k+2) * P) (Csf := C^(k+2)) (Csg := C * C)
    (Clg := C * P) (Cext := C) (Cq7 := (C^(k+2))^2 * (Q + C * P)) (Cb := C) (Cuw := P)
    hγ hδ hδ1 hS hSγ hK hL hc (by positivity) (by positivity) (by positivity)
    (by positivity) hc₀ (by positivity) hc₀ hP D hD ℓ₀ (T := univ)
    (fun _ _ => mem_univ _) (step_closed D r hπ) (subset_univ _)
    (fun i _ => step_periodic D r hπ i) hr (subset_univ _) hdis (by simp : w ∈ ({u,w} : Finset _))
    hwπ hb' m hm _ t Z rfl ht hZ (fun i => i = u) (fun _ => True) (fun _ _ => False)
    ⟨u, by simp,rfl⟩ True.intro
    (fun i => C * dneg L (γ * m i))
    (fun i hi => hf i (lt_of_not_ge fun ge => (mem_sdiff.mp hi).2
      (mem_filter.mpr ⟨mem_univ _,ge⟩))) (fun _ _ => le_rfl)
    hL1 hSF pref piv p hp (fun b => C * G b) (fun b => mul_nonneg hc₀ (hn b))
    (fun y => (branch_last hD ℓ₀ (ne_of_lt hw) hwπ huπ hc hf' y).trans
      (mul_le_mul_of_nonneg_left (hdom y) hc₀))
    (fun b => mul_le_mul_of_nonneg_left (hsup b) hc₀)
    (by
      simp_rw [mul_left_comm (dneg L t) C]
      rw [← mul_sum,mul_assoc C P]
      exact mul_le_mul_of_nonneg_left havg hc₀)
    hext (by rw [add_sum_erase _ _ hr]; exact hG7) hb (fun i _ hi => huw i hi)
    (fun _ he _ => h9 he.symm) (fun h => h.elim)
  rw [card_univ, Fintype.card_fin, show γ * δ / (2*S) / 3 = γ * δ / (6*S) by
      have hs : 0 < S := zero_lt_one.trans_le hS; field_simp; ring] at he
  exact he.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (charge101 k hC hP hQ) (Real.exp_pos _).le) hZ)
    (dneg_pos _ _).le)

end CritFPTAS.CA1V2J.P16.P16K3.ArrowForest
end
