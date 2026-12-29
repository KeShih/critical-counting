import CritFPTAS.CA1V2_P16K3_ArrowSpine
import CritFPTAS.CA1V2_P16K3_G5

/-! The G5 estimate on the ordered shape of a marked orbit.
A cycle at the mark uses G7 directly. For a proper incoming path the
indices before the first repeated position are the propagation chain. -/

noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.ArrowForest
open Finset CritFPTAS.SCGen CritFPTAS.SCGeom
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
variable {k : ℕ} {Λ J : Type*} [Fintype Λ] [DecidableEq Λ] [Fintype J] [DecidableEq J]

def cycle (r : Fin (k+1)) := univ.filter (fun i => r ≤ i)

omit [Fintype Λ] [DecidableEq Λ] in
theorem step_closed (D : Diagram (Fin (k+1)) Λ) (r : Fin (k+1)) (hπ : D.π = step r) :
    D.Closed (cycle r) := by
  intro i hi
  have hh := (mem_filter.mp hi).2
  rw [hπ]
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  unfold step
  split <;> simp only [Fin.le_def] <;> omega

omit [Fintype Λ] [DecidableEq Λ] in
theorem step_periodic (D : Diagram (Fin (k+1)) Λ) (r : Fin (k+1)) (hπ : D.π = step r)
    (i : Fin (k+1)) (hi : D.Periodic i) : i ∈ cycle r := by
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  by_contra hh
  have hj : ∀ j, i ≤ j → i < D.π j := by
    intro j hij
    rw [hπ]
    unfold step
    split <;> simp only [Fin.lt_def] <;> omega
  have ht (n : ℕ) : i < D.π^[n+1] i := by
    induction n with
    | zero => exact hj i le_rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact hj _ ih.le
  obtain ⟨n,hn,he⟩ := hi
  cases n with
  | zero => omega
  | succ n => exact (ht n).ne he.symm

theorem g5_spine
    {γ c₁ L Cf Cb Cpc Csf Cq7 Cpiv Z : ℝ}
    (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hc₁ : 0 < c₁) (hc₁γ : c₁ ≤ γ / 2) (hL : 0 ≤ L)
    (hCf : 1 ≤ Cf) (hCb : 1 ≤ Cb) (hCpc : 0 ≤ Cpc) (hCsf : 0 ≤ Csf) (hCq7 : 0 ≤ Cq7)
    (hCpiv : 0 ≤ Cpiv) (hZ : 0 ≤ Z)
    (D : Diagram (Fin (k+1)) Λ) (hD : D.Pos) (ℓ₀ : Λ)
    (r : Fin (k+1)) (hπ : D.π = step r) (piv : Λ → J)
    (m t : Fin (k+1) → ℝ) (hm : ∀ i, 0 ≤ m i) (ht : ∀ i < r, 0 ≤ t i)
    (hfwd : ∀ i < r, D.FwdBd i (Cf * dneg L (γ * m i)))
    (hbwd : ∀ i < r, ∀ y, ∑ ℓ, D.A i y ℓ * D.μ (D.π i) ℓ ≤ Cb * dneg L (γ * t i))
    (hL1 : D.massOn ℓ₀ (cycle r) ≤ Cpc * Z)
    (hSF : ∀ ℓ, (D.pin r ℓ).massOn ℓ₀ (cycle r) ≤
      Csf * dneg L (γ / 2 * ∑ i ∈ (cycle r).erase r, m i))
    (hG7 : ∑ j, (∑ ℓ ∈ univ.filter (fun ℓ => piv ℓ = j),
        D.μ r ℓ * (D.pin r ℓ).massOn ℓ₀ (cycle r)) ^ 2 ≤
      Cq7 * dneg L (c₁ * ∑ i ∈ cycle r, m i) * Z)
    (hA1 : ∀ i < r, D.π i = r → ∀ x y, D.A i x y ≤ 1)
    (S : Λ → Finset J)
    (hS : ∀ i < r, D.π i = r → ∀ x y, 0 < D.μ i x → 0 < D.μ r y →
      0 < D.A i x y → piv y ∈ S x)
    (hcard : ∀ i < r, D.π i = r → ∀ x, ((S x).card : ℝ) * dneg L (t i) ≤ Cb)
    (hpiv : ∀ j, ∑ x ∈ univ.filter (fun x => piv x = j), D.μ 0 x ≤ Cpiv) :
    ∑ j, (∑ ℓ ∈ univ.filter (fun ℓ => piv ℓ = j),
        D.μ 0 ℓ * (D.pin 0 ℓ).massOn ℓ₀ univ) ^ 2 ≤
      max 1 Cpiv * ((Cf ^ 2 * Cb) ^ (k+1) * (Csf * Cpc + Cq7) * Z *
        dneg L (γ * c₁ / 2 * ∑ i, m i)) := by
  have hCf0 : 0 ≤ Cf := zero_le_one.trans hCf
  have hCb0 : 0 ≤ Cb := zero_le_one.trans hCb
  have hκ := dneg_pos L (γ * c₁ / 2 * ∑ i, m i)
  by_cases hr : r = 0
  · subst r
    have he : cycle (0 : Fin (k+1)) = univ := by ext i; simp [cycle]
    rw [he] at hG7
    refine hG7.trans ?_
    rw [mul_right_comm]
    refine le_trans ?_ (le_mul_of_one_le_left (by positivity) (le_max_left ..))
    have hC : 1 ≤ (Cf ^ 2 * Cb) ^ (k+1) :=
      one_le_pow₀ (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hCf) hCb)
    refine mul_le_mul (mul_le_mul_of_nonneg_right ?_ hZ)
      (dneg_anti hL ?_) (dneg_pos _ _).le (by positivity)
    · exact (le_add_of_nonneg_left (mul_nonneg hCsf hCpc)).trans
        (le_mul_of_one_le_left (by positivity) hC)
    · exact mul_le_mul_of_nonneg_right (by nlinarith) (sum_nonneg fun i _ => hm i)
  let n := r.val - 1
  have hn : n + 1 = r.val := by
    have h0 : r.val ≠ 0 := fun h => hr (Fin.ext h)
    unfold n; omega
  let u : Fin (n+1) → Fin (k+1) := fun j => ⟨j.val,by omega⟩
  have hu (j) : u j < r := by change j.val < r.val; omega
  have hstep (j : Fin n) : D.π (u j.castSucc) = u j.succ := by
    rw [hπ,step,dif_pos (show (u j.castSucc).val < k by change j.val < k; omega)]
    rfl
  have hlast : D.π (u (Fin.last n)) = r := by
    rw [hπ,step,dif_pos (show (u (Fin.last n)).val < k by change n < k; omega)]
    exact Fin.ext hn
  have hmem : r ∈ cycle r := mem_filter.mpr ⟨mem_univ _,le_rfl⟩
  have hlt (i) (hi : i ∈ univ \ cycle r) : i < r :=
    lt_of_not_ge (fun h => (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨mem_univ _,h⟩))
  have hg := G5.g5_second_chain hγ hγ1 hc₁ hc₁γ hL hCf hCb hCpc hCsf hCq7 hCpiv D hD ℓ₀
    (T := univ) (fun i _ => mem_univ _) (step_closed D r hπ) (subset_univ _)
    (fun i _ => step_periodic D r hπ i) hmem m hm _ _ rfl hZ
    n u (fun i j he => Fin.ext (congrArg (fun z : Fin (k+1) => z.val) he)) (fun _ => mem_univ _)
    (fun j hj => (not_le.mpr (hu j)) (mem_filter.mp hj).2) hstep hlast
    (fun j => t (u j)) (fun j => ht _ (hu j))
    (fun i => Cf * dneg L (γ * m i)) (fun i hi => hfwd _ (hlt i hi))
    (fun _ _ => le_rfl) (fun j => hbwd _ (hu j)) hL1 hSF
    piv (by rw [add_sum_erase _ _ hmem]; exact hG7) (hA1 _ (hu _) hlast) S
    (hS _ (hu _) hlast) (hcard _ (hu _) hlast) piv hpiv
  rw [card_univ,Fintype.card_fin] at hg
  exact hg.trans (mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity))

end CritFPTAS.CA1V2J.P16.P16K3.ArrowForest
