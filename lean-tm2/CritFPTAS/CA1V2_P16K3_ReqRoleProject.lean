import CritFPTAS.CA1V2_P16K3_ArrowDiagram

/-! # Projecting finite families of labels onto a diagram

The zeroth label can be restricted either to one pivot class or to a
single value. For a single value the change of measure is exact even
when the original atom has mass zero.
-/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.ReqRole.Fibre

open Finset CritFPTAS.SCGen ArrowForest
set_option autoImplicit false

variable {k t : ℕ} {Λ : Type} [Fintype Λ] [DecidableEq Λ]

theorem labels_all (J : Diagram (Fin (k+1)) Λ) (hJ : J.Pos) (ℓ₀ : Λ)
    (S : Finset (Fin (k+1) → Λ)) :
    ∑ ℓ ∈ S, cost J ℓ ≤ J.massOn ℓ₀ univ := by
  change (∑ ℓ ∈ S, cost J ℓ) ≤
    ∑ ℓ ∈ Diagram.labelsOn ℓ₀ (univ : Finset (Fin (k+1))), cost J ℓ
  refine sum_le_sum_of_subset_of_nonneg ?_ ?_
  · intro ℓ _
    exact mem_labelsOn.mpr fun i hi => (hi (mem_univ i)).elim
  · exact fun _ _ _ => prod_nonneg fun i _ => mul_nonneg (hJ.1 i _) (hJ.2 i _ _)

theorem labels_group (J : Diagram (Fin (k+1)) Λ) (hJ : J.Pos) (ℓ₀ : Λ)
    (S : Finset (Fin (k+1) → Λ)) (p : Λ → Fin t) (j : Fin t)
    (hj : ∀ ℓ ∈ S, p (ℓ 0) = j) :
    ∑ ℓ ∈ S, cost J ℓ ≤
      ∑ z ∈ univ.filter (fun z => p z = j), J.μ 0 z * (J.pin 0 z).massOn ℓ₀ univ := by
  rw [← grouped_mass J ℓ₀ 0 p j]
  exact sum_le_sum_of_subset_of_nonneg (fun ℓ hℓ => mem_filter.mpr ⟨mem_univ _,hj ℓ hℓ⟩)
    (fun _ _ _ => prod_nonneg fun i _ => mul_nonneg (hJ.1 i _) (hJ.2 i _ _))

theorem labels_pin (J : Diagram (Fin (k+1)) Λ) (hJ : J.Pos) (ℓ₀ : Λ)
    (S : Finset (Fin (k+1) → Λ)) (z : Λ) :
    ∑ ℓ ∈ S, cost (J.pin 0 z) ℓ ≤ (J.pin 0 z).massOn ℓ₀ univ := by
  refine labels_all (J.pin 0 z) ⟨?_,hJ.2⟩ ℓ₀ S
  intro i x
  change 0 ≤ Function.update J.μ 0 (Pi.single z (1 : ℝ)) i x
  by_cases hi : i = 0
  · rw [hi,Function.update_self,Pi.single_apply]
    split_ifs <;> norm_num
  · rw [Function.update_of_ne hi]
    exact hJ.1 i x

omit [Fintype Λ] in
theorem labels_pin_eq (J : Diagram (Fin (k+1)) Λ) (S : Finset (Fin (k+1) → Λ))
    (z : Λ) (hz : ∀ ℓ ∈ S, ℓ 0 = z) :
    ∑ ℓ ∈ S, cost J ℓ = J.μ 0 z * ∑ ℓ ∈ S, cost (J.pin 0 z) ℓ := by
  rw [mul_sum]
  refine sum_congr rfl fun ℓ hℓ => ?_
  rw [cost_pin,if_pos (hz ℓ hℓ)]

/-- Distinct external indices with nonempty label sets give distinct pivot
classes. Empty sets contribute zero, including when there are no pivots. -/
theorem labels_shift_sq (J : Diagram (Fin (k+1)) Λ) (hJ : J.Pos) (ℓ₀ : Λ)
    {X : Type*} [Fintype X] (S : X → Finset (Fin (k+1) → Λ))
    (p : Λ → Fin t) (e : Fin t ↪ ℕ) (u : X ↪ ℕ)
    (h : ∀ j, ∀ ℓ ∈ S j, e (p (ℓ 0)) = u j) :
    ∑ j, (∑ ℓ ∈ S j, cost J ℓ)^2 ≤
      ∑ j, (∑ z ∈ univ.filter (fun z => p z = j), J.μ 0 z * (J.pin 0 z).massOn ℓ₀ univ)^2 := by
  classical
  let B := univ.filter fun j => (S j).Nonempty
  let M := fun i => ∑ z ∈ univ.filter (fun z => p z = i),
    J.μ 0 z * (J.pin 0 z).massOn ℓ₀ univ
  have pick : ∀ j, ∃ i, j ∈ B → e i = u j := by
    intro j
    by_cases hj : j ∈ B
    · obtain ⟨ℓ,hℓ⟩ := (mem_filter.mp hj).2
      exact ⟨p (ℓ 0),fun _ => h j ℓ hℓ⟩
    · exact ⟨p ℓ₀,fun hj' => (hj hj').elim⟩
  choose f hf using pick
  have hinj : Set.InjOn f (↑B : Set X) := by
    intro j hj l hl he
    exact u.injective ((hf j hj).symm.trans ((congrArg e he).trans (hf l hl)))
  calc
    _ = ∑ j ∈ B, (∑ ℓ ∈ S j, cost J ℓ)^2 := by
      symm
      refine sum_subset (subset_univ _) ?_
      intro j hj hn
      have hz : S j = ∅ := not_nonempty_iff_eq_empty.mp
        (fun hne => hn (mem_filter.mpr ⟨hj,hne⟩))
      simp [hz]
    _ ≤ ∑ i ∈ B.image f, M i ^ 2 := by
      rw [sum_image hinj]
      refine sum_le_sum fun j hj => pow_le_pow_left₀ ?_ ?_ 2
      · exact sum_nonneg fun _ _ => prod_nonneg fun i _ =>
          mul_nonneg (hJ.1 i _) (hJ.2 i _ _)
      · exact labels_group J hJ ℓ₀ (S j) p (f j) fun ℓ hℓ =>
          e.injective ((h j ℓ hℓ).trans (hf j hj).symm)
    _ ≤ ∑ i, M i ^ 2 :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)


end CritFPTAS.CA1V2J.P16.P16K3.ReqRole.Fibre
end
