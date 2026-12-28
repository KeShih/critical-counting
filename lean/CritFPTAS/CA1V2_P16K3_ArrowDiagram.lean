import CritFPTAS.CA1V2_P16K3_ArrowProjection
import CritFPTAS.SCGenADLDefs

/-!
# From a labelled spine to an arrow diagram

The labels retain the pivot of the marked vertex. At each coordinate the
local slot may see both its own label and the receiver label. Once every
slot has been priced, summing over the full diagram gives exactly the
pivot-grouped pinned mass appearing in G5.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.ArrowForest
open Finset CritFPTAS.SCGen
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 650000
variable {ι Λ α J : Type*} [Fintype ι] [DecidableEq ι] [Fintype Λ] [DecidableEq Λ]
  [DecidableEq α] [DecidableEq J]

def cost (D : Diagram ι Λ) (ℓ : ι → Λ) :=
  ∏ i, D.μ i (ℓ i) * D.A i (ℓ i) (ℓ (D.π i))

omit [Fintype Λ] in
theorem cost_pin (D : Diagram ι Λ) (v : ι) (x : Λ) (ℓ : ι → Λ) :
    D.μ v x * cost (D.pin v x) ℓ = if ℓ v = x then cost D ℓ else 0 := by
  have h (i : ι) (hi : i ∈ univ.erase v) :
      (D.pin v x).μ i (ℓ i) * (D.pin v x).A i (ℓ i) (ℓ ((D.pin v x).π i)) =
        D.μ i (ℓ i) * D.A i (ℓ i) (ℓ (D.π i)) := by
    simp [Diagram.pin,(mem_erase.mp hi).1]
  unfold cost
  rw [← mul_prod_erase _ _ (mem_univ v),← mul_prod_erase _ _ (mem_univ v),
    prod_congr rfl h]
  by_cases he : ℓ v = x <;> simp [Diagram.pin,he,mul_assoc]

theorem grouped_mass (D : Diagram ι Λ) (ℓ₀ : Λ) (v : ι) (piv : Λ → J) (j : J) :
    ∑ ℓ ∈ univ.filter (fun ℓ : ι → Λ => piv (ℓ v) = j), cost D ℓ =
      ∑ x ∈ univ.filter (fun x => piv x = j), D.μ v x * (D.pin v x).massOn ℓ₀ univ := by
  have he : Diagram.labelsOn ℓ₀ (univ : Finset ι) = univ := by
    ext ℓ
    simp [mem_labelsOn]
  have hm (x : Λ) : (D.pin v x).massOn ℓ₀ univ = ∑ ℓ, cost (D.pin v x) ℓ := by
    rw [Diagram.massOn,he]; rfl
  simp_rw [hm,mul_sum,cost_pin]
  rw [sum_comm (s := univ.filter (fun x => piv x = j)),sum_filter]
  refine sum_congr rfl fun ℓ _ => ?_
  simp

theorem project_pivot (D : Diagram ι Λ) (hD : D.Pos) (ℓ₀ : Λ)
    (v : ι) (piv : Λ → J) (j : J)
    (S : Finset (ι → α)) (label : (ι → α) → ι → Λ)
    (f : (ι → α) → ℝ) (ρ : ℝ) (W : (ι → Λ) → ι → α → ℝ)
    (hρ : 0 ≤ ρ)
    (hpiv : ∀ u ∈ S, piv (label u v) = j)
    (hW : ∀ ℓ ∈ S.image label, ∀ i, ∀ x ∈ slot S label ℓ i, 0 ≤ W ℓ i x)
    (hf : ∀ u ∈ S, f u ≤ ρ * ∏ i, W (label u) i (u i))
    (hA : ∀ ℓ ∈ S.image label, ∀ i,
      ∑ x ∈ slot S label ℓ i, W ℓ i x ≤ D.μ i (ℓ i) * D.A i (ℓ i) (ℓ (D.π i))) :
    ∑ u ∈ S, f u ≤ ρ *
      ∑ x ∈ univ.filter (fun x => piv x = j), D.μ v x * (D.pin v x).massOn ℓ₀ univ := by
  refine (project_sum S label f (fun _ => ρ) W
    (fun ℓ i => D.μ i (ℓ i) * D.A i (ℓ i) (ℓ (D.π i)))
    (fun _ _ => hρ) hW hf hA).trans ?_
  rw [← grouped_mass,← mul_sum]
  refine mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg ?_ ?_) hρ
  · intro ℓ hℓ
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hℓ
    exact mem_filter.mpr ⟨mem_univ _,hpiv u hu⟩
  · exact fun _ _ _ => prod_nonneg fun i _ => mul_nonneg (hD.1 i _) (hD.2 i _ _)

end CritFPTAS.CA1V2J.P16.P16K3.ArrowForest
