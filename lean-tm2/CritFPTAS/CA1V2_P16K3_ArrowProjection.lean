import CritFPTAS.CA1V2_P16K3_ArrowSpine

/-!
# Prices of projected labelled spines

Use only labels that occur. For each fixed label vector the menu of a
coordinate is the image of the whole fibre at that coordinate. Thus the
next label, the marked site and all simultaneous constraints are still
fixed when the single-record estimate is applied.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.ArrowForest
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 500000
variable {ι α β : Type*} [DecidableEq α] [DecidableEq β]

def slot (S : Finset (ι → α)) (label : (ι → α) → β) (b : β) (i : ι) : Finset α :=
  (S.filter (fun u => label u = b)).image fun u => u i

variable [Fintype ι]

theorem project_sum (S : Finset (ι → α)) (label : (ι → α) → β)
    (f : (ι → α) → ℝ) (c : β → ℝ) (W : β → ι → α → ℝ) (A : β → ι → ℝ)
    (hc : ∀ b ∈ S.image label, 0 ≤ c b)
    (hW : ∀ b ∈ S.image label, ∀ i, ∀ x ∈ slot S label b i, 0 ≤ W b i x)
    (hf : ∀ u ∈ S, f u ≤ c (label u) * ∏ i, W (label u) i (u i))
    (hA : ∀ b ∈ S.image label, ∀ i, ∑ x ∈ slot S label b i, W b i x ≤ A b i) :
    ∑ u ∈ S, f u ≤ ∑ b ∈ S.image label, c b * ∏ i, A b i := by
  have hmap : ∀ u ∈ S, label u ∈ S.image label := fun _ hu => mem_image_of_mem _ hu
  rw [← sum_fiberwise_of_maps_to (g := label) hmap]
  refine sum_le_sum fun b hb => ?_
  let T := S.filter fun u => label u = b
  have ht : T ⊆ Fintype.piFinset (slot S label b) := by
    intro u hu
    exact Fintype.mem_piFinset.mpr fun i => mem_image_of_mem (fun z => z i) hu
  have h (u : ι → α) (hu : u ∈ T) : f u ≤ c b * ∏ i, W b i (u i) := by
    simpa only [(mem_filter.mp hu).2] using hf u (mem_filter.mp hu).1
  refine (sum_le_sum h).trans ?_
  rw [← mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (hc b hb)
  refine le_trans ?_ (prod_le_prod₀ (fun i _ => sum_nonneg (hW b hb i))
    (fun i _ => hA b hb i))
  rw [prod_univ_sum (slot S label b) (W b)]
  exact sum_le_sum_of_subset_of_nonneg ht fun u hu _ =>
    prod_nonneg fun i _ => hW b hb i _ (Fintype.mem_piFinset.mp hu i)

end CritFPTAS.CA1V2J.P16.P16K3.ArrowForest
