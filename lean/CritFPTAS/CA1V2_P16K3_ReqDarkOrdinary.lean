import CritFPTAS.CA1V2_P16K3_ReqDarkSize
import CritFPTAS.CA1V2_P16K3_ReqRoleBranch
import CritFPTAS.CA1V2_P16K3_ReqRoleMax

/-! A connected non-wall encoding occurs as a block in its own right.
Removing its tilt only decreases the incoming scalar price. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.ReqDark
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words P16 P16K
open altAgy altAgy.W2 Principal.Mixed P16K2Skeptic.DartCX ReqRole
open scoped Classical
set_option autoImplicit false

variable {d t : ℕ} (L : Plan d) (σ : ℝ) (hσ : 0 ≤ σ)
  (A S : Finset (CanonComp d t)) (V : Atom d t → ℝ)
local notation "G₀" => (Cluster.blocks adj (A.image encode))
local notation "D₀" => (verts G₀)
local notation "R₀" => (inbound G₀)
local notation "W₀" => (removeTilt L σ V)
local notation "A₁" => (fun y : Atom d t => σ * (receiverSize y : ℝ))

include hσ in
theorem ordinary_data (hV : ∀ u, 0 ≤ V u) (hload : incoming G₀ V A₁)
    (hS : S ⊆ A.filter solo) :
    (∀ y ∈ D₀, 0 ≤ W₀ y) ∧
    (∀ y, ∑ u ∈ (D₀).filter (fun u => R₀ u y), W₀ u * Real.exp (A₁ u) ≤ A₁ y) ∧
    (∀ γ ∈ S, Cluster.Linked adj (encode γ)) ∧
    (∀ γ ∈ S, encode γ ⊆ D₀) ∧
    (∀ γ ∈ S, ∀ u ∈ encode γ, ∀ y ∈ encode γ, sends u y → ScalarRole u → R₀ u y) ∧
    (∀ y ∈ D₀, A₁ y ≤ σ * (receiverSize y : ℝ)) := by
  have hc (γ) (hγ : γ ∈ S) : Cluster.Linked adj (encode γ) := (mem_filter.mp (hS hγ)).2.1
  have hb (γ) (hγ : γ ∈ S) : encode γ ∈ G₀ :=
    Cluster.member_block adj _ _ (mem_image_of_mem encode (mem_filter.mp (hS hγ)).1) (hc γ hγ)
  refine ⟨fun y _ => removeTilt_nn L σ hV y,?_,hc,?_,?_,fun _ _ => le_rfl⟩
  · intro y
    refine le_trans (sum_le_sum fun u _ => ?_) (hload y)
    exact mul_le_mul_of_nonneg_right (div_le_self (hV u) (Real.one_le_exp (by positivity)))
      (Real.exp_pos _).le
  · intro γ hγ u hu
    exact mem_biUnion.mpr ⟨encode γ,hb γ hγ,hu⟩
  · intro γ hγ u hu y hy hr hs
    exact ⟨hs,hr,encode γ,hb γ hγ,hu,hy⟩

end CritFPTAS.CA1V2J.P16.P16K3.ReqDark
end
