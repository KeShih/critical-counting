import CritFPTAS.CA1V2_P16K3_TrimCharge
import CritFPTAS.CA1V2_P16K3_TrimFiber

/-! Sum the discarded blocks before applying the paired-class inequality. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.Principal.Mixed.Trim
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SCProb Predict P16 P16K
open altAgy altAgy.W2
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d) (w : Word d x.t)
  (η : D6.Sample (plan hd Q ε h) p x)
local notation "L₀" => (plan hd Q ε h)
local notation "δ₀" => (δK hd ε h)
local notation "Γ₀" => (CanonComp d x.t)
local notation "P₀" => (PlacedReq hd Q ε h p x w)
local notation "V₀" => (reqCompVal hd Q ε h p x w η)
local notation "C₀" => (allReqComps hd Q ε h p x w η)
local notation "F₀" => (mkComp hd Q ε h p x w)

attribute [local irreducible] reqClass' allReqComps validChoices reqCompCount reqCompVal liftToIdx siteCls

theorem lift_filter (Γ : Finset Γ₀) :
    liftToIdx hd Q ε h p x w η (Γ.filter main) =
      cut hd Q ε h p x w η (liftToIdx hd Q ε h p x w η Γ) := by
  ext j
  simp only [cut, mem_filter, mem_liftToIdx_iff]

theorem dominates_of_sum
    (u : U3) (z v : ℂ) (a : D7.Cover (plan hd Q ε h) p x) (θ : Fin x.t → Fin m)
    (hx : OK (L₀).K ε p x)
    (f : ∀ r : P₀, ChoiceMap hd Q ε h p x w r)
    (hf : ∀ r : P₀, f r ∈ validChoices hd Q ε h p x w η r)
    (V : Finset Γ₀ → Γ₀ → ℝ) (hV : ∀ B γ, 0 ≤ V B γ)
    (W : Γ₀ → ℝ) (hW : ∀ γ, 0 ≤ W γ)
    (T U : ℝ)
    (hr : ∀ r : P₀, let Γ := F₀ r (f r);
      Real.exp (-T) * (‖rawExact hd Q ε h p x w η a u z v θ r.1.1.2‖ *
       Real.exp (δ₀ * ((footprint' L₀ x r.1.1.2).card : ℝ))) ≤
         ∏ γ ∈ Γ, V (Γ.filter main) γ)
    (he : ∀ r : P₀, let B := (F₀ r (f r)).filter main;
      Real.exp ((∑ γ ∈ C₀ with ¬ main γ, V B γ) - U) * (∏ γ ∈ B, V B γ) ≤
        ∏ γ ∈ B, W γ) :
    Dominates hd Q ε h p x u z v w η a θ (T+U) W := by
  intro D k
  let s := reqClass' hd Q ε h p x w D k
  let F := fun r : P₀ => F₀ r (f r)
  let b := fun r : P₀ => (F r).filter main
  have hi : Set.InjOn F (s : Set P₀) := fun r _ r' _ hrr =>
    congrArg Sigma.fst (mkComp_injective hd Q ε h p x w hx hrr)
  have hs (r : P₀) : b r ⊆ F r := filter_subset ..
  have ha (r : P₀) : F r ⊆ C₀ :=
    mkComp_subset_allReqComps hd Q ε h p x w η r (hf r)
  have hout (r : P₀) : F r \ b r ⊆ (C₀).filter (fun γ => ¬ main γ) := by
    intro γ hγ
    obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hγ
    exact mem_filter.mpr ⟨ha r h₁,fun h => h₂ (mem_filter.mpr ⟨h₁,h⟩)⟩
  let cost := fun r : P₀ => ‖rawExact hd Q ε h p x w η a u z v θ r.1.1.2‖ *
    Real.exp (δ₀ * ((footprint' L₀ x r.1.1.2).card : ℝ))
  refine (group s _ (s.image b) F b hi (fun r _ => hs r) (fun r _ => hout r)
    (fun r h => mem_image_of_mem b h) V hV W hW cost T U (fun r _ => hr r) ?_).trans ?_
  · intro B hB
    obtain ⟨r,_,rfl⟩ := mem_image.mp hB
    exact he r
  have hsub : ∀ B ∈ s.image b, B ⊆ C₀ := by
    intro B hB
    obtain ⟨r,_,rfl⟩ := mem_image.mp hB
    exact (hs r).trans (ha r)
  let j := liftToIdx hd Q ε h p x w η
  have hj : (s.image b).image j ⊆ classes hd Q ε h p x w η D k := by
    intro ρ hρ
    obtain ⟨B,hB,rfl⟩ := mem_image.mp hρ
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hB
    exact mem_image.mpr ⟨_,(mem_siteCls_iff hd Q ε h p x w η D k _).mpr
      ⟨r,hr,f r,hf r,rfl⟩,(lift_filter hd Q ε h p x w η (F r)).symm⟩
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hj
    (f := fun B => ∏ i ∈ B, W (V₀ i)) (fun _ _ _ => prod_nonneg fun i _ => hW _))
  have hin : Set.InjOn j (s.image b : Set (Finset Γ₀)) := by
    intro A hA B hB hab
    have hh := congrArg (fun S : Finset (Fin (reqCompCount hd Q ε h p x w η)) => S.image V₀) hab
    exact (liftToIdx_image_val hd Q ε h p x w η (hsub A hA)).symm.trans
      (hh.trans (liftToIdx_image_val hd Q ε h p x w η (hsub B hB)))
  rw [sum_image hin]
  exact le_of_eq (sum_congr rfl fun B hB =>
    (prod_liftToIdx hd Q ε h p x w η (hsub B hB) W).symm)

end CritFPTAS.CA1V2J.P16.P16K3.Principal.Mixed.Trim
