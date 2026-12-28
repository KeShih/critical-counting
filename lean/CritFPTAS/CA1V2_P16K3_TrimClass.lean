import CritFPTAS.CA1V2_P16K3_Chosen

/-!
# Removing purely directional components without retained labels

Every permanent or free label has an owner in the remaining configuration.
Two realizations with the same remaining configuration therefore agree on
the entire ordered list of labels at each free departure.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.Principal.Mixed.Trim
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SCProb Predict P16 P16K
open Classical altAgy altAgy.W2
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096

/-- A retained component contains a non-directional part or a nonempty list of labels. -/
def main {d t : ℕ} (γ : CanonComp d t) : Prop :=
  ∃ nd ∈ γ, nd.1.core.recd.base.tkind ≠ .D ∨ ∃ k : Fin t, W2.partKeep nd.1 k ≠ []

variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d) (w : Word d x.t)
  (η : D6.Sample (plan hd Q ε h) p x)
local notation "L₀" => (plan hd Q ε h)
local notation "Ω₀" => (Fin (reqCompCount hd Q ε h p x w η))
local notation "V₀" => (reqCompVal hd Q ε h p x w η)

attribute [local irreducible] reqClass' allReqComps validChoices reqCompCount reqCompVal liftToIdx siteCls

def cut (ρ : Finset Ω₀) : Finset Ω₀ :=
  ρ.filter fun j => main (V₀ j)

def classes (D : Witness.Sig (permBare x.P w)) (k : Copies.Key d x.t) :
    Finset (Finset Ω₀) :=
  (siteCls hd Q ε h p x w η D k).image (cut hd Q ε h p x w η)

local notation "C₀" => (cut hd Q ε h p x w η)

open private altAgy.W2.siteCls_cls_sep altAgy.W2.siteCls_cls_sig altAgy.W2.siteCls_cls_allows
  from CritFPTAS.CA1V2_P16_alt_agy_SiteGas

private theorem cut_union {α : Type} [DecidableEq α]
    (ρ : Finset Ω₀) (F : CanonComp d x.t → Finset α)
    (hm : ∀ γ, ∀ k ∈ F γ, main γ) :
    (C₀ ρ).biUnion (fun j => F (V₀ j)) = ρ.biUnion (fun j => F (V₀ j)) := by
  ext k
  simp only [mem_biUnion,cut,mem_filter]
  exact ⟨fun ⟨j,hj,hk⟩ => ⟨j,hj.1,hk⟩, fun ⟨j,hj,hk⟩ => ⟨j,⟨hj,hm _ _ hk⟩,hk⟩⟩

private theorem main_of_sig (γ : CanonComp d x.t) (n : ℕ) (hn : n ∈ compSig x w γ) :
    main γ := by
  have hc := (mem_filter.mp hn).2
  by_cases ht : n < x.t
  · rw [dif_pos ht] at hc
    obtain ⟨nd,hnd,hkeep⟩ := hc
    exact ⟨nd,hnd,Or.inr ⟨_,hkeep⟩⟩
  · rw [dif_neg ht] at hc
    exact hc.elim

private theorem main_of_mark (γ : CanonComp d x.t) (k : Fin x.t) (hk : k ∈ compMarks x w γ) :
    main γ := by
  obtain ⟨_,_,nd,hnd,hkeep⟩ := mem_filter.mp hk
  exact ⟨nd,hnd,Or.inr ⟨_,hkeep⟩⟩

theorem classes_cls_sep (hx : OK (L₀).K ε p x)
    (D : Witness.Sig (permBare x.P w)) (k : Copies.Key d x.t)
    {ρ : Finset (Fin (reqCompCount hd Q ε h p x w η))}
    (hρ : ρ ∈ classes hd Q ε h p x w η D k)
    {j₁ j₂ : Fin (reqCompCount hd Q ε h p x w η)} (hj₁ : j₁ ∈ ρ) (hj₂ : j₂ ∈ ρ)
    (hne : j₁ ≠ j₂) :
    Disjoint (compMarks x w (reqCompVal hd Q ε h p x w η j₁))
      (compMarks x w (reqCompVal hd Q ε h p x w η j₂)) ∧
    Disjoint (compSig x w (reqCompVal hd Q ε h p x w η j₁))
      (compSig x w (reqCompVal hd Q ε h p x w η j₂)) := by
  obtain ⟨σ,hσ,rfl⟩ := mem_image.mp hρ
  exact altAgy.W2.siteCls_cls_sep hd Q ε h p x w η hx D k hσ
    (mem_filter.mp hj₁).1 (mem_filter.mp hj₂).1 hne

theorem classes_cls_sig (hx : OK (L₀).K ε p x)
    (D : Witness.Sig (permBare x.P w)) (k : Copies.Key d x.t)
    {ρ : Finset (Fin (reqCompCount hd Q ε h p x w η))}
    (hρ : ρ ∈ classes hd Q ε h p x w η D k) :
    D.val = ρ.biUnion (fun j => compSig x w (reqCompVal hd Q ε h p x w η j)) := by
  obtain ⟨σ,hσ,rfl⟩ := mem_image.mp hρ
  rw [cut_union hd Q ε h p x w η σ (compSig x w) (main_of_sig x w)]
  exact altAgy.W2.siteCls_cls_sig hd Q ε h p x w η hx D k hσ

theorem classes_cls_allows (hx : OK (L₀).K ε p x)
    (D : Witness.Sig (permBare x.P w)) (k : Copies.Key d x.t)
    {ρ : Finset (Fin (reqCompCount hd Q ε h p x w η))}
    (hρ : ρ ∈ classes hd Q ε h p x w η D k) (J : Finset (Fin x.t)) :
    Copies.Allows x.P w k J ↔
      ρ.biUnion (fun j => compSingles x w (reqCompVal hd Q ε h p x w η j)) ⊆ J ∧
      J ⊆ ρ.biUnion (fun j => compMarks x w (reqCompVal hd Q ε h p x w η j)) := by
  obtain ⟨σ,hσ,rfl⟩ := mem_image.mp hρ
  have hm := main_of_mark x w
  rw [cut_union hd Q ε h p x w η σ (compSingles x w)
      (fun γ j hj => hm γ j (compSingles_sub x w γ hj)),
    cut_union hd Q ε h p x w η σ (compMarks x w) hm]
  exact altAgy.W2.siteCls_cls_allows hd Q ε h p x w η hx D k hσ J

local notation "M₀" => (mkComp hd Q ε h p x w)
local notation "U₀" => (mkNode hd Q ε h p x w)
local notation "I₀" => (liftToIdx hd Q ε h p x w η)
local notation "R₀" => (PlacedReq hd Q ε h p x w)
private def ownersKept (r : R₀) (k : Fin x.t) :=
  Copies.keep (ReplayScale.owners L₀ p r.1.1.2 k)
local notation "O₀" => (ownersKept hd Q ε h p x w)

/-- A nonempty label list witnesses that the owner's component was retained.
Every other realization containing this component has the same owner list. -/
private theorem keep_transfer (hx : OK (L₀).K ε p x)
    (r s : R₀) (f : ChoiceMap hd Q ε h p x w r) (g : ChoiceMap hd Q ε h p x w s)
    (hf : f ∈ validChoices hd Q ε h p x w η r)
    (hsub : C₀ (I₀ (M₀ r f)) ⊆ C₀ (I₀ (M₀ s g))) (k : Fin x.t)
    (hne : O₀ r k ≠ []) : O₀ r k = O₀ s k := by
  rcases owners_keep_eq_of_unique_part hd Q ε h p x w hx r.1 k with
    ⟨_,hnil⟩ | ⟨i,hi,he,_⟩
  · exact (hne hnil).elim
  let nd := U₀ r f i
  have hu : nd ∈ (M₀ r f).biUnion id := by
    rw [mkComp_biUnion_eq]
    exact mem_image_of_mem _ (mem_univ i)
  obtain ⟨γ,hγ,hnd⟩ := mem_biUnion.mp hu
  have hmk : main γ := ⟨nd,hnd,Or.inr ⟨k,hi⟩⟩
  obtain ⟨j,hj⟩ := exists_reqCompVal_eq hd Q ε h p x w η
    (mkComp_subset_allReqComps hd Q ε h p x w η r hf hγ)
  have hmem : j ∈ C₀ (I₀ (M₀ r f)) := mem_filter.mpr
    ⟨(mem_liftToIdx_iff hd Q ε h p x w η _ j).mpr (hj.symm ▸ hγ),hj.symm ▸ hmk⟩
  have hγ' : γ ∈ M₀ s g := hj ▸ (mem_liftToIdx_iff hd Q ε h p x w η _ j).mp
    (mem_filter.mp (hsub hmem)).1
  have hv : nd ∈ (M₀ s g).biUnion id := mem_biUnion.mpr ⟨γ,hγ',hnd⟩
  rw [mkComp_biUnion_eq] at hv
  obtain ⟨l,_,hl⟩ := mem_image.mp hv
  have he' : O₀ r k = partKeep (canonPart L₀ p (s.1.1.2.get l)) k :=
    he.trans (congrArg (fun u : CanonNode d x.t => partKeep u.1 k) hl.symm)
  rcases owners_keep_eq_of_unique_part hd Q ε h p x w hx s.1 k with
    ⟨hall,_⟩ | ⟨l',_,heq,hoth⟩
  · exact (hne (he'.trans (hall l))).elim
  · by_cases hll : l = l'
    · subst l'
      exact he'.trans heq.symm
    · exact (hne (he'.trans (hoth l hll))).elim

theorem classes_cls_key (hx : OK (L₀).K ε p x)
    (D : Witness.Sig (permBare x.P w)) (k k' : Copies.Key d x.t)
    {ρ : Finset (Fin (reqCompCount hd Q ε h p x w η))}
    (hρ : ρ ∈ classes hd Q ε h p x w η D k)
    (hρ' : ρ ∈ classes hd Q ε h p x w η D k') : k = k' := by
  obtain ⟨ρ₁,hρ₁,h1⟩ := mem_image.mp hρ
  obtain ⟨ρ₂,hρ₂,h2⟩ := mem_image.mp hρ'
  obtain ⟨r,hr,f,hf,rfl⟩ := (mem_siteCls_iff hd Q ε h p x w η D k ρ₁).mp hρ₁
  obtain ⟨s,hs,g,hg,rfl⟩ := (mem_siteCls_iff hd Q ε h p x w η D k' ρ₂).mp hρ₂
  have hcut := h1.trans h2.symm
  rw [← ((mem_reqClass'_iff hd Q ε h p x w D k r).mp hr).2,
    ← ((mem_reqClass'_iff hd Q ε h p x w D k' s).mp hs).2]
  funext j
  unfold Copies.key
  split
  · rfl
  · by_cases h₁ : O₀ r (Fin.rev j) = []
    · by_cases h₂ : O₀ s (Fin.rev j) = []
      · exact h₁.trans h₂.symm
      · exact (keep_transfer hd Q ε h p x w η hx s r g f hg hcut.symm.subset _ h₂).symm
    · exact keep_transfer hd Q ε h p x w η hx r s f g hf hcut.subset _ h₁

end CritFPTAS.CA1V2J.P16.P16K3.Principal.Mixed.Trim
end
