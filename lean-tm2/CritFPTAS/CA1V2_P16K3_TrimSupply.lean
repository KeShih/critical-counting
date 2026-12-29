import CritFPTAS.CA1V2_P16K3_TrimLevels
import CritFPTAS.CA1V2_P16K3_TrimBasis

/-! Reduce the time and log estimates to sums of single arrow components. -/

noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.Principal.Mixed.Trim
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SCProb Predict P16 P16K
open ReqRead altAgy altAgy.W2
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 4096

variable {d m t : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d) (w : Word d x.t)
  (η : D6.Sample (plan hd Q ε h) p x) (a : D7.Cover (plan hd Q ε h) p x)
local notation "L₀" => (plan hd Q ε h)
local notation "δ₀" => (δK hd ε h)
local notation "Γ₀" => (CanonComp d x.t)
local notation "T₀" => (Fin (x.t+1))
local notation "C₀" => (allReqComps hd Q ε h p x w η)
local notation "M₀" => (CanonPart d x.t)
local notation "A₀" => (edgeCap hd Q ε h p x w)
local notation "P₀" => (selfPaid hd Q ε h p x w η a)
local notation "W₀" => (partW hd Q ε h p x w η a)
local notation "r₀" => (D0.tube hd ε h)
local notation "eu₀" => (Stop.jointUnits hd Q ε h p x (shifted_mark hd) (shifted_slope hd))
local notation "b₀" => (KBDTol.χ (D0.tolerance hd ε h) * scoreEOf hd Q ε h p x eu₀ w η a)
local notation "R₀" => (PlacedReq hd Q ε h p x w)
local notation "f₀" => (ReqSelf.loop hd Q ε h p x w η)

attribute [local irreducible] allReqComps validChoices reqCompCount reqCompVal liftToIdx siteCls

variable (v : ℂ) (H : Fin (x.t+1) → ℝ)


open Chosen hiding Dominates Required dominates_discount required_of_log_load
local notation "B₀" => (boosted hd Q ε h p x w η a v H)
local notation "m₀" => (compMarks x w)
local notation "N₀" => (fun γ : Γ₀ => compSingles x w γ = ∅)
local notation "c₀" => (altCore.cperm hd ε h)

local notation "F₁" => (weighted hd ε h x w)
local notation "F₀" => (mkComp hd Q ε h p x w)
local notation "D₁" => (fun (q : Γ₀ → ℝ) (K : T₀ → ℝ) => F₁ (discount L₀ K (B₀ q)))



open P16K2Skeptic.DartCX
local notation "X₀" => (premium hd Q ε h p x w η a v H)

def saturated (γ : Γ₀) : ℝ :=
  if ReqSelf.goodSelf hd Q ε h p x w η γ then
    W2Dom.paid L₀ x (W₀ v H) (fun _ e _ => A₀ e) δ₀ (ReqRead.good hd Q ε h p x w) γ
  else 0

local notation "U₀" => (saturated hd Q ε h p x w η a v H)

theorem saturated_nn (γ : Γ₀) : 0 ≤ U₀ γ := by
  unfold saturated
  split
  · exact W2Dom.paid_nn hd Q ε h x (W₀ v H) (fun _ e _ => A₀ e)
      (fun _ => partW_nn ..) (fun _ _ _ => edgeCap_nn ..) _ _ _
  · exact le_rfl

theorem self_le_saturated (G : Finset M₀) (γ : Γ₀) : P₀ v H G γ ≤ U₀ γ := by
  unfold selfPaid saturated W2Dom.paid
  split_ifs <;> first | contradiction | exact le_rfl | skip
  refine mul_le_mul_of_nonneg_left (W2Dom.comp_mono (fun _ => partW_nn ..)
    (fun _ _ => selfEdge_nn ..) ?_ _) (Real.exp_pos _).le
  intro e t
  unfold selfEdge
  split
  · exact min_le_right _ _
  · exact edgeCap_nn ..

theorem active_good (γ : Γ₀) (hγ : U₀ γ ≠ 0) :
    ReqSelf.goodSelf hd Q ε h p x w η γ ∧ ReqRead.good hd Q ε h p x w γ ∧ γ ∈ C₀ := by
  unfold saturated W2Dom.paid at hγ
  split_ifs at hγ with h₁ h₂ <;> try contradiction
  exact ⟨h₁,h₂,ReqSelf.all hd Q ε h p x w η h₁⟩

theorem premium_zero (γ : Γ₀) (hz : U₀ γ = 0) : X₀ γ = 0 := by
  have hL : retained hd Q ε h p x w η a v H γ = 0 := by
    unfold saturated at hz
    unfold retained
    split
    · rename_i hγ
      rwa [if_pos hγ.2] at hz
    · rfl
  simp [premium,weighted,boosted,hL]

def activeSet := (C₀).filter fun γ => U₀ γ ≠ 0
local notation "V₀" => (activeSet hd Q ε h p x w η a v H)

theorem mem_activeSet (γ : Γ₀) : γ ∈ V₀ ↔ U₀ γ ≠ 0 := by
  refine ⟨fun hγ => (mem_filter.mp hγ).2,fun hγ => ?_⟩
  exact mem_filter.mpr ⟨(active_good hd Q ε h p x w η a v H γ hγ).2.2,hγ⟩

local notation "J₀" => (fun γ : Γ₀ => main γ ∧ N₀ γ)

variable (F : CanonComp d x.t → ℝ) (L : CanonComp d x.t → Prop)
def restricted (γ : Γ₀) : ℝ := if γ ∈ V₀ then F γ else 0

local notation "Y₀" => (restricted hd Q ε h p x w η a v H F)

theorem restricted_bounds
    (hp : ∀ γ ∈ V₀, X₀ γ ≤ F γ)
    (ho : ∀ γ ∈ V₀, ¬ main γ → U₀ γ ≤ F γ) :
    (∀ γ, X₀ γ ≤ Y₀ γ) ∧ (∀ G γ, ¬ main γ → P₀ v H G γ ≤ Y₀ γ) := by
  have hz (γ) (hγ : γ ∉ V₀) : U₀ γ = 0 :=
    not_not.mp (fun hn => hγ ((mem_activeSet hd Q ε h p x w η a v H γ).mpr hn))
  constructor
  · intro γ
    unfold restricted
    split
    · exact hp γ ‹_›
    · exact (premium_zero hd Q ε h p x w η a v H γ (hz γ ‹_›)).le
  · intro G γ hγ
    refine (self_le_saturated hd Q ε h p x w η a v H G γ).trans ?_
    unfold restricted
    split
    · exact ho γ ‹_› hγ
    · exact (hz γ ‹_›).le

local notation "D₀" => (Finset.filter L V₀)
local notation "S₀" => (C₀ \ D₀)

theorem exceptional_sum (K : T₀ → ℝ) :
    ∑ γ ∈ S₀, discount L₀ K Y₀ γ =
      ∑ γ ∈ V₀ with ¬ L γ, discount L₀ K F γ := by
  have hsub : V₀ ⊆ C₀ := filter_subset _ _
  have hs : (V₀).filter (fun γ => ¬ L γ) ⊆ S₀ := by
    intro γ hγ
    obtain ⟨hi,hl⟩ := mem_filter.mp hγ
    exact mem_sdiff.mpr ⟨hsub hi,fun ht => hl (mem_filter.mp ht).2⟩
  rw [← sum_subset hs (f := discount L₀ K Y₀) (by
    intro γ hγ hg
    have he : γ ∉ V₀ := by
      intro hv
      exact hg (mem_filter.mpr ⟨hv, fun hl => (mem_sdiff.mp hγ).2 (mem_filter.mpr ⟨hv,hl⟩)⟩)
    simp [discount,restricted,he])]
  exact sum_congr rfl fun γ hγ => by
    simp only [discount,restricted,if_pos (mem_filter.mp hγ).1]

theorem levels_of_supply (K : T₀ → ℝ) (hK : ∀ i, 0 ≤ K i)
    (hp : ∀ γ ∈ V₀, X₀ γ ≤ F γ)
    (ho : ∀ γ ∈ V₀, ¬ main γ → U₀ γ ≤ F γ)
    (hT : (∑ i, K i) + (∑ γ ∈ V₀ with ¬ L γ, discount L₀ K F γ) ≤ b₀ / 64)
    (hc : (∑ γ ∈ D₀ with J₀ γ, F γ) ≤ b₀ / 8)
    (hm : (∑ i, atTime L₀ (D₀) F i ^ 2) ≤ b₀ / 2)
    (hdark : ∀ r : R₀, let G := trimTargets (F₀ r (f₀ r))
      (∑ γ ∈ D₀ with ¬ main γ, P₀ v H G γ) ≤ b₀ / 64 + G.card) :
    ∃ W : Γ₀ → ℝ, (∀ γ, X₀ γ ≤ W γ) ∧
      (∀ (G : Finset M₀) γ, ¬ main γ → P₀ v H G γ ≤ W γ) ∧
      ∃ S : Finset Γ₀, S ⊆ C₀ ∧
      ∃ K : T₀ → ℝ, (∀ i, 0 ≤ K i) ∧
        (∑ i, K i) + (∑ γ ∈ S, discount L₀ K W γ) ≤ b₀ / 64 ∧
        (∑ γ ∈ C₀ \ S with J₀ γ, W γ) ≤ b₀ / 8 ∧
        (∑ i, atTime L₀ (C₀ \ S) W i ^ 2) ≤ b₀ / 2 ∧
        ∀ r : R₀, let G := trimTargets (F₀ r (f₀ r))
          (∑ γ ∈ C₀ \ S with ¬ main γ, P₀ v H G γ) ≤ b₀ / 64 + G.card := by

  obtain ⟨h₁,h₂⟩ := restricted_bounds hd Q ε h p x w η a v H F hp ho
  have ds : D₀ ⊆ C₀ := (filter_subset _ _).trans (filter_subset _ _)
  have he : C₀ \ S₀ = D₀ := by
    ext γ
    simp only [mem_sdiff]
    exact ⟨fun hγ => by by_contra hv; exact hγ.2 ⟨hγ.1,hv⟩, fun hγ => ⟨ds hγ,fun hh => hh.2 hγ⟩⟩
  refine ⟨Y₀,h₁,h₂,S₀,sdiff_subset,K,hK,?_,?_,?_,?_⟩
  · rwa [exceptional_sum]
  · rw [he]
    refine le_trans (le_of_eq ?_) hc
    exact sum_congr rfl fun γ hγ => if_pos (mem_filter.mp (mem_filter.mp hγ).1).1
  · rw [he]
    refine le_trans (le_of_eq ?_) hm
    refine sum_congr rfl fun i _ => congrArg (fun z : ℝ => z ^ 2) ?_
    exact sum_congr rfl fun γ hγ => if_pos (mem_filter.mp (mem_filter.mp hγ).1).1
  · rwa [he]

end CritFPTAS.CA1V2J.P16.P16K3.Principal.Mixed.Trim
end
