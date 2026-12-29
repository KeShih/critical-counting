import CritFPTAS.CA1V2_P16K3_TrimSplit

/-! The cost of many arrow components and of wall anchors is measured
in first power. A single component without walls uses the time load
already needed for the collision discount. -/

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


def count (γ : CanonComp d t) : ℝ := γ.card

theorem count_le (Γ : Finset (CanonComp d t)) :
    ((trimTargets Γ).card : ℝ) ≤ ∑ γ ∈ Γ with main γ, count γ := by
  have ht : (trimTargets Γ).card ≤ ∑ γ ∈ Γ with main γ, γ.card :=
    card_biUnion_le.trans (sum_le_sum fun γ _ => card_image_le)
  unfold count
  exact_mod_cast ht

def atTime (L : Plan d) (S : Finset (CanonComp d t)) (W : CanonComp d t → ℝ) (i : Fin (t+1)) :=
  ∑ γ ∈ S with i ∈ time L γ, W γ

local notation "D₂" => (D₁ count)
local notation "J₀" => (fun γ : Γ₀ => main γ ∧ N₀ γ)

theorem mark_sq (S : Finset Γ₀) (hS : S ⊆ C₀)
    (F W : Γ₀ → ℝ) (hF : ∀ γ, 0 ≤ F γ)
    (hW : ∀ γ, 4^(m₀ γ).card * F γ ≤ W γ) :
    ∑ j, NormCX.Budget.marked m₀ F S j ^ 2 ≤ ∑ i, atTime L₀ S W i ^ 2 := by
  let f : Fin x.t → T₀ := fun j => j.rev.castSucc
  have hi : Function.Injective f := by
    intro i k hik
    have he : i.rev = k.rev := Fin.castSucc_injective _ hik
    simpa only [Fin.rev_rev] using congrArg Fin.rev he
  have hsub : univ.image f ⊆ univ := subset_univ _
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (f := fun i => atTime L₀ S W i ^ 2)
    hsub (fun _ _ _ => sq_nonneg _))
  rw [sum_image hi.injOn]
  refine sum_le_sum fun j _ => pow_le_pow_left₀ (NormCX.Budget.marked_nn m₀ F S hF j) ?_ 2
  rw [atTime,sum_filter]
  refine sum_le_sum fun γ hγ => ?_
  split
  · next hj =>
      rw [if_pos (mark_time hd Q ε h p x w η γ (hS hγ) j hj)]
      have hp : (2:ℝ)^((m₀ γ).card - 1) ≤ 4^(m₀ γ).card :=
        (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (Nat.sub_le _ _)).trans
          (pow_le_pow_left₀ (by norm_num) (by norm_num) _)
      exact (mul_le_mul_of_nonneg_right hp (hF γ)).trans (hW γ)
  · exact ite_nonneg ((mul_nonneg (by positivity) (hF γ)).trans (hW γ)) le_rfl

section
variable {α : Type} [DecidableEq α]

theorem split_sum (C S : Finset α) (hS : S ⊆ C) (R : α → Prop) [DecidablePred R]
    (F W : α → ℝ) (hW : ∀ i, 0 ≤ W i)
    (h : ∀ i, R i → F i ≤ W i) :
    ∑ i ∈ C with R i, F i ≤
      (∑ i ∈ C \ S with R i, F i) + ∑ i ∈ S, W i := by
  simp only [sum_filter]
  rw [← sum_sdiff hS (f := fun i => if R i then F i else 0)]
  exact add_le_add le_rfl (sum_le_sum fun i _ => by split <;> [exact h _ ‹_›; exact hW _])

end

theorem first_le (S : Finset Γ₀) (hS : S ⊆ C₀)
    (F W V : Γ₀ → ℝ) (hV : ∀ γ, 0 ≤ V γ)
    (hw : ∀ γ, F γ ≤ W γ) (hv : ∀ γ, F γ ≤ V γ)
    (hz : ∀ γ, ¬ main γ → F γ = 0) :
    firstMass N₀ F C₀ ≤ (∑ γ ∈ C₀ \ S with J₀ γ, W γ) + ∑ γ ∈ S, V γ := by
  refine (@split_sum _ _ C₀ S hS N₀ (fun _ => Classical.propDecidable _) F V hV (fun i _ => hv i)).trans (add_le_add ?_ le_rfl)
  simp only [sum_filter]
  refine sum_le_sum fun γ _ => ?_
  by_cases hm : main γ
  · simp only [hm,true_and]
    split
    · exact hw γ
    · exact le_rfl
  · simp [hm,hz γ hm]

def premium (γ : Γ₀) : ℝ :=
  4^(m₀ γ).card * F₁ (B₀ count) γ

local notation "X₀" => (premium hd Q ε h p x w η a v H)

theorem net_le (K : T₀ → ℝ) (hK : ∀ i, 0 ≤ K i)
    (W : Γ₀ → ℝ) (hW : ∀ γ, X₀ γ ≤ W γ) (γ : Γ₀) :
    0 ≤ D₂ K γ ∧ 4^(m₀ γ).card * D₂ K γ ≤ discount L₀ K W γ ∧
      4^(m₀ γ).card * D₂ K γ ≤ W γ := by
  have h0 := weighted_nn hd ε h x w _ (discount_nonneg L₀ K (B₀ count) (fun _ => boosted_nn ..)) γ
  have h1 : 4^(m₀ γ).card * D₂ K γ ≤ discount L₀ K W γ := by
    simp only [discount, weighted]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (hW γ) (Real.exp_pos _).le)
    unfold premium weighted
    ring
  have h2 : ∀ γ, 0 ≤ W γ := fun γ =>
    (mul_nonneg (by positivity) (weighted_nn hd ε h x w (B₀ count) (fun _ => boosted_nn ..) γ)).trans (hW γ)
  exact ⟨h0,h1,h1.trans (discount_le L₀ K W hK h2 γ)⟩

theorem net_split (K : T₀ → ℝ) (hK : ∀ i, 0 ≤ K i)
    (S : Finset Γ₀) (hS : S ⊆ C₀)
    (W : Γ₀ → ℝ) (hp : ∀ γ, X₀ γ ≤ W γ)
    (hT : (∑ i, K i) + (∑ γ ∈ S, discount L₀ K W γ) ≤ b₀ / 64)
    (hc : (∑ γ ∈ C₀ \ S with J₀ γ, W γ) ≤ b₀ / 8)
    (hm : (∑ i, atTime L₀ (C₀ \ S) W i ^ 2) ≤ b₀ / 2) :
    4 * firstMass N₀ (D₂ K) C₀ +
      (∑ j, NormCX.Budget.marked m₀ (D₂ K) (C₀ \ S) j ^ 2) +
      2 * (∑ γ ∈ S, 4 ^ (m₀ γ).card * D₂ K γ) ≤
      11 * b₀ / 8 + 2 * Real.log (D0.base0 hd ε h) := by
  have he := net_le hd Q ε h p x w η a v H K hK W hp
  have hf (γ) : D₂ K γ ≤ 4^(m₀ γ).card * D₂ K γ :=
    le_mul_of_one_le_left (he γ).1 (one_le_pow₀ (by norm_num))
  have hn (γ) : 0 ≤ discount L₀ K W γ := (he γ).1.trans ((hf γ).trans (he γ).2.1)
  have hfirst := first_le hd Q ε h p x w η S hS (D₂ K) W _ hn
    (fun γ => (hf γ).trans (he γ).2.2) (fun γ => (hf γ).trans (he γ).2.1)
    (fun γ hh => by simp [weighted,discount,boosted,retained,hh])
  have hmark := (mark_sq hd Q ε h p x w η _ (sdiff_subset : C₀ \ S ⊆ C₀) (D₂ K) W
    (fun γ => (he γ).1) (fun γ => (he γ).2.2)).trans hm
  have hc' : (∑ γ ∈ S, 4 ^ (m₀ γ).card * D₂ K γ) ≤ ∑ γ ∈ S, discount L₀ K W γ :=
    sum_le_sum fun γ _ => (he γ).2.1
  have hl := Real.log_nonneg (D0.base0_ge hd ε h)
  have h0 := sum_nonneg (s := univ) fun i _ => hK i
  have h1 := sum_nonneg (s := S) fun γ _ => hn γ
  linarith only [hfirst,hmark,hc',hc,hT,h0,h1,hl]

/-- S contains the families with several arrow components or a wall.
Only the omitted single arrow components require a distinguished reader. -/
theorem required_of_levels (hx : OK (L₀).K ε p x) (ht : 1 ≤ x.t) (hw : x.P.live w)
    (hη : η.1 ∈ indepSets x.P.G x.P.S) (hH : ∀ i, 0 ≤ H i)
    (hv : v ∈ InterpLog.tube (L₀).K.rv)
    (hs : (∑ i, H i) ≤ b₀ / 64)
    (K : T₀ → ℝ) (hK : ∀ i, 0 ≤ K i)
    (S : Finset Γ₀) (hS : S ⊆ C₀)
    (W : Γ₀ → ℝ) (hp : ∀ γ, X₀ γ ≤ W γ)
    (ho : ∀ (G : Finset M₀) γ, ¬ main γ → P₀ v H G γ ≤ W γ)
    (hT : (∑ i, K i) + (∑ γ ∈ S, discount L₀ K W γ) ≤ b₀ / 64)
    (hc : (∑ γ ∈ C₀ \ S with J₀ γ, W γ) ≤ b₀ / 8)
    (hm : (∑ i, atTime L₀ (C₀ \ S) W i ^ 2) ≤ b₀ / 2)
    (hdark : ∀ r : R₀, let G := trimTargets (F₀ r (f₀ r))
      (∑ γ ∈ C₀ \ S with ¬ main γ, P₀ v H G γ) ≤ b₀ / 64 + G.card)
    (u : U3) (hu : ∀ j, ‖u j‖ ≤ r₀) (z : ℂ) (hz : ‖z‖ ≤ Real.exp r₀)
    (θ : Fin x.t → Fin m) :
    Required hd Q ε h p x eu₀ u z v w η a θ := by
  let Y := ∑ γ ∈ S, discount L₀ K W γ
  have hn (γ) : 0 ≤ discount L₀ K W γ := by
    have he := net_le hd Q ε h p x w η a v H K hK W hp γ
    exact (mul_nonneg (by positivity) he.1).trans he.2.1
  have hy : 0 ≤ Y := sum_nonneg fun γ _ => hn γ
  refine required_of_split hd Q ε h p x w η a v H hx ht hw hη hH hv count (b₀ / 64 + Y)
    K hK ?_ (add_nonneg ((sum_nonneg fun i _ => hH i).trans hs) hy) ?_ S hS
    (net_split hd Q ε h p x w η a v H K hK S hS W hp hT hc hm) u hu z hz θ
  · intro r Γ
    let G := trimTargets Γ
    let P := P₀ v H G
    refine (split_sum C₀ S hS (fun γ => ¬ main γ) (discount L₀ K P) _ hn
      (fun γ hγ => mul_le_mul_of_nonneg_left (ho G γ hγ) (Real.exp_pos _).le)).trans ?_
    rw [add_right_comm (b₀ / 64)]
    refine add_le_add ?_ le_rfl
    refine le_trans ?_ ((hdark r).trans (add_le_add le_rfl (count_le Γ)))
    exact sum_le_sum fun γ _ => discount_le L₀ K P hK (fun _ => selfPaid_nn ..) γ
  · unfold Y
    linarith only [hT,hs]

end CritFPTAS.CA1V2J.P16.P16K3.Principal.Mixed.Trim
end
