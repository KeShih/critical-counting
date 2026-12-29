import CritFPTAS.CA1V2_P16K3_TrimBridge
import CritFPTAS.CA1V2_P16K3_ReqSelfPrice

/-! Only retained blocks enter the priority estimate. Omitted blocks
use the actual set of emitters, with the common charge paid once. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.Principal.Mixed.Trim
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SCProb Predict P16 P16K SC.Words
open altAgy altAgy.W2 altAgyR2 ConcreteD ReqRead
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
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
local notation "F₀" => (mkComp hd Q ε h p x w)
attribute [local irreducible] allReqComps validChoices reqCompCount reqCompVal liftToIdx siteCls

variable (v : ℂ) (H : Fin (x.t+1) → ℝ)

def retained (γ : Γ₀) : ℝ :=
  if main γ ∧ ReqSelf.goodSelf hd Q ε h p x w η γ then
    W2Dom.paid L₀ x (W₀ v H) (fun _ e _ => A₀ e) δ₀ (ReqRead.good hd Q ε h p x w) γ
  else 0

local notation "L₁" => (retained hd Q ε h p x w η a v H)

theorem retained_nn (γ : Γ₀) : 0 ≤ L₁ γ := by
  unfold retained
  split
  · exact W2Dom.paid_nn hd Q ε h x (W₀ v H) (fun _ e _ => A₀ e)
      (fun _ => partW_nn ..) (fun _ _ _ => edgeCap_nn ..) _ _ _
  · exact le_rfl

theorem retained_le (G : Finset M₀) (γ : Γ₀) (hm : main γ) :
    P₀ v H G γ ≤ L₁ γ := by
  unfold selfPaid retained W2Dom.paid
  simp only [hm, true_and]
  split_ifs <;> first | contradiction | exact le_rfl | skip
  refine mul_le_mul_of_nonneg_left (W2Dom.comp_mono (fun _ => partW_nn ..)
    (fun _ _ => selfEdge_nn ..) ?_ _) (Real.exp_pos _).le
  intro e t
  unfold selfEdge
  split
  · exact min_le_right _ _
  · exact edgeCap_nn ..

def boosted (q : Γ₀ → ℝ) (γ : Γ₀) := Real.exp (q γ) * L₁ γ
local notation "B₀" => (boosted hd Q ε h p x w η a v H)

theorem boosted_nn (q : Γ₀ → ℝ) (γ : Γ₀) : 0 ≤ B₀ q γ :=
  mul_nonneg (Real.exp_pos _).le (retained_nn ..)

open P16K2 P16K2S P16K.P3acx P16K.V2CX NormCX

/-- Only actual retained lists are used in this inequality. -/
theorem dominates_of_dark (hx : OK (L₀).K ε p x) (ht : 1 ≤ x.t) (hw : x.P.live w)
    (hη : η.1 ∈ indepSets x.P.G x.P.S) (hH : ∀ i, 0 ≤ H i)
    (hv : v ∈ InterpLog.tube (L₀).K.rv)
    (q : Γ₀ → ℝ) (U : ℝ)
    (K : T₀ → ℝ) (hK : ∀ i, 0 ≤ K i)
    (hdark : ∀ r : R₀, let Γ := F₀ r (f₀ r)
      (∑ γ ∈ C₀ with ¬ main γ, Chosen.discount L₀ K (P₀ v H (trimTargets Γ)) γ) ≤
        U + ∑ γ ∈ Γ with main γ, q γ)
    (u : U3) (hu : ∀ j, ‖u j‖ ≤ r₀) (z : ℂ) (hz : ‖z‖ ≤ Real.exp r₀)
    (θ : Fin x.t → Fin m) :
    ∃ T : ℝ, 0 ≤ T ∧ T ≤ b₀ / 64 ∧
      Dominates hd Q ε h p x u z v w η a θ ((∑ i, K i) + ((∑ i, H i) + T) + U)
        (Chosen.discount L₀ K (B₀ q)) := by
  obtain ⟨X,hX,hXS,hprod⟩ := raw_self hd Q ε h p x w η a hx ht hw hη
  refine ⟨∑ i, X i, sum_nonneg fun i _ => hX i, hXS, ?_⟩
  rw [← Finset.sum_add_distrib]
  refine dominates_of_sum hd Q ε h p x w η u z v a θ hx f₀
    (fun r => by unfold validChoices; exact mem_filter.mpr ⟨mem_univ _,ReqSelf.valid hd Q ε h p x w η r⟩)
    (fun B => Chosen.discount L₀ K (P₀ v H (B.biUnion fun γ => γ.image Prod.fst)))
    (fun _ _ => mul_nonneg (Real.exp_pos _).le (selfPaid_nn ..))
    _ (Chosen.discount_nonneg L₀ K (B₀ q) (fun _ => boosted_nn ..)) _ _ ?_ ?_
  · intro r Γ
    rw [neg_add, Real.exp_add, mul_assoc]
    refine (mul_le_mul_of_nonneg_left (hprod H hH v hv u hu z hz θ r) (Real.exp_pos _).le).trans ?_
    exact SitePayment.pay_once Γ (Chosen.time L₀) (P₀ v H (trimTargets Γ))
      (fun _ => selfPaid_nn ..) K hK (Chosen.time_disjoint hd Q ε h p x w r (f₀ r))
  intro r B
  have hh : Chosen.discount L₀ K (B₀ q) =
      fun γ => Real.exp (q γ) * Chosen.discount L₀ K L₁ γ := by
    funext γ
    exact mul_left_comm _ _ _
  rw [hh, Finset.prod_mul_distrib, ← Real.exp_sum]
  refine mul_le_mul (Real.exp_le_exp.mpr (sub_le_iff_le_add'.mpr (hdark r)))
    (prod_le_prod₀ (fun _ _ => mul_nonneg (Real.exp_pos _).le (selfPaid_nn ..))
      (fun γ hγ => mul_le_mul_of_nonneg_left
        (retained_le hd Q ε h p x w η a v H _ γ (mem_filter.mp hγ).2) (Real.exp_pos _).le))
    (prod_nonneg fun _ _ => mul_nonneg (Real.exp_pos _).le (selfPaid_nn ..)) (Real.exp_pos _).le

open P16K2 P16K2S P16K.P3acx P16K.V2CX NormCX
open Chosen hiding Dominates Required dominates_discount required_of_log_load
section Payments
variable (eu : Predict.Units hd Q ε h p x)
variable (u : U3) (z : ℂ) (θ : Fin x.t → Fin m)
local notation "τ₀" => (D0.tolerance hd ε h)
local notation "E₀" => (scoreEOf hd Q ε h p x eu w η a)
local notation "V₀" => (reqCompVal hd Q ε h p x w η)
theorem dominates_discount (T : ℝ) (W : Γ₀ → ℝ) (K : T₀ → ℝ)
    (hW : ∀ γ, 0 ≤ W γ) (hK : ∀ j, 0 ≤ K j)
    (hdm : Dominates hd Q ε h p x u z v w η a θ T W) :
    Dominates hd Q ε h p x u z v w η a θ (T + ∑ j, K j) (discount L₀ K W) := by
  intro D k
  rw [add_comm T _, neg_add, Real.exp_add, mul_assoc]
  refine (mul_le_mul_of_nonneg_left (hdm D k) (Real.exp_pos _).le).trans ?_
  rw [Finset.mul_sum]
  refine sum_le_sum fun ρ hρ => ?_
  unfold classes at hρ
  obtain ⟨σ,hσ,rfl⟩ := mem_image.mp hρ
  obtain ⟨r,_,f,hf,rfl⟩ := (mem_siteCls_iff hd Q ε h p x w η D k _).mp hσ
  let Γ := F₀ r f
  have hs : Γ.filter main ⊆ C₀ :=
    (filter_subset ..).trans (mkComp_subset_allReqComps hd Q ε h p x w η r hf)
  rw [← lift_filter, prod_liftToIdx hd Q ε h p x w η hs W,
    prod_liftToIdx hd Q ε h p x w η hs (discount L₀ K W)]
  refine SitePayment.pay_once _ (time L₀) W hW K hK ?_
  intro γ hγ γ' hγ' hne
  exact time_disjoint hd Q ε h p x w r f (mem_filter.mp hγ).1 (mem_filter.mp hγ').1 hne

theorem required_of_log_load (T : ℝ) (W : CanonComp d x.t → ℝ) (hT : 0 ≤ T)
    (hW : ∀ γ, 0 ≤ W γ) (hdm : Dominates hd Q ε h p x u z v w η a θ T W)
    (b : CanonComp d x.t → Fin (x.t+1))
    (hb : ∀ γ ∈ C₀, compSingles x w γ = ∅ → b γ ∈ time L₀ γ)
    (A : Fin (x.t+1) → ℝ) (M : Fin x.t → ℝ)
    (hA : ∀ i, unmarkedAt hd Q ε h p x w η W b i ≤ A i)
    (hM : ∀ j, markedAt hd Q ε h p x w η W j ≤ M j)
    (hj : 2 * (T + 2 * ∑ i, Real.log (1 + A i)) +
      (∑ j, Real.log (1 + M j ^ 2)) ≤
        3 * ((τ₀).χ * E₀) / 2 + 2 * Real.log (D0.base0 hd ε h)) :
    Required hd Q ε h p x eu u z v w η a θ := by
  let H (i : Fin (x.t+1)) := Real.log (1 + A i)
  have hA0 (i : Fin (x.t+1)) : 0 ≤ A i :=
    (unmarkedAt_nonneg hd Q ε h p x w η W hW b i).trans (hA i)
  have hH (i : Fin (x.t+1)) : 0 ≤ H i :=
    Real.log_nonneg (le_add_of_nonneg_right (hA0 i))
  have hV := discount_nonneg L₀ H W hW
  refine ⟨T + ∑ i, H i, discount L₀ H W, add_nonneg hT (sum_nonneg fun i _ => hH i), hV,
    dominates_discount hd Q ε h p x w η a v u z θ T W H hW hH hdm, ?_⟩
  have he : unmarked hd Q ε h p x w η (discount L₀ H W) ≤ ∑ i, H i := by
    refine (unmarked_discount_le hd Q ε h p x w η W hW b hb H hH).trans ?_
    exact sum_le_sum fun i _ =>
      (mul_le_mul_of_nonneg_left (hA i) (Real.exp_pos _).le).trans (NormCX.leftover (hA0 i))
  have hm : (∑ j, Real.log (1 + markedAt hd Q ε h p x w η (discount L₀ H W) j ^ 2)) ≤
      ∑ j, Real.log (1 + M j ^ 2) := by
    refine sum_le_sum fun j _ => Real.log_le_log
      (add_pos_of_pos_of_nonneg one_pos (sq_nonneg _)) (add_le_add le_rfl
        (pow_le_pow_left₀ (markedAt_nonneg hd Q ε h p x w η _ hV j) ?_ _))
    exact (markedAt_mono hd Q ε h p x w η _ W
      (fun γ _ => discount_le L₀ H W hH hW γ) j).trans (hM j)
  unfold Chosen.Budget
  dsimp only [H] at he hm ⊢
  linarith only [he,hm,hj]

end Payments

/-- Numerical obligations after the actual-target grouping. The same
score pays the two site discounts, the dark sum and the paired loads. -/
theorem required_of_dark (hx : OK (L₀).K ε p x) (ht : 1 ≤ x.t) (hw : x.P.live w)
    (hη : η.1 ∈ indepSets x.P.G x.P.S) (hH : ∀ i, 0 ≤ H i)
    (hv : v ∈ InterpLog.tube (L₀).K.rv)
    (q : Γ₀ → ℝ) (U : ℝ)
    (K : T₀ → ℝ) (hK : ∀ i, 0 ≤ K i)
    (hdark : ∀ r : R₀, let Γ := F₀ r (f₀ r)
      (∑ γ ∈ C₀ with ¬ main γ, discount L₀ K (P₀ v H (trimTargets Γ)) γ) ≤
        U + ∑ γ ∈ Γ with main γ, q γ)
    (hU : 0 ≤ U)
    (hT : (∑ i, H i) + U + (∑ i, K i) ≤ 3 * b₀ / 64)
    (b : Γ₀ → T₀) (hb : ∀ γ ∈ C₀, compSingles x w γ = ∅ → b γ ∈ time L₀ γ)
    (A : T₀ → ℝ) (M : Fin x.t → ℝ)
    (hA : ∀ i, unmarkedAt hd Q ε h p x w η (discount L₀ K (B₀ q)) b i ≤ A i)
    (hM : ∀ j, markedAt hd Q ε h p x w η (discount L₀ K (B₀ q)) j ≤ M j)
    (hAM : 4 * (∑ i, Real.log (1 + A i)) + (∑ j, Real.log (1 + M j ^ 2)) ≤
      11 * b₀ / 8 + 2 * Real.log (D0.base0 hd ε h))
    (u : U3) (hu : ∀ j, ‖u j‖ ≤ r₀) (z : ℂ) (hz : ‖z‖ ≤ Real.exp r₀)
    (θ : Fin x.t → Fin m) :
    Required hd Q ε h p x eu₀ u z v w η a θ := by
  obtain ⟨T,hT₀,hTX,hdm⟩ := dominates_of_dark hd Q ε h p x w η a v H hx ht hw hη hH hv
    q U K hK hdark u hu z hz θ
  have hW : ∀ γ, 0 ≤ B₀ q γ := fun _ => boosted_nn ..
  have hc := add_nonneg (add_nonneg (sum_nonneg (s := univ) fun i _ => hK i)
    (add_nonneg (sum_nonneg (s := univ) fun i _ => hH i) hT₀)) hU
  refine required_of_log_load hd Q ε h p x w η a v eu₀ u z θ _ _ hc
    (discount_nonneg L₀ K (B₀ q) hW) hdm b hb A M hA hM ?_
  linarith only [hT,hTX,hAM]

end CritFPTAS.CA1V2J.P16.P16K3.Principal.Mixed.Trim
