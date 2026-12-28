import CritFPTAS.CA1V2_P16K3_ReqRaw
import CritFPTAS.CA1V2_P16K3_ReqPartPrice
import CritFPTAS.CA1V2_P16K3_OuterInvariant
import CritFPTAS.CA1V2_P16K3_W2Dom
import CritFPTAS.CA1V2_P16K3_Chosen
import CritFPTAS.CA1V2_P16K3_ReqRep

/-! Domination by canonical components with one paid reader edge per active row. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.ReqRead
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SCProb Predict P16 P16K SC.Words
open Classical altAgy altAgy.W2 altAgyR2 ConcreteD
set_option autoImplicit false
set_option maxHeartbeats 1050000
set_option maxRecDepth 4096

variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d) (w : Word d x.t)
  (η : D6.Sample (plan hd Q ε h) p x) (a : D7.Cover (plan hd Q ε h) p x)
local notation "L₀" => (plan hd Q ε h)
local notation "C₀" => (D8.placements L₀ p x w)
local notation "r₀" => (D0.tube hd ε h)
local notation "T₀" => (Fin (x.t+1))
local notation "u₀" => (Stop.jointUnits hd Q ε h p x (shifted_mark hd) (shifted_slope hd))
local notation "E₁" => (scoreEOf hd Q ε h p x u₀ w η a)
local notation "χ₀" => (KBDTol.χ (D0.tolerance hd ε h))
local notation "Y₀" => (Readers.atTail L₀ p x η a (Prod.snd (Prod.snd (Prod.snd (P8.basePoint L₀ p x)))))
local notation "W₀" => (partW hd Q ε h p x w η a)
local notation "E₀" => (edgePrice hd Q ε h p x w)
local notation "δ₀" => (δK hd ε h)
local notation "R₀" => (PlacedReq hd Q ε h p x w)

theorem outer_invariant (hx : OK (L₀).K ε p x) : OuterInvariant hd Q ε h p x w η a := by
  intro c l hc hl I J hI hJ heq
  have he := P16K3.OuterInvariant.part_equiv hd Q ε h p x w hx hc hl hI hJ heq
  unfold partOuter
  rw [he.intrinsic,he.cost,he.replay_eq Y₀ false,he.coverFactor_eq Y₀]

theorem raw_product (hx : OK (L₀).K ε p x) (ht : 1 ≤ x.t) (hw : (x.P.bareRun w).isSome)
    (hη : η.1 ∈ indepSets x.P.G x.P.S) :
    ∃ X : T₀ → ℝ, (∀ i, 0 ≤ X i) ∧ (∑ i, X i ≤ χ₀ * E₁ / 64) ∧
      ∀ H : T₀ → ℝ, (∀ i, 0 ≤ H i) → ∀ v ∈ InterpLog.tube (L₀).K.rv,
      ∀ (u : U3), (∀ j, ‖u j‖ ≤ r₀) → ∀ z : ℂ, ‖z‖ ≤ Real.exp r₀ → ∀ (θ : Fin x.t → Fin m),
      ∀ r : R₀, let c := r.1.1.2
      Real.exp (-(∑ i, (H + X) i)) * ‖rawExact hd Q ε h p x w η a u z v θ c‖ ≤
      ‖if (P7.Matrix.darts x (P7.matrixRows x c)).Nodup then (1 : ℂ) else 0‖ *
      componentRows hd Q ε h p x w η (W₀ v H) c := by
  obtain ⟨X,hX,hXS,hcapped⟩ := raw_capped hd Q ε h p x w η a hx.1 ht hw hη
  refine ⟨X,hX,hXS,?_⟩
  intro H hH v hv u hu z hz θ r c
  by_cases he : rawExact hd Q ε h p x w η a u z v θ c = 0
  · rw [he,norm_zero,mul_zero]
    exact mul_nonneg (norm_nonneg _) (prod_nonneg fun i _ =>
      mul_nonneg (partW_nn ..) (prod_nonneg fun _ _ => edgeRow_nn ..))
  have hc : c ∈ C₀ := by
    obtain ⟨⟨hidx,hsp⟩,hcomp⟩ := (P21.Occurrence.placed_mem L₀ p x w).mp r.1.2
    unfold D8.placements
    refine List.mem_filter.mpr ⟨List.mem_flatMap.mpr
      ⟨P21.Path.replayAt L₀ p x (permanents x.P w) r.1.1.1,
        P21.Slice.final_mem hidx,hsp⟩,decide_eq_true hcomp⟩
  obtain ⟨hnd,hused⟩ := raw_used hd Q ε h p x w η a u z v θ he
  have hi := placed_canon_get_injective hd Q ε h p x w hx r.1
  have ho := outer_invariant hd Q ε h p x w η a hx
  rw [if_pos hnd,norm_one,one_mul,componentRows_eq hd Q ε h p x w η a v H ho hc hi hused]
  exact hcapped H hH v hv u hu z hz θ c hc

def good (γ : CanonComp d x.t) : Prop :=
  ∀ j : Comp hd Q ε h p x w,
    (((C₀).get j.1).map (canonPart L₀ p)).toFinset = γ.image Prod.fst →
    (P7.Matrix.darts x (P7.matrixRows x ((C₀).get j.1))).Nodup

local notation "g₀" => (good hd Q ε h p x w)

theorem good_of_mkComp (hx : OK (L₀).K ε p x) (hw : x.P.live w)
    (r : R₀) (f : ChoiceMap hd Q ε h p x w r) (γ : CanonComp d x.t)
    (hγ : γ ∈ mkComp hd Q ε h p x w r f)
    (hnd : (P7.Matrix.darts x (P7.matrixRows x r.1.1.2)).Nodup) : g₀ γ :=
  fun j hc => ReqRep.darts_of_canon hd Q ε h p x w hx hw r f γ hγ j hc hnd

theorem weight_nn (v : ℂ) (H : T₀ → ℝ) (γ : CanonComp d x.t) :
    0 ≤ W2Dom.paid L₀ x (W₀ v H) E₀ δ₀ g₀ γ :=
  W2Dom.paid_nn hd Q ε h x (W₀ v H) E₀
    (partW_nn hd Q ε h p x w η a v H) (edgePrice_nn hd Q ε h p x w) δ₀ g₀ γ

theorem raw_dominates (hx : OK (L₀).K ε p x) (ht : 1 ≤ x.t) (hw : x.P.live w)
    (hη : η.1 ∈ indepSets x.P.G x.P.S) :
    ∃ X : T₀ → ℝ, (∀ i, 0 ≤ X i) ∧ (∑ i, X i ≤ χ₀ * E₁ / 64) ∧
      ∀ H : T₀ → ℝ, (∀ i, 0 ≤ H i) → ∀ v ∈ InterpLog.tube (L₀).K.rv,
      ∀ (u : U3), (∀ j, ‖u j‖ ≤ r₀) → ∀ z : ℂ, ‖z‖ ≤ Real.exp r₀ → ∀ (θ : Fin x.t → Fin m),
      Principal.Mixed.Chosen.Dominates hd Q ε h p x u z v w η a θ (∑ i, (H + X) i)
        (W2Dom.paid L₀ x (W₀ v H) E₀ δ₀ g₀) := by
  obtain ⟨X,hX,hXS,hprod⟩ := raw_product hd Q ε h p x w η a hx ht (x.P.sdl_bareLive_of_live w hw) hη
  refine ⟨X,hX,hXS,?_⟩
  intro H hH v hv u hu z hz θ r
  rw [← mul_assoc]
  refine (mul_le_mul_of_nonneg_right
    (hprod H hH v hv u hu z hz θ r) (Real.exp_pos _).le).trans ?_
  rw [mul_right_comm]
  exact W2Dom.product_le_paid hd Q ε h p x w η hx (W₀ v H) E₀
    (partW_nn hd Q ε h p x w η a v H) (edgePrice_nn hd Q ε h p x w)
    (fun hs => edgePrice_anti hd Q ε h p x w hs)
    r δ₀ (δK_pos hd ε h).le g₀ (good_of_mkComp hd Q ε h p x w hx hw r)

end CritFPTAS.CA1V2J.P16.P16K3.ReqRead
end
