import CritFPTAS.CA1V2_P16K3_TimeFinish
import CritFPTAS.CA1V2_P16K3_TrimLevels
import CritFPTAS.CA1V2_P16K3_ReqStopPaid

/-! # Required component prices at the fixed stop charge

The same majorant controls the retained premium and every omitted loop.
The four sums bound the discounted family, the unmarked remainder,
the time loads, and the omitted loops at their actual emitters.
All prices are chosen before the interpolation variables u, z and θ.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.Multi
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words SCProb Predict P16 P16K
open Classical altAgy altAgy.W2 Principal Principal.Mixed
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 4096

attribute [local irreducible] allReqComps validChoices reqCompCount reqCompVal liftToIdx siteCls

theorem kbd_of_levels
    (levels : ∀ {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
      (p : Par) (x : Instc d), OK (plan hd Q ε h).K ε p x →
      let L := plan hd Q ε h
      L.block.g < x.t → x.t < x.P.S.card →
      ∀ v ∈ InterpLog.tube L.K.rv,
      ∀ w : Word d x.t, x.P.live w → maskBare x.P x.n x.T w ≠ 0 →
      ∀ η : D6.Sample L p x, SampleGood hd Q ε h p x η → ∀ a : D7.Cover L p x,
      let H := ReqStop.charge hd Q ε h p x w η (D0.Link.alpha hd ε h)
      let C := allReqComps hd Q ε h p x w η
      let P := ReqRead.selfPaid hd Q ε h p x w η a v H
      let eu := Stop.jointUnits hd Q ε h p x (shifted_mark hd) (shifted_slope hd)
      let b := KBDTol.χ (D0.tolerance hd ε h) * scoreEOf hd Q ε h p x eu w η a
      ∃ W : CanonComp d x.t → ℝ,
        (∀ γ, Trim.premium hd Q ε h p x w η a v H γ ≤ W γ) ∧
        (∀ (G : Finset (CanonPart d x.t)) γ, ¬ Trim.main γ → P G γ ≤ W γ) ∧
        ∃ S : Finset (CanonComp d x.t), S ⊆ C ∧
        ∃ K : Fin (x.t+1) → ℝ, (∀ i, 0 ≤ K i) ∧
          (∑ i, K i) + (∑ γ ∈ S, Chosen.discount L K W γ) ≤ b / 64 ∧
          (∑ γ ∈ C \ S with Trim.main γ ∧ compSingles x w γ = ∅, W γ) ≤ b / 8 ∧
          (∑ i, Trim.atTime L (C \ S) W i ^ 2) ≤ b / 2 ∧
          ∀ r : PlacedReq hd Q ε h p x w,
            let G := ReqRead.trimTargets
              (mkComp hd Q ε h p x w r (ReqSelf.loop hd Q ε h p x w η r))
            (∑ γ ∈ C \ S with ¬ Trim.main γ, P G γ) ≤ b / 64 + G.card) :
    KbdGoal := by
  intro d m hd Q ε h p x hx
  refine body_dart hd Q ε h p x hx (time_of_profiles hd Q ε h p x hx) ?_
  let family := retained hd Q ε h p x (discard hd Q ε h p x)
  intro ht hc v hv w hw hmask η hη a u hu z hz θ ℓ hl hg D
  obtain ⟨W,hp,ho,S,hS,K,hK,hT,hc',hm,hdark⟩ :=
    levels hd Q ε h p x hx ht hc v hv w hw hmask η hη a
  let H := ReqStop.charge hd Q ε h p x w η (D0.Link.alpha hd ε h)
  let eu := Stop.jointUnits hd Q ε h p x (shifted_mark hd) (shifted_slope hd)
  have hr := Trim.required_of_levels hd Q ε h p x w η a v H hx (by omega) hw hη.1
    (ReqStop.charge_nn hd Q ε h p x w η (D0.Link.alpha hd ε h)) hv
    (ReqStop.charge_paid hd Q ε h p x w η a) K hK S hS W hp ho hT hc' hm hdark u hu z hz θ
  exact Trim.charge_of_required hd Q ε h p x eu family u z v w η a θ hx hw ℓ hl hg hr D

end CritFPTAS.CA1V2J.P16.P16K3.Multi
end
