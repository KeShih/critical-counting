import CritFPTAS.CA1V2_P16K3_ReqRoleBudget
import CritFPTAS.CA1V2_P16K3_ReqDarkHomePaid
import CritFPTAS.CA1V2_P16K3_ReqDarkForecastPaid
import CritFPTAS.CA1V2_P16K3_ReqMatPaid
import CritFPTAS.CA1V2_P16K3_ReqArmPaid
import CritFPTAS.CA1V2_P16K3_ReqDarkDirect
import CritFPTAS.CA1V2_P16K3_ReqDarkRates

/-! Bound omitted loops at each emitting placement. The same envelope
controls the three initial sums and the four kinds of distinguished rows. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.ReqRole
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words SCProb Predict P16 P16K
open altAgy altAgy.W2 altAgyR2 ConcreteD P16K2Skeptic.DartCX Principal Principal.Mixed ReqRead
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 6144
set_option quotPrecheck false
attribute [local irreducible] allReqComps validChoices reqCompCount reqCompVal liftToIdx siteCls

variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d) (w : Word d x.t)
  (η : D6.Sample (plan hd Q ε h) p x) (a : D7.Cover (plan hd Q ε h) p x)
  (v : ℂ) (hx : OK (plan hd Q ε h).K ε p x) (ht : 1 ≤ x.t) (hw : x.P.live w)
  (hs : SampleGood hd Q ε h p x η)
local notation "L₀" => (plan hd Q ε h)
local notation "σ₀" => (D0.small hd ε / 65536)
local notation "ν₀" => (D0.tube hd ε h)
local notation "H₀" => (ReqStop.charge hd Q ε h p x w η (D0.Link.alpha hd ε h))
local notation "W₀" => (partW hd Q ε h p x w η a v H₀)
local notation "A₀" => (Trim.activeSet hd Q ε h p x w η a v H₀)
local notation "G₀" => (Cluster.blocks adj (Finset.image encode A₀))
local notation "Q₀" => (quote hd Q ε h p x w η a v)
local notation "P₀" => (ReqFine.rates hd ε h)
local notation "u₀" => (Stop.jointUnits hd Q ε h p x (shifted_mark hd) (shifted_slope hd))
local notation "E₀" => (scoreEOf hd Q ε h p x u₀ w η a)
local notation "χ₀" => (KBDTol.χ (D0.tolerance hd ε h))
local notation "b₀" => (χ₀ * E₀)
local notation "λ₀" => (fun z : Atom d x.t => σ₀ * receiverSize z)
local notation "O₀" => (D0.Req.orbit hd ε h)
local notation "X₀" => (ReqLedger.Xload P₀ O₀ ν₀ E₀)
local notation "Y₀" => (ReqLedger.Ywall (ReqWall.Cwall hd ε h) ν₀ E₀)
local notation "y₀" => (ReqLedger.y P₀ O₀ ν₀)
local notation "Γ₀" => (CanonComp d x.t)
local notation "S₀" => (Finset.filter solo A₀)
variable (V : Atom d x.t → ℝ) (hV : Envelope (plan hd Q ε h) p x w (partW hd Q ε h p x w η a v (ReqStop.charge hd Q ε h p x w η (D0.Link.alpha hd ε h))) (quote hd Q ε h p x w η a v) V)
local notation "c₀" => (removeTilt L₀ σ₀ V)
local notation "F₀" => (ReqRole.cost c₀)


open P16K2 P16K2S P16K.P3acx
local notation "α₀" => (D0.Link.alpha hd ε h)
local notation "R₀" => (ReqDark.actualRates hd ε h)
local notation "m₀" => (mkComp hd Q ε h p x w)
local notation "f₀" => (ReqSelf.loop hd Q ε h p x w η)

include hx ht hw hs hV

theorem four_paid (hload : incoming G₀ V λ₀) (G : Finset (CanonPart d x.t))
    (S : Finset Γ₀) (z : Γ₀ → ReqDark.Pick d x.t) (hS : S ⊆ S₀)
    (hz : ∀ γ ∈ S, ReqDark.PlacedRoot hd Q ε h p x w η a v α₀ G γ (z γ)) :
    ReqDark.Direct hd Q ε h p x w η a v α₀ G S z R₀ F₀ :=
  ⟨ReqDark.stops_paid hd Q ε h p x w η a v G hx hw hs V hV S z hz,
   ReqDark.forecast_paid hd Q ε h p x w η a v G hx hw hs V hV hload S z hS hz,
   ReqDark.matrix_paid hd Q ε h p x w η a v G hx hw hs V hV hload S z hS hz,
   ReqDark.arm_paid hd Q ε h p x w η a v G hx hw hs V hV hload S z hS hz
     ht (energy_nn hd Q ε h p x w η a)⟩

theorem omitted (hv : v ∈ InterpLog.tube (L₀).K.rv) (hload : incoming G₀ V λ₀)
    (hsharp : (∑ i, (∑ γ ∈ S₀ with i ∈ Chosen.time L₀ γ, F₀ γ)^2) ≤ X₀) :
    ∀ r : PlacedReq hd Q ε h p x w, let G := trimTargets (m₀ r (f₀ r))
      (∑ γ ∈ S₀ with ¬ Trim.main γ, selfPaid hd Q ε h p x w η a v H₀ G γ) ≤ b₀ / 64 + G.card := by
  have ha := ReqStop.stopChange_pos hd ε h
  have he := energy_nn hd Q ε h p x w η a
  refine ReqDark.dark_direct hd Q ε h p x w η a v hx ht hw R₀ S₀
    (ReqDark.tube_le_direct hd ε h) ha hs hv F₀
    (fun γ _ => cost_nn (removeTilt_nn L₀ σ₀ hV.nn) γ)
    (hsharp.trans_eq (stop_factor ha he O₀ (ReqSeries.U P₀) ν₀)) ?_
  intro r G f hf
  exact four_paid hd Q ε h p x w η a v hx ht hw hs V hV hload G _ f
    ((filter_subset _ _).trans (filter_subset _ _)) hf

end CritFPTAS.CA1V2J.P16.P16K3.ReqRole
end
