import CritFPTAS.CA1V2_P16K3_ReqDarkOrdinary
import CritFPTAS.CA1V2_P16K3_ReqDarkHomePaid
import CritFPTAS.CA1V2_P16K3_ReqDarkRates

/-! Actual forecast roots in the active family use the same envelope
and the same incoming bound as the other selected terminals. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.ReqDark
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SCProb Predict P16 P16K SC.Words
open altAgy altAgyR2 altAgy.W2 Principal.Mixed ReqSelf ReqRead ConcreteD
open P16K2Skeptic.DartCX ReqRole
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 4096

variable {d m : ℕ}
variable (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d) (w : Word d x.t)
  (η : D6.Sample (plan hd Q ε h) p x) (a : D7.Cover (plan hd Q ε h) p x)
  (v : ℂ) (G : Finset (CanonPart d x.t))
  (hx : OK (plan hd Q ε h).K ε p x) (hw : x.P.live w)
  (hs : SampleGood hd Q ε h p x η)
local notation "L₀" => (plan hd Q ε h)
local notation "α₀" => (D0.Link.alpha hd ε h)
local notation "σ₀" => (D0.small hd ε / 65536)
local notation "H₀" => (ReqStop.charge hd Q ε h p x w η α₀)
local notation "W₀" => (partW hd Q ε h p x w η a v H₀)
local notation "Q₀" => (ReqRole.quote hd Q ε h p x w η a v)
local notation "OK₀" => (PlacedRoot hd Q ε h p x w η a v α₀ G)
local notation "A₀" => (Trim.activeSet hd Q ε h p x w η a v H₀)
local notation "G₀" => (Cluster.blocks adj (Finset.image encode A₀))
local notation "A₁" => (fun y : ReqRole.Atom d x.t => σ₀ * (receiverSize y : ℝ))

include hx hw hs in
theorem forecast_paid (V : ReqRole.Atom d x.t → ℝ)
    (hV : Envelope L₀ p x w W₀ Q₀ V) (hload : incoming G₀ V A₁)
    (S : Finset (CanonComp d x.t)) (z : CanonComp d x.t → Pick d x.t)
    (hS : S ⊆ (A₀).filter solo) (hz : ∀ γ ∈ S, OK₀ γ (z γ)) :
    ForeBudget hd Q ε h p x w η a α₀ (forecasts x S z) z
      (forePrice hd ε h * D0.tube hd ε h) := by
  obtain ⟨hn,hl,hc,hdm,hr,hA⟩ := ordinary_data L₀ σ₀
    (div_nonneg (D0.small_pos hd h).le (by norm_num)) A₀ S V hV.nn hload hS
  refine forecast_by_size hd Q ε h p x w η a v G hx hw (verts G₀) (inbound G₀)
    (removeTilt L₀ σ₀ V) A₁ S z hn hl hz hc hdm hr ?_ hA hs (tube_le_grades hd ε h)
  exact fun γ hγ u hu _ => point_paid hd Q ε h p x w η a v G hx hw hs V hV (hz γ hγ) u hu

end CritFPTAS.CA1V2J.P16.P16K3.ReqDark
end
