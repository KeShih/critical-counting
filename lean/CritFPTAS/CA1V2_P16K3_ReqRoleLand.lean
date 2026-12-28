import CritFPTAS.CA1V2_P16K3_ReqRoleSupport
import CritFPTAS.CA1V2_P16K3_ReqRoleQuote
import CritFPTAS.CA1V2_P16K3_ReqRoleIncomingBound
import CritFPTAS.CA1V2_P16K3_WallSum

/-! # The receiving side of the active graph

Use the same envelope on every block. A wall has already reserved its
exact tree allowance in the quote. The scalar column uses only the
non-wall quotes of eligible senders. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.ReqRole
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words SCProb Predict P16 P16K
open altAgy altAgy.W2 altAgyR2 ConcreteD P16K2Skeptic.DartCX Principal.Mixed ReqRead
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 4096

variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d) (w : Word d x.t)
  (η : D6.Sample (plan hd Q ε h) p x) (a : D7.Cover (plan hd Q ε h) p x)
  (v : ℂ) (hx : OK (plan hd Q ε h).K ε p x) (hw : x.P.live w)
  (hs : SampleGood hd Q ε h p x η)
local notation "L₀" => (plan hd Q ε h)
local notation "σ₀" => (D0.small hd ε / 65536)
local notation "ν₀" => (D0.tube hd ε h)
local notation "H₀" => (ReqStop.charge hd Q ε h p x w η (D0.Link.alpha hd ε h))
local notation "W₀" => (partW hd Q ε h p x w η a v H₀)
local notation "A₀" => (Trim.activeSet hd Q ε h p x w η a v H₀)
local notation "G₀" => (Cluster.blocks adj (Finset.image encode A₀))
local notation "Q₀" => (quote hd Q ε h p x w η a v)
local notation "B₀" => (ReqWall.price hd Q ε h p x w η a v)
local notation "F₀" => (ReqFine.rolePriceHigh hd Q ε h p x w η a)
local notation "P₀" => (ReqFine.rates hd ε h)
local notation "f₀" => (Stop.jointUnits hd Q ε h p x (shifted_mark hd) (shifted_slope hd))
local notation "E₀" => (scoreEOf hd Q ε h p x f₀ w η a)

include hx hw in
theorem active_quotes (V : Atom d x.t → ℝ) (hv : Envelope L₀ p x w W₀ Q₀ V) :
    LocalQuotes L₀ p x w W₀ G₀ V B₀ F₀ σ₀ :=
  representatives hd Q ε h p x w η a v H₀ hx hw Q₀ V hv

include hx hw in
/-- A total selector needs one default part. A vertex of an active block
supplies it without any inhabitance condition on the input. -/
theorem land_select (V : Atom d x.t → ℝ) (hv : Envelope L₀ p x w W₀ Q₀ V)
    (hne : (verts G₀).Nonempty) :
    ∃ f : Atom d x.t → Part d x.t, ∀ z ∈ verts G₀,
      Eligible L₀ p x w W₀ (f z) z ∧ V z = Q₀ (f z) z := by
  have hr := representatives hd Q ε h p x w η a v H₀ hx hw Q₀ V hv
  obtain ⟨z,hz⟩ := hne
  obtain ⟨I,_,_⟩ := hr z hz
  obtain ⟨f,hf⟩ := hv.select I
  refine ⟨f,fun y hy => hf y ?_⟩
  obtain ⟨J,hJ,_⟩ := hr y hy
  exact ⟨J,hJ⟩

include hx hw hs in
theorem land (V : Atom d x.t → ℝ) (hv : Envelope L₀ p x w W₀ Q₀ V)
    (hcap : ν₀ ≤ ReqSeries.cap P₀ (incomingC hd ε h) (P₀).σ)
    (ht : ν₀ ≤ ReqWall.wallCap hd ε h) :
    incoming G₀ V (fun z => σ₀ * receiverSize z) ∧
    walls G₀ V (fun z => σ₀ * receiverSize z) ≤ ReqWall.Cwall hd ε h * ν₀ * E₀ := by
  have hq := active_quotes hd Q ε h p x w η a v hx hw V hv
  constructor
  · have hcol := incoming_bound hd Q ε h p x w η a v H₀ hx hw hs hcap G₀ V
      (actual_blocks hd Q ε h p x w η a v H₀)
      (representatives_free L₀ p x w W₀ G₀ V B₀ F₀ σ₀ hq)
    exact hcol
  · have hf := Stop.jointUnits_nonneg hd Q ε h p x (shifted_mark hd) (shifted_slope hd)
    have he : 0 ≤ E₀ :=
      zero_le_one.trans (scoreB26_ge_one _ _ _ _ (fun b _ _ A => hf b A _)
        (obstacle_ge hd ε) w η a)
    exact wall_charge L₀ p x w W₀ G₀ V B₀ F₀ σ₀ hq (ReqWall.Cwall hd ε h * ν₀ * E₀)
      (mul_nonneg (mul_nonneg (ReqWall.Cwall_nn hd ε h) (D0.tube_pos hd ε h).le) he)
      (ReqWall.price_sum hd Q ε h p x w η a v hx hw hs ht f₀ hf)

end CritFPTAS.CA1V2J.P16.P16K3.ReqRole
end
