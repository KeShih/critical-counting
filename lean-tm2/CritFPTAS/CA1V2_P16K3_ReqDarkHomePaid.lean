import CritFPTAS.CA1V2_P16K3_ReqRoleQuote
import CritFPTAS.CA1V2_P16K3_ReqDarkStop
import CritFPTAS.CA1V2_P16K3_ReqDarkSplit

/-! Every part in the selected component has one primary role. The same
placement witnesses the envelope comparison at the owner and its neighbours. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.ReqDark
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SCProb Predict P16 P16K SC.Words
open altAgy altAgyR2 altAgy.W2 Principal.Mixed ReqSelf ReqRead ConcreteD
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000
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
local notation "P₀" => (selfPaid hd Q ε h p x w η a v H₀ G)
local notation "W₀" => (partW hd Q ε h p x w η a v H₀)
local notation "OK₀" => (PlacedRoot hd Q ε h p x w η a v α₀ G)
local notation "O₀" => (baseOuter hd Q ε h p x w η a)
local notation "R₀" => (ReqStop.highPrefix hd Q ε h p x w η α₀)
local notation "T₀" => (terminalProduct hd Q ε h p x w η α₀ ∅ none)
local notation "B₀" => (tilt hd Q ε h x)
local notation "C₁" => (plain hd Q ε h p x w η a α₀)
local notation "K₁" => (ReqRead.Kernel.stopChange hd ε h)
variable (V : ReqRole.Atom d x.t → ℝ)
  (hV : ReqRole.Envelope (plan hd Q ε h) p x w
    (partW hd Q ε h p x w η a v (ReqStop.charge hd Q ε h p x w η (D0.Link.alpha hd ε h)))
    (ReqRole.quote hd Q ε h p x w η a v) V)
local notation "C₀" => (ReqRole.removeTilt L₀ σ₀ V)
variable {γ : CanonComp d x.t} {z : Pick d x.t}
include hx hw hs hV

theorem home_paid (hz : OK₀ γ z) (u : CanonPart d x.t) (hu : u ∈ γ.image Prod.fst) :
    B₀ u * (O₀ (z.part u) * R₀ (z.part u) * T₀ (z.part u)) ≤ C₀ (ReqRole.primary u) := by
  obtain ⟨c,hc,hI⟩ := hz.placed
  have hp : W₀ (canonPart L₀ p (z.part u)) ≠ 0 := by
    rw [hz.canon u hu]
    exact hz.pos u hu
  have hq := ReqRole.primary_high_of_kind hd Q ε h p x w η a v hx
    (x.P.sdl_bareLive_of_live w hw) hs V hV hc (hI u hu)
    (by simp [hz.kind u hu]) hp (by simp [hz.kind u hu])
  rw [hz.canon u hu] at hq
  exact hq

theorem point_paid (hz : OK₀ γ z) (u : CanonPart d x.t) (hu : u ∈ γ.image Prod.fst) :
    B₀ u * C₁ (z.part u) ≤ C₀ (ReqRole.primary u) :=
  (plain_high hd Q ε h p x w η a v α₀ G hx hz hu).trans
    (home_paid hd Q ε h p x w η a v G hx hw hs V hV hz u hu)

theorem stop_paid (hz : OK₀ γ z) (hj : z.stop ≠ none)
    {b : ℕ → ℝ} (hcol : ReqRead.Kernel.StopColumn hd Q ε h p x w η G b) :
    ∃ i ∈ Chosen.time L₀ γ, K₁ * P₀ γ ≤ b i.val * ReqRole.cost C₀ γ :=
  paid_stop_cost hd Q ε h p x w η a v α₀ G hx hz hj hcol C₀
    (home_paid hd Q ε h p x w η a v G hx hw hs V hV hz)

theorem stops_paid (S : Finset (CanonComp d x.t)) (f : CanonComp d x.t → Pick d x.t)
    (hf : ∀ γ ∈ S, OK₀ γ (f γ)) :
    ∀ b, ReqRead.Kernel.StopColumn hd Q ε h p x w η G b →
      ∀ γ ∈ stops x S f, ∃ i ∈ Chosen.time L₀ γ,
        K₁ * P₀ γ ≤ b i.val * ReqRole.cost C₀ γ := by
  intro b hcol γ hγ
  exact stop_paid hd Q ε h p x w η a v G hx hw hs V hV
    (hf γ (mem_filter.mp hγ).1) (mem_filter.mp hγ).2 hcol

end CritFPTAS.CA1V2J.P16.P16K3.ReqDark
end
