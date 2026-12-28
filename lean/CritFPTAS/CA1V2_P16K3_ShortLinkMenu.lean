import CritFPTAS.CA1V2_P16K3_LinkMenu
import CritFPTAS.CA1V2_P16K3_ShortForm

/-! Price all preceding links of a short directional terminal. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.ShortForm
open LinkForm
open Finset MeasureTheory AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words D4 P21 P12 P12.altCodex P16
open AH.N.RD8S (slotL)
open altAgy altAgy.ShiftedN15 altAgy.W2 altAgyR2

set_option maxHeartbeats 800000
set_option maxRecDepth 4096
set_option autoImplicit false

variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d)
local notation "L₀" => (plan hd Q ε h)

variable (hδ : D0.markLoss hd ≤ δcapSh hd) (hM : M_sh hd = D0.stopSlope hd)
  (w : Word d x.t) (η : D6.Sample (plan hd Q ε h) p x) (α : ℝ)
local notation "θ₀" => (P16K3.Stop.price hd ε)
local notation "K₀" => (P16K3.Stop.prefactor hd ε h hδ hM)
local notation "M₀" => (P16K3.Stop.marker hd Q ε h p x hδ hM w η α)

theorem link_menu_le (hα : 0 < α) (hw : (x.P.bareRun w).isSome)
    (hs : SampleGood hd Q ε h p x η) (hr : 1 ≤ p.R)
    {idx : P21.Path.Index d x.t} (hidx : idx ∈ P21.Path.indices L₀ p x ∅)
    {I : Part d x.t} (hsp : [I] ∈ split L₀ p x (P21.Path.replayAt L₀ p x ∅ idx))
    (hdec : [I] ∈ D4.decorate L₀ p x w [I.hist])
    (hfp : D4.filterPair L₀ x w I.recd I.recd)
    (hopt : isOptPart L₀ p x I) (hshort : HasShort I)
    {z : Profile d} (hfit : P12.FitsProfile I z)
    {j : Fin x.t} (htm : I.recd.base.tmark = j.val)
    (J : IRec2 d) (hgap : ∀ i : Fin z.1, D5.stopGap J.base (issue z j i).val = z.2.2.2.1 i)
    (i : Fin z.1) :
    linkPrice hd Q ε h p x w η J z j i .static ≤
      ((d : ℝ) - 1) * |D0.proj5 hd ε| * θ₀ ^ (z.2.2.2.1 i) ∧
    (∑ c ∈ extra x w z j i, linkPrice hd Q ε h p x w η J z j i c) ≤
      M₀ (issue z j i).castSucc *
        (((d : ℝ) - 1) * Real.exp (D0.tube hd ε h) * K₀ / α * θ₀ ^ (z.2.2.2.1 i)) := by
  obtain ⟨_, _, _, hpw, _, front, qb, hrw⟩ :=
    structure_rows hd L₀ p x hr (two_le_plan_g hd Q ε h) w hidx hsp hdec hfp hopt hshort
  have hv := hrw.issue_spec hfit hpw htm idx i
  dsimp only at hv
  have hgt : z.2.2.2.1 i ≤ x.t + 1 := by
    have := hv.2.2.1
    have := j.isLt
    omega
  exact ⟨link_static_le hd Q ε h p x w η J z j i (hgap i),
    link_extra_le hd Q ε h p x hδ hM w η α J z j i hα hw hs (hgap i) hv.2.1 hgt⟩

end CritFPTAS.CA1V2J.P16.P16K3.ShortForm
end
