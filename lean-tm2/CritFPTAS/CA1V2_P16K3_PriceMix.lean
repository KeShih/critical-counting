import CritFPTAS.CA1V2_P16K3_Multi
import CritFPTAS.CA1V2_P16K3_ShortPaid
import CritFPTAS.CA1V2_P16K3_PredPaid
import CritFPTAS.CA1V2_P16_alt_agy_OptShortBudget

/-! Combine the paid scalar estimates on the joint score used by the
conditional-mean strategy and the required components. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.Multi
open Finset MeasureTheory AH SCB25 ReadoutAsm CA2 SC.Phi SCProb Predict P16 P16K P16K2 P16K2S
open Classical altAgy altAgy.W2 P16K.P3acx P16K.V2CX NormCX
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 4096

variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d) (w : Word d x.t)
  (η : D6.Sample (plan hd Q ε h) p x) (a : D7.Cover (plan hd Q ε h) p x)
local notation "L₀" => (plan hd Q ε h)
local notation "χ₀" => (SCB25.KBDTol.χ (D0.tolerance hd ε h))
local notation "δ₀" => (δK hd ε h)
local notation "F₀" => (V2CX.sites hd Q ε h p x w)
local notation "f₀" => (Stop.jointUnits hd Q ε h p x (shifted_mark hd) (shifted_slope hd))
local notation "E₀" => (scoreEOf hd Q ε h p x f₀ w η a)
local notation "R₀" => (atRadius hd Q ε h p x w η a)

theorem tests_of_multi
    (errFamily : ∀ w : Word d x.t, CutOptComp hd Q ε h p x w → Prop)
    (hx : OK (L₀).K ε p x)
    (hw : x.P.live w) (hs : SampleGood hd Q ε h p x η)
    (hf : FreeSite (L₀).block.g x w)
    (hClean : SCCube.b20C δ₀ * retainedSq hd Q ε h p x errFamily w η a ≤ χ₀ * E₀ / 64)
    (hDirty : small hd Q ε h p x f₀ w η a (rejected hd Q ε h p x errFamily w)) :
    FamilyTests hd Q ε h p x f₀ errFamily w η a := by
  have ht : (L₀).block.g + 1 < x.t := by
    have := room_of_free x w hf
    omega
  refine ⟨Or.inr ⟨PredSq.paid hd ε h Q p x hx w hw η a, hClean⟩,
    LinkSum.u4E_prices hd Q ε h p x w η a hx hw hs ht, ?_, hDirty⟩
  have he := Stop.static_le_jointUnits hd Q ε h p x (shifted_mark hd) (shifted_slope hd) w η a
  have hn : 0 ≤ scoreE hd Q ε h p x w η a :=
    zero_le_one.trans (SCB25.scoreB26_ge_one _ _ _ _
      (fun b _ _ A => euStatic_nonneg hd Q ε h p x b A _) (P16.obstacle_ge hd ε) w η a)
  exact singleShort_errorLog_le_of_err hd Q ε h p x (shTube4a_le hd ε h)
    (shPrice_le hd ε h (D0.tube_le_shortStaticCap hd ε h)) hx ht w hw η hs.1 a f₀
    (by linarith only [hn, he]) (LinkSum.single_short_prices hd Q ε h p x w η a hx hw hs ht)

end CritFPTAS.CA1V2J.P16.P16K3.Multi
end
