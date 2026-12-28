import CritFPTAS.CA1V2_P16K3_ChosenLevels
import CritFPTAS.CA1V2_P16K3_ReqPaid
import CritFPTAS.CA1V2_P16K3_ReqRolePay
import CritFPTAS.CA1V2_P16K3_ReqRoleQuote

/-! The fixed stop charge and a single price envelope for the required
components give the four bounds for the deletion argument. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words SCProb Predict P16 P16K
open altAgy altAgy.W2 Principal Principal.Mixed ReqRead ReqRole
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 6144

attribute [local irreducible] allReqComps validChoices reqCompCount reqCompVal liftToIdx siteCls

theorem kbd_done : P16.KbdGoal := by
  refine Multi.kbd_of_levels ?_
  intro d m hd Q ε h p x hx L hgt _ v hv w hw _ η hs a H C P eu b
  have ht : 1 ≤ x.t := Nat.succ_le_of_lt ((Nat.zero_le _).trans_lt hgt)
  obtain ⟨V,hV⟩ := quote_envelope hd Q ε h p x w η a v
  obtain ⟨hl,hsharp,K,hK,hT,hc,hm⟩ := initial_budget hd Q ε h p x w η a v hx ht hw hs V hV
  let σ := D0.small hd ε / 65536
  let F := ReqRole.cost (removeTilt L σ V)
  have hp := quote_prices hd Q ε h p x w η a v hx (x.P.sdl_bareLive_of_live w hw) hs
  have paid {γ} (hγ : γ ∈ Trim.activeSet hd Q ε h p x w η a v H) := active_payment hd Q ε h p x w η a v H hx hw σ
    (quote hd Q ε h p x w η a v) V
    (fun I z _ => quote_nn hd Q ε h p x w η a v I z) hV hp hγ
  exact Trim.levels_of_supply hd Q ε h p x w η a v H F solo K hK
    (fun γ hγ => (paid hγ).1) (fun γ hγ _ => (paid hγ).2) hT hc hm
    (omitted hd Q ε h p x w η a v hx ht hw hs V hV hv hl hsharp)

end CritFPTAS.CA1V2J.P16.P16K3
end
