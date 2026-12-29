import CritFPTAS.CA1V2_P16K3_ReqRoleMax
import CritFPTAS.CA1V2_P16K3_TrimSupply
import CritFPTAS.CA1V2_P16K3_ReqDarkPick

/-! Apply the local majorant to the full active set. The marked premium
and the completely capped stamp cost are both charged to the same product. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.ReqRole
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words P16 P16K
open altAgy altAgy.W2 P16K2Skeptic.DartCX Principal.Mixed ReqRead
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096

variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d) (w : Word d x.t)
  (η : D6.Sample (plan hd Q ε h) p x) (a : D7.Cover (plan hd Q ε h) p x)
  (ν : ℂ) (H : Fin (x.t+1) → ℝ)
  (hx : OK (plan hd Q ε h).K ε p x) (hw : x.P.live w)
local notation "L₀" => (plan hd Q ε h)
local notation "Γ₀" => (CanonComp d x.t)
local notation "A₀" => (Trim.activeSet hd Q ε h p x w η a ν H)
local notation "G₀" => (ReqSelf.goodSelf hd Q ε h p x w η)
local notation "U₀" => (Trim.saturated hd Q ε h p x w η a ν H)
local notation "X₀" => (Trim.premium hd Q ε h p x w η a ν H)
local notation "W₀" => (partW hd Q ε h p x w η a ν H)
local notation "E₀" => (fun (e : P7.Entry d) (_ : CanonPart d x.t) => edgeCap hd Q ε h p x w e)
local notation "B₀" => (ReqDark.tilt hd Q ε h x)

attribute [local irreducible] allReqComps validChoices reqCompCount reqCompVal liftToIdx siteCls

theorem active_data {γ : Γ₀} (hγ : γ ∈ A₀) :
    G₀ γ ∧ ReqRead.good hd Q ε h p x w γ ∧
    U₀ γ = Real.exp (δK hd ε h * (W2Dom.fp L₀ x γ).card) * compWeight W₀ E₀ γ ∧ compWeight W₀ E₀ γ ≠ 0 := by
  have hn := (mem_filter.mp hγ).2
  change U₀ γ ≠ 0 at hn
  unfold Trim.saturated W2Dom.paid at hn ⊢
  split_ifs at hn ⊢ with hu hv <;> try contradiction
  exact ⟨hu,hv,rfl,right_ne_zero_of_mul hn⟩

include hx hw in
theorem active_eligible {γ : Γ₀} (hγ : γ ∈ A₀) {z : Atom d x.t} (hz : z ∈ encode γ) :
    ∃ I, Eligible L₀ p x w W₀ I z := by
  obtain ⟨hg,_,_,hn⟩ := active_data hd Q ε h p x w η a ν H hγ
  exact eligible_of_comp hd Q ε h p x w η hx hw W₀ E₀ hg hn hz

variable (σ : ℝ) (price : Part d x.t → Atom d x.t → ℝ) (v : Atom d x.t → ℝ)
local notation "C₀" => (cost (removeTilt L₀ σ v))

include hx hw in
theorem active_payment
    (hp : ∀ I z, Eligible L₀ p x w W₀ I z → 0 ≤ price I z)
    (hv : Envelope L₀ p x w W₀ price v)
    (hs : Prices hd Q ε h p x w η W₀ E₀ B₀ σ price)
    {γ : Γ₀} (hγ : γ ∈ A₀) :
    X₀ γ ≤ C₀ γ ∧ U₀ γ ≤ C₀ γ := by
  obtain ⟨hγ',hg,he,_⟩ := active_data hd Q ε h p x w η a ν H hγ
  obtain ⟨h₁,h₂⟩ := envelope_cover hd Q ε h p x w η hx hw W₀ E₀ B₀ σ price v
    (partW_nn hd Q ε h p x w η a ν H) (fun e _ => edgeCap_nn ..)
    (fun u => (Real.exp_pos _).le) hp hv hs hγ' (ReqDark.tilt_cover hd Q ε h x γ)
  refine ⟨?_,he.le.trans h₂⟩
  by_cases hm : Trim.main γ
  · rw [Trim.premium,Trim.weighted,Trim.boosted,Trim.retained,if_pos ⟨hm,hγ'⟩,
      W2Dom.paid,if_pos hg,Trim.count]
    exact h₁
  · simp only [Trim.premium,Trim.weighted,Trim.boosted,Trim.retained,hm,false_and,
      if_false,mul_zero,zero_mul]
    exact prod_nonneg fun z _ => removeTilt_nn L₀ σ hv.nn z

end CritFPTAS.CA1V2J.P16.P16K3.ReqRole
end
