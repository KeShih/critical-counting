import CritFPTAS.CA1V2_P16K3_ReqRoleFibreSum
import CritFPTAS.CA1V2_P16K3_ReqFineFibre

/-! # Incoming tree bound for the attaining prices

The coefficient is independent of the placement and the quadrature.
No wall price enters this column, since a wall cannot be a scalar sender.
-/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.ReqRole
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words SCProb Predict P16 P16K
open altAgy altAgy.W2 altAgyR2 ConcreteD
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 4096
variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
    (p : Par) (x : Instc d) (w : Word d x.t)
    (η : D6.Sample (plan hd Q ε h) p x) (a : D7.Cover (plan hd Q ε h) p x)
    (ξ : ℂ) (H : Fin (x.t+1) → ℝ)
    (hx : OK (plan hd Q ε h).K ε p x) (hw : x.P.live w)
    (hs : SampleGood hd Q ε h p x η)
local notation "L₀" => (plan hd Q ε h)
local notation "W₀" => (ReqRead.partW hd Q ε h p x w η a ξ H)
local notation "F₀" => (ReqFine.rolePriceHigh hd Q ε h p x w η a)
local notation "A₀" => (Atom d x.t)
local notation "P₀" => (ReqFine.rates hd ε h)
local notation "C₀" => (ReqFine.C0 hd ε h)

def incomingC := columnC d (D0.disp d (D0.small hd ε)) C₀

theorem incomingC_pos : 0 < incomingC hd ε h :=
  columnC_pos _ _ (ReqFine.C0_nn hd ε h)

theorem incoming_cap_pos : 0 < ReqSeries.cap P₀ (incomingC hd ε h) (P₀).σ :=
  ReqSeries.cap_pos (ReqFine.rates_ready hd ε h) (incomingC_pos hd ε h)
    (ReqFine.rates_ready hd ε h).hσ

include hx hw hs in
theorem incoming_bound (hcap : D0.tube hd ε h ≤
      ReqSeries.cap P₀ (incomingC hd ε h) (P₀).σ)
    (G : Finset (Finset A₀)) (v : A₀ → ℝ)
    (hG : ∀ B ∈ G, ∃ γ, ReqSelf.goodSelf hd Q ε h p x w η γ ∧ B ⊆ encode γ)
    (hrep : ∀ u ∈ verts G, ∃ I, Eligible L₀ p x w W₀ I u ∧
      (u.row ≠ none → v u = F₀ I u)) :
    incoming G v (fun z => (P₀).σ * receiverSize z) := by
  refine incoming_of_fibres hd Q ε h p x w η a ξ H hx hw (ReqFine.rates_ready hd ε h)
    rfl (D0.tube_pos hd ε h).le C₀ (ReqFine.C0_nn hd ε h) hcap F₀
    (ReqFine.rolePriceHigh_nn hd Q ε h p x w η a) ?_ ?_ G v hG hrep
  · intro I hi hn
    have ha : ReqWord.Actual L₀ p x w I.recd.base.tmark I.recd.base.kDeg
        I.recd.base.lCont I.recd.base.Gst I := ⟨hi,hn,rfl,rfl,rfl,rfl⟩
    have ht := ha.long hd Q ε h p x w hx.1
    exact (ha.bounds hd Q ε h p x w hx.1 ht).2.2.2
  · intro T f q M hf ha hm hq hM
    have hb := x.P.sdl_bareLive_of_live w hw
    refine (ReqFine.fibreHigh hd Q ε h p x w η a hx.1 hb hs T f q.2.wd q M
      ha hm hq hM).trans_eq ?_
    change C₀ * ReqFine.localPrice hd ε h M * ReqFine.μ hd ε h q *
      ReqFine.vtx hd Q ε h p x w η q = _
    simp only [ReqFine.μ,if_neg hf,ReqFine.vtx,mul_one]
    rfl

end CritFPTAS.CA1V2J.P16.P16K3.ReqRole
end
