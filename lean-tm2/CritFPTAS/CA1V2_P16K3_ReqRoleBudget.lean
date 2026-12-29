import CritFPTAS.CA1V2_P16K3_ReqRoleCells
import CritFPTAS.CA1V2_P16K3_ReqRoleLand
import CritFPTAS.CA1V2_P16K3_ReqRoleSharp
import CritFPTAS.CA1V2_P16K3_WallEarly

/-! The first three sums and the sharper estimate on the time loads,
on the active set of a single envelope. -/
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

theorem energy_nn : 0 ≤ E₀ := by
  have hf := Stop.jointUnits_nonneg hd Q ε h p x (shifted_mark hd) (shifted_slope hd)
  exact zero_le_one.trans (scoreB26_ge_one _ _ _ _ (fun b _ _ A => hf b A _)
    (obstacle_ge hd ε) w η a)

theorem orbit_nonneg : 0 ≤ O₀ :=
  D0.Req.orbit_nn hd ε h (D0.Time.reqScale_ge hd ε h) (ReqFine.C0_nn hd ε h)

include hx ht hw hs hV

theorem site_pair :
    (∑ i, tally G₀ V λ₀ (fun u => i ∈ ReqRole.g L₀ u) False ^ 2) ≤ X₀ ∧
    tally G₀ V λ₀ (fun _ => True) True ≤ 4*y₀ * E₀ := by
  have hp := ReqFine.rates_ready hd ε h
  have he := energy_nn hd Q ε h p x w η a
  have hy := ReqLedger.y_nonneg hp (orbit_nonneg hd ε h) ν₀
  rcases (verts G₀).eq_empty_or_nonempty with hzero|hn
  · have hX : 0 ≤ X₀ := mul_nonneg (sq_nonneg _) he
    have hY : 0 ≤ 4 * y₀ * E₀ := mul_nonneg (mul_nonneg (by norm_num) hy) he
    simp only [tally,hzero,card_empty,range_zero,sum_empty,zero_pow (by decide : (2 : ℕ) ≠ 0),sum_const_zero]
    exact ⟨hX,hY⟩
  obtain ⟨f,hf⟩ := land_select hd Q ε h p x w η a v hx hw V hV hn
  have hA : ∀ γ ∈ A₀, ReqSelf.goodSelf hd Q ε h p x w η γ ∧
      ∃ (a : D7.Cover L₀ p x) (v : ℂ) (H : Fin (x.t+1) → ℝ)
        (E : P7.Entry d → CanonPart d x.t → ℝ),
        compWeight (partW hd Q ε h p x w η a v H) E γ ≠ 0 := by
    intro γ hγ
    obtain ⟨hg,_,_,hn⟩ := active_data hd Q ε h p x w η a v H₀ hγ
    exact ⟨hg,a,v,H₀,fun e _ => edgeCap hd Q ε h p x w e,hn⟩
  obtain ⟨hν,htop⟩ := D0.Req.affordable hd ε h hp (incomingC_pos hd ε h)
  exact ⟨Fibre.site_bill hd Q ε h p x w η a v hx ht hw hs A₀ hA V hV.nn f hf hν htop he,
    Fibre.pair_bill hd Q ε h p x w η a v hx ht hw hs A₀ hA V hV.nn f hf hν htop he⟩

theorem initial_budget :
    incoming G₀ V λ₀ ∧
    (∑ i, (∑ γ ∈ S₀ with i ∈ Chosen.time L₀ γ, F₀ γ)^2) ≤ X₀ ∧
    ∃ K : Fin (x.t+1) → ℝ, (∀ i, 0 ≤ K i) ∧
      (∑ i, K i) + (∑ γ ∈ A₀ with ¬ solo γ, Chosen.discount L₀ K F₀ γ) ≤ b₀ / 64 ∧
      (∑ γ ∈ S₀ with Trim.main γ ∧ compSingles x w γ = ∅, F₀ γ) ≤ b₀ / 8 ∧
      (∑ i, (∑ γ ∈ S₀ with i ∈ Chosen.time L₀ γ, F₀ γ)^2) ≤ b₀ / 2 := by
  have hp := ReqFine.rates_ready hd ε h
  have hi := incomingC_pos hd ε h
  have hwc₀ : ν₀ ≤ D0.Req.wallCap hd ε h :=
    (D0.tube_le_req hd ε h).trans (min_le_left _ _)
  have hwc := hwc₀.trans (ReqWall.early_cap hd ε h)
  obtain ⟨hl,hw'⟩ := land hd Q ε h p x w η a v hx hw hs V hV
    (D0.Req.column_cap hd ε h hp hi).1 hwc
  obtain ⟨hsite,hpair⟩ := site_pair hd Q ε h p x w η a v hx ht hw hs V hV
  have ha : ∀ γ ∈ A₀, ReqSelf.goodSelf hd Q ε h p x w η γ :=
    fun _ hγ => (active_data hd Q ε h p x w η a v H₀ hγ).1
  have he := energy_nn hd Q ε h p x w η a
  obtain ⟨hc,hm,hx'⟩ := D0.Req.marked_rates hd ε h hp hi (orbit_nonneg hd ε h) he
  exact ⟨hl,sharp hd Q ε h p x w η hx hw A₀ ha V λ₀ σ₀ hV.nn hp.hσ hl hsite,
    grouped_orbits hd Q ε h p x w η hx hw A₀ ha c₀ V λ₀ σ₀ X₀ Y₀ b₀
      (removeTilt_nn L₀ σ₀ hV.nn) hV.nn hp.hσ (fun u _ => (removeTilt_eq L₀ σ₀ V u).le)
      hl hsite hw' hc (hpair.trans hm) hx'⟩

end CritFPTAS.CA1V2J.P16.P16K3.ReqRole
end
