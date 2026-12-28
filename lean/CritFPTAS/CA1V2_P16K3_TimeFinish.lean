import CritFPTAS.CA1V2_P16K3_ChosenDart
import CritFPTAS.CA1V2_P16K3_ArrowModeTotal
import CritFPTAS.CA1V2_P16K3_TimeCover
import CritFPTAS.CA1V2_P16K3_TimePrice

/-! # Time-site estimate on bare words

For each source table, charge the scalar trees by the incoming load.
Sum the remaining profiles over their actual modes and orbit lengths.
The final estimate uses the same rate and energy as the chosen-block bound. -/

noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.Multi
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words SCProb Predict P16 P16K P16K2 P16K2S
open Classical altAgy altAgy.W2 P16K.P3acx P16K.V2CX NormCX P16K2Skeptic.DartCX
open Principal Principal.Mixed

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d) (hx : OK (plan hd Q ε h).K ε p x)
local notation "L₀" => (plan hd Q ε h)
local notation "f₀" => (Stop.jointUnits hd Q ε h p x (shifted_mark hd) (shifted_slope hd))
local notation "E₀" => (scoreEOf hd Q ε h p x f₀)
local notation "W₀" => (Word d x.t)
local notation "H₀" => (D6.Sample L₀ p x)
local notation "A₀" => (D7.Cover L₀ p x)
local notation "q₀" => (D0.Dart.ratio hd ε)

include hx in
theorem time_of_profiles (ht : (L₀).block.g + 1 < x.t) (_hn : x.t < x.P.S.card)
    (w : W₀) (hw : Good x w) (η : H₀) (hy : SampleGood hd Q ε h p x η) (a : A₀)
    (G : Finset (Finset (CanonPart d x.t)))
    (hG : ∀ T ∈ G, ∃ c, Arrow.Context L₀ p x w c ∧ isOpt L₀ p x c ∧
      Cluster.Closed Arrow.adj (Arrow.records L₀ p c) T ∧ Cluster.Linked Arrow.adj T ∧
      ∀ I ∈ c, Arrow.EmptySource L₀ p x I) :
    timeSq hd Q ε h p x q₀ w η G ≤ timeRate hd ε h q₀ * E₀ w η a := by
  have hq : 1 < q₀ :=
    Real.one_lt_exp_iff.mpr (div_pos (D0.small_pos hd h) (by norm_num))
  have hE : 0 ≤ E₀ w η a :=
    nonneg_of_mul_nonneg_right ((P4R.scoreE_nonneg hd Q ε h p x w η a).trans
      (Stop.static_le_jointUnits hd Q ε h p x (shifted_mark hd) (shifted_slope hd) w η a))
        (by norm_num : (0 : ℝ) < 2)
  have hTube := (Arrow.matrix_cap hd ε h (D0.tube_le_dart hd ε h)).1
  have hload := Arrow.scalar_load_bare hd Q ε h p x w η hx.1 ht hw.1 hy hTube
    q₀ hq.le le_rfl G hG (Arrow.scalar_small hd ε h (D0.tube_le_scalar hd ε h))
  obtain ⟨mode,M,hcover,hvalid,hX⟩ :=
    TimeMode.cover_modes hd Q ε h p x w η a hx.1 ht hw.1 hy hTube q₀ hq.le le_rfl G hG
  obtain ⟨hρ,hρ₁,hbudget⟩ := Arrow.time_budget hd ε h
  have hv := Arrow.major_nonneg hd Q ε h p x w η (Signal.divisor hd Q ε h p x w η)
    (Signal.divisor_pos hd Q ε h p x w η)
  refine le_trans ?_ (hbudget _ hE)
  exact Arrow.time_sq_of_profiles hd Q ε h p x w (G.biUnion id) G (Arrow.scalarEdge G)
    (Arrow.major hd Q ε h p x w η (Signal.divisor hd Q ε h p x w η))
    (Arrow.inflationAt hd Q ε h) q₀ hx.1 hG (Arrow.scalarEdge_of_parent G) hv hq.le hload
    (fun T hT _ hu => mem_biUnion.mpr ⟨T,hT,hu⟩) (D0.Time.speed_pos hd ε h) hρ hρ₁ hE
    mode M (fun _ _ _ b => TimeMode.price hd ε h b) hcover
    (fun _ _ _ _ b _ => TimeMode.price_nn hd ε h b)
    (fun k hk r i => TimeMode.price_sum hd ε h (M k r i) (hvalid k hk r i)) hX


end CritFPTAS.CA1V2J.P16.P16K3.Multi
end
