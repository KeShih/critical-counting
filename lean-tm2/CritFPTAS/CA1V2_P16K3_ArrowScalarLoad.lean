import CritFPTAS.CA1V2_P16K3_ArrowIncoming
import CritFPTAS.CA1V2_P16K3_ArrowTerminalScalar

/-! # Scalar incoming loads for optional blocks with empty-obstacle sources -/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.Arrow
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words P16 altAgy altAgy.W2
open P16K P16K.P3acx P16K2Skeptic.DartCX P7K P7K.S2w P21 MatJoint
open CritFPTAS.SCGen
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 4096
variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
    (p : Par) (x : Instc d) (w : Word d x.t)
    (η : D6.Sample (plan hd Q ε h) p x)
local notation "L₀" => (plan hd Q ε h)
local notation "s₀" => (D0.small hd ε)
local notation "ν₀" => (D0.tube hd ε h)
local notation "M₀" => (Multi.Signal.divisor hd Q ε h p x w η)
local notation "V₀" => (dartWeight hd Q ε h p x w η M₀)
local notation "K₀" => (frontMass hd ε h)
local notation "B₀" => (profilePrice hd ε h K₀ * ν₀)
local notation "A₀" => (inflationAt hd Q ε h)
local notation "F₀" => (scalarPrice hd ε x w (scalarBase hd ε h))
local notation "K₁" => (scalarColumn hd ε (scalarBase hd ε h))

theorem scalar_load_bare (hr : 1 ≤ p.R) (ht : (L₀).block.g + 1 < x.t) (hw : (x.P.bareRun w).isSome)
    (hs : SampleGood hd Q ε h p x η) (hTube : ν₀ * profileDegree hd ε h K₀ ≤ 1/2)
    (q₀ : ℝ) (hq₀ : 1 ≤ q₀) (hq₁ : q₀ ≤ Real.exp (s₀ / 128))
    (G : Finset (Finset (CanonPart d x.t)))
    (hG : ∀ T ∈ G, ∃ c, Context L₀ p x w c ∧ isOpt L₀ p x c ∧
      Cluster.Closed adj (records L₀ p c) T ∧ Cluster.Linked adj T ∧
      ∀ I ∈ c, EmptySource L₀ p x I)
    (hsmall : 4 * (P25.Volume.cap d (D0.layout hd ε).Dc : ℝ) * (d * K₁) * B₀ ≤ s₀ / 128) :
    ∀ v, ∑ u ∈ (G.biUnion id).filter (fun u => scalarEdge G u v), V₀ q₀ A₀ u ≤ A₀ v := by
  have hW := dartWeight_nonneg hd Q ε h p x w η M₀ q₀ A₀
    (Multi.Signal.divisor_pos hd Q ε h p x w η) hq₀
  have hb := scalarBase_nn hd ε h
  have ha := inflationAt_le hd Q ε h p x w G hG
  exact incoming_load_bare hd Q ε h p x w G hG hr hw (V₀ q₀ A₀) hW F₀
    (scalarPrice_nn hd ε x w hb) B₀ K₁ (frontPrice_nonneg hd ε h)
    (scalarColumn_nn hd ε hb) (scalarPrice_slot hd Q ε h x w hb)
    (scalar_rows_bare hd Q ε h p x w η hr ht hw hs hTube q₀ A₀ hq₀ hq₁ G hG ha) hsmall

theorem scalar_load (hr : 1 ≤ p.R) (ht : (L₀).block.g + 1 < x.t) (hw : x.P.live w)
    (hs : SampleGood hd Q ε h p x η) (hTube : ν₀ * profileDegree hd ε h K₀ ≤ 1/2)
    (q₀ : ℝ) (hq₀ : 1 ≤ q₀) (hq₁ : q₀ ≤ Real.exp (s₀ / 128))
    (G : Finset (Finset (CanonPart d x.t)))
    (hG : ∀ T ∈ G, ∃ c, Context L₀ p x w c ∧ isOpt L₀ p x c ∧
      Cluster.Closed adj (records L₀ p c) T ∧ Cluster.Linked adj T ∧
      ∀ I ∈ c, EmptySource L₀ p x I)
    (hsmall : 4 * (P25.Volume.cap d (D0.layout hd ε).Dc : ℝ) * (d * K₁) * B₀ ≤ s₀ / 128) :
    ∀ v, ∑ u ∈ (G.biUnion id).filter (fun u => scalarEdge G u v), V₀ q₀ A₀ u ≤ A₀ v := by
  exact scalar_load_bare hd Q ε h p x w η hr ht ((SC.KID.bare_path_simple x.P w).1 hw) hs hTube q₀ hq₀ hq₁ G hG hsmall

end CritFPTAS.CA1V2J.P16.P16K3.Arrow
