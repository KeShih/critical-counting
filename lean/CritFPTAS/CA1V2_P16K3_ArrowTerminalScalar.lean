import CritFPTAS.CA1V2_P16K3_ArrowTerminal
import CritFPTAS.CA1V2_P16K3_ArrowScalar

noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.Arrow
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words P16 altAgy altAgy.W2
open P16K P16K.P3acx P16K2Skeptic.DartCX ArrowForest P7K P21 MatJoint
open CritFPTAS.SCGen
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
    (p : Par) (x : Instc d) (w : Word d x.t)
    (η : D6.Sample (plan hd Q ε h) p x)
local notation "L₀" => (plan hd Q ε h)
local notation "s₀" => (D0.small hd ε)
local notation "ν₀" => (D0.tube hd ε h)
local notation "X₀" => (Path.Index d x.t × Part d x.t)
local notation "α₀" => (Multi.scale hd ε h / 4)
local notation "M₀" => (Multi.Signal.divisor hd Q ε h p x w η)
local notation "J₀" => (Stop.marker hd Q ε h p x (shifted_mark hd) (shifted_slope hd) w η)
local notation "V₀" => (dartWeight hd Q ε h p x w η M₀)
local notation "K₀" => (frontMass hd ε h)
local notation "B₀" => (profilePrice hd ε h K₀ * ν₀)

local notation "F₀" => (scalarPrice hd ε x w (scalarBase hd ε h))

theorem scalar_sources_bare (hr : 1 ≤ p.R) (ht : (L₀).block.g + 1 < x.t) (hw : (x.P.bareRun w).isSome)
    (hs : SampleGood hd Q ε h p x η) (hTube : ν₀ * profileDegree hd ε h K₀ ≤ 1/2)
    (q₀ : ℝ) (a : CanonPart d x.t → ℝ) (hq₀ : 1 ≤ q₀) (hq₁ : q₀ ≤ Real.exp (s₀ / 128))
    (e : D4.Inc d) (S : Finset X₀)
    (hS : ∀ y ∈ S, Source L₀ p x w y ∧ Terminal y.2.recd e)
    (ha : ∀ y ∈ S, a (canonPart L₀ p y.2) ≤ s₀ / 128 *
      (((sites L₀ (canonPart L₀ p y.2)).card : ℝ) + (P16K3.Terminal.size e.1 : ℝ) + 1))
    (he : e.1.ch = .phys ∨ e.1.ch = .aux) :
    ∑ y ∈ S, V₀ q₀ a (canonPart L₀ p y.2) ≤ B₀ * F₀ (P7K.S2w.unw e) := by
  refine terminal_sources_bare hd Q ε h p x w η hr ht hw hs hTube q₀ a hq₀ hq₁
    (scalarPrice_nn hd ε x w (scalarBase_nn hd ε h) _) e S hS ha ?_
  intro y hy
  obtain ⟨⟨_,_,c,hc,ho,hI,_⟩,hq⟩ := hS y hy
  exact scalar_major hd Q ε h p x w η (by omega) hw hs hc ho hI
    hq.1 (decide_eq_true he)

theorem scalar_sources (hr : 1 ≤ p.R) (ht : (L₀).block.g + 1 < x.t) (hw : x.P.live w)
    (hs : SampleGood hd Q ε h p x η) (hTube : ν₀ * profileDegree hd ε h K₀ ≤ 1/2)
    (q₀ : ℝ) (a : CanonPart d x.t → ℝ) (hq₀ : 1 ≤ q₀) (hq₁ : q₀ ≤ Real.exp (s₀ / 128))
    (e : D4.Inc d) (S : Finset X₀)
    (hS : ∀ y ∈ S, Source L₀ p x w y ∧ Terminal y.2.recd e)
    (ha : ∀ y ∈ S, a (canonPart L₀ p y.2) ≤ s₀ / 128 *
      (((sites L₀ (canonPart L₀ p y.2)).card : ℝ) + (P16K3.Terminal.size e.1 : ℝ) + 1))
    (he : e.1.ch = .phys ∨ e.1.ch = .aux) :
    ∑ y ∈ S, V₀ q₀ a (canonPart L₀ p y.2) ≤ B₀ * F₀ (P7K.S2w.unw e) :=
  scalar_sources_bare hd Q ε h p x w η hr ht (x.P.sdl_bareLive_of_live w hw)
    hs hTube q₀ a hq₀ hq₁ e S hS ha he

theorem scalar_rows_bare (hr : 1 ≤ p.R) (ht : (L₀).block.g + 1 < x.t) (hw : (x.P.bareRun w).isSome)
    (hs : SampleGood hd Q ε h p x η) (hTube : ν₀ * profileDegree hd ε h K₀ ≤ 1/2)
    (q₀ : ℝ) (a : CanonPart d x.t → ℝ) (hq₀ : 1 ≤ q₀) (hq₁ : q₀ ≤ Real.exp (s₀ / 128))
    (G : Finset (Finset (CanonPart d x.t)))
    (hG : ∀ B ∈ G, ∃ c, Context L₀ p x w c ∧ isOpt L₀ p x c ∧
      Cluster.Closed adj (records L₀ p c) B ∧ Cluster.Linked adj B ∧
      ∀ I ∈ c, EmptySource L₀ p x I)
    (ha : ∀ u ∈ G.biUnion id, ∀ e, Terminal u.core.recd e → a u ≤ s₀ / 128 *
      (((sites L₀ u).card : ℝ) + (P16K3.Terminal.size e.1 : ℝ) + 1))
    (e : D4.Inc d) (he : e.1.ch = .phys ∨ e.1.ch = .aux) :
    (∑ u ∈ (G.biUnion id).filter (fun u => Terminal u.core.recd e), V₀ q₀ a u) ≤
      B₀ * F₀ (P7K.S2w.unw e) := by
  refine terminal_rows_bare hd Q ε h p x w η hr ht hw hs hTube q₀ a hq₀ hq₁ G hG ha e
    (scalarPrice_nn hd ε x w (scalarBase_nn hd ε h) _) ?_
  intro c hc ho I hI hq
  exact scalar_major hd Q ε h p x w η (by omega) hw hs hc ho hI
    hq.1 (decide_eq_true he)

theorem scalar_rows (hr : 1 ≤ p.R) (ht : (L₀).block.g + 1 < x.t) (hw : x.P.live w)
    (hs : SampleGood hd Q ε h p x η) (hTube : ν₀ * profileDegree hd ε h K₀ ≤ 1/2)
    (q₀ : ℝ) (a : CanonPart d x.t → ℝ) (hq₀ : 1 ≤ q₀) (hq₁ : q₀ ≤ Real.exp (s₀ / 128))
    (G : Finset (Finset (CanonPart d x.t)))
    (hG : ∀ B ∈ G, ∃ c, Context L₀ p x w c ∧ isOpt L₀ p x c ∧
      Cluster.Closed adj (records L₀ p c) B ∧ Cluster.Linked adj B ∧
      ∀ I ∈ c, EmptySource L₀ p x I)
    (ha : ∀ u ∈ G.biUnion id, ∀ e, Terminal u.core.recd e → a u ≤ s₀ / 128 *
      (((sites L₀ u).card : ℝ) + (P16K3.Terminal.size e.1 : ℝ) + 1))
    (e : D4.Inc d) (he : e.1.ch = .phys ∨ e.1.ch = .aux) :
    (∑ u ∈ (G.biUnion id).filter (fun u => Terminal u.core.recd e), V₀ q₀ a u) ≤
      B₀ * F₀ (P7K.S2w.unw e) :=
  scalar_rows_bare hd Q ε h p x w η hr ht (x.P.sdl_bareLive_of_live w hw)
    hs hTube q₀ a hq₀ hq₁ G hG ha e he

end CritFPTAS.CA1V2J.P16.P16K3.Arrow
end
