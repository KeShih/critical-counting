import CritFPTAS.CA1V2_P16K3_TimeMode

/-! Geometry only needs actual nonzero rows on the support of the measure.
A forecast uses its normalized mass at each pivot. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.TimeGeo
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words P16 P16K2Skeptic.DartCX
open Arrow TimeMode altAgy altAgy.W2
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 4096
variable {d m : ℕ}
structure Slot (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
    (p : Par) (x : Instc d) (w : Word d x.t) (η : D6.Sample (plan hd Q ε h) p x)
    (b : Mode) (μ : ↥(labelMenu (plan hd Q ε h) x w) → ℝ) : Prop where
  valid : b.Valid
  nn : ∀ i, 0 ≤ μ i
  occurs : ∀ i, 0 < μ i → ∃ c : List (Part d x.t), ∃ I ∈ c,
    Arrow.Context (plan hd Q ε h) p x w c ∧ isOpt (plan hd Q ε h) p x c ∧
    Matches b (canonPart (plan hd Q ε h) p I) i.val ∧
    ∃ q, Arrow.Terminal I.recd q ∧ unitFixedRow (plan hd Q ε h) p x w hd η (I.recd,q) ≠ 0
  nominal_le : b.ch ≠ .fore → ∀ i, 0 < μ i → μ i ≤ nominal d b.m
  forecast : b.ch = .fore → ∀ j : Fin x.t, ∑ i ∈ univ.filter (fun i : ↥(labelMenu (plan hd Q ε h) x w) => i.val.1 = j), μ i ≤ 1

end CritFPTAS.CA1V2J.P16.P16K3.TimeGeo
end
