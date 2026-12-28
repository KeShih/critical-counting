import CritFPTAS.CA1V2_P16K3_TimeMode

/-! A labelled orbit has one common list of receiving depths and
one common cycle type throughout its mode fibre. -/

noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.TimeMode
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words P16 P16K altAgy altAgy.W2
open Arrow ArrowForest P16K2Skeptic.DartCX P7K
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 4096

variable {d t m n : ℕ}

def target (b : Fin (n+1) → Mode) (r i : Fin (n+1)) : Port :=
  (b (ArrowForest.step r i)).incoming i

structure Shape (r : Fin (n+1)) (b : Fin (n+1) → Mode) : Prop where
  valid : ∀ i, (b i).Valid
  forecast : ∀ i, (b i).ch = .fore → (b i).m = 0 ∧ (b i).term = .static
  legal : ∀ i, (b i).ch ≠ .fore → (target b r i).Legal (b (ArrowForest.step r i))
  send : ∀ i, (b i).ch ≠ .mat → (b i).sendLen = (b i).m
  span : ∀ i, (b i).m ≤ (b i).sendLen + (b i).outLen
  reception : ∀ i, (b i).ch = .mat → (b (ArrowForest.step r i)).outLen ≤ (target b r i).depth
  path : ∀ i < r, (b i).ch ≠ .fore ∧ (b i).ch ≠ .mat
  cycle : (r = Fin.last n ∧ (b r).ch = .fore) ∨
    (∀ i ≥ r, (b i).ch ≠ .fore ∧ (b i).ch ≠ .mat) ∨
    (r < Fin.last n ∧ ∀ i ≥ r, (b i).ch = .mat)

structure Covers (x : Instc d) (w : Word d x.t) (D : ℕ) (r : Fin (n+1))
    (b : Fin (n+1) → Mode) (u : Fin (n+1) → CanonPart d x.t)
    (l : Fin (n+1) → WireLabel d x.t) : Prop extends Shape r b where
  matchesAt : ∀ i, Matches (b i) (u i) (l i)
  touches : ∀ i, (b i).ch ≠ .fore →
    (target b r i).Contact x w D (l i).1.val (sendArm x (l i)) (l (ArrowForest.step r i))

end CritFPTAS.CA1V2J.P16.P16K3.TimeMode
end
