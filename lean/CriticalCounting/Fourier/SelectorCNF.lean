import CriticalCounting.Fourier.SwitchTheorem
import CriticalCounting.Fourier.SelectorCNFCore

namespace CriticalCounting.Fourier.SelectorCNF

universe u
variable {n : Nat} {Ω : Fin n → Type u}

noncomputable abbrev value (tests : List (Test Ω)) (w : ∀ i, Ω i) : ℝ :=
  truth (1 : ℝ) 0 tests w

theorem pullback (tests : List (Test Ω)) (x y : ∀ i, Ω i) :
    (fun z : Cube n => value tests (fun i => if z i then y i else x i)) =
      indicator (compile tests x y) :=
  truth_pullback (1 : ℝ) 0 tests x y

/-- Constants are uniform over tests, coordinates, domains and both selectors. -/
theorem selector_tail :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ (m : Nat) (A : Fin m → Type u) (tests : List (Test A))
        (x y : ∀ i, A i) (k : Nat),
        tail (fun z : Cube m => value tests (fun i => if z i then y i else x i)) k ≤
          C * Real.exp (-c * (k : ℝ)) := by
  obtain ⟨C, c, hC, hc, h⟩ := Switch.twoCNF_exponential_Walsh_tail
  refine ⟨C, c, hC, hc, ?_⟩
  intro m A tests x y k
  rw [pullback]
  exact h m _ k (width tests x y)

end CriticalCounting.Fourier.SelectorCNF
