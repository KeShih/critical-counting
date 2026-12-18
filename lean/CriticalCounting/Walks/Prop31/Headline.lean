import CriticalCounting.Walks.Prop31.Final.All
import CriticalCounting.Walks.HardCore.AlgMain

/-!
# Walks/Prop31/Headline: the hard-core QPTAS at the uniqueness threshold, unconditionally

Paper: *Critical Ising and hard-core counting by compressing walks* (December 2026 draft), Theorem 1(2):
for every `Δ ≥ 3`, the hard-core partition function at `λ_c(Δ) = d^d/(d−1)^{d+1}` (`d = Δ − 1`) of
graphs of maximum degree `≤ Δ` can be approximated within relative error `ε` deterministically in
time `exp(poly_Δ(log(n/ε)))`. This is Theorem 1 of `paper/hard-core.tex` with every activity equal
to `λ_c`; activities that vary by vertex are not formalized (see `Walks/Prop31/README.md` for the
numbering).

This module only combines two proved theorems about the same algorithm `HardCore.Alg.hcAlg`:

* accuracy, `HardCore.Alg.hcAlg_correct` (§3; unconditional, December 14), and
* time, `Prop31.Final.hcAlgM_quasipoly_unconditional` (§3 cost bound with Proposition 3.1 now
  proved in Lean via §§4–9: `Prop31.Final.prop31`).

## Scope (read before citing)

* Time is the charged cost of the monadic mirror `Cost.hcAlgM` in the `TimeM` writer monad, tied to
  `hcAlg` by `Cost.hcAlgM_val`; it is not compiled-code or Turing-machine time. Known polynomial
  undercharges are listed in `Walks/Cost/HCHeadline.lean` and `Walks/NOTES.md`.
* The additive term `tAccQ (sizeQ ε)` pays for reading and rounding an arbitrary rational `ε`.
* `C'`, `K'` are existential (they depend only on `Δ`).
* Input: a simple graph on `Fin n` with maximum degree `≤ Δ` (the port numbering is computed).
-/

namespace CriticalCounting.Walks.Prop31

open CriticalCounting.Walks.HardCore CriticalCounting.Ising.Cost Finset

/-- **Deterministic QPTAS for the hard-core model at criticality** (`Δ ≥ 3`, `λ = λ_c(Δ)`): the
algorithm `hcAlg` returns `Ẑ` with `|Ẑ / Z_G(λ_c) − 1| ≤ ε`, and its `TimeM` mirror computes the same
value in time `≤ exp(C' (1 + log((n+2)/ε))^{K'}) + tAccQ(size ε)`. No hypotheses beyond `Δ ≥ 3`. -/
theorem hardcore_qptas {Δ : ℕ} (hΔ : 3 ≤ Δ) :
    ∃ (C' : ℝ) (K' : ℕ), ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ Δ) → ∀ ε : ℚ, 0 < ε → ε < 1 →
        |(Alg.hcAlg G Δ ε : ℝ) / hcZ G (lamC (Δ - 1)) univ - 1| ≤ ε ∧
        (Cost.hcAlgM G Δ ε).val = Alg.hcAlg G Δ ε ∧
        ((Cost.hcAlgM G Δ ε).time : ℝ) ≤
          Real.exp (C' * (1 + Real.log ((n + 2) / (ε : ℝ))) ^ K') + Cost.tAccQ (sizeQ ε) := by
  obtain ⟨C', K', h⟩ := Final.hcAlgM_quasipoly_unconditional hΔ
  exact ⟨C', K', fun n G _ hdeg ε h0 h1 =>
    ⟨Alg.hcAlg_correct G hΔ hdeg h0 h1, (h n G hdeg ε h0 h1).1, (h n G hdeg ε h0 h1).2⟩⟩

end CriticalCounting.Walks.Prop31
