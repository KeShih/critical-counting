import CritFPTAS.ScaleDampProof

/-!
# HYP-M, assembled (scale.md Theorem 3 and §6)

The stated nodes `scale_damping` (SCALE-U) and `hypm` (HYP-M), moved here from `ScaleMain`
with their statements verbatim, now that both halves are proved: `scale_thm3`
(ScaleMain, through `scale_lemma2`) and `scale_damping_proof` (ScaleDampProof).
-/

namespace CritFPTAS

/-- **SCALE-U** (scale.md §6, (11)–(12); balance.tex eq:chargemoment, eq:scaledamp, eq:dampedmax).
Conditional on the conclusions of Theorem 3 for a table (bounded, one on far rows, (6)), for every
window `rb ≥ N` and all sufficiently large damping exponents the damped moments hold uniformly
over directed problems and admissible cycle bounds `D⁺`. Inputs: `close_le_bareClose`,
`bareClose_sum`, `bareCycle_unif` (walks.md (14)), `ordered_moments`, `dampU_bounds`. -/
theorem scale_damping {d : ℕ} (hd : 2 ≤ d) {r Nf : ℕ} (tab : LocalTable d r) {Cb p₀ C : ℝ}
    (hCb : 1 ≤ Cb) (htab : TableBounded tab Cb)
    (hthm : ∀ (V : Type) [DecidableEq V] (P : DirectedProblem V d),
      FarOne hd P Nf (P.tableFactor tab) ∧ MomentMax (P.toTree hd) (P.tableFactor tab) p₀ C) :
    ∀ rb : ℕ, Nf ≤ rb → ∃ bexp₀ : ℕ, ∀ bexp : ℕ, bexp₀ ≤ bexp → ∃ a C' : ℝ, 0 < a ∧
      ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (n : ℕ) (Dp : V → ℝ),
        P.S.card ≤ n → P.DampSandwich Dp n →
          DampedMoments hd P (P.tableFactor tab) Dp rb bexp p₀ a C' :=
  scale_damping_proof hd tab hCb htab hthm

/-- **HYP-M** from its two halves (assembly only; all mathematical content is in `scale_thm3` and
`scale_damping`). -/
theorem hypm {d : ℕ} (hd : 2 ≤ d) : HYPM d hd := by
  obtain ⟨r, Nf, tab, Cb, p₀, C, hNr, hCb, hp₀, htab, hthm⟩ := scale_thm3 hd
  exact ⟨r, Nf, tab, Cb, p₀, C, hNr, hCb, hp₀, htab, hthm,
    scale_damping hd tab hCb htab hthm⟩

end CritFPTAS
