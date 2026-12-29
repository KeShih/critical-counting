import CriticalCounting.Walks.HardCore.SampleSize

/-!
# Walks/HardCore/Sample: the sample `ν_t` of §3.1 (entry point)

Paper: *Critical Ising and hard-core counting by compressing walks* (December 2026), §3.1,
"Which moments suffice" and "Computing the sample" (`paper/critical-counting-walks.tex`
l. 238–270):

> Match the expectation of every product of up to four tests under `µ_t` to within `ζ`.
> …
> Construct a separate sample for each final depth `t`. Put `k = 4l`. … Compress by Lemma 1.1, or
> keep the mixture unchanged when it has at most `M` terms. At step `s` all unconditional weights
> have denominator dividing `M d^s` … Thus `M ≥ (H+2)² J_0/ζ²` suffices. At the end discard dead
> paths without renormalizing.

This file only bundles the results of the `Sample*` files for the consumers (the fit, the check
and the cost lanes).

## Files

* `SampleRun`: computable directed query (`bport`, `runC`, `muC`, `dartC`, `agreeC`), the
  nominal chain (`nom`, `walkS`), masking (`runF_maskS`), concatenation (`cat`, `runF_cat`),
  suffix expectations (`sufE`).
* `SampleList`: grouping keyed lists (`groupK`).
* `SampleGram`: the prefix vectors (`vec`), the Markov product (`markovC`) and the Gram matrix
  (3.7) (`gramC`, `gramC_eq`), norms (`norm_vec_le_J0`), test vectors (`uvec`).
* `SampleFactor`: four-test products are coordinate functionals of the prefix vectors
  (`fac_test4`, `sufE_eq_inner`).
* `SampleAlgo`: **the algorithm** (`sample P s0 t l H M : List (Word d t × ℚ) × Bool`), computable.
* `SampleStep`: one advance/compression step (`Phi_advance`, `compress_err`, `stepRows_err`).
* `SampleMain`: the hybrid argument (`hybrid_le`), **`sample_momentMatch`**, `sample_exact`,
  positivity, support, mass.
* `SampleSize`: sizes and denominators (`length_sampleK_le`, `herd_candidates_le`,
  `den_runRows`, `gramC_den`, …).

## Main result

`sample_spec`: under `PortInj P`, `0 < d`, `t ≤ H`, `0 < ζ` and `M ≥ (H+2)² J₀/ζ²`
(`J₀ = 2^d B_{4l}(H + 1)`), the output `(out, unchanged) = sample P s0 t l H M` satisfies

1. `MomentMatch P s0 t l µ_t ν_t ζ` with `ν_t = wfun out`;
2. every item of `out` has positive weight and a live word; `ν_t ≥ 0`; `∑ ν_t ≤ 1`;
3. `unchanged = true → ν_t = µ_t`;
4. `out` has at most `M |V| (d + 1)` items and every weight times `M d^t` is a natural number.

## Deviations

See the individual files.  Global: `PortInj P` is assumed to identify the computable process with
`PortNumbering.runF` (whose back ports are chosen by `Classical.choose`); no `Good` hypothesis on
the start state is needed.
-/

set_option linter.unusedSectionVars false

namespace CriticalCounting.Walks.HardCore

open Finset CriticalCounting

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {d : ℕ}

namespace Sample

variable (P : PortNumbering G d)

/-- **The sample `ν_t` (§3.1), bundled.** -/
theorem sample_spec (hP : PortInj P) (hd : 0 < d) (s0 : HState V d) {t l H M : ℕ}
    (htH : t ≤ H) {ζ : ℝ} (hζ : 0 < ζ)
    (hM : ((H : ℝ) + 2) ^ 2 * (J0 d (4 * l) H : ℝ) / ζ ^ 2 ≤ M) :
    MomentMatch P s0 t l (Hist.mu P s0 t) (wfun (sample P s0 t l H M).1) ζ
    ∧ (∀ p ∈ (sample P s0 t l H M).1, 0 < p.2 ∧ (P.runF s0 t p.1).isSome)
    ∧ (∀ w, 0 ≤ wfun (sample P s0 t l H M).1 w)
    ∧ (∀ w, wfun (sample P s0 t l H M).1 w ≠ 0 → (P.runF s0 t w).isSome)
    ∧ ∑ w, wfun (sample P s0 t l H M).1 w ≤ 1
    ∧ ((sample P s0 t l H M).2 = true → wfun (sample P s0 t l H M).1 = Hist.mu P s0 t)
    ∧ (sample P s0 t l H M).1.length ≤ M * (Fintype.card V * (d + 1))
    ∧ (∀ p ∈ (sample P s0 t l H M).1, IsNat (p.2 * (M * (d : ℚ) ^ t))) := by
  have hJ : (0 : ℝ) < (J0 d (4 * l) H : ℝ) := by exact_mod_cast J0_pos d (4 * l) H
  have hM1 : 1 ≤ M := one_le_M hJ hζ hM
  refine ⟨sample_momentMatch P hP hd s0 htH hζ hM, fun p hp => ⟨?_, ?_⟩, fun w => ?_, fun w hw => ?_,
    ?_, sample_exact P hP hd s0 hM1, ?_, fun p hp => ?_⟩
  · exact sample_pos P hP hd s0 t _ _ hM1 hp
  · exact sample_out_live P hP s0 t _ _ M hp
  · exact sample_nonneg P hP hd s0 t _ _ hM1 w
  · exact sample_live P hP s0 t _ _ M hw
  · exact sample_mass_le_one P hP hd s0 t _ _ hM1
  · exact length_sampleK_le P s0 t _ _ hM1
  · exact den_sampleK P hd s0 t _ _ hM1 hp

end Sample

end CriticalCounting.Walks.HardCore
