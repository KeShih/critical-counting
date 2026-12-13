import Mathlib.Analysis.RCLike.Basic

/-!
# Normalizing an approximate list (Appendix A, (Tape 3))

This file formalizes the final normalization step of Appendix A ("Deterministic integration of
tapes", paragraph on locally normalized component tapes) of *Critical Ising and Hard-Core
Counting: compact self-contained proof*:

> The final uniform raw list has `Q′, N′` within `δ` of `Q, N`; take `δ ≪ Q`. Weight by `h`
> on each representative and normalize the list. Since `|N′| ≤ Q′`,
> `|N/Q − N′/Q′| ≤ 2δ/Q`.   (Tape 3)

## Main result

* `abs_div_sub_div_le`: for reals with `Q > 0`, `|Q − Q′| ≤ δ`, `|N − N′| ≤ δ` and
  `|N′| ≤ Q′`, we have `|N/Q − N′/Q′| ≤ 2δ/Q`.

## Remarks

* No smallness `δ ≪ Q` is needed for the inequality itself (the paper uses it elsewhere, to
  keep `Q′ > 0`). The hypothesis `Q′ ≥ 0` is implied by `|N′| ≤ Q′`.
* Lean's convention `x / 0 = 0` makes the degenerate case `Q′ = 0` harmless: then `N′ = 0`,
  so `N′/Q′ = 0` and `|N/Q| = |N − N′|/Q ≤ δ/Q`. Thus the statement needs no `Q′ > 0`.
* In the paper the observation integrals `N, N′` may be complex while `Q, Q′` are real;
  `norm_div_sub_div_le` states the same bound for `N, N′` in any `RCLike` field
  (e.g. `ℂ`), with `Q, Q′` real.
-/

namespace CriticalCounting.Integration

/-- **(Tape 3).** If `Q > 0`, `|Q − Q′| ≤ δ`, `|N − N′| ≤ δ` and `|N′| ≤ Q′`, then
`|N/Q − N′/Q′| ≤ 2δ/Q`. (With Lean's `x / 0 = 0`, the case `Q′ = 0` is included.) -/
theorem abs_div_sub_div_le {Q Q' N N' δ : ℝ} (hQ : 0 < Q) (hQQ : |Q - Q'| ≤ δ)
    (hNN : |N - N'| ≤ δ) (hN' : |N'| ≤ Q') :
    |N / Q - N' / Q'| ≤ 2 * δ / Q := by
  have hδ : 0 ≤ δ := (abs_nonneg _).trans hNN
  have hQ'0 : 0 ≤ Q' := (abs_nonneg _).trans hN'
  rcases hQ'0.eq_or_lt with h | h
  · -- degenerate case `Q′ = 0`: then `N′ = 0`
    subst h
    have hN'0 : N' = 0 := abs_nonpos_iff.1 hN'
    subst hN'0
    rw [sub_zero] at hNN
    rw [zero_div, sub_zero, abs_div, abs_of_pos hQ]
    gcongr
    linarith
  · have key : N / Q - N' / Q' = ((N - N') + (N' / Q') * (Q' - Q)) / Q := by
      field_simp
      ring
    have hr : |N' / Q'| ≤ 1 := by
      rw [abs_div, abs_of_pos h]
      exact (div_le_one h).2 hN'
    rw [key, abs_div, abs_of_pos hQ]
    gcongr
    calc |N - N' + N' / Q' * (Q' - Q)| ≤ |N - N'| + |N' / Q'| * |Q' - Q| := by
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul]
      _ ≤ δ + 1 * δ := by
          rw [abs_sub_comm Q' Q]
          gcongr
      _ = 2 * δ := by ring

/-- **(Tape 3)** for complex (more generally `RCLike`) observation integrals `N, N′` and real
normalizations `Q, Q′`: if `Q > 0`, `|Q − Q′| ≤ δ`, `‖N − N′‖ ≤ δ` and `‖N′‖ ≤ Q′`, then
`‖N/Q − N′/Q′‖ ≤ 2δ/Q`. -/
theorem norm_div_sub_div_le {𝕜 : Type*} [RCLike 𝕜] {Q Q' δ : ℝ} {N N' : 𝕜} (hQ : 0 < Q)
    (hQQ : |Q - Q'| ≤ δ) (hNN : ‖N - N'‖ ≤ δ) (hN' : ‖N'‖ ≤ Q') :
    ‖N / (Q : 𝕜) - N' / (Q' : 𝕜)‖ ≤ 2 * δ / Q := by
  have hδ : 0 ≤ δ := (norm_nonneg _).trans hNN
  have hQ'0 : 0 ≤ Q' := (norm_nonneg _).trans hN'
  have hQne : (Q : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.2 hQ.ne'
  rcases hQ'0.eq_or_lt with h | h
  · subst h
    have hN'0 : N' = 0 := norm_le_zero_iff.1 hN'
    subst hN'0
    rw [sub_zero] at hNN
    rw [zero_div, sub_zero, norm_div, RCLike.norm_ofReal, abs_of_pos hQ]
    gcongr
    linarith
  · have hQ'ne : (Q' : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.2 h.ne'
    have key : N / (Q : 𝕜) - N' / (Q' : 𝕜) =
        ((N - N') + (N' / (Q' : 𝕜)) * ((Q' : 𝕜) - Q)) / Q := by
      field_simp
      ring
    have hr : ‖N' / (Q' : 𝕜)‖ ≤ 1 := by
      rw [norm_div, RCLike.norm_ofReal, abs_of_pos h]
      exact (div_le_one h).2 hN'
    have hd : ‖(Q' : 𝕜) - Q‖ ≤ δ := by
      rw [← RCLike.ofReal_sub, RCLike.norm_ofReal, abs_sub_comm]
      exact hQQ
    rw [key, norm_div, RCLike.norm_ofReal, abs_of_pos hQ]
    gcongr
    calc ‖N - N' + N' / (Q' : 𝕜) * ((Q' : 𝕜) - Q)‖
        ≤ ‖N - N'‖ + ‖N' / (Q' : 𝕜)‖ * ‖(Q' : 𝕜) - Q‖ := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_mul]
      _ ≤ δ + 1 * δ := by gcongr
      _ = 2 * δ := by ring

end CriticalCounting.Integration
