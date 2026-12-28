import CritFPTAS.ScaleL2Main

/-!
# HYP-M specification, part 5: scale.md Lemma 2 (the strict comparison (4))

Sources: `proof/scale.md` lines 85–141 (§4), `proof/angles.md` §3 (influence expansion),
`paper/parts/balance.tex` Lemma `lem:strict`. Reviews: V1 §3 "§4 Lemma 2", S-2 §3.4 (the constant
`(1+√3)/3` is **sharp**: margin ≈ 8.9% at `d = 2`).

The proved leaves of Lemma 2 (`vac_ratio_psi`, `aPos_succ_sub`, `gSib_eq_pairs`, `endpoint_absorb`,
`psiWalk_eq`, `psiWalk_le_arr`, …) were moved verbatim to `ScaleL2Base.lean` in round 6 (same names
and namespaces). The proof of `scale_lemma2` is assembled in `ScaleL2Main.lean` (`l2_main`) from
* `l2_row_log` (`ScaleL2Row`): identity (1) and the linearised log-ratio, `2|g| ≤ (1+η)(√d/(d-1))
  · avg AW`, `AW` the `W`-weighted first arrival (5);
* `l2_wl_sum` (`ScaleL2WL`): `W → L` with the forced step back to the launch vertex, summed by
  `scale_lemma1`;
* `l2_late_sum` (`ScaleL2Late`): unclean (late) arrivals, split `a ≤ λ + a^{3/2}/√λ`, summed by
  `entry_sum` and the `3/2` moment of `scale_lemma1_moments`;
* the geometric nodes `l2_split`, `l2_endpt`, `l2_indep`, `l2_short`, `l2_hlow`, `l2_late_geo`
  (`ScaleL2Geo`);
* the averaging and the limiting constant `l2_alg`, `l2_const` (`ScaleL2Alg`).
-/

namespace CritFPTAS

open Finset DeletionTree

/-! ## scale.md Lemma 2 -/

/-- **SCALE-LEM2** (scale.md Lemma 2, eq. (4); balance.tex Lemma `lem:strict`). Fix
`(1+√3)/3 < ρ < 1`. For every `ε > 0`, choosing `R` large, then `M`, then any sufficiently large
far scale `Nf`, the nonnegative predictable error `e = (2|g| - ρH)_+` on far rows has expected
remaining sum at most `ε` from every prefix. -/
theorem scale_lemma2 {d : ℕ} (hd : 2 ≤ d) : ∀ ρ : ℝ, (1 + Real.sqrt 3) / 3 < ρ → ρ < 1 →
    ∀ ε : ℝ, 0 < ε → ∃ R₀ : ℕ, ∀ R : ℕ, R₀ ≤ R → ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M → ∃ N₀ : ℕ,
      ∀ Nf : ℕ, N₀ ≤ Nf → ∀ (V : Type) [DecidableEq V] (P : DirectedProblem V d),
        UnifRem P.liveP ((P.toTree hd).onFull Nf
          (fun t w => max 0 (2 * |(P.toTree hd).gSib w| - ρ * P.HPot hd R M t w))) ε := by
  exact l2_main hd

end CritFPTAS
