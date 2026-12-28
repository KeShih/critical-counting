import CritFPTAS.LOPercLemmas

/-!
# loperc node A10 `stepQ_geom` (step geometry)

Frozen statement: `LOPercNodes.lean:163` (`CritFPTAS.LOPerc.stepQ_geom`, v1); design report
`formalization/reports/LOPERC-design.md` §3–§4, §13.  `may_assume`: none.

Source: learner.md Lemma 7, "`N_k` … then `N_k ∈ [‖a_k‖, 2‖a_k‖)`"; here
`s = sqrtLoRel(‖a‖², 1/2) ∈ [‖a‖/√2, ‖a‖]`, so the step length `ρ‖a‖/s ∈ [ρ, √2ρ]`; the grid
`shrinkRound 0 Ng` moves each of the `t·N²` entries by `≤ 1/Ng` (`shrinkRound_err`).

## Proof

* `‖toE X‖² = Σ_j Σ_a Σ_b X_j[a,b]²` (`stepG_toE_norm_sq`, from
  `EuclideanSpace.real_norm_sq_eq` and `Fintype.sum_prod_type`), so `‖toE (ptR a)‖² = nrm2 a` (cast).
* `sqrtLoRel_bracket` with `τ = 1/2`: `nrm2/2 ≤ s² ≤ nrm2`, and `s ≥ 0` (`lowerSqrt_nonneg`), so
  `s > 0`.  The step length is `ℓ := ρ‖a‖/s`; `s ≤ ‖a‖` gives `ℓ ≥ ρ ≥ ρ/2`, and
  `‖a‖² ≤ 2s² ≤ (9/4)s²` gives `ℓ ≤ 3ρ/2`.  Moreover `(ℓ/‖a‖)•a = (ρ/s)•a`.
* Every coordinate of `toE(ptR(stepQ H a)) − (toE(ptR H) + (ρ/s)•toE(ptR a))` is the cast of
  `shrinkRound 0 Ng A − (1−0)·A` at one entry, of absolute value `≤ 1/Ng` (`shrinkRound_err`).
  Hence the squared norm is `≤ t·N²/Ng² ≤ ((t·N² + 1)/Ng)²`.

Helpers carry the prefix `stepG_` (no clash with the other node files of namespace
`CritFPTAS.LOPerc.N`).
-/

set_option linter.unusedSectionVars false

namespace CritFPTAS.LOPerc.N

open Matrix
open CritFPTAS.KLA
open CritFPTAS.LOPerc

variable {V : Type} [DecidableEq V] {d : ℕ}

/-- **[PROVED] The squared norm of the Frobenius embedding** `toE`:
`‖toE X‖² = Σ_j Σ_a Σ_b X_j[a,b]²`. -/
theorem stepG_toE_norm_sq {o : ObjRepT V d} {t : ℕ} (X : PtR o t) :
    ‖toE X‖ ^ 2 = ∑ j, ∑ a, ∑ b, X j a b ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp only [toE, PiLp.toLp_apply, Fintype.sum_prod_type]

/-- **[PROVED]** `‖toE (ptR a)‖² = nrm2 a` (cast). -/
theorem stepG_toE_ptR_norm_sq {o : ObjRepT V d} {t : ℕ} (a : Pt o t) :
    ‖toE (ptR a)‖ ^ 2 = (nrm2 o t a : ℝ) := by
  rw [stepG_toE_norm_sq]
  simp only [ptR, nrm2, sq]
  push_cast
  rfl

/-- **[PROVED] The step on one entry**: `stepQ` is `shrinkRound 0 Ng` of `H + (ρ/s)a`, entrywise
within `1/Ng` (`shrinkRound_err`, cast to `ℝ`). -/
theorem stepG_entry_err (o : ObjRepT V d) (t : ℕ) (ρ : ℚ) {Ng : ℕ} (hNg : 1 ≤ Ng)
    (H a : Pt o t) (j : Fin t) (x y : Fin (nH o)) :
    |((stepQ o t ρ Ng H a j x y : ℚ) : ℝ) - ((H j x y : ℝ) +
        (ρ : ℝ) / (sqrtLoRel (nrm2 o t a) (1 / 2) : ℝ) * (a j x y : ℝ))| ≤ 1 / (Ng : ℝ) := by
  have h := shrinkRound_err (0 : ℚ) hNg
    (fun x y => H j x y + ρ / sqrtLoRel (nrm2 o t a) (1 / 2) * a j x y) x y
  have e : stepQ o t ρ Ng H a j x y = shrinkRound 0 Ng
      (fun x y => H j x y + ρ / sqrtLoRel (nrm2 o t a) (1 / 2) * a j x y) x y := rfl
  rw [e]
  simp only [sub_zero, one_mul] at h
  have h' : ((|shrinkRound 0 Ng
      (fun x y => H j x y + ρ / sqrtLoRel (nrm2 o t a) (1 / 2) * a j x y) x y -
      (H j x y + ρ / sqrtLoRel (nrm2 o t a) (1 / 2) * a j x y)| : ℚ) : ℝ) ≤
      ((1 / (Ng : ℚ) : ℚ) : ℝ) := by exact_mod_cast h
  push_cast at h'
  exact h'

/-- **A10. Step geometry** (learner.md Lemma 7: "`N_k` … then `N_k ∈ [‖a_k‖, 2‖a_k‖)`";
here `s = sqrtLoRel(‖a‖², 1/2) ∈ [‖a‖/√2, ‖a‖]`, so the step length `ρ‖a‖/s ∈ [ρ, √2ρ]`; the grid
`shrinkRound 0 Ng` moves each of the `t·N²` entries by `≤ 1/Ng`, `shrinkRound_err`).  (Statement
verbatim from `LOPercNodes.lean:163`, `CritFPTAS.LOPerc.stepQ_geom`.) -/
theorem stepQ_geom_proof (o : ObjRepT V d) (t : ℕ) {ρ : ℚ} (hρ : 0 < ρ) {Ng : ℕ} (hNg : 1 ≤ Ng)
    (H a : Pt o t) (ha : 0 < nrm2 o t a) :
    ∃ ℓ : ℝ, (ρ : ℝ) / 2 ≤ ℓ ∧ ℓ ≤ 3 * (ρ : ℝ) / 2 ∧
      ‖toE (ptR (stepQ o t ρ Ng H a)) - (toE (ptR H) + (ℓ / ‖toE (ptR a)‖) • toE (ptR a))‖ ≤
        ((t * nH o * nH o + 1 : ℕ) : ℝ) / Ng := by
  -- the relative bracket `s`
  obtain ⟨hs1, hs2⟩ := sqrtLoRel_bracket ha (by norm_num : (0 : ℚ) < 1 / 2) (by norm_num)
  have hs0 : 0 ≤ sqrtLoRel (nrm2 o t a) (1 / 2) :=
    CriticalCounting.Walks.HardCore.Arith.lowerSqrt_nonneg _ _
  set s := sqrtLoRel (nrm2 o t a) (1 / 2) with hs
  have hspos : 0 < s := by
    rcases hs0.lt_or_eq with h | h
    · exact h
    · exfalso
      rw [← h] at hs1
      nlinarith
  -- real quantities
  have hnorm := stepG_toE_ptR_norm_sq a
  set n := ‖toE (ptR a)‖ with hn
  have hn0 : 0 ≤ n := norm_nonneg _
  have haR : (0 : ℝ) < (nrm2 o t a : ℝ) := by exact_mod_cast ha
  have hnpos : 0 < n := by
    rcases hn0.lt_or_eq with h | h
    · exact h
    · exfalso
      rw [← h] at hnorm
      nlinarith
  have hsR : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hspos
  have hρR : (0 : ℝ) < (ρ : ℝ) := by exact_mod_cast hρ
  have hs1' : nrm2 o t a / 2 ≤ s ^ 2 := by linarith
  have hs1R : (nrm2 o t a : ℝ) / 2 ≤ (s : ℝ) ^ 2 := by exact_mod_cast hs1'
  have hs2R : (s : ℝ) ^ 2 ≤ (nrm2 o t a : ℝ) := by exact_mod_cast hs2
  rw [← hnorm] at hs1R hs2R
  -- `s ≤ ‖a‖` and `‖a‖ ≤ (3/2) s`
  have hsn : (s : ℝ) ≤ n := by nlinarith
  have hns : n ≤ 3 / 2 * (s : ℝ) := by nlinarith
  refine ⟨(ρ : ℝ) * n / s, ?_, ?_, ?_⟩
  · -- `ρ/2 ≤ ρ ≤ ρ‖a‖/s`
    rw [le_div_iff₀ hsR]
    nlinarith
  · rw [div_le_iff₀ hsR]
    nlinarith
  · -- the rounding error
    have hc : (ρ : ℝ) * n / s / n = (ρ : ℝ) / s := by field_simp
    rw [hc]
    set D := toE (ptR (stepQ o t ρ Ng H a)) - (toE (ptR H) + ((ρ : ℝ) / s) • toE (ptR a)) with hD
    have hNgR : (0 : ℝ) < (Ng : ℝ) := by exact_mod_cast hNg
    have hcoord : ∀ i, D i ^ 2 ≤ (1 / (Ng : ℝ)) ^ 2 := by
      intro i
      have e : D i = ((stepQ o t ρ Ng H a i.1 i.2.1 i.2.2 : ℚ) : ℝ) -
          ((H i.1 i.2.1 i.2.2 : ℝ) + (ρ : ℝ) / (s : ℝ) * (a i.1 i.2.1 i.2.2 : ℝ)) := by
        simp only [hD, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, toE, ptR, smul_eq_mul]
      rw [e]
      have h := stepG_entry_err o t ρ hNg H a i.1 i.2.1 i.2.2
      rw [← hs] at h
      exact sq_le_sq' (abs_le.1 h).1 (abs_le.1 h).2
    have hsum : ‖D‖ ^ 2 ≤ ((t * nH o * nH o : ℕ) : ℝ) * (1 / (Ng : ℝ)) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      calc ∑ i, D i ^ 2 ≤ ∑ _i : Fin t × Fin (nH o) × Fin (nH o), (1 / (Ng : ℝ)) ^ 2 :=
            Finset.sum_le_sum fun i _ => hcoord i
        _ = ((t * nH o * nH o : ℕ) : ℝ) * (1 / (Ng : ℝ)) ^ 2 := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
              nsmul_eq_mul]
            push_cast
            ring
    have hB0 : (0 : ℝ) ≤ ((t * nH o * nH o + 1 : ℕ) : ℝ) / Ng := by positivity
    apply le_of_pow_le_pow_left₀ (by norm_num : (2 : ℕ) ≠ 0) hB0
    refine hsum.trans ?_
    set c : ℝ := ((t * nH o * nH o : ℕ) : ℝ) with hcdef
    have hc0 : (0 : ℝ) ≤ c := by positivity
    have e2 : ((t * nH o * nH o + 1 : ℕ) : ℝ) = c + 1 := by rw [hcdef]; push_cast; ring
    rw [e2, div_pow, div_pow, one_pow, mul_one_div]
    gcongr
    nlinarith

/-- The node under its frozen name (§13 convention: same name in namespace `CritFPTAS.LOPerc.N`). -/
theorem stepQ_geom (o : ObjRepT V d) (t : ℕ) {ρ : ℚ} (hρ : 0 < ρ) {Ng : ℕ} (hNg : 1 ≤ Ng)
    (H a : Pt o t) (ha : 0 < nrm2 o t a) :
    ∃ ℓ : ℝ, (ρ : ℝ) / 2 ≤ ℓ ∧ ℓ ≤ 3 * (ρ : ℝ) / 2 ∧
      ‖toE (ptR (stepQ o t ρ Ng H a)) - (toE (ptR H) + (ℓ / ‖toE (ptR a)‖) • toE (ptR a))‖ ≤
        ((t * nH o * nH o + 1 : ℕ) : ℝ) / Ng :=
  stepQ_geom_proof o t hρ hNg H a ha

end CritFPTAS.LOPerc.N
