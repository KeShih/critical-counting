import CritFPTAS.klakitDefsLA

/-!
# klakit node `sqrtHiRelM_time_le` (time of the relative upper square-root bracket)

Frozen statement: `KLANodes.lean:176` (`CritFPTAS.KLA.sqrtHiRelM_time_le`, new in v1, statement
review P6); design report `formalization/reports/KLA-design.md` §12.5–§12.6 (row 15).
`may_assume`: none, hence no `H_` hypotheses.  `sqrtHiRelM_time_le_proof` is the same statement
under the name requested by the round-1 task.

Source: "Mirrors for all of them", COMPUTABLE-SIMPLIFIED §3 Step 2 (K-SQRT: "`sqrtLo`/`sqrtHi`
(from `lowerSqrt`)"); docstring of the frozen node: "Time of the relative upper bracket."

## Proof

`sqrtHiRelM x τ` (KLAMirror) is `divQ τ 2`, `mulQ (τ/2) x`, `addQ x 1`, `divQ (τ/2·x) (x+1)`,
then `sqrtHiM x tol` = `lowerSqrtM x tol` followed by `addQ (lowerSqrt x tol) tol`.
* Sizes (`sizeQ x, sizeQ τ ≤ s`): `sizeQ 2 = 3` (`sizeQ_two`), `sizeQ 1 = 2` (`sizeQ_one`),
  `sizeQ_div_le`, `sizeQ_mul_le`, `sizeQ_add_le` give `sizeQ (τ/2) ≤ s + 3`,
  `sizeQ (τ/2·x) ≤ 2s + 3`, `sizeQ (x+1) ≤ 2s + 5`, `sizeQ tol ≤ 4s + 8`; the old
  `sizeQ_lowerSqrt_le` (via `sizeQ_sqrtLo_le`) gives `sizeQ (lowerSqrt x tol) ≤ 13s + 41`.
* Charges: `(s+4)², (2s+4)², (s+3)², (4s+9)²`, then `lowerSqrtM_time_le` (via `sqrtLoM_time_le`)
  with `tLowerSqrt_mono`: `≤ tLowerSqrt (5s + 8)` (a cubic), and the final `addQ` `≤ (17s + 50)²`.
* The explicit sum is `≤ 2^15 · (s+2)³` (coefficientwise after `ring_nf`), and
  `2^15 ≤ (s+2)^15`, so `C = 18`.

Reused (exact names): `CritFPTAS.KLA.sqrtHiRelM`, `CritFPTAS.KLA.sqrtHiM` (KLAMirror),
`CritFPTAS.KLA.sqrtLoM_time_le` (= `CriticalCounting.Walks.Cost.lowerSqrtM_time_le`),
`CritFPTAS.KLA.sizeQ_sqrtLo_le` (= `CriticalCounting.Walks.Cost.sizeQ_lowerSqrt_le`),
`CriticalCounting.Walks.Cost.lowerSqrtM_val`, `CriticalCounting.Walks.Cost.tLowerSqrt`,
`CriticalCounting.Walks.Cost.tLowerSqrt_mono`, `CriticalCounting.Walks.Cost.sizeQ_two`,
`CriticalCounting.Ising.Cost.sizeQ_one`, `CriticalCounting.Ising.Cost.sizeQ_div_le`,
`CriticalCounting.Ising.Cost.sizeQ_mul_le`, `CriticalCounting.Ising.Cost.sizeQ_add_le`,
`CriticalCounting.Ising.Cost.TimeM.time_bind`, `CriticalCounting.Ising.Cost.TimeM.time_charge`,
`CriticalCounting.Ising.Cost.TimeM.val_charge`.
-/

namespace CritFPTAS.KLA.N

open Matrix Finset
open CriticalCounting.Ising.Cost
open CriticalCounting.Walks.Solve (schur qf_cons qf_schur schur_posDef)

/-- **[PROVED]** Explicit cubic bound on the time of `sqrtHiRelM`. -/
theorem sqrtHiRelM_time_le_cubic (s : ℕ) (x τ : ℚ) (hx : sizeQ x ≤ s) (hτ : sizeQ τ ≤ s) :
    (sqrtHiRelM x τ).time ≤ 2 ^ 15 * (s + 2) ^ 3 := by
  simp only [sqrtHiRelM, sqrtHiM, TimeM.time_bind, divQ, mulQ, addQ, TimeM.time_charge,
    TimeM.val_charge, CriticalCounting.Walks.Cost.lowerSqrtM_val]
  have h2 : sizeQ (2 : ℚ) = 3 := CriticalCounting.Walks.Cost.sizeQ_two
  have h1 : sizeQ (1 : ℚ) = 2 := sizeQ_one
  have hh : sizeQ (τ / 2) ≤ s + 3 := (sizeQ_div_le τ 2).trans (by omega)
  have hhx : sizeQ (τ / 2 * x) ≤ 2 * s + 3 := (sizeQ_mul_le _ x).trans (by omega)
  have hx1 : sizeQ (x + 1) ≤ 2 * s + 5 := (sizeQ_add_le x 1).trans (by omega)
  have htol : sizeQ (τ / 2 * x / (x + 1)) ≤ 4 * s + 8 := (sizeQ_div_le _ _).trans (by omega)
  have hL : (CriticalCounting.Walks.Cost.lowerSqrtM x (τ / 2 * x / (x + 1))).time ≤
      CriticalCounting.Walks.Cost.tLowerSqrt (5 * s + 8) :=
    (sqrtLoM_time_le x _).trans (CriticalCounting.Walks.Cost.tLowerSqrt_mono (by omega))
  have hS : sizeQ (CriticalCounting.Walks.HardCore.Arith.lowerSqrt x (τ / 2 * x / (x + 1))) ≤
      13 * s + 41 := (sizeQ_sqrtLo_le x _).trans (by omega)
  have e1 : (sizeQ τ + sizeQ (2 : ℚ) + 1) ^ 2 ≤ (s + 4) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have e2 : (sizeQ (τ / 2) + sizeQ x + 1) ^ 2 ≤ (2 * s + 4) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have e3 : (sizeQ x + sizeQ (1 : ℚ) + 1) ^ 2 ≤ (s + 3) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have e4 : (sizeQ (τ / 2 * x) + sizeQ (x + 1) + 1) ^ 2 ≤ (4 * s + 9) ^ 2 :=
    Nat.pow_le_pow_left (by omega) 2
  have e5 : (sizeQ (CriticalCounting.Walks.HardCore.Arith.lowerSqrt x (τ / 2 * x / (x + 1))) +
      sizeQ (τ / 2 * x / (x + 1)) + 1) ^ 2 ≤ (17 * s + 50) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have hP : (s + 4) ^ 2 + (2 * s + 4) ^ 2 + (s + 3) ^ 2 + (4 * s + 9) ^ 2 +
      CriticalCounting.Walks.Cost.tLowerSqrt (5 * s + 8) + (17 * s + 50) ^ 2 ≤
      2 ^ 15 * (s + 2) ^ 3 := by
    unfold CriticalCounting.Walks.Cost.tLowerSqrt
    ring_nf
    omega
  omega

/-- **[PROVED] Time of the relative upper bracket** (frozen statement
`CritFPTAS.KLA.sqrtHiRelM_time_le`, `KLANodes.lean:176`, verbatim). -/
theorem sqrtHiRelM_time_le :
    ∃ C : ℕ, ∀ (s : ℕ) (x τ : ℚ), sizeQ x ≤ s → sizeQ τ ≤ s →
      (sqrtHiRelM x τ).time ≤ (s + 2) ^ C := by
  refine ⟨18, fun s x τ hx hτ => (sqrtHiRelM_time_le_cubic s x τ hx hτ).trans ?_⟩
  have h : 2 ^ 15 ≤ (s + 2) ^ 15 := Nat.pow_le_pow_left (by omega) 15
  calc 2 ^ 15 * (s + 2) ^ 3 ≤ (s + 2) ^ 15 * (s + 2) ^ 3 := Nat.mul_le_mul_right _ h
    _ = (s + 2) ^ 18 := by rw [← pow_add]

/-- The same theorem under the workflow's name `sqrtHiRelM_time_le_proof`. -/
theorem sqrtHiRelM_time_le_proof :
    ∃ C : ℕ, ∀ (s : ℕ) (x τ : ℚ), sizeQ x ≤ s → sizeQ τ ≤ s →
      (sqrtHiRelM x τ).time ≤ (s + 2) ^ C :=
  sqrtHiRelM_time_le

end CritFPTAS.KLA.N
