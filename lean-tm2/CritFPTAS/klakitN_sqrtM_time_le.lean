import CritFPTAS.klakitDefsLA

/-!
# klakit node `sqrtM_time_le` (time of the upper and relative square-root brackets)

Frozen statement: `KLANodes.lean` (`CritFPTAS.KLA.sqrtM_time_le`, v0 statement unchanged in v1);
design report `formalization/reports/KLA-design.md` §12.5–§12.6.  `may_assume`: none, hence no
`H_` hypotheses.  `sqrtM_time_le_proof` is the same statement under the name requested by the
round-1 task.

Source: "Mirrors for all of them", COMPUTABLE-SIMPLIFIED §3 Step 2 (K-SQRT: "`sqrtLo`/`sqrtHi`
(from `lowerSqrt`)"); docstring of the frozen node: "Time of the upper and relative brackets."

## Proof

* `sqrtHiM x τ` is `lowerSqrtM x τ` followed by one `addQ a τ` with `a = lowerSqrt x τ`.  The old
  `lowerSqrtM_time_le` bounds the first step by `tLowerSqrt (sizeQ x + sizeQ τ) ≤ tLowerSqrt (2s)`
  (`tLowerSqrt_mono`); `sizeQ_sqrtLo_le` (= old `sizeQ_lowerSqrt_le`) gives
  `sizeQ a ≤ s + 3s + 17`, so the `addQ` costs `≤ (5s + 18)²`.
* `sqrtLoRelM x τ` is `divQ τ 2`, `mulQ (τ/2) x`, `addQ x 1`, `divQ (τ/2·x) (x+1)` and
  `lowerSqrtM x tol`.  With `sizeQ 2 = 3` (`sizeQ_two`), `sizeQ 1 = 2` (`sizeQ_one`),
  `sizeQ_div_le`, `sizeQ_mul_le`, `sizeQ_add_le`: `sizeQ (τ/2) ≤ s + 3`, `sizeQ (τ/2·x) ≤ 2s + 3`,
  `sizeQ (x+1) ≤ 2s + 5`, `sizeQ tol ≤ 4s + 8`; the four charges are `≤ (s+4)², (2s+4)², (s+3)²,
  (4s+9)²` and the last step `≤ tLowerSqrt (5s + 8)`.
* Both bounds are explicit polynomials in `s` (`tLowerSqrt` is a cubic); the private one-variable
  closure `P1` (bounded by a fixed power of `s + 2`, closed under constants, `s`, `+`, `*`, `^k`)
  absorbs them, and the larger of the two exponents works for both conjuncts.

Reused (exact names): `CriticalCounting.Walks.Cost.lowerSqrtM_time_le`,
`CriticalCounting.Walks.Cost.tLowerSqrt`, `CriticalCounting.Walks.Cost.tLowerSqrt_mono`,
`CriticalCounting.Walks.Cost.lowerSqrtM_val`, `CriticalCounting.Walks.Cost.sizeQ_two`,
`CritFPTAS.KLA.sizeQ_sqrtLo_le` (= `CriticalCounting.Walks.Cost.sizeQ_lowerSqrt_le`),
`CriticalCounting.Ising.Cost.sizeQ_div_le`, `CriticalCounting.Ising.Cost.sizeQ_mul_le`,
`CriticalCounting.Ising.Cost.sizeQ_add_le`, `CriticalCounting.Ising.Cost.sizeQ_one`,
`CriticalCounting.Ising.Cost.TimeM.time_bind`, `CriticalCounting.Ising.Cost.TimeM.time_charge`.
Negative search: no one-variable polynomial closure on `ℕ → ℕ` in the old project or the root
(the two-variable private `PB` of `klakitN_invQM_time_le.lean` is private to that file), so a
private 30-line one is written here.
-/

namespace CritFPTAS.KLA.N

open Matrix Finset
open CriticalCounting.Ising.Cost
open CriticalCounting.Walks.Solve (schur qf_cons qf_schur schur_posDef)

/-! ## A private one-variable polynomial-bound closure -/

/-- `f s` is at most a fixed power of `s + 2`. -/
private def P1 (f : ℕ → ℕ) : Prop := ∃ C : ℕ, ∀ s, f s ≤ (s + 2) ^ C

private theorem P1.const (c : ℕ) : P1 (fun _ => c) :=
  ⟨c, fun s => (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_left (by omega) c)⟩

private theorem P1.var : P1 (fun s => s) :=
  ⟨1, fun s => by show s ≤ _; rw [pow_one]; omega⟩

private theorem P1.add {f g : ℕ → ℕ} (hf : P1 f) (hg : P1 g) : P1 (fun s => f s + g s) := by
  obtain ⟨a, ha⟩ := hf
  obtain ⟨b, hb⟩ := hg
  refine ⟨a + b + 1, fun s => ?_⟩
  show f s + g s ≤ _
  have hX : 1 ≤ s + 2 := by omega
  have h1 : (s + 2) ^ a ≤ (s + 2) ^ (a + b) := Nat.pow_le_pow_right hX (by omega)
  have h2 : (s + 2) ^ b ≤ (s + 2) ^ (a + b) := Nat.pow_le_pow_right hX (by omega)
  have h3 : (s + 2) ^ (a + b) * 2 ≤ (s + 2) ^ (a + b) * (s + 2) :=
    Nat.mul_le_mul_left _ (by omega)
  rw [pow_succ]
  have := ha s
  have := hb s
  omega

private theorem P1.mul {f g : ℕ → ℕ} (hf : P1 f) (hg : P1 g) : P1 (fun s => f s * g s) := by
  obtain ⟨a, ha⟩ := hf
  obtain ⟨b, hb⟩ := hg
  exact ⟨a + b, fun s => by rw [pow_add]; exact Nat.mul_le_mul (ha s) (hb s)⟩

private theorem P1.pow {f : ℕ → ℕ} (hf : P1 f) (k : ℕ) : P1 (fun s => f s ^ k) := by
  obtain ⟨a, ha⟩ := hf
  exact ⟨a * k, fun s => by rw [pow_mul]; exact Nat.pow_le_pow_left (ha s) k⟩

/-- `tLowerSqrt` at a linear argument is polynomial. -/
private theorem P1.tLowerSqrt (a b : ℕ) :
    P1 (fun s => CriticalCounting.Walks.Cost.tLowerSqrt (a * s + b)) := by
  unfold CriticalCounting.Walks.Cost.tLowerSqrt
  repeat' (first
    | with_reducible exact P1.var
    | with_reducible apply P1.add
    | with_reducible apply P1.mul
    | with_reducible apply P1.pow
    | with_reducible apply P1.const)

/-! ## The two pieces -/

/-- Time of `sqrtHiM`: one `lowerSqrtM` and one `addQ`. -/
private theorem sqrtM_time_le_hi (s : ℕ) (x τ : ℚ) (hx : sizeQ x ≤ s) (hτ : sizeQ τ ≤ s) :
    (sqrtHiM x τ).time ≤
      CriticalCounting.Walks.Cost.tLowerSqrt (2 * s + 0) + (5 * s + 18) ^ 2 := by
  unfold sqrtHiM
  rw [TimeM.time_bind, CriticalCounting.Walks.Cost.lowerSqrtM_val, addQ, TimeM.time_charge]
  refine Nat.add_le_add ?_ ?_
  · exact (CriticalCounting.Walks.Cost.lowerSqrtM_time_le x τ).trans
      (CriticalCounting.Walks.Cost.tLowerSqrt_mono (by omega))
  · have ha := sizeQ_sqrtLo_le x τ
    unfold sqrtLo at ha
    exact Nat.pow_le_pow_left (by omega) 2

/-- Time of `sqrtLoRelM`: `divQ`, `mulQ`, `addQ`, `divQ`, then one `lowerSqrtM`. -/
private theorem sqrtM_time_le_loRel (s : ℕ) (x τ : ℚ) (hx : sizeQ x ≤ s) (hτ : sizeQ τ ≤ s) :
    (sqrtLoRelM x τ).time ≤
      (s + 4) ^ 2 + ((2 * s + 4) ^ 2 + ((s + 3) ^ 2 + ((4 * s + 9) ^ 2 +
        CriticalCounting.Walks.Cost.tLowerSqrt (5 * s + 8)))) := by
  unfold sqrtLoRelM
  simp only [TimeM.time_bind, divQ, mulQ, addQ, TimeM.time_charge, TimeM.val_charge]
  have h2 := CriticalCounting.Walks.Cost.sizeQ_two
  have h1 := sizeQ_one
  have hh : sizeQ (τ / 2) ≤ s + 3 := (sizeQ_div_le τ 2).trans (by omega)
  have hhx : sizeQ (τ / 2 * x) ≤ 2 * s + 3 := (sizeQ_mul_le (τ / 2) x).trans (by omega)
  have hx1 : sizeQ (x + 1) ≤ 2 * s + 5 := (sizeQ_add_le x 1).trans (by omega)
  have htol : sizeQ (τ / 2 * x / (x + 1)) ≤ 4 * s + 8 :=
    (sizeQ_div_le (τ / 2 * x) (x + 1)).trans (by omega)
  refine Nat.add_le_add (Nat.pow_le_pow_left (by omega) 2) (Nat.add_le_add
    (Nat.pow_le_pow_left (by omega) 2) (Nat.add_le_add (Nat.pow_le_pow_left (by omega) 2)
    (Nat.add_le_add (Nat.pow_le_pow_left (by omega) 2) ?_)))
  exact (CriticalCounting.Walks.Cost.lowerSqrtM_time_le x _).trans
    (CriticalCounting.Walks.Cost.tLowerSqrt_mono (by omega))

/-! ## The node -/

/-- **[PROVED] Time of the upper and relative brackets** (frozen statement
`CritFPTAS.KLA.sqrtM_time_le`, `KLANodes.lean`, verbatim). -/
theorem sqrtM_time_le :
    ∃ C : ℕ, ∀ (s : ℕ) (x τ : ℚ), sizeQ x ≤ s → sizeQ τ ≤ s →
      (sqrtHiM x τ).time ≤ (s + 2) ^ C ∧ (sqrtLoRelM x τ).time ≤ (s + 2) ^ C := by
  have hP1 : P1 (fun s => CriticalCounting.Walks.Cost.tLowerSqrt (2 * s + 0) + (5 * s + 18) ^ 2) :=
    P1.add (P1.tLowerSqrt 2 0) (P1.pow (P1.add (P1.mul (P1.const 5) P1.var) (P1.const 18)) 2)
  have hP2 : P1 (fun s => (s + 4) ^ 2 + ((2 * s + 4) ^ 2 + ((s + 3) ^ 2 + ((4 * s + 9) ^ 2 +
      CriticalCounting.Walks.Cost.tLowerSqrt (5 * s + 8))))) := by
    refine P1.add ?_ (P1.add ?_ (P1.add ?_ (P1.add ?_ (P1.tLowerSqrt 5 8)))) <;>
    repeat' (first
      | with_reducible exact P1.var
      | with_reducible apply P1.add
      | with_reducible apply P1.mul
      | with_reducible apply P1.pow
      | with_reducible apply P1.const)
  obtain ⟨C₁, hC₁⟩ := hP1
  obtain ⟨C₂, hC₂⟩ := hP2
  refine ⟨C₁ + C₂, fun s x τ hx hτ => ⟨?_, ?_⟩⟩
  · exact (sqrtM_time_le_hi s x τ hx hτ).trans
      ((hC₁ s).trans (Nat.pow_le_pow_right (by omega) (by omega)))
  · exact (sqrtM_time_le_loRel s x τ hx hτ).trans
      ((hC₂ s).trans (Nat.pow_le_pow_right (by omega) (by omega)))

/-- The same theorem under the name requested by the round-1 task (`sqrtM_time_le_proof`). -/
theorem sqrtM_time_le_proof :
    ∃ C : ℕ, ∀ (s : ℕ) (x τ : ℚ), sizeQ x ≤ s → sizeQ τ ≤ s →
      (sqrtHiM x τ).time ≤ (s + 2) ^ C ∧ (sqrtLoRelM x τ).time ≤ (s + 2) ^ C :=
  sqrtM_time_le

end CritFPTAS.KLA.N
