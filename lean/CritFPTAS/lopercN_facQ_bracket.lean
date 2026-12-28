import CritFPTAS.LOPercLemmas

/-!
# loperc node A17b `facQ_bracket` (the pivot brackets of the factor)

Frozen statement: `LOPercNodes.lean:271` (`CritFPTAS.LOPerc.facQ_bracket`, v1 sub-node of A15, A17);
design report `formalization/reports/LOPERC-design.md` §12.2.  `may_assume`: none.

Source: learner.md Lemma 9, "Choose rationals `s_{j,k}` with `(1−τ)d_{j,k} ≤ s²_{j,k} ≤ d_{j,k}`
(T4, lower brackets).  Put `F_j := diag(s_j) L_jᵀ`.  Then `H̃_j := F_jᵀ F_j` satisfies
`(1−τ)H°_j ⪯ H̃_j ⪯ H°_j`."

## Proof

* `S := symQ H` is symmetric and has the same quadratic form as `H` (`facQb_quad`, over `ℝ`), so the
  real `QPSD` hypothesis gives rational PSD of `S`; `ldlQ_complete_psd` gives `ldlQ n S = .psd L D`
  and `ldlQ_sound` gives `S = L · diag D · Lᵀ`, `D ≥ 0`.
* `xᵀHx = Σ_k D_k (Σ_a L[a,k] x_a)²` (`facQb_ldl_form`) and
  `Σ_k (Σ_a F[k,a] x_a)² = Σ_k s_k² (Σ_a L[a,k] x_a)²` with `s_k = sqrtLoRel (D k) τ`.
* Per pivot, `(1−τ) D_k ≤ s_k² ≤ D_k` (`facQb_pivot`): `sqrtLoRel_bracket` for `D_k > 0`; for
  `D_k = 0`, `sqrtLoRel 0 τ = lowerSqrt 0 _`, which is `≥ 0` (`lowerSqrt_nonneg`) and `≤ √0 = 0`
  (`lowerSqrt_le_sqrt`), so `s_k = 0`.
* Multiply by `(Σ_a L[a,k] x_a)² ≥ 0` and sum.

No hypothesis beyond the frozen statement; no source input.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.LOPerc.N

open Matrix
open CritFPTAS.KLA
open CriticalCounting.Walks.HardCore.Arith (lowerSqrt lowerSqrt_nonneg lowerSqrt_le_sqrt)

/-- `symQ` is symmetric. -/
theorem facQb_symQ_symm {n : ℕ} (H : Matrix (Fin n) (Fin n) ℚ) (i j : Fin n) :
    symQ H i j = symQ H j i := by
  simp only [symQ]; ring

/-- The real quadratic form of `H` is the double sum of `symQ H`. -/
theorem facQb_quad {n : ℕ} (H : Matrix (Fin n) (Fin n) ℚ) (y : Fin n → ℝ) :
    y ⬝ᵥ (H.map (fun q : ℚ => (q : ℝ)) *ᵥ y) =
      ∑ a, ∑ b, y a * ((symQ H a b : ℚ) : ℝ) * y b := by
  have e1 : ∑ a, ∑ b, y a * ((H b a : ℚ) : ℝ) * y b = ∑ a, ∑ b, y a * ((H a b : ℚ) : ℝ) * y b := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  have e2 : ∑ a, ∑ b, y a * ((symQ H a b : ℚ) : ℝ) * y b =
      (1 / 2) * (∑ a, ∑ b, y a * ((H a b : ℚ) : ℝ) * y b) +
        (1 / 2) * (∑ a, ∑ b, y a * ((H b a : ℚ) : ℝ) * y b) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    simp only [symQ]; push_cast; ring
  rw [e2, e1]
  simp only [dotProduct, mulVec, Matrix.map_apply, Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  ring

/-- The rational quadratic form of `symQ H` casts to the real quadratic form of `H`. -/
theorem facQb_quadQ {n : ℕ} (H : Matrix (Fin n) (Fin n) ℚ) (y : Fin n → ℚ) :
    ((y ⬝ᵥ (symQ H *ᵥ y) : ℚ) : ℝ) =
      (fun i => (y i : ℝ)) ⬝ᵥ (H.map (fun q : ℚ => (q : ℝ)) *ᵥ fun i => (y i : ℝ)) := by
  rw [facQb_quad]
  simp only [dotProduct, mulVec, Finset.mul_sum]
  push_cast
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

/-- The quadratic form of `L · diag D · Lᵀ` in the `LDLᵀ` coordinates. -/
theorem facQb_ldl_form {n : ℕ} (L : Matrix (Fin n) (Fin n) ℚ) (D : Fin n → ℚ) (y : Fin n → ℝ) :
    ∑ a, ∑ b, y a * (((L * diagonal D * Lᵀ) a b : ℚ) : ℝ) * y b =
      ∑ k, (D k : ℝ) * (∑ a, (L a k : ℝ) * y a) ^ 2 := by
  have hent : ∀ a b, (((L * diagonal D * Lᵀ) a b : ℚ) : ℝ) =
      ∑ k, (L a k : ℝ) * (D k : ℝ) * (L b k : ℝ) := by
    intro a b
    rw [Matrix.mul_apply, Rat.cast_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.mul_diagonal, Matrix.transpose_apply]
    push_cast; ring
  have h1 : ∑ a, ∑ b, y a * (((L * diagonal D * Lᵀ) a b : ℚ) : ℝ) * y b =
      ∑ a, ∑ b, ∑ k, (D k : ℝ) * ((L a k : ℝ) * y a) * ((L b k : ℝ) * y b) := by
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [hent, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  have h2 : ∑ k, (D k : ℝ) * (∑ a, (L a k : ℝ) * y a) ^ 2 =
      ∑ k, ∑ a, ∑ b, (D k : ℝ) * ((L a k : ℝ) * y a) * ((L b k : ℝ) * y b) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    ring
  rw [h1, h2]
  calc ∑ a, ∑ b, ∑ k, (D k : ℝ) * ((L a k : ℝ) * y a) * ((L b k : ℝ) * y b)
      = ∑ a, ∑ k, ∑ b, (D k : ℝ) * ((L a k : ℝ) * y a) * ((L b k : ℝ) * y b) :=
        Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ k, ∑ a, ∑ b, (D k : ℝ) * ((L a k : ℝ) * y a) * ((L b k : ℝ) * y b) :=
        Finset.sum_comm

/-- **Pivot bracket**, including the zero pivot: for `0 ≤ x`, `0 < τ ≤ 1`,
`(1 − τ) x ≤ (sqrtLoRel x τ)² ≤ x`. -/
theorem facQb_pivot {x τ : ℚ} (hx : 0 ≤ x) (hτ : 0 < τ) (hτ1 : τ ≤ 1) :
    (1 - τ) * x ≤ sqrtLoRel x τ ^ 2 ∧ sqrtLoRel x τ ^ 2 ≤ x := by
  rcases hx.lt_or_eq with hpos | hzero
  · exact sqrtLoRel_bracket hpos hτ hτ1
  · subst hzero
    have h0 : sqrtLoRel 0 τ = lowerSqrt 0 (τ / 2 * 0 / (0 + 1)) := rfl
    have a := lowerSqrt_nonneg (0 : ℚ) (τ / 2 * 0 / (0 + 1))
    have b := lowerSqrt_le_sqrt (le_refl (0 : ℚ)) (τ / 2 * 0 / (0 + 1))
    have hz : lowerSqrt 0 (τ / 2 * 0 / (0 + 1)) = 0 := by
      have b' : ((lowerSqrt 0 (τ / 2 * 0 / (0 + 1)) : ℚ) : ℝ) ≤ 0 := by simpa using b
      have : lowerSqrt (0 : ℚ) (τ / 2 * 0 / (0 + 1)) ≤ 0 := by exact_mod_cast b'
      exact le_antisymm this a
    rw [h0, hz]; simp

/-- **[PROVED] A17b `facQ_bracket`** (learner.md Lemma 9: "Choose rationals `s_{j,k}` with
`(1−τ)d_{j,k} ≤ s²_{j,k} ≤ d_{j,k}` (T4, lower brackets). Put `F_j := diag(s_j) L_j^T`. Then
`H̃_j := F_j^T F_j` satisfies `(1−τ)H°_j ⪯ H̃_j ⪯ H°_j`").  Type verbatim the frozen statement
`LOPercNodes.lean:271`. -/
theorem facQ_bracket_proof {n : ℕ} {τ : ℚ} (hτ : 0 < τ) (hτ1 : τ ≤ 1) (H : Matrix (Fin n) (Fin n) ℚ)
    (hH : QPSD (H.map (fun q : ℚ => (q : ℝ)))) (x : Fin n → ℝ) :
    (1 - (τ : ℝ)) * (x ⬝ᵥ (H.map (fun q : ℚ => (q : ℝ)) *ᵥ x)) ≤
        ∑ k, (∑ a, (facQ τ H k a : ℝ) * x a) ^ 2 ∧
      ∑ k, (∑ a, (facQ τ H k a : ℝ) * x a) ^ 2 ≤ x ⬝ᵥ (H.map (fun q : ℚ => (q : ℝ)) *ᵥ x) := by
  have hS : ∀ i j, symQ H i j = symQ H j i := facQb_symQ_symm H
  have hpsd : ∀ y : Fin n → ℚ, 0 ≤ y ⬝ᵥ (symQ H *ᵥ y) := by
    intro y
    have h := hH (fun i => (y i : ℝ))
    rw [← facQb_quadQ] at h
    exact_mod_cast h
  obtain ⟨L, D, hr⟩ := ldlQ_complete_psd hS hpsd
  obtain ⟨hLDL, hD, -, -⟩ := ldlQ_sound hS hr
  have hfac : facQ τ H = fun k a => sqrtLoRel (D k) τ * L a k := by
    unfold facQ; rw [hr]
  -- the two quadratic forms in the `LDLᵀ` coordinates `c k = (Σ_a L[a,k] x_a)`
  have hHx : x ⬝ᵥ (H.map (fun q : ℚ => (q : ℝ)) *ᵥ x) =
      ∑ k, (D k : ℝ) * (∑ a, (L a k : ℝ) * x a) ^ 2 := by
    rw [facQb_quad, ← facQb_ldl_form, ← hLDL]
  have hFx : ∑ k, (∑ a, (facQ τ H k a : ℝ) * x a) ^ 2 =
      ∑ k, ((sqrtLoRel (D k) τ : ℚ) : ℝ) ^ 2 * (∑ a, (L a k : ℝ) * x a) ^ 2 := by
    rw [hfac]
    refine Finset.sum_congr rfl fun k _ => ?_
    have : ∑ a, ((sqrtLoRel (D k) τ * L a k : ℚ) : ℝ) * x a =
        ((sqrtLoRel (D k) τ : ℚ) : ℝ) * ∑ a, (L a k : ℝ) * x a := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      push_cast; ring
    rw [this, mul_pow]
  rw [hHx, hFx]
  -- per-pivot brackets over `ℝ`
  have hpiv : ∀ k, (1 - (τ : ℝ)) * (D k : ℝ) ≤ ((sqrtLoRel (D k) τ : ℚ) : ℝ) ^ 2 ∧
      ((sqrtLoRel (D k) τ : ℚ) : ℝ) ^ 2 ≤ (D k : ℝ) := by
    intro k
    obtain ⟨h1, h2⟩ := facQb_pivot (hD k) hτ hτ1
    exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
  constructor
  · rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    have hc := sq_nonneg (∑ a, (L a k : ℝ) * x a)
    have := mul_le_mul_of_nonneg_right (hpiv k).1 hc
    linarith
  · refine Finset.sum_le_sum fun k _ => ?_
    exact mul_le_mul_of_nonneg_right (hpiv k).2 (sq_nonneg _)

end CritFPTAS.LOPerc.N
