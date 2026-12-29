import CritFPTAS.LOPercLemmas

/-!
# loperc node A5 `valR_le_B` (the value bound `B = 18c⁴`)

Frozen statement: `LOPercNodes.lean:110` (`CritFPTAS.LOPerc.valR_le_B`, v1, unchanged from v0;
skeleton sha256 `d8536ef4…`); design report `formalization/reports/LOPERC-design.md` §3–§4.
`may_assume`: A4 `reg_trace_bound` (taken as the explicit hypothesis `H_reg_trace_bound`, its frozen
statement `LOPercNodes.lean:94` copied verbatim, universally quantified over its explicit
arguments at the same `V`, `d`).

Source: learner.md §5.3, "`OPT_ε ≤ (ec² + η₀/8)² ≤ 9c⁴`", here from A4 at the corrected
parameters: "`Val(H) ≤ ‖e‖² tr G_t ≤ c²·9(c² + tεr) ≤ 18c⁴`".

## Proof

* **`G_t` is PSD** (`valB_gR_qpsd`): `G_0 = f fᵀ` has quadratic form `(xᵀf)² ≥ 0`;
  `G_{j+1} = V_j H_j V_jᵀ = V_j * H_j * V_jᵀ` has quadratic form `(V_jᵀx)ᵀ H_j (V_jᵀx) ≥ 0`
  (Mathlib `mulVec_mulVec`, `dotProduct_mulVec`, `mulVec_transpose`).  No symmetry is needed.
* **`eᵀAe ≤ ‖e‖² tr A` for a PSD quadratic form** (`valB_quad_le_trace`), by the Lagrange identity
  `Σ_{p,p'} q_A(e_{p'}δ_p − e_pδ_{p'}) = 2‖e‖² tr A − 2eᵀAe` (`valB_quad_pair` evaluates one term).
* **A4** at `j = t`, `ε = (prmOf o t η₀).ε = σ² ≥ 0`, `θ' = 0`: `tr G_t ≤ θ^{2t}(‖f‖² + tεr)`.
* **Parameters**: `θ^{2t} = (θ^t)² ≤ 9` (`theta_pow_le_three`); `‖f‖², ‖e‖² ≤ c²` since
  `c = cO o ≥ sqrtHi(‖·‖², 1) ≥ √‖·‖²` (`sqrt_bracket`, `sqrt_bracket_sq`, `Nat.le_ceil`);
  `tεr ≤ c²` since `σ = η/(24c(t+1)(r+1))`, `0 < η ≤ 1` (`prm_eta`), `c ≥ 1` (`one_le_cO`), so
  `tεr ≤ (t+1)(r+1)η²/D² ≤ 1/D ≤ 1` with `D = 24c(t+1)(r+1) ≥ 24`; `B = 18(c·c·(c·c))` by `rfl`.
  Hence `Val ≤ c² · 9(c² + c²) = 18c⁴ = B`.

No hypothesis beyond the frozen statement and the `may_assume` node A4; no source input.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.LOPerc.N

open Matrix
open CritFPTAS.KLA

/-! ## 1. Quadratic forms -/

/-- The quadratic form at `a δ_p − b δ_{p'}`. -/
theorem valB_quad_pair {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (p p' : Fin n) (a b : ℝ) :
    (Pi.single p a - Pi.single p' b) ⬝ᵥ (A *ᵥ (Pi.single p a - Pi.single p' b)) =
      a ^ 2 * A p p - a * b * (A p p' + A p' p) + b ^ 2 * A p' p' := by
  simp only [Matrix.mulVec_sub, Matrix.mulVec_single, sub_dotProduct, dotProduct_sub,
    single_dotProduct, Pi.smul_apply, op_smul_eq_mul, Matrix.col_apply]
  ring

/-- Diagonal entries of a QPSD matrix are nonnegative. -/
theorem valB_diag_nonneg {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : QPSD A) (p : Fin n) :
    0 ≤ A p p := by
  have h := hA (Pi.single p 1 - Pi.single p 0)
  rw [valB_quad_pair] at h
  simpa using h

/-- The trace of a QPSD matrix is nonnegative. -/
theorem valB_trace_nonneg {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : QPSD A) :
    0 ≤ A.trace :=
  Finset.sum_nonneg fun p _ => valB_diag_nonneg hA p

/-- **`eᵀ A e ≤ ‖e‖² tr A` for a QPSD matrix** (no symmetry required), by the Lagrange identity
`Σ_{p,p'} q_A(e_{p'} δ_p − e_p δ_{p'}) = 2‖e‖² tr A − 2 eᵀ A e`. -/
theorem valB_quad_le_trace {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : QPSD A) (e : Fin n → ℝ) :
    ∑ p, e p * ∑ p', A p p' * e p' ≤ (∑ p, e p ^ 2) * A.trace := by
  have hsum : 0 ≤ ∑ p, ∑ p', (e p' ^ 2 * A p p - e p' * e p * (A p p' + A p' p) +
      e p ^ 2 * A p' p') := by
    refine Finset.sum_nonneg fun p _ => Finset.sum_nonneg fun p' _ => ?_
    rw [← valB_quad_pair]
    exact hA _
  have h1 : ∑ p, ∑ p', e p' ^ 2 * A p p = (∑ p, e p ^ 2) * A.trace := by
    rw [Matrix.trace, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← Finset.sum_mul]
    rfl
  have h2 : ∑ p, ∑ p', e p ^ 2 * A p' p' = (∑ p, e p ^ 2) * A.trace := by
    rw [Matrix.trace, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.mul_sum]
    rfl
  have h3 : ∑ p, ∑ p', e p' * e p * A p p' = ∑ p, e p * ∑ p', A p p' * e p' := by
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p' _ => ?_
    ring
  have h4 : ∑ p, ∑ p', e p' * e p * A p' p = ∑ p, e p * ∑ p', A p p' * e p' := by
    rw [Finset.sum_comm, ← h3]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun p' _ => ?_
    ring
  have hsplit : ∑ p, ∑ p', (e p' ^ 2 * A p p - e p' * e p * (A p p' + A p' p) +
      e p ^ 2 * A p' p') =
      ∑ p, ∑ p', e p' ^ 2 * A p p -
        (∑ p, ∑ p', e p' * e p * A p p' + ∑ p, ∑ p', e p' * e p * A p' p) +
        ∑ p, ∑ p', e p ^ 2 * A p' p' := by
    simp only [mul_add, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [hsplit, h1, h2, h3, h4] at hsum
  linarith

section Obj

variable {V : Type} [DecidableEq V] {d : ℕ}

/-- **Every `G_j` of a point with QPSD layers is QPSD** (`G_0 = f fᵀ`, `G_{j+1} = V_j H_j V_jᵀ`). -/
theorem valB_gR_qpsd (o : ObjRepT V d) (t : ℕ) (H : PtR o t) (hH : ∀ j, QPSD (H j)) :
    ∀ j, QPSD (gR o t H j)
  | 0 => fun x => by
    have : x ⬝ᵥ (gR o t H 0 *ᵥ x) = (∑ p, x p * ((o.f p : ℚ) : ℝ)) ^ 2 := by
      simp only [dotProduct, mulVec, gR]
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p' _ => ?_
      ring
    rw [this]
    exact sq_nonneg _
  | j + 1 => fun x => by
    by_cases h : j < t
    · have hG : gR o t H (j + 1) = vmatR o j * H ⟨j, h⟩ * (vmatR o j)ᵀ := by
        show (if h : j < t then _ else 0) = _
        refine (dif_pos h).trans ?_
        ext p p'
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul,
          mul_assoc]
        exact Finset.sum_comm
      rw [hG, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
        ← Matrix.mulVec_transpose]
      exact hH _ _
    · have hG : gR o t H (j + 1) = 0 := by
        show (if h : j < t then _ else 0) = _
        exact dif_neg h
      rw [hG]
      simp

/-- The endpoint scale bounds the upper square-root bracket of `‖f‖²`. -/
theorem valB_sqrtHi_f_le (o : ObjRepT V d) :
    sqrtHi (∑ p, o.f p * o.f p) 1 ≤ ((cO o : ℕ) : ℚ) := by
  unfold cO
  refine le_trans ?_ (Nat.le_ceil _)
  unfold maxQ
  split_ifs with h1 h2 <;> linarith

/-- The endpoint scale bounds the upper square-root bracket of `‖e‖²`. -/
theorem valB_sqrtHi_e_le (o : ObjRepT V d) :
    sqrtHi (∑ p, o.e p * o.e p) 1 ≤ ((cO o : ℕ) : ℚ) := by
  unfold cO
  refine le_trans ?_ (Nat.le_ceil _)
  unfold maxQ
  split_ifs with h1 h2 <;> linarith

/-- `‖g‖² ≤ n²` from `sqrtHi(‖g‖², 1) ≤ n` (`sqrt_bracket`). -/
theorem valB_sum_sq_le {r : ℕ} (g : Fin r → ℚ) (n : ℕ)
    (h : sqrtHi (∑ p, g p * g p) 1 ≤ (n : ℚ)) : ∑ p, ((g p : ℚ) : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 := by
  have hx : 0 ≤ ∑ p, g p * g p := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  obtain ⟨h0, -, -, hd⟩ := sqrt_bracket hx one_pos
  have hpos : 0 ≤ sqrtHi (∑ p, g p * g p) 1 := by linarith
  have hsq := (sqrt_bracket_sq hx one_pos).2
  have hq : ∑ p, g p * g p ≤ (n : ℚ) ^ 2 := hsq.trans (pow_le_pow_left₀ hpos h 2)
  have hR : ((∑ p, g p * g p : ℚ) : ℝ) ≤ (((n : ℚ) ^ 2 : ℚ) : ℝ) := by exact_mod_cast hq
  push_cast at hR
  simpa [sq] using hR

/-- The noise term of the trace bound: `t ε r ≤ c²` at the parameters `prmOf o t η₀`. -/
theorem valB_eps_term (o : ObjRepT V d) (t : ℕ) {η₀ : ℚ} (hη : 0 < η₀) :
    (t : ℚ) * (prmOf o t η₀).ε * (o.r : ℚ) ≤ ((cO o : ℕ) : ℚ) ^ 2 := by
  obtain ⟨hη0, -, hη1⟩ := prm_eta o t hη
  have hc1 : (1 : ℚ) ≤ ((cO o : ℕ) : ℚ) := by exact_mod_cast one_le_cO o
  have hε : (prmOf o t η₀).ε =
      (prmOf o t η₀).η / (24 * ((cO o : ℕ) : ℚ) * ((t : ℚ) + 1) * ((o.r : ℚ) + 1)) *
        ((prmOf o t η₀).η / (24 * ((cO o : ℕ) : ℚ) * ((t : ℚ) + 1) * ((o.r : ℚ) + 1))) := rfl
  rw [hε]
  have ht : (0 : ℚ) ≤ (t : ℚ) := Nat.cast_nonneg _
  have hr : (0 : ℚ) ≤ (o.r : ℚ) := Nat.cast_nonneg _
  have hD1 : (24 : ℚ) ≤ 24 * ((cO o : ℕ) : ℚ) * ((t : ℚ) + 1) * ((o.r : ℚ) + 1) := by
    have h1 : (1 : ℚ) ≤ ((cO o : ℕ) : ℚ) * ((t : ℚ) + 1) * ((o.r : ℚ) + 1) := by
      have : (1 : ℚ) ≤ ((cO o : ℕ) : ℚ) * ((t : ℚ) + 1) := by nlinarith
      nlinarith
    nlinarith
  have htr : (t : ℚ) * (o.r : ℚ) ≤ 24 * ((cO o : ℕ) : ℚ) * ((t : ℚ) + 1) * ((o.r : ℚ) + 1) := by
    have h1 : (t : ℚ) * (o.r : ℚ) ≤ ((t : ℚ) + 1) * ((o.r : ℚ) + 1) := by nlinarith
    have h2 : ((t : ℚ) + 1) * ((o.r : ℚ) + 1) ≤
        24 * ((cO o : ℕ) : ℚ) * ((t : ℚ) + 1) * ((o.r : ℚ) + 1) := by
      have : (0 : ℚ) ≤ ((t : ℚ) + 1) * ((o.r : ℚ) + 1) := by positivity
      nlinarith
    linarith
  set D := 24 * ((cO o : ℕ) : ℚ) * ((t : ℚ) + 1) * ((o.r : ℚ) + 1) with hD
  set η := (prmOf o t η₀).η
  have hDpos : 0 < D := by linarith
  have hηη : η * η ≤ 1 := by nlinarith
  have key : (t : ℚ) * (η / D * (η / D)) * (o.r : ℚ) = ((t : ℚ) * (o.r : ℚ)) * (η * η) / (D * D) := by
    field_simp
  rw [key, div_le_iff₀ (by positivity)]
  have hc2 : (1 : ℚ) ≤ ((cO o : ℕ) : ℚ) ^ 2 := by nlinarith
  have htr0 : 0 ≤ (t : ℚ) * (o.r : ℚ) := mul_nonneg ht hr
  calc (t : ℚ) * (o.r : ℚ) * (η * η) ≤ D * 1 := mul_le_mul htr hηη (by positivity) hDpos.le
    _ ≤ 1 * (D * D) := by nlinarith
    _ ≤ ((cO o : ℕ) : ℚ) ^ 2 * (D * D) := by
      apply mul_le_mul_of_nonneg_right hc2 (by positivity)

/-- **[PROVED] A5** (the implication `A4 ⇒ A5`; statement verbatim from `LOPercNodes.lean:110`,
the hypothesis `H_reg_trace_bound` verbatim from `LOPercNodes.lean:94`). -/
theorem valR_le_B_proof
    (H_reg_trace_bound : ∀ (o : ObjRepT V d) (hnd : (o.ent.map Prod.fst).Nodup) (t : ℕ)
      (hccp : o.LayerCCP t) {ε θ' : ℝ} (hε : 0 ≤ ε) (H : PtR o t) (hF : RegFeas o t ε θ' H)
      (j : ℕ) (hj : j ≤ t),
      (gR o t H j).trace ≤
        (1 + 1 / ((t : ℝ) + 1)) ^ (2 * j) * (∑ p, ((o.f p : ℚ) : ℝ) ^ 2 + j * ε * o.r))
    (o : ObjRepT V d) (hnd : (o.ent.map Prod.fst).Nodup) (t : ℕ)
    (hccp : o.LayerCCP t) {η₀ : ℚ} (hη : 0 < η₀) (H : PtR o t)
    (hF : RegFeas o t (prmOf o t η₀).ε 0 H) : valR o t H ≤ (prmOf o t η₀).B := by
  -- (1) `G_t` is QPSD; Lagrange: `Val ≤ ‖e‖² tr G_t`
  have hG : QPSD (gR o t H t) := valB_gR_qpsd o t H hF.1 t
  have h1 : valR o t H ≤ (∑ p, ((o.e p : ℚ) : ℝ) ^ 2) * (gR o t H t).trace :=
    valB_quad_le_trace hG (fun p => ((o.e p : ℚ) : ℝ))
  have htr0 : 0 ≤ (gR o t H t).trace := valB_trace_nonneg hG
  -- (2) the trace bound A4 at `j = t`
  have hεq : (0 : ℚ) ≤ (prmOf o t η₀).ε := mul_self_nonneg (prmOf o t η₀).σ
  have hεR : (0 : ℝ) ≤ ((prmOf o t η₀).ε : ℝ) := by exact_mod_cast hεq
  have h2 := H_reg_trace_bound o hnd t hccp hεR H hF t le_rfl
  -- (3) the parameters
  set c : ℝ := ((cO o : ℕ) : ℝ) with hc
  have hf : ∑ p, ((o.f p : ℚ) : ℝ) ^ 2 ≤ c ^ 2 := valB_sum_sq_le o.f (cO o) (valB_sqrtHi_f_le o)
  have he : ∑ p, ((o.e p : ℚ) : ℝ) ^ 2 ≤ c ^ 2 := valB_sum_sq_le o.e (cO o) (valB_sqrtHi_e_le o)
  have hter : (t : ℝ) * ((prmOf o t η₀).ε : ℝ) * (o.r : ℝ) ≤ c ^ 2 := by
    have := valB_eps_term o t hη
    have h' : (((t : ℚ) * (prmOf o t η₀).ε * (o.r : ℚ) : ℚ) : ℝ) ≤
        ((((cO o : ℕ) : ℚ) ^ 2 : ℚ) : ℝ) := by exact_mod_cast this
    push_cast at h'
    exact h'
  have hθ : (1 + 1 / ((t : ℝ) + 1)) ^ (2 * t) ≤ 9 := by
    rw [pow_mul']
    have h0 : (0 : ℝ) ≤ (1 + 1 / ((t : ℝ) + 1)) ^ t := by positivity
    calc ((1 + 1 / ((t : ℝ) + 1)) ^ t) ^ 2 ≤ 3 ^ 2 :=
          pow_le_pow_left₀ h0 (theta_pow_le_three t) 2
      _ = 9 := by norm_num
  have hB : (prmOf o t η₀).B =
      18 * (((cO o : ℕ) : ℚ) * ((cO o : ℕ) : ℚ) * (((cO o : ℕ) : ℚ) * ((cO o : ℕ) : ℚ))) := rfl
  have hsum0 : 0 ≤ ∑ p, ((o.f p : ℚ) : ℝ) ^ 2 + (t : ℝ) * ((prmOf o t η₀).ε : ℝ) * (o.r : ℝ) :=
    add_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hεR) (Nat.cast_nonneg _))
  calc valR o t H ≤ (∑ p, ((o.e p : ℚ) : ℝ) ^ 2) * (gR o t H t).trace := h1
    _ ≤ c ^ 2 * (gR o t H t).trace := mul_le_mul_of_nonneg_right he htr0
    _ ≤ c ^ 2 * (9 * (c ^ 2 + c ^ 2)) := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      calc (gR o t H t).trace ≤ _ := h2
        _ ≤ 9 * (c ^ 2 + c ^ 2) :=
          mul_le_mul hθ (add_le_add hf hter) hsum0 (by norm_num)
    _ = ((prmOf o t η₀).B : ℝ) := by
      rw [hB, hc]
      push_cast
      ring

/-- **[PROVED] A5** under the frozen name (same statement as `valR_le_B_proof`). -/
theorem valR_le_B
    (H_reg_trace_bound : ∀ (o : ObjRepT V d) (hnd : (o.ent.map Prod.fst).Nodup) (t : ℕ)
      (hccp : o.LayerCCP t) {ε θ' : ℝ} (hε : 0 ≤ ε) (H : PtR o t) (hF : RegFeas o t ε θ' H)
      (j : ℕ) (hj : j ≤ t),
      (gR o t H j).trace ≤
        (1 + 1 / ((t : ℝ) + 1)) ^ (2 * j) * (∑ p, ((o.f p : ℚ) : ℝ) ^ 2 + j * ε * o.r))
    (o : ObjRepT V d) (hnd : (o.ent.map Prod.fst).Nodup) (t : ℕ)
    (hccp : o.LayerCCP t) {η₀ : ℚ} (hη : 0 < η₀) (H : PtR o t)
    (hF : RegFeas o t (prmOf o t η₀).ε 0 H) : valR o t H ≤ (prmOf o t η₀).B :=
  valR_le_B_proof H_reg_trace_bound o hnd t hccp hη H hF

end Obj

end CritFPTAS.LOPerc.N
