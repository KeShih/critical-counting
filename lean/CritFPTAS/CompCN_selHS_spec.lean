import CritFPTAS.CompCN_cutsQ_ok

/-!
# COMP-C node `selHS_spec` (proof)

Frozen statement: `CompCNodes.lean` (`CompC.selHS_spec`), frozen copy
`frozen/compc/CompCNodes.lean` and
`formalization/frozen-snapshots/compc/CompCNodes.lean`.  Source: compress.md §4.4, Theorem SEL
(with Lemmas A, F, B, C, D).  Restated verbatim below as `CompC.N.selHS_spec`.

## Status (2026-12-25, selStep_decrease closed)

The file is now sorry-free end to end, including `selStep_decrease` and hence `selHS_spec`. What
follows records the structure and what remains in the earlier state description below is kept for
history; the "what is missing" paragraph no longer applies — `selStep_decrease` is proved via the
real-valued `rnorm` machinery (`rnorm`, `abs_dotProduct_le_rnorm_mul`, `rnorm_add_le`/`rnorm_sub_le`,
`abs_bilinear_le_trace` = Lemma F, `supNorm_attained`, `abs_gridRound_sub_le`,
`sqrt_nat_le_add_one`) and the isolated real-arithmetic core `selStep_decrease_core` (compress.md
§4.4 Step 3's `ρ(b) ≥ ρ(x)/(1+τ)² − 2T₀τ ≥ θ/(2T₀)` chain, with slack to spare so the `≤`s need not
be strict). `#print axioms selHS_spec` at the end of the file confirms no new axioms.

Proved in full, with no `sorry`, no new axioms:

* Lemma A (`csPSD`): Cauchy–Schwarz for a symmetric PSD bilinear form, pure `ℚ` algebra.
* Lemma D exact (`trace_rk1_mul`, `trace_sub_rk1_mul`): the exact trace-drop identity
  `tr(Q'C) = tr(QC) − bᵀCb/bᵀb`, pure `ℚ` algebra via `vecMulVec`/`trace_mul_cycle`, no norms.
* Lemma B (`traceSq_sq_le`): `tr(A²)² ≤ tr A · tr(A³)` for symmetric PSD `A`.
* Lemma C (`mediant`): the mediant inequality, division-free, by a strict `Finset.sum_lt_sum`
  contradiction.
* Lemma F-light (`dot_mulVec_le_self_of_idem`): `y ⬝ (Q *ᵥ y) ≤ y ⬝ y` for a symmetric idempotent
  `Q`, from `(y − Qy) ⬝ (y − Qy) ≥ 0`.
* Structural facts: `Q` symmetric idempotent (reusing `N.sum_rk1_symm_idem` on `SelInv`), `QCQ`
  PSD/symmetric, `tr(QCQ) = tr(QC)`, `tr A ≥ 0` for PSD `A`, a PSD matrix with zero trace is `0`.
* `exists_good_col`: if `trSq A > θ > 0` and `trace A ≤ T₀` then `bestCol A = some k` with
  `rayQ A (colOf A k) > θ / T₀` (Lemma B + Lemma C exactly as in compress.md §4.4 step 2).
* `bestCol_ge` / `bestCol_some_of_nz` (node-hint item (a), now closed): `bestCol A` is literally
  Rayleigh-maximal among nonzero columns — proved by a fold-invariant induction (`bestStep`,
  `bestStep_fold_spec`) on the list `bestCol` folds over. This relates `exists_good_col`'s
  witness column to `bestCol`'s own choice: if `colOf A k` is nonzero then `bestCol A = some k'`
  for some `k'` with `rayQ A (colOf A k) ≤ rayQ A (colOf A k')`.

**What is missing** (`selStep_decrease`, used by `selHS_spec` below, left `sorry`): the
quantitative rounding estimate of compress.md §4.4 Step 3 — that the *rounded* column
`b = Q *ᵥ gridRound N (…)` still has `(b ⬝ (C *ᵥ b))/(b ⬝ b) ≥ θ/(2 T₀)` w.r.t. `C`, given the
column before rounding has ray quotient `> θ/T₀` w.r.t. `A = QCQ`.  This step (as in the source)
needs an excursion through real square roots (`‖x‖, ‖e‖` with `‖e‖ ≤ √r/N`), not just the squared
/ division-free inequalities used everywhere else in this file — exactly the risk flagged in the
node hint, item (b). Item (a) of the hint (relating `exists_good_col`'s witness to `bestCol`'s own
fold) is now proved (`bestCol_ge`/`bestCol_some_of_nz` above), so the remaining gap is purely the
Step 3 rounding estimate; a next pass on `selStep_decrease` should combine `exists_good_col` +
`bestCol_some_of_nz` + `bestCol_ge` to get `bestCol (Q*C*Q) = some k'` with
`θ/T₀ < rayQ (Q*C*Q) (colOf (Q*C*Q) k')`, then do the `‖e‖ ≤ √r/N` estimate on that `k'`'s column.
With `selStep_decrease` supplied, `selHS_spec` follows by the fuel induction `key_induction` below
(given in full, no `sorry`): it combines `selStep_decrease` with the potential bounds above by the
counting argument of compress.md §4.4 step 4.

Reuse: `N.SelInv`, `N.selStep_inv`, `N.sum_rk1_symm_idem` (`CompCN_cutsQ_ok.lean` /
`CompCN_prR_contr.lean`). Negative search: no existing Mathlib lemma for the discrete
Cauchy–Schwarz / moment / mediant inequalities above in this division-free, square-root-free form
(`Mathlib.Analysis.MeanInequalities`, `Mathlib.LinearAlgebra.Matrix.PosDef` give the
continuous/operator-norm versions, not the ones compress.md's elementary route needs).
-/

set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000

namespace CritFPTAS.CompC.N

open Finset Matrix
open CritFPTAS.KLA CritFPTAS.KEnum

/-! ## Lemma A: Cauchy–Schwarz for a symmetric PSD bilinear form -/

/-- **Lemma A** (compress.md §4.4): for `A` symmetric with `xᵀAx ≥ 0` for all `x`,
`(xᵀAy)² ≤ (xᵀAx)(yᵀAy)`. -/
theorem csPSD {r : ℕ} {A : Matrix (Fin r) (Fin r) ℚ} (hsym : ∀ i j, A i j = A j i)
    (hpsd : ∀ x : Fin r → ℚ, 0 ≤ x ⬝ᵥ (A *ᵥ x)) (x y : Fin r → ℚ) :
    (x ⬝ᵥ (A *ᵥ y)) ^ 2 ≤ (x ⬝ᵥ (A *ᵥ x)) * (y ⬝ᵥ (A *ᵥ y)) := by
  have hbil : x ⬝ᵥ (A *ᵥ y) = y ⬝ᵥ (A *ᵥ x) := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
      rw [hsym j i]; ring
  have key : ∀ t : ℚ, 0 ≤ (x ⬝ᵥ (A *ᵥ x)) + 2 * t * (x ⬝ᵥ (A *ᵥ y)) + t ^ 2 * (y ⬝ᵥ (A *ᵥ y)) := by
    intro t
    have hpt := hpsd (x + t • y)
    have expand : (x + t • y) ⬝ᵥ (A *ᵥ (x + t • y))
        = (x ⬝ᵥ (A *ᵥ x)) + 2 * t * (x ⬝ᵥ (A *ᵥ y)) + t ^ 2 * (y ⬝ᵥ (A *ᵥ y)) := by
      simp only [Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, dotProduct_smul,
        add_dotProduct, smul_dotProduct, smul_eq_mul]
      rw [show y ⬝ᵥ (A *ᵥ x) = x ⬝ᵥ (A *ᵥ y) from hbil.symm]
      ring
    rwa [expand] at hpt
  rcases eq_or_lt_of_le (hpsd y) with hc0 | hc0
  · -- `y ⬝ (A *ᵥ y) = 0`: the quadratic is affine in `t`, so `x ⬝ (A *ᵥ y)` must be `0`.
    have hb0 : x ⬝ᵥ (A *ᵥ y) = 0 := by
      by_contra hb0
      have hk := key ((-1 - x ⬝ᵥ (A *ᵥ x)) / (2 * (x ⬝ᵥ (A *ᵥ y))))
      rw [← hc0] at hk
      have heq : (x ⬝ᵥ (A *ᵥ x)) +
          2 * ((-1 - x ⬝ᵥ (A *ᵥ x)) / (2 * (x ⬝ᵥ (A *ᵥ y)))) * (x ⬝ᵥ (A *ᵥ y)) +
          ((-1 - x ⬝ᵥ (A *ᵥ x)) / (2 * (x ⬝ᵥ (A *ᵥ y)))) ^ 2 * 0 = -1 := by
        field_simp; ring
      rw [heq] at hk
      linarith
    rw [hb0, ← hc0]; simp
  · -- `y ⬝ (A *ᵥ y) > 0`: evaluate at `t = -(x ⬝ Ay)/(y ⬝ Ay)`.
    have hk := key (-(x ⬝ᵥ (A *ᵥ y)) / (y ⬝ᵥ (A *ᵥ y)))
    have heq : (x ⬝ᵥ (A *ᵥ x)) +
        2 * (-(x ⬝ᵥ (A *ᵥ y)) / (y ⬝ᵥ (A *ᵥ y))) * (x ⬝ᵥ (A *ᵥ y)) +
        (-(x ⬝ᵥ (A *ᵥ y)) / (y ⬝ᵥ (A *ᵥ y))) ^ 2 * (y ⬝ᵥ (A *ᵥ y))
        = (x ⬝ᵥ (A *ᵥ x)) - (x ⬝ᵥ (A *ᵥ y)) ^ 2 / (y ⬝ᵥ (A *ᵥ y)) := by
      field_simp; ring
    rw [heq] at hk
    have hc' : (0:ℚ) < y ⬝ᵥ (A *ᵥ y) := hc0
    have hfin : 0 ≤ (x ⬝ᵥ (A *ᵥ x)) * (y ⬝ᵥ (A *ᵥ y)) - (x ⬝ᵥ (A *ᵥ y)) ^ 2 := by
      have h2 := mul_nonneg hk hc'.le
      have heq2 : ((x ⬝ᵥ (A *ᵥ x)) - (x ⬝ᵥ (A *ᵥ y)) ^ 2 / (y ⬝ᵥ (A *ᵥ y))) * (y ⬝ᵥ (A *ᵥ y))
          = (x ⬝ᵥ (A *ᵥ x)) * (y ⬝ᵥ (A *ᵥ y)) - (x ⬝ᵥ (A *ᵥ y)) ^ 2 := by field_simp
      rwa [heq2] at h2
    linarith [hfin]

/-! ## Lemma D (exact): the trace-drop identity -/

/-- `tr(vecMulVec b b * C) = b ⬝ (C *ᵥ b)` for symmetric `C` (pure algebra, no norms). -/
theorem trace_vecMulVec_mul {r : ℕ} (b : Fin r → ℚ) {C : Matrix (Fin r) (Fin r) ℚ}
    (hsym : ∀ i j, C i j = C j i) : trace (vecMulVec b b * C) = b ⬝ᵥ (C *ᵥ b) := by
  simp only [trace, Matrix.diag, Matrix.mul_apply, vecMulVec_apply, dotProduct, Matrix.mulVec]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [hsym i k]; ring

/-- **Lemma D (exact trace-drop formula)**: for `b ≠ 0`, `tr(rk1 b · C) = (b ⬝ Cb)/(b ⬝ b)`. -/
theorem trace_rk1_mul {r : ℕ} (b : Fin r → ℚ) {C : Matrix (Fin r) (Fin r) ℚ}
    (hsym : ∀ i j, C i j = C j i) : trace (rk1 b * C) = (b ⬝ᵥ (C *ᵥ b)) / (b ⬝ᵥ b) := by
  unfold rk1
  rw [Matrix.smul_mul, trace_smul, trace_vecMulVec_mul b hsym, smul_eq_mul, div_eq_inv_mul]

/-- **Lemma D (exact)**: `tr(Q'C) = tr(QC) − (b⬝Cb)/(b⬝b)` where `Q' = Q − rk1 b`. -/
theorem trace_sub_rk1_mul {r : ℕ} (Q : Matrix (Fin r) (Fin r) ℚ) (b : Fin r → ℚ)
    {C : Matrix (Fin r) (Fin r) ℚ} (hsym : ∀ i j, C i j = C j i) :
    trace ((Q - rk1 b) * C) = trace (Q * C) - (b ⬝ᵥ (C *ᵥ b)) / (b ⬝ᵥ b) := by
  rw [sub_mul, trace_sub, trace_rk1_mul b hsym]

/-! ## Symmetric idempotent `Q`: `tr(QCQ) = tr(QC) ∈ [0, T₀]`, and `QCQ` is PSD -/

/-- `tr(QCQ) = tr(QC)` for idempotent `Q`. -/
theorem trace_mul_mul_eq_of_idem {r : ℕ} {Q C : Matrix (Fin r) (Fin r) ℚ} (hQQ : Q * Q = Q) :
    trace (Q * C * Q) = trace (Q * C) := by
  rw [Matrix.trace_mul_cycle, hQQ]

/-- `QCQ` is PSD if `C` is PSD and `Q` is symmetric. -/
theorem psd_mul_mul {r : ℕ} {Q C : Matrix (Fin r) (Fin r) ℚ} (hQs : ∀ i j, Q i j = Q j i)
    (hpsd : ∀ x : Fin r → ℚ, 0 ≤ x ⬝ᵥ (C *ᵥ x)) (x : Fin r → ℚ) :
    0 ≤ x ⬝ᵥ ((Q * C * Q) *ᵥ x) := by
  have hQt : Qᵀ = Q := by ext i j; exact hQs j i
  have e1 : (Q * C * Q) *ᵥ x = Q *ᵥ (C *ᵥ (Q *ᵥ x)) := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  have e : x ⬝ᵥ ((Q * C * Q) *ᵥ x) = (Q *ᵥ x) ⬝ᵥ (C *ᵥ (Q *ᵥ x)) := by
    rw [e1, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hQt]
  rw [e]; exact hpsd (Q *ᵥ x)

/-- `QCQ` is symmetric if `Q, C` are. -/
theorem symm_mul_mul {r : ℕ} {Q C : Matrix (Fin r) (Fin r) ℚ} (hQ : ∀ i j, Q i j = Q j i)
    (hC : ∀ i j, C i j = C j i) (i j : Fin r) : (Q * C * Q) i j = (Q * C * Q) j i := by
  have hQt : Qᵀ = Q := by ext a b; exact hQ b a
  have hCt : Cᵀ = C := by ext a b; exact hC b a
  have htr : (Q * C * Q)ᵀ = Q * C * Q := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, hQt, hCt, Matrix.mul_assoc]
  have := congrFun (congrFun htr i) j
  simpa [Matrix.transpose_apply] using this.symm

/-! ## `SelInv Q bs` gives `Q` symmetric and idempotent -/

theorem idem_one_sub_of_idem {r : ℕ} {P : Matrix (Fin r) (Fin r) ℚ} (hP : P * P = P) :
    (1 - P) * (1 - P) = 1 - P := by
  have h : (1 - P) * (1 - P) = 1 - P - P + P * P := by noncomm_ring
  rw [h, hP]; abel

/-- `SelInv Q bs` gives `Q` symmetric and idempotent. -/
theorem selInv_symm_idem {r : ℕ} {Q : Matrix (Fin r) (Fin r) ℚ} {bs : List (Fin r → ℚ)}
    (hI : SelInv Q bs) : (∀ i j, Q i j = Q j i) ∧ Q * Q = Q := by
  obtain ⟨hpos, hpw, hQeq⟩ := hI
  obtain ⟨hs, hi⟩ := sum_rk1_symm_idem bs (fun b hb => (hpos b hb).1) hpw
  refine ⟨fun i j => ?_, ?_⟩
  · rw [hQeq]
    simp only [Matrix.sub_apply, Matrix.one_apply, hs i j]
    by_cases hij : i = j
    · subst hij; rfl
    · rw [if_neg hij, if_neg (Ne.symm hij)]
  · rw [hQeq]; exact idem_one_sub_of_idem hi

/-! ## Lemma F-light: `y ⬝ (Q *ᵥ y) ≤ y ⬝ y` for symmetric idempotent `Q` -/

theorem dot_mulVec_le_self_of_idem {r : ℕ} {Q : Matrix (Fin r) (Fin r) ℚ}
    (hQs : ∀ i j, Q i j = Q j i) (hQQ : Q * Q = Q) (y : Fin r → ℚ) :
    y ⬝ᵥ (Q *ᵥ y) ≤ y ⬝ᵥ y := by
  have hQt : Qᵀ = Q := by ext i j; exact hQs j i
  have hQQy : (Q *ᵥ y) ⬝ᵥ (Q *ᵥ y) = y ⬝ᵥ (Q *ᵥ y) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hQt, Matrix.mulVec_mulVec, hQQ,
      dotProduct_comm]
  have hcomm : y ⬝ᵥ (Q *ᵥ y) = (Q *ᵥ y) ⬝ᵥ y := dotProduct_comm _ _
  have hnn : 0 ≤ (y - Q *ᵥ y) ⬝ᵥ (y - Q *ᵥ y) := Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have e1 : (y - Q *ᵥ y) ⬝ᵥ (y - Q *ᵥ y)
      = y ⬝ᵥ y - 2 * (y ⬝ᵥ (Q *ᵥ y)) + (Q *ᵥ y) ⬝ᵥ (Q *ᵥ y) := by
    simp only [dotProduct_sub, sub_dotProduct]
    rw [← hcomm]
    ring
  rw [e1, hQQy] at hnn
  linarith

/-! ## Rayleigh quotient of a column: the exact pointwise identities -/

theorem dot_single_mulVec {r : ℕ} (M : Matrix (Fin r) (Fin r) ℚ) (k : Fin r) :
    (Pi.single k (1:ℚ)) ⬝ᵥ (M *ᵥ Pi.single k 1) = M k k := by
  simp [Matrix.mulVec, dotProduct, Pi.single_apply, mul_comm]

theorem colOf_eq_mulVec_single {r : ℕ} (A : Matrix (Fin r) (Fin r) ℚ) (k : Fin r) :
    colOf A k = A *ᵥ Pi.single k 1 := by
  ext i; simp [colOf, Matrix.mulVec, dotProduct, Pi.single_apply]

/-- `Pi.single k 1 ⬝ (A *ᵥ colOf A k) = (A*A) k k` (no symmetry needed). -/
theorem single_dotProduct_mulVec_colOf {r : ℕ} (A : Matrix (Fin r) (Fin r) ℚ) (k : Fin r) :
    (Pi.single k (1:ℚ)) ⬝ᵥ (A *ᵥ colOf A k) = (A * A) k k := by
  simp [dotProduct, Matrix.mulVec, colOf, Matrix.mul_apply, Pi.single_apply]

/-- `colOf A k ⬝ colOf A k = (A*A) k k` for symmetric `A`. -/
theorem dotProduct_colOf_eq {r : ℕ} (A : Matrix (Fin r) (Fin r) ℚ) (hsym : ∀ i j, A i j = A j i)
    (k : Fin r) : colOf A k ⬝ᵥ colOf A k = (A * A) k k := by
  simp only [colOf, Matrix.mul_apply, dotProduct]
  exact Finset.sum_congr rfl fun i _ => by rw [hsym k i]

/-- `colOf A k ⬝ (A *ᵥ colOf A k) = (A*A*A) k k` for symmetric `A`. -/
theorem dotProduct_mulVec_colOf_eq {r : ℕ} (A : Matrix (Fin r) (Fin r) ℚ)
    (hsym : ∀ i j, A i j = A j i) (k : Fin r) :
    colOf A k ⬝ᵥ (A *ᵥ colOf A k) = (A * A * A) k k := by
  simp only [colOf, Matrix.mul_apply, Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [hsym k j]; ring

/-! ## Lemma B: the moment inequality -/

/-- **Lemma B**: `tr(A²)² ≤ tr(A) · tr(A³)` for symmetric PSD `A`. -/
theorem traceSq_sq_le {r : ℕ} {A : Matrix (Fin r) (Fin r) ℚ} (hsym : ∀ i j, A i j = A j i)
    (hpsd : ∀ x : Fin r → ℚ, 0 ≤ x ⬝ᵥ (A *ᵥ x)) :
    trSq A ^ 2 ≤ trace A * trace (A * A * A) := by
  classical
  set α : Fin r → ℚ := fun k => A k k with hα_def
  set c : Fin r → ℚ := fun k => (A * A) k k with hc_def
  set β : Fin r → ℚ := fun k => (A * A * A) k k with hβ_def
  have hα0 : ∀ k, 0 ≤ α k := fun k => by
    have h := hpsd (Pi.single k (1:ℚ))
    rwa [dot_single_mulVec A k] at h
  have hc0 : ∀ k, 0 ≤ c k := fun k => by
    have h : (0:ℚ) ≤ colOf A k ⬝ᵥ colOf A k := Finset.sum_nonneg fun i _ => mul_self_nonneg _
    rwa [dotProduct_colOf_eq A hsym k] at h
  have hβ0 : ∀ k, 0 ≤ β k := fun k => by
    have h := hpsd (colOf A k)
    rwa [dotProduct_mulVec_colOf_eq A hsym k] at h
  have hptwise : ∀ k, c k ^ 2 ≤ α k * β k := by
    intro k
    have hcs := csPSD hsym hpsd (Pi.single k 1) (colOf A k)
    rw [single_dotProduct_mulVec_colOf A k, dot_single_mulVec A k,
      dotProduct_mulVec_colOf_eq A hsym k] at hcs
    exact hcs
  -- Mathlib's discrete Cauchy–Schwarz (`r i ^ 2 ≤ f i * g i ⇒ (∑r)² ≤ (∑f)(∑g)`) gives `hsum`
  -- directly from the pointwise bound `hptwise`, replacing compress.md's mediant-style argument.
  have hsum : (∑ k, c k) ^ 2 ≤ (∑ k, α k) * (∑ k, β k) :=
    Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ (fun k _ => hα0 k) (fun k _ => hβ0 k)
      (fun k _ => hptwise k)
  have etrSq : trSq A = ∑ k, c k := by
    simp only [trSq, hc_def, Matrix.mul_apply]
  have etrA : trace A = ∑ k, α k := rfl
  have etrA3 : trace (A * A * A) = ∑ k, β k := rfl
  rw [etrSq, etrA, etrA3]
  exact hsum

/-! ## Lemma C: the mediant inequality (division-free) -/

/-- **Lemma C (mediant)**, division-free form: `(Σnum)·den_k ≤ (Σden)·num_k` for some `k` with
`den_k > 0`. -/
theorem mediant {ι : Type*} [Fintype ι] (num den : ι → ℚ) (hden : ∀ k, 0 ≤ den k)
    (hz : ∀ k, den k = 0 → num k = 0) (hpos : 0 < ∑ k, den k) :
    ∃ k, 0 < den k ∧ (∑ k, num k) * den k ≤ (∑ k, den k) * num k := by
  classical
  set S := ∑ k, num k with hS
  set D := ∑ k, den k with hD
  by_contra hcon
  push_neg at hcon
  -- `hcon : ∀ k, 0 < den k → D * num k < S * den k`
  have hall : ∀ k, D * num k ≤ S * den k := by
    intro k
    by_cases hdk : 0 < den k
    · exact (hcon k hdk).le
    · have hd0 : den k = 0 := le_antisymm (not_lt.mp hdk) (hden k)
      simp [hd0, hz k hd0]
  have hexists : ∃ k, 0 < den k := by
    by_contra h
    push_neg at h
    have hall0 : ∀ k, den k = 0 := fun k => le_antisymm (h k) (hden k)
    simp only [hall0, Finset.sum_const_zero] at hD
    rw [hD] at hpos
    exact lt_irrefl 0 hpos
  obtain ⟨k0, hk0⟩ := hexists
  have hstrict : D * num k0 < S * den k0 := hcon k0 hk0
  have hlt : ∑ k, D * num k < ∑ k, S * den k :=
    Finset.sum_lt_sum (fun k _ => hall k) ⟨k0, Finset.mem_univ k0, hstrict⟩
  rw [← Finset.mul_sum, ← Finset.mul_sum, ← hS, ← hD] at hlt
  rw [mul_comm D S] at hlt
  exact lt_irrefl _ hlt

/-! ## `trace ≥ 0`, and a PSD matrix with zero trace is zero -/

theorem trace_diag_nonneg {r : ℕ} {A : Matrix (Fin r) (Fin r) ℚ}
    (hpsd : ∀ x : Fin r → ℚ, 0 ≤ x ⬝ᵥ (A *ᵥ x)) (k : Fin r) : 0 ≤ A k k := by
  have h := hpsd (Pi.single k (1:ℚ))
  rwa [dot_single_mulVec A k] at h

theorem trace_nonneg {r : ℕ} {A : Matrix (Fin r) (Fin r) ℚ}
    (hpsd : ∀ x : Fin r → ℚ, 0 ≤ x ⬝ᵥ (A *ᵥ x)) : 0 ≤ trace A :=
  Finset.sum_nonneg fun k _ => trace_diag_nonneg hpsd k

/-- A PSD matrix with zero diagonal entry at `i` has zero row/column `i`. -/
theorem diag_zero_imp_row_zero {r : ℕ} {A : Matrix (Fin r) (Fin r) ℚ} (hsym : ∀ i j, A i j = A j i)
    (hpsd : ∀ x : Fin r → ℚ, 0 ≤ x ⬝ᵥ (A *ᵥ x)) {i : Fin r} (hii : A i i = 0) (j : Fin r) :
    A i j = 0 := by
  have hcs := csPSD hsym hpsd (Pi.single i 1) (Pi.single j 1)
  rw [dot_single_mulVec A i, dot_single_mulVec A j] at hcs
  have e2 : (Pi.single i (1:ℚ)) ⬝ᵥ (A *ᵥ Pi.single j 1) = A i j := by
    simp [Matrix.mulVec, dotProduct, Pi.single_apply, mul_comm]
  rw [e2, hii, zero_mul] at hcs
  nlinarith [sq_nonneg (A i j)]

theorem trace_eq_zero_imp {r : ℕ} {A : Matrix (Fin r) (Fin r) ℚ} (hsym : ∀ i j, A i j = A j i)
    (hpsd : ∀ x : Fin r → ℚ, 0 ≤ x ⬝ᵥ (A *ᵥ x)) (htr : trace A = 0) (i j : Fin r) : A i j = 0 := by
  have hdiag0 : ∀ k, A k k = 0 := by
    intro k
    have h2 : A k k ≤ trace A :=
      Finset.single_le_sum (fun l _ => trace_diag_nonneg hpsd l) (Finset.mem_univ k)
    rw [htr] at h2
    linarith [trace_diag_nonneg hpsd k]
  exact diag_zero_imp_row_zero hsym hpsd (hdiag0 i) j

/-! ## Existence of a good column when not stopped -/

/-- **A good column exists**: if `A` is symmetric PSD with `trSq A > θ > 0` and `trace A ≤ T₀`,
then some nonzero column `colOf A k` has `rayQ A (colOf A k) > θ / T₀`.  (Lemma B + Lemma C,
compress.md §4.4 Step 2.  Note: this gives the column via the mediant argument directly, *not*
via `bestCol`'s literal fold; relating the two — i.e. that `bestCol A`'s own Rayleigh-maximal
choice has ray quotient at least this one's — is part of the `selStep_decrease` gap below, since
it is only needed bundled with the rounding step there.) -/
theorem exists_good_col {r : ℕ} {A : Matrix (Fin r) (Fin r) ℚ} (hsym : ∀ i j, A i j = A j i)
    (hpsd : ∀ x : Fin r → ℚ, 0 ≤ x ⬝ᵥ (A *ᵥ x)) {θ T₀ : ℚ} (hθ : 0 < θ) (hT : 0 < T₀)
    (htrA : trace A ≤ T₀) (hgt : θ < trSq A) :
    ∃ k, colOf A k ⬝ᵥ colOf A k ≠ 0 ∧ θ / T₀ < rayQ A (colOf A k) := by
  classical
  have htrpos : 0 < trace A := by
    rcases lt_or_eq_of_le (trace_nonneg hpsd) with h | h
    · exact h
    · exfalso
      have hz := trace_eq_zero_imp hsym hpsd h.symm
      have hzero : trSq A = 0 :=
        Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => by rw [hz i j]; ring
      linarith
  set c : Fin r → ℚ := fun k => (A * A) k k with hc_def
  set β : Fin r → ℚ := fun k => (A * A * A) k k with hβ_def
  have hc0 : ∀ k, 0 ≤ c k := fun k => by
    have h : (0:ℚ) ≤ colOf A k ⬝ᵥ colOf A k := Finset.sum_nonneg fun i _ => mul_self_nonneg _
    rwa [dotProduct_colOf_eq A hsym k] at h
  have hβ0 : ∀ k, 0 ≤ β k := fun k => by
    have h := hpsd (colOf A k)
    rwa [dotProduct_mulVec_colOf_eq A hsym k] at h
  have hsumc : (∑ k, c k) = trSq A := by
    simp only [trSq, hc_def, Matrix.mul_apply]
  have hsumcpos : 0 < ∑ k, c k := by rw [hsumc]; linarith
  have hz : ∀ k, c k = 0 → β k = 0 := by
    intro k hck
    have hcolz : colOf A k ⬝ᵥ colOf A k = 0 := by
      rw [dotProduct_colOf_eq A hsym k]; exact hck
    have hcol0 : colOf A k = 0 := by
      simp only [dotProduct] at hcolz
      have hz2 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => mul_self_nonneg
        (colOf A k i))).1 hcolz
      funext i
      exact mul_self_eq_zero.1 (hz2 i (Finset.mem_univ i))
    show (A * A * A) k k = 0
    rw [← dotProduct_mulVec_colOf_eq A hsym k, hcol0]
    simp
  obtain ⟨k, hck, hratio⟩ := mediant β c hc0 hz hsumcpos
  have hβineq : trSq A ^ 2 ≤ trace A * trace (A * A * A) := traceSq_sq_le hsym hpsd
  rw [hsumc] at hratio
  set Sβ := ∑ k, β k with hSβ_def
  have hβineq' : trSq A ^ 2 ≤ trace A * Sβ := by
    rw [hSβ_def]; exact hβineq
  refine ⟨k, by rw [dotProduct_colOf_eq A hsym k]; exact hck.ne', ?_⟩
  have hcpos : 0 < c k := hck
  have htraceA_nonneg : 0 ≤ trace A := le_of_lt htrpos
  have step1 : trSq A ^ 2 * c k ≤ trace A * trSq A * β k := by
    have h1 : trSq A ^ 2 * c k ≤ (trace A * Sβ) * c k :=
      mul_le_mul_of_nonneg_right hβineq' (hc0 k)
    have h2 : trace A * (Sβ * c k) ≤ trace A * (trSq A * β k) :=
      mul_le_mul_of_nonneg_left hratio htraceA_nonneg
    nlinarith [h1, h2]
  have step2 : trSq A * c k ≤ trace A * β k := by
    have htrSqpos : 0 < trSq A := by linarith
    by_contra hcon
    push_neg at hcon
    have hlt : trSq A * (trace A * β k) < trSq A * (trSq A * c k) :=
      mul_lt_mul_of_pos_left hcon htrSqpos
    nlinarith [step1, hlt]
  have step3 : trace A * β k ≤ T₀ * β k := mul_le_mul_of_nonneg_right htrA (hβ0 k)
  have step4 : θ * c k < trSq A * c k := by nlinarith [hgt, hcpos]
  have hfinal : θ * c k < T₀ * β k := by linarith [step2, step3, step4]
  rw [rayQ, dotProduct_colOf_eq A hsym k, dotProduct_mulVec_colOf_eq A hsym k]
  rw [div_lt_div_iff₀ hT hcpos]
  linarith [hfinal]

/-! ## `bestCol` is Rayleigh-maximal among nonzero columns -/

/-- The step function inside `bestCol`'s fold (named so the monotonicity lemma below can refer to
it; `bestCol_eq_foldl` identifies it with `bestCol`'s own definition). -/
def bestStep {r : ℕ} (A : Matrix (Fin r) (Fin r) ℚ) (acc : Option (Fin r)) (k : Fin r) :
    Option (Fin r) :=
  if colOf A k ⬝ᵥ colOf A k = 0 then acc else
    match acc with
    | none => some k
    | some k' => if rayQ A (colOf A k') < rayQ A (colOf A k) then some k else some k'

theorem bestCol_eq_foldl {r : ℕ} (A : Matrix (Fin r) (Fin r) ℚ) :
    bestCol A = (List.finRange r).foldl (bestStep A) none := rfl

/-- **The fold invariant** for `bestStep`'s accumulator: nonzero-ness is preserved, and every
processed nonzero column's ray quotient is `≤` the final accumulator's (given the initial
accumulator is itself nonzero-respecting). -/
theorem bestStep_fold_spec {r : ℕ} (A : Matrix (Fin r) (Fin r) ℚ) :
    ∀ (l : List (Fin r)) (acc0 : Option (Fin r)),
      (∀ k, acc0 = some k → colOf A k ⬝ᵥ colOf A k ≠ 0) →
      (∀ k, l.foldl (bestStep A) acc0 = some k → colOf A k ⬝ᵥ colOf A k ≠ 0) ∧
      (∀ j ∈ l, colOf A j ⬝ᵥ colOf A j ≠ 0 →
        ∃ k, l.foldl (bestStep A) acc0 = some k ∧ rayQ A (colOf A j) ≤ rayQ A (colOf A k)) ∧
      (∀ k0, acc0 = some k0 →
        ∃ k, l.foldl (bestStep A) acc0 = some k ∧ rayQ A (colOf A k0) ≤ rayQ A (colOf A k))
  | [], acc0, hInv => by
      refine ⟨hInv, fun j hj => absurd hj (List.not_mem_nil), fun k0 hk0 => ⟨k0, ?_, le_refl _⟩⟩
      simp [hk0]
  | j :: l', acc0, hInv => by
      have hInv1 : ∀ k, bestStep A acc0 j = some k → colOf A k ⬝ᵥ colOf A k ≠ 0 := by
        intro k hk
        rcases acc0 with _ | k0
        · simp only [bestStep] at hk
          by_cases hz : colOf A j ⬝ᵥ colOf A j = 0
          · rw [if_pos hz] at hk; cases hk
          · rw [if_neg hz] at hk; cases hk; exact hz
        · simp only [bestStep] at hk
          by_cases hz : colOf A j ⬝ᵥ colOf A j = 0
          · rw [if_pos hz] at hk; exact hInv k hk
          · rw [if_neg hz] at hk
            by_cases hlt : rayQ A (colOf A k0) < rayQ A (colOf A j)
            · rw [if_pos hlt] at hk; cases hk; exact hz
            · rw [if_neg hlt] at hk; cases hk; exact hInv k rfl
      obtain ⟨F1, F2, F3⟩ := bestStep_fold_spec A l' (bestStep A acc0 j) hInv1
      rw [List.foldl_cons]
      refine ⟨F1, ?_, ?_⟩
      · intro j' hj' hnz
        rw [List.mem_cons] at hj'
        rcases hj' with hjj | hj'
        · rw [hjj] at hnz ⊢
          have hcol : ∃ k1, bestStep A acc0 j = some k1 ∧
              rayQ A (colOf A j) ≤ rayQ A (colOf A k1) := by
            rcases acc0 with _ | k0
            · refine ⟨j, ?_, le_refl _⟩
              simp only [bestStep]; rw [if_neg hnz]
            · by_cases hlt : rayQ A (colOf A k0) < rayQ A (colOf A j)
              · refine ⟨j, ?_, le_refl _⟩
                simp only [bestStep]; rw [if_neg hnz, if_pos hlt]
              · refine ⟨k0, ?_, not_lt.mp hlt⟩
                simp only [bestStep]; rw [if_neg hnz, if_neg hlt]
          obtain ⟨k1, hk1, hle1⟩ := hcol
          obtain ⟨k, hk, hle2⟩ := F3 k1 hk1
          exact ⟨k, hk, hle1.trans hle2⟩
        · exact F2 j' hj' hnz
      · intro k0 hk0
        subst hk0
        by_cases hz : colOf A j ⬝ᵥ colOf A j = 0
        · refine F3 k0 ?_
          simp only [bestStep]; rw [if_pos hz]
        · by_cases hlt : rayQ A (colOf A k0) < rayQ A (colOf A j)
          · obtain ⟨k, hk, hle⟩ := F3 j (by simp only [bestStep]; rw [if_neg hz, if_pos hlt])
            exact ⟨k, hk, hlt.le.trans hle⟩
          · refine F3 k0 ?_
            simp only [bestStep]; rw [if_neg hz, if_neg hlt]

/-- **`bestCol` is Rayleigh-maximal**: if `bestCol A = some k'`, then every nonzero column's ray
quotient is `≤ rayQ A (colOf A k')` (relating `exists_good_col`'s witness to `bestCol`'s own
choice, per the node hint). -/
theorem bestCol_ge {r : ℕ} (A : Matrix (Fin r) (Fin r) ℚ) (k k' : Fin r)
    (hnz : colOf A k ⬝ᵥ colOf A k ≠ 0) (hk' : bestCol A = some k') :
    rayQ A (colOf A k) ≤ rayQ A (colOf A k') := by
  rw [bestCol_eq_foldl] at hk'
  obtain ⟨_, F2, _⟩ := bestStep_fold_spec A (List.finRange r) none (fun k h => by simp at h)
  obtain ⟨k'', hk'', hle⟩ := F2 k (List.mem_finRange k) hnz
  rw [hk'] at hk''
  cases hk''
  exact hle

/-- **`bestCol` is `none` only when every column is zero**: so if some column is nonzero,
`bestCol A` is `some`, and (by `bestCol_ge`) that column's ray quotient dominates. -/
theorem bestCol_some_of_nz {r : ℕ} (A : Matrix (Fin r) (Fin r) ℚ) (k : Fin r)
    (hnz : colOf A k ⬝ᵥ colOf A k ≠ 0) : ∃ k', bestCol A = some k' := by
  rw [bestCol_eq_foldl]
  obtain ⟨F1, F2, _⟩ := bestStep_fold_spec A (List.finRange r) none (fun k h => by simp at h)
  obtain ⟨k', hk', _⟩ := F2 k (List.mem_finRange k) hnz
  exact ⟨k', hk'⟩

/-! ## Real-valued Euclidean norm machinery (compress.md §4.4 Step 3) -/

/-- The real Euclidean norm of a rational vector, `√(x ⬝ x)`. -/
noncomputable def rnorm {r : ℕ} (x : Fin r → ℚ) : ℝ := Real.sqrt ((x ⬝ᵥ x : ℚ) : ℝ)

theorem rnorm_nonneg {r : ℕ} (x : Fin r → ℚ) : 0 ≤ rnorm x := Real.sqrt_nonneg _

theorem rnorm_sq {r : ℕ} (x : Fin r → ℚ) : rnorm x ^ 2 = ((x ⬝ᵥ x : ℚ) : ℝ) :=
  Real.sq_sqrt (by exact_mod_cast dot_self_nonneg x)

theorem rnorm_neg {r : ℕ} (x : Fin r → ℚ) : rnorm (-x) = rnorm x := by
  unfold rnorm
  congr 1
  push_cast [dotProduct]
  simp

/-- Discrete Cauchy–Schwarz for the dot product, real-cast (Lemma A with `A = 1`). -/
theorem abs_dotProduct_le_rnorm_mul {r : ℕ} (x y : Fin r → ℚ) :
    |((x ⬝ᵥ y : ℚ) : ℝ)| ≤ rnorm x * rnorm y := by
  have hsym1 : ∀ i j : Fin r,
      (1 : Matrix (Fin r) (Fin r) ℚ) i j = (1 : Matrix (Fin r) (Fin r) ℚ) j i := by
    intro i j
    by_cases h : i = j
    · subst h; rfl
    · simp [h, Ne.symm h]
  have hpsd1 : ∀ z : Fin r → ℚ, 0 ≤ z ⬝ᵥ ((1 : Matrix (Fin r) (Fin r) ℚ) *ᵥ z) := by
    intro z; rw [Matrix.one_mulVec]; exact dot_self_nonneg z
  have hcs := csPSD hsym1 hpsd1 x y
  simp only [Matrix.one_mulVec] at hcs
  have hcsR : ((x ⬝ᵥ y : ℚ) : ℝ) ^ 2 ≤ ((x ⬝ᵥ x : ℚ) : ℝ) * ((y ⬝ᵥ y : ℚ) : ℝ) := by
    exact_mod_cast hcs
  have hprod_nonneg : 0 ≤ rnorm x * rnorm y := mul_nonneg (rnorm_nonneg x) (rnorm_nonneg y)
  have hsq : |((x ⬝ᵥ y : ℚ) : ℝ)| ^ 2 ≤ (rnorm x * rnorm y) ^ 2 := by
    rw [sq_abs, mul_pow, rnorm_sq, rnorm_sq]; exact hcsR
  calc |((x ⬝ᵥ y : ℚ) : ℝ)| = Real.sqrt (|((x ⬝ᵥ y : ℚ) : ℝ)| ^ 2) :=
        (Real.sqrt_sq (abs_nonneg _)).symm
    _ ≤ Real.sqrt ((rnorm x * rnorm y) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = rnorm x * rnorm y := Real.sqrt_sq hprod_nonneg

/-- Triangle inequality for `rnorm`. -/
theorem rnorm_add_le {r : ℕ} (x y : Fin r → ℚ) : rnorm (x + y) ≤ rnorm x + rnorm y := by
  have hdot : ((x + y) ⬝ᵥ (x + y) : ℚ) = x ⬝ᵥ x + 2 * (x ⬝ᵥ y) + y ⬝ᵥ y := by
    simp only [dotProduct_add, add_dotProduct]
    rw [dotProduct_comm y x]; ring
  have hle : ((x ⬝ᵥ y : ℚ) : ℝ) ≤ rnorm x * rnorm y :=
    le_trans (le_abs_self _) (abs_dotProduct_le_rnorm_mul x y)
  have hsq : rnorm (x + y) ^ 2 ≤ (rnorm x + rnorm y) ^ 2 := by
    rw [rnorm_sq, hdot]
    push_cast
    nlinarith [rnorm_sq x, rnorm_sq y, hle]
  have h1 := rnorm_nonneg (x + y)
  have h2 : 0 ≤ rnorm x + rnorm y := add_nonneg (rnorm_nonneg x) (rnorm_nonneg y)
  calc rnorm (x + y) = Real.sqrt (rnorm (x + y) ^ 2) := (Real.sqrt_sq h1).symm
    _ ≤ Real.sqrt ((rnorm x + rnorm y) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = rnorm x + rnorm y := Real.sqrt_sq h2

theorem rnorm_sub_le {r : ℕ} (x y : Fin r → ℚ) : rnorm (x - y) ≤ rnorm x + rnorm y := by
  rw [sub_eq_add_neg, ← rnorm_neg y]
  exact rnorm_add_le x (-y)

/-- Cauchy–Schwarz for `|x_i| · √(A i i)` against `rnorm x` and `√(trace A)` (for PSD `A`). -/
theorem sum_abs_mul_sqrt_diag_le {r : ℕ} (x : Fin r → ℚ) {A : Matrix (Fin r) (Fin r) ℚ}
    (hpsd : ∀ z : Fin r → ℚ, 0 ≤ z ⬝ᵥ (A *ᵥ z)) :
    ∑ i, |((x i : ℚ) : ℝ)| * Real.sqrt (A i i) ≤ rnorm x * Real.sqrt ((trace A : ℚ) : ℝ) := by
  have hApos : ∀ k, 0 ≤ A k k := trace_diag_nonneg hpsd
  have htrpos : 0 ≤ trace A := trace_nonneg hpsd
  have hcs : (∑ i, |((x i : ℚ) : ℝ)| * Real.sqrt (A i i)) ^ 2 ≤
      (∑ i, |((x i : ℚ) : ℝ)| ^ 2) * (∑ i, (Real.sqrt (A i i)) ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
  have e1 : ∑ i, |((x i : ℚ) : ℝ)| ^ 2 = ((x ⬝ᵥ x : ℚ) : ℝ) := by
    have hxx : (x ⬝ᵥ x : ℚ) = ∑ i, x i * x i := rfl
    rw [hxx]
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [sq_abs]; ring
  have e2 : ∑ i, (Real.sqrt (A i i)) ^ 2 = ((trace A : ℚ) : ℝ) := by
    have htraceA : (trace A : ℚ) = ∑ i, A i i := rfl
    rw [htraceA]
    push_cast
    exact Finset.sum_congr rfl fun i _ => Real.sq_sqrt (by exact_mod_cast hApos i)
  rw [e1, e2, ← rnorm_sq x] at hcs
  have hLHSnonneg : 0 ≤ ∑ i, |((x i : ℚ) : ℝ)| * Real.sqrt (A i i) :=
    Finset.sum_nonneg fun i _ => mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)
  have hRHSnonneg : 0 ≤ rnorm x * Real.sqrt ((trace A : ℚ) : ℝ) :=
    mul_nonneg (rnorm_nonneg x) (Real.sqrt_nonneg _)
  have hsq2 : (∑ i, |((x i : ℚ) : ℝ)| * Real.sqrt (A i i)) ^ 2 ≤
      (rnorm x * Real.sqrt ((trace A : ℚ) : ℝ)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by exact_mod_cast htrpos : (0:ℝ) ≤ ((trace A : ℚ) : ℝ))]
    exact hcs
  calc ∑ i, |((x i : ℚ) : ℝ)| * Real.sqrt (A i i)
      = Real.sqrt ((∑ i, |((x i : ℚ) : ℝ)| * Real.sqrt (A i i)) ^ 2) :=
        (Real.sqrt_sq hLHSnonneg).symm
    _ ≤ Real.sqrt ((rnorm x * Real.sqrt ((trace A : ℚ) : ℝ)) ^ 2) := Real.sqrt_le_sqrt hsq2
    _ = rnorm x * Real.sqrt ((trace A : ℚ) : ℝ) := Real.sqrt_sq hRHSnonneg

/-- **Lemma F** (compress.md §4.4): for symmetric PSD `A`, `|xᵀAy| ≤ tr(A)·‖x‖·‖y‖`. -/
theorem abs_bilinear_le_trace {r : ℕ} {A : Matrix (Fin r) (Fin r) ℚ} (hsym : ∀ i j, A i j = A j i)
    (hpsd : ∀ z : Fin r → ℚ, 0 ≤ z ⬝ᵥ (A *ᵥ z)) (x y : Fin r → ℚ) :
    |((x ⬝ᵥ (A *ᵥ y) : ℚ) : ℝ)| ≤ ((trace A : ℚ) : ℝ) * rnorm x * rnorm y := by
  have hApos : ∀ k, 0 ≤ A k k := trace_diag_nonneg hpsd
  have htrpos : 0 ≤ trace A := trace_nonneg hpsd
  have hAij : ∀ i j : Fin r, |((A i j : ℚ) : ℝ)| ≤ Real.sqrt (A i i) * Real.sqrt (A j j) := by
    intro i j
    have hcs := csPSD hsym hpsd (Pi.single i 1) (Pi.single j 1)
    rw [dot_single_mulVec A i, dot_single_mulVec A j] at hcs
    have e2 : (Pi.single i (1 : ℚ)) ⬝ᵥ (A *ᵥ Pi.single j 1) = A i j := by
      simp [Matrix.mulVec, dotProduct, Pi.single_apply, mul_comm]
    rw [e2] at hcs
    have hcsR : ((A i j : ℚ) : ℝ) ^ 2 ≤ (A i i : ℝ) * (A j j : ℝ) := by exact_mod_cast hcs
    have hprod_nonneg : 0 ≤ Real.sqrt (A i i) * Real.sqrt (A j j) :=
      mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    have hsq : |((A i j : ℚ) : ℝ)| ^ 2 ≤ (Real.sqrt (A i i) * Real.sqrt (A j j)) ^ 2 := by
      rw [sq_abs, mul_pow, Real.sq_sqrt (by exact_mod_cast hApos i : (0:ℝ) ≤ ((A i i : ℚ):ℝ)),
        Real.sq_sqrt (by exact_mod_cast hApos j : (0:ℝ) ≤ ((A j j : ℚ):ℝ))]
      exact hcsR
    calc |((A i j : ℚ) : ℝ)| = Real.sqrt (|((A i j : ℚ) : ℝ)| ^ 2) :=
          (Real.sqrt_sq (abs_nonneg _)).symm
      _ ≤ Real.sqrt ((Real.sqrt (A i i) * Real.sqrt (A j j)) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = Real.sqrt (A i i) * Real.sqrt (A j j) := Real.sqrt_sq hprod_nonneg
  have hxAy : ((x ⬝ᵥ (A *ᵥ y) : ℚ) : ℝ) =
      ∑ i, ∑ j, ((x i : ℚ) : ℝ) * ((A i j : ℚ) : ℝ) * ((y j : ℚ) : ℝ) := by
    have hstep : (x ⬝ᵥ (A *ᵥ y) : ℚ) = ∑ i, ∑ j, x i * A i j * y j := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]
    rw [hstep]
    push_cast
    rfl
  rw [hxAy]
  have habs : |∑ i, ∑ j, ((x i : ℚ) : ℝ) * ((A i j : ℚ) : ℝ) * ((y j : ℚ) : ℝ)| ≤
      ∑ i, ∑ j, |((x i : ℚ) : ℝ)| * (Real.sqrt (A i i) * Real.sqrt (A j j)) * |((y j : ℚ) : ℝ)| := by
    calc |∑ i, ∑ j, ((x i : ℚ) : ℝ) * ((A i j : ℚ) : ℝ) * ((y j : ℚ) : ℝ)|
        ≤ ∑ i, |∑ j, ((x i : ℚ) : ℝ) * ((A i j : ℚ) : ℝ) * ((y j : ℚ) : ℝ)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, ∑ j, |((x i : ℚ) : ℝ) * ((A i j : ℚ) : ℝ) * ((y j : ℚ) : ℝ)| :=
          Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i, ∑ j, |((x i : ℚ) : ℝ)| * |((A i j : ℚ) : ℝ)| * |((y j : ℚ) : ℝ)| :=
          Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
            rw [abs_mul, abs_mul]
      _ ≤ ∑ i, ∑ j, |((x i : ℚ) : ℝ)| * (Real.sqrt (A i i) * Real.sqrt (A j j)) *
            |((y j : ℚ) : ℝ)| := by
          refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
          have h1 : 0 ≤ |((x i : ℚ) : ℝ)| := abs_nonneg _
          have h2 : 0 ≤ |((y j : ℚ) : ℝ)| := abs_nonneg _
          have h3 := hAij i j
          have h4 : |((x i : ℚ) : ℝ)| * |((A i j : ℚ) : ℝ)| ≤
              |((x i : ℚ) : ℝ)| * (Real.sqrt (A i i) * Real.sqrt (A j j)) :=
            mul_le_mul_of_nonneg_left h3 h1
          calc |((x i : ℚ) : ℝ)| * |((A i j : ℚ) : ℝ)| * |((y j : ℚ) : ℝ)|
              ≤ (|((x i : ℚ) : ℝ)| * (Real.sqrt (A i i) * Real.sqrt (A j j))) *
                  |((y j : ℚ) : ℝ)| := mul_le_mul_of_nonneg_right h4 h2
            _ = |((x i : ℚ) : ℝ)| * (Real.sqrt (A i i) * Real.sqrt (A j j)) *
                  |((y j : ℚ) : ℝ)| := by ring
  have hfactor :
      ∑ i, ∑ j, |((x i : ℚ) : ℝ)| * (Real.sqrt (A i i) * Real.sqrt (A j j)) * |((y j : ℚ) : ℝ)| =
        (∑ i, |((x i : ℚ) : ℝ)| * Real.sqrt (A i i)) *
          (∑ j, Real.sqrt (A j j) * |((y j : ℚ) : ℝ)|) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hsum1 : ∑ i, |((x i : ℚ) : ℝ)| * Real.sqrt (A i i) ≤
      rnorm x * Real.sqrt ((trace A : ℚ) : ℝ) := sum_abs_mul_sqrt_diag_le x hpsd
  have hsum2 : ∑ j, Real.sqrt (A j j) * |((y j : ℚ) : ℝ)| ≤
      rnorm y * Real.sqrt ((trace A : ℚ) : ℝ) := by
    have h := sum_abs_mul_sqrt_diag_le y hpsd
    calc ∑ j, Real.sqrt (A j j) * |((y j : ℚ) : ℝ)|
        = ∑ j, |((y j : ℚ) : ℝ)| * Real.sqrt (A j j) := Finset.sum_congr rfl fun j _ => by ring
      _ ≤ rnorm y * Real.sqrt ((trace A : ℚ) : ℝ) := h
  have hs2nn : 0 ≤ ∑ j, Real.sqrt (A j j) * |((y j : ℚ) : ℝ)| :=
    Finset.sum_nonneg fun j _ => mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _)
  have hprod :
      (∑ i, |((x i : ℚ) : ℝ)| * Real.sqrt (A i i)) *
          (∑ j, Real.sqrt (A j j) * |((y j : ℚ) : ℝ)|) ≤
        (rnorm x * Real.sqrt ((trace A : ℚ) : ℝ)) * (rnorm y * Real.sqrt ((trace A : ℚ) : ℝ)) :=
    mul_le_mul hsum1 hsum2 hs2nn (mul_nonneg (rnorm_nonneg x) (Real.sqrt_nonneg _))
  have hsqsq : Real.sqrt ((trace A : ℚ) : ℝ) * Real.sqrt ((trace A : ℚ) : ℝ) =
      ((trace A : ℚ) : ℝ) := Real.mul_self_sqrt (by exact_mod_cast htrpos)
  have hfinal :
      (rnorm x * Real.sqrt ((trace A : ℚ) : ℝ)) * (rnorm y * Real.sqrt ((trace A : ℚ) : ℝ)) =
        ((trace A : ℚ) : ℝ) * rnorm x * rnorm y := by
    rw [show (rnorm x * Real.sqrt ((trace A : ℚ) : ℝ)) * (rnorm y * Real.sqrt ((trace A : ℚ) : ℝ))
        = rnorm x * rnorm y * (Real.sqrt ((trace A : ℚ) : ℝ) * Real.sqrt ((trace A : ℚ) : ℝ))
        from by ring, hsqsq]
    ring
  calc |∑ i, ∑ j, ((x i : ℚ) : ℝ) * ((A i j : ℚ) : ℝ) * ((y j : ℚ) : ℝ)|
      ≤ ∑ i, ∑ j, |((x i : ℚ) : ℝ)| * (Real.sqrt (A i i) * Real.sqrt (A j j)) *
          |((y j : ℚ) : ℝ)| := habs
    _ = (∑ i, |((x i : ℚ) : ℝ)| * Real.sqrt (A i i)) *
          (∑ j, Real.sqrt (A j j) * |((y j : ℚ) : ℝ)|) := hfactor
    _ ≤ (rnorm x * Real.sqrt ((trace A : ℚ) : ℝ)) * (rnorm y * Real.sqrt ((trace A : ℚ) : ℝ)) :=
          hprod
    _ = ((trace A : ℚ) : ℝ) * rnorm x * rnorm y := hfinal

/-! ## `supNorm` is attained, and `gridRound`'s entrywise error is `≤ 1/N` -/

theorem supNorm_fold_eq {r : ℕ} (c : Fin r → ℚ) :
    ∀ (l : List (Fin r)) (a : ℚ), l.foldl (fun m i => max m |c i|) a = a ∨
      ∃ i ∈ l, l.foldl (fun m i => max m |c i|) a = |c i|
  | [], _ => Or.inl rfl
  | i₁ :: l, a => by
      rw [List.foldl_cons]
      rcases supNorm_fold_eq c l (max a |c i₁|) with h | ⟨i, hi, h⟩
      · rcases le_total a |c i₁| with hle | hle
        · right; exact ⟨i₁, List.mem_cons_self, by rw [h, max_eq_right hle]⟩
        · left; rw [h, max_eq_left hle]
      · right; exact ⟨i, List.mem_cons_of_mem _ hi, h⟩

theorem supNorm_attained {r : ℕ} (c : Fin r → ℚ) (h0 : supNorm c ≠ 0) :
    ∃ i, |c i| = supNorm c := by
  rcases supNorm_fold_eq c (List.finRange r) 0 with h | ⟨i, _, h⟩
  · exact absurd h h0
  · exact ⟨i, h.symm⟩

theorem supNorm_nonneg {r : ℕ} (c : Fin r → ℚ) : 0 ≤ supNorm c :=
  (supNorm_fold_ge c (List.finRange r) 0).1

/-- The scaled column has every entry in `[−1, 1]`. -/
theorem abs_scaled_le_one {r : ℕ} (c : Fin r → ℚ) (i : Fin r) :
    |((supNorm c)⁻¹ • c) i| ≤ 1 := by
  simp only [Pi.smul_apply, smul_eq_mul, abs_mul]
  rcases eq_or_lt_of_le (abs_nonneg (c i)) with h0 | h0
  · rw [← h0, mul_zero]; norm_num
  · have hs : 0 < supNorm c := h0.trans_le (abs_le_supNorm c i)
    rw [abs_inv, abs_of_pos hs, inv_mul_le_iff₀ hs, mul_one]
    exact abs_le_supNorm c i

/-- The scaled column's Euclidean norm is `≥ 1` (it has an entry of absolute value exactly `1`). -/
theorem supNorm_ne_zero_of_ne_zero {r : ℕ} (c : Fin r → ℚ) (hc : c ⬝ᵥ c ≠ 0) : supNorm c ≠ 0 := by
  intro h
  apply hc
  have hc0 : c = 0 := by
    funext i
    have hle := abs_le_supNorm c i
    rw [h] at hle
    exact abs_eq_zero.1 (le_antisymm hle (abs_nonneg _))
  rw [hc0]; simp

theorem one_le_rnorm_scaled {r : ℕ} (c : Fin r → ℚ) (hc : c ⬝ᵥ c ≠ 0) :
    1 ≤ rnorm ((supNorm c)⁻¹ • c) := by
  have hs0 : supNorm c ≠ 0 := supNorm_ne_zero_of_ne_zero c hc
  have hs : 0 < supNorm c := lt_of_le_of_ne (supNorm_nonneg c) (Ne.symm hs0)
  obtain ⟨i0, hi0⟩ := supNorm_attained c hs0
  have hxi0 : |((supNorm c)⁻¹ • c) i0| = 1 := by
    simp only [Pi.smul_apply, smul_eq_mul, abs_mul, abs_inv, abs_of_pos hs]
    rw [hi0, inv_mul_cancel₀ hs.ne']
  have hterm : (((supNorm c)⁻¹ • c) i0) ^ 2 = 1 := by
    rw [← sq_abs, hxi0]; norm_num
  have hdot_ge : (((supNorm c)⁻¹ • c) i0) ^ 2 ≤ ((supNorm c)⁻¹ • c) ⬝ᵥ ((supNorm c)⁻¹ • c) := by
    rw [sq]
    exact Finset.single_le_sum (fun j _ => mul_self_nonneg _) (Finset.mem_univ i0)
  rw [hterm] at hdot_ge
  have hcast : (1:ℝ) ≤ ((((supNorm c)⁻¹ • c) ⬝ᵥ ((supNorm c)⁻¹ • c) : ℚ)) := by exact_mod_cast hdot_ge
  unfold rnorm
  calc (1:ℝ) = Real.sqrt 1 := (Real.sqrt_one).symm
    _ ≤ Real.sqrt _ := Real.sqrt_le_sqrt (by exact_mod_cast hcast)

/-- The grid-rounding error is entrywise `≤ 1/N`. -/
theorem abs_gridRound_sub_le {r : ℕ} (N : ℕ) (hN : 0 < N) (z : Fin r → ℚ) (i : Fin r) :
    |gridRound N z i - z i| ≤ (N : ℚ)⁻¹ := by
  unfold gridRound
  have hN' : (0 : ℚ) < N := by exact_mod_cast hN
  have h1 : (⌊(N : ℚ) * z i⌋ : ℚ) ≤ (N : ℚ) * z i := Int.floor_le _
  have h2 : (N : ℚ) * z i < (⌊(N : ℚ) * z i⌋ : ℚ) + 1 := Int.lt_floor_add_one _
  have hub : (⌊(N : ℚ) * z i⌋ : ℚ) / (N : ℚ) ≤ z i := by
    rw [div_le_iff₀ hN']; linarith [h1]
  have heq : (⌊(N : ℚ) * z i⌋ : ℚ) / (N : ℚ) + (N : ℚ)⁻¹
      = ((⌊(N : ℚ) * z i⌋ : ℚ) + 1) / (N : ℚ) := by
    rw [add_div, inv_eq_one_div]
  have hlb : z i ≤ (⌊(N : ℚ) * z i⌋ : ℚ) / (N : ℚ) + (N : ℚ)⁻¹ := by
    rw [heq, le_div_iff₀ hN']
    linarith [h2]
  rw [abs_le]
  exact ⟨by linarith [hlb], by linarith [hub]⟩

/-- `√r ≤ r + 1` (as reals), used to compare `τ = √r/N` against the rational step-size bounds. -/
theorem sqrt_nat_le_add_one (r : ℕ) : Real.sqrt (r : ℝ) ≤ (r : ℝ) + 1 := by
  rw [show ((r : ℝ) + 1) = Real.sqrt (((r : ℝ) + 1) ^ 2) from (Real.sqrt_sq (by positivity)).symm]
  apply Real.sqrt_le_sqrt
  nlinarith [Nat.cast_nonneg (α := ℝ) r]

/-- **`Qb = b`, `C'b=Ab`**: for symmetric `Q` and `b` fixed by `Q`, `b ⬝ (QCQ *ᵥ b) = b ⬝ (C *ᵥ b)`. -/
theorem dotProduct_mul_mul_eq_of_fixed {r : ℕ} {Q C : Matrix (Fin r) (Fin r) ℚ}
    (hQs : ∀ i j, Q i j = Q j i) {b : Fin r → ℚ} (hQb : Q *ᵥ b = b) :
    b ⬝ᵥ ((Q * C * Q) *ᵥ b) = b ⬝ᵥ (C *ᵥ b) := by
  have hQt : Qᵀ = Q := by ext i j; exact hQs j i
  have e1 : (Q * C * Q) *ᵥ b = Q *ᵥ (C *ᵥ (Q *ᵥ b)) := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  rw [e1, hQb, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hQt, hQb]

/-- `rayQ` is invariant under scaling by a nonzero rational. -/
theorem rayQ_smul {r : ℕ} (A : Matrix (Fin r) (Fin r) ℚ) (c : Fin r → ℚ) {t : ℚ} (ht : t ≠ 0) :
    rayQ A (t • c) = rayQ A c := by
  unfold rayQ
  have hn : (t • c) ⬝ᵥ (A *ᵥ (t • c)) = t ^ 2 * (c ⬝ᵥ (A *ᵥ c)) := by
    rw [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]; ring
  have hd : (t • c) ⬝ᵥ (t • c) = t ^ 2 * (c ⬝ᵥ c) := by
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]; ring
  rw [hn, hd]
  exact mul_div_mul_left _ _ (pow_ne_zero 2 ht)

/-- **The real-arithmetic core of compress.md §4.4 Step 3**: given the Rayleigh quotient of `x`
exceeds `θ/T₀`, `‖x‖ ≥ 1`, and the rounding-error size `τ` is within the stated bounds, the
rounded-and-reprojected vector's numerator/denominator pair satisfies the `2T₀`-cleared form of
`ρ(b) ≥ θ/(2T₀)`. Pure real arithmetic; isolated so the matrix bookkeeping around it stays simple. -/
theorem selStep_decrease_core {X τ T0 θ : ℝ} (hX : 1 ≤ X) (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1 / 8)
    (hτ2 : τ ≤ θ / (8 * T0 ^ 2)) (hT0 : 0 < T0) (hθ : 0 < θ) :
    (θ / T0 * X ^ 2 - 2 * T0 * X * τ) * (2 * T0) ≥ θ * (X + τ) ^ 2 := by
  have h1 : 4 * T0 ^ 2 * X * τ ≤ (θ / 2) * X := by
    have hstep : 8 * T0 ^ 2 * τ ≤ θ := by
      have h := mul_le_mul_of_nonneg_left hτ2 (by positivity : (0:ℝ) ≤ 8 * T0 ^ 2)
      rwa [mul_div_cancel₀ _ (by positivity : (8 * (T0:ℝ) ^ 2 : ℝ) ≠ 0)] at h
    have hX0 : 0 ≤ X := le_trans zero_le_one hX
    nlinarith [mul_le_mul_of_nonneg_right hstep hX0]
  have h2 : 2 * θ * X * τ ≤ (θ / 4) * X := by
    have hX0 : 0 ≤ X := le_trans zero_le_one hX
    have hθX0 : 0 ≤ θ * X := mul_nonneg hθ.le hX0
    nlinarith [mul_le_mul_of_nonneg_left hτ1 hθX0]
  have h3 : θ * τ ^ 2 ≤ θ / 64 := by
    have hτsq : τ ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := by nlinarith [hτ1, hτ0]
    nlinarith [mul_le_mul_of_nonneg_left hτsq hθ.le]
  have h4 : X ≤ X ^ 2 := by
    nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ X) (by linarith : (0:ℝ) ≤ X - 1)]
  have hX2ge1 : 1 ≤ X ^ 2 := by
    nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ X - 1) (by linarith : (0:ℝ) ≤ X + 1)]
  have h5 : θ / 64 ≤ (θ / 4) * X ^ 2 := by
    have hθX2 : 0 ≤ θ * X ^ 2 := mul_nonneg hθ.le (by positivity)
    nlinarith [mul_le_mul_of_nonneg_left hX2ge1 hθ.le, hθX2]
  have hT0ne : T0 ≠ 0 := hT0.ne'
  have hexpand1 : (θ / T0 * X ^ 2 - 2 * T0 * X * τ) * (2 * T0) = 2 * θ * X ^ 2 - 4 * T0 ^ 2 * X * τ := by
    field_simp
    ring
  rw [hexpand1]
  nlinarith [h1, h2, h3, h4, h5, hθ.le, mul_le_mul_of_nonneg_left h4 (by linarith : (0:ℝ) ≤ 3 * θ / 4)]

/-! ## `selStep_decrease`: the quantitative one-step bound (NOT YET PROVED)

This bundles compress.md §4.4 Steps 2–3: it must show `selStep` does **not** return `none` when
`trSq (matA (Q*C*Q)) > θ` — ruling out both `bestCol = none` (using `exists_good_col` above
together with `bestCol`'s own Rayleigh-maximality, not yet related to it) and `b = 0` after
rounding — and that the resulting `b`'s ray quotient w.r.t. `C` is `≥ θ/(2 T₀)`.  The second half
needs an excursion through real square roots (`‖·‖`, not just `⬝ᵥ`), per compress.md §4.4 Step 3
("`‖e‖ ≤ ‖x̃ − x‖ ≤ √r/N`"), which is the risk flagged in the node hint.  Left as the single gap
of this file; everything downstream (`key_induction`, `selHS_spec`) is complete modulo it. -/
theorem selStep_decrease {r : ℕ} (C : Matrix (Fin r) (Fin r) ℚ) (hsym : ∀ i j, C i j = C j i)
    (hpsd : ∀ x : Fin r → ℚ, 0 ≤ x ⬝ᵥ (C *ᵥ x)) (T₀ θ : ℚ) (hT : 0 < T₀) (hθ : 0 < θ) (N : ℕ)
    (hN1 : 8 * ((r : ℚ) + 1) ≤ N) (hN2 : 8 * T₀ ^ 2 * ((r : ℚ) + 1) ≤ θ * N)
    {Q : Matrix (Fin r) (Fin r) ℚ} {bs : List (Fin r → ℚ)} (hI : SelInv Q bs)
    (htrQC : trace (Q * C) ≤ T₀) (hgt : θ < trSq (matA (Q * C * Q))) :
    ∃ b, selStep C θ N Q = some b ∧
      trace (matA (projRankOne Q b) * C) ≤ trace (Q * C) - θ / (2 * T₀) := by
  obtain ⟨hQs, hQQ⟩ := selInv_symm_idem hI
  rw [matA_eq] at hgt
  have hAsym := symm_mul_mul hQs hsym
  have hApsd := psd_mul_mul hQs hpsd
  have htrA : trace (Q * C * Q) ≤ T₀ := by
    rw [trace_mul_mul_eq_of_idem hQQ]; exact htrQC
  obtain ⟨k, hnzk, hrayk⟩ := exists_good_col hAsym hApsd hθ hT htrA hgt
  obtain ⟨k', hbest⟩ := bestCol_some_of_nz (Q * C * Q) k hnzk
  have hraykk' := bestCol_ge (Q * C * Q) k k' hnzk hbest
  have hray : θ / T₀ < rayQ (Q * C * Q) (colOf (Q * C * Q) k') := lt_of_lt_of_le hrayk hraykk'
  have hnzk' := bestCol_ne hbest
  set c : Fin r → ℚ := colOf (Q * C * Q) k' with hcdef
  set x : Fin r → ℚ := (supNorm c)⁻¹ • c with hxdef
  have hQA : Q * (Q * C * Q) = Q * C * Q := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hQQ]
  have hQAv : ∀ v : Fin r → ℚ, Q *ᵥ ((Q * C * Q) *ᵥ v) = (Q * C * Q) *ᵥ v := by
    intro v; rw [Matrix.mulVec_mulVec, hQA]
  have hQcolOf : Q *ᵥ c = c := by
    rw [hcdef, colOf_eq_mulVec_single]; exact hQAv _
  have hQx : Q *ᵥ x = x := by rw [hxdef, Matrix.mulVec_smul, hQcolOf]
  set e : Fin r → ℚ := gridRound N x - x with hedef
  set b : Fin r → ℚ := Q *ᵥ gridRound N x with hbdef
  have hb_eq2 : b = x + Q *ᵥ e := by
    rw [hbdef, show gridRound N x = x + e from by rw [hedef]; abel, Matrix.mulVec_add, hQx]
  have hQt : Qᵀ = Q := by ext i j; exact hQs j i
  have hQeQe_eq : (Q *ᵥ e) ⬝ᵥ (Q *ᵥ e) = e ⬝ᵥ (Q *ᵥ e) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hQt, Matrix.mulVec_mulVec, hQQ,
      dotProduct_comm]
  have hQeQe : (Q *ᵥ e) ⬝ᵥ (Q *ᵥ e) ≤ e ⬝ᵥ e := by
    rw [hQeQe_eq]; exact dot_mulVec_le_self_of_idem hQs hQQ e
  have hXge1 : 1 ≤ rnorm x := by rw [hxdef]; exact one_le_rnorm_scaled c hnzk'
  have hNpos : 0 < N := by
    rcases Nat.eq_zero_or_pos N with h0 | h0
    · exfalso; rw [h0] at hN1; push_cast at hN1
      nlinarith [Nat.cast_nonneg (α := ℚ) r, hN1]
    · exact h0
  have heentry : ∀ i, |e i| ≤ (N : ℚ)⁻¹ := by
    intro i; rw [hedef]; exact abs_gridRound_sub_le N hNpos x i
  have heesq : (e ⬝ᵥ e : ℚ) ≤ (r : ℚ) * ((N : ℚ)⁻¹) ^ 2 := by
    have hbound : ∀ i, e i * e i ≤ ((N : ℚ)⁻¹) ^ 2 := by
      intro i
      have h1 : (e i) ^ 2 ≤ ((N : ℚ)⁻¹) ^ 2 := by
        rw [← sq_abs (e i)]
        exact pow_le_pow_left₀ (abs_nonneg _) (heentry i) 2
      rwa [pow_two] at h1
    show ∑ i, e i * e i ≤ (r : ℚ) * ((N : ℚ)⁻¹) ^ 2
    calc ∑ i, e i * e i ≤ ∑ _i : Fin r, ((N : ℚ)⁻¹) ^ 2 := Finset.sum_le_sum fun i _ => hbound i
      _ = (r : ℚ) * ((N : ℚ)⁻¹) ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; ring
  have heRnorm : rnorm e ≤ Real.sqrt (r : ℝ) / (N : ℝ) := by
    have hcast : ((e ⬝ᵥ e : ℚ) : ℝ) ≤ (r : ℝ) * ((N : ℝ)⁻¹) ^ 2 := by
      have h0 : ((e ⬝ᵥ e : ℚ) : ℝ) ≤ (((r : ℚ) * ((N : ℚ)⁻¹) ^ 2 : ℚ) : ℝ) := by
        exact_mod_cast heesq
      rwa [show (((r : ℚ) * ((N : ℚ)⁻¹) ^ 2 : ℚ) : ℝ) = (r : ℝ) * ((N : ℝ)⁻¹) ^ 2
          from by push_cast; ring] at h0
    have hNR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hNpos
    have hrhs_eq : (r : ℝ) * ((N : ℝ)⁻¹) ^ 2 = (Real.sqrt (r : ℝ) / (N : ℝ)) ^ 2 := by
      rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg r)]; ring
    rw [hrhs_eq] at hcast
    have h1 := rnorm_nonneg e
    have h2 : 0 ≤ Real.sqrt (r : ℝ) / (N : ℝ) := div_nonneg (Real.sqrt_nonneg _) hNR.le
    calc rnorm e = Real.sqrt (rnorm e ^ 2) := (Real.sqrt_sq h1).symm
      _ ≤ Real.sqrt ((Real.sqrt (r : ℝ) / (N : ℝ)) ^ 2) := by
          apply Real.sqrt_le_sqrt; rw [rnorm_sq]; exact hcast
      _ = Real.sqrt (r : ℝ) / (N : ℝ) := Real.sqrt_sq h2
  have hrnormQe : rnorm (Q *ᵥ e) ≤ rnorm e := by
    have h1R : (((Q *ᵥ e) ⬝ᵥ (Q *ᵥ e) : ℚ) : ℝ) ≤ ((e ⬝ᵥ e : ℚ) : ℝ) := by exact_mod_cast hQeQe
    rw [← rnorm_sq (Q *ᵥ e), ← rnorm_sq e] at h1R
    have hnn1 := rnorm_nonneg (Q *ᵥ e)
    have hnn2 := rnorm_nonneg e
    calc rnorm (Q *ᵥ e) = Real.sqrt (rnorm (Q *ᵥ e) ^ 2) := (Real.sqrt_sq hnn1).symm
      _ ≤ Real.sqrt (rnorm e ^ 2) := Real.sqrt_le_sqrt h1R
      _ = rnorm e := Real.sqrt_sq hnn2
  have hτ1 : Real.sqrt (r : ℝ) / (N : ℝ) ≤ 1 / 8 := by
    have hs : Real.sqrt (r : ℝ) ≤ (r : ℝ) + 1 := sqrt_nat_le_add_one r
    have hNR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hNpos
    have hN1R : 8 * ((r : ℝ) + 1) ≤ (N : ℝ) := by exact_mod_cast hN1
    rw [div_le_iff₀ hNR]
    nlinarith [hs, hN1R]
  have hτ2 : Real.sqrt (r : ℝ) / (N : ℝ) ≤ (θ : ℝ) / (8 * (T₀ : ℝ) ^ 2) := by
    have hs : Real.sqrt (r : ℝ) ≤ (r : ℝ) + 1 := sqrt_nat_le_add_one r
    have hNR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hNpos
    have hN2R : 8 * (T₀ : ℝ) ^ 2 * ((r : ℝ) + 1) ≤ (θ : ℝ) * (N : ℝ) := by exact_mod_cast hN2
    have hcross : Real.sqrt (r : ℝ) * (8 * (T₀ : ℝ) ^ 2) ≤ (θ : ℝ) * (N : ℝ) := by
      have h8 : 8 * (T₀ : ℝ) ^ 2 * Real.sqrt (r : ℝ) ≤ 8 * (T₀ : ℝ) ^ 2 * ((r : ℝ) + 1) :=
        mul_le_mul_of_nonneg_left hs (by positivity)
      nlinarith [h8, hN2R]
    rw [div_le_iff₀ hNR, div_mul_eq_mul_div, le_div_iff₀ (by positivity : (0:ℝ) < 8 * (T₀:ℝ)^2)]
    nlinarith [hcross]
  have hbnormUB : rnorm b ≤ rnorm x + Real.sqrt (r : ℝ) / (N : ℝ) := by
    rw [hb_eq2]
    calc rnorm (x + Q *ᵥ e) ≤ rnorm x + rnorm (Q *ᵥ e) := rnorm_add_le x (Q *ᵥ e)
      _ ≤ rnorm x + rnorm e := by linarith [hrnormQe]
      _ ≤ rnorm x + Real.sqrt (r : ℝ) / (N : ℝ) := by linarith [heRnorm]
  have hbnormLB : 1 - Real.sqrt (r : ℝ) / (N : ℝ) ≤ rnorm b := by
    have hxeq : x = b - Q *ᵥ e := by rw [hb_eq2]; abel
    have htri : rnorm x ≤ rnorm b + rnorm (Q *ᵥ e) := by
      rw [hxeq]; exact rnorm_sub_le b (Q *ᵥ e)
    linarith [htri, hrnormQe, heRnorm, hXge1]
  have hbnormPos : 0 < rnorm b := by linarith [hbnormLB, hτ1]
  have hbb_pos : (0:ℚ) < b ⬝ᵥ b := by
    have h1 : (0:ℝ) < rnorm b ^ 2 := by positivity
    rw [rnorm_sq] at h1
    exact_mod_cast h1
  have hbnz : b ⬝ᵥ b ≠ 0 := hbb_pos.ne'
  have hQb : Q *ᵥ b = b := by
    rw [hb_eq2, Matrix.mulVec_add, hQx, Matrix.mulVec_mulVec, hQQ]
  have hAT : (Q * C * Q)ᵀ = Q * C * Q := by ext i j; exact (hAsym j i)
  have hbil : x ⬝ᵥ ((Q * C * Q) *ᵥ (Q *ᵥ e)) = (Q *ᵥ e) ⬝ᵥ ((Q * C * Q) *ᵥ x) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hAT, dotProduct_comm]
  have hbAb_expand : b ⬝ᵥ ((Q * C * Q) *ᵥ b) =
      x ⬝ᵥ ((Q * C * Q) *ᵥ x) + 2 * (x ⬝ᵥ ((Q * C * Q) *ᵥ (Q *ᵥ e))) +
        (Q *ᵥ e) ⬝ᵥ ((Q * C * Q) *ᵥ (Q *ᵥ e)) := by
    rw [hb_eq2, Matrix.mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct]
    linarith [hbil]
  have he'Ae'_nonneg : 0 ≤ (Q *ᵥ e) ⬝ᵥ ((Q * C * Q) *ᵥ (Q *ᵥ e)) := hApsd (Q *ᵥ e)
  have hxxpos : (0:ℚ) < x ⬝ᵥ x := by
    have h1 : (0:ℝ) < ((x ⬝ᵥ x : ℚ) : ℝ) := by
      rw [← rnorm_sq x]; nlinarith [hXge1, sq_nonneg (rnorm x - 1)]
    exact_mod_cast h1
  have hxAx_eq : x ⬝ᵥ ((Q * C * Q) *ᵥ x) = rayQ (Q * C * Q) x * (x ⬝ᵥ x) := by
    unfold rayQ
    rw [div_mul_cancel₀ _ hxxpos.ne']
  have hrayx : rayQ (Q * C * Q) x = rayQ (Q * C * Q) c := by
    rw [hxdef]
    exact rayQ_smul (Q * C * Q) c (inv_ne_zero (supNorm_ne_zero_of_ne_zero c hnzk'))
  have hrayx' : θ / T₀ < rayQ (Q * C * Q) x := by rw [hrayx]; exact hray
  have hxAx_ge : (θ / T₀) * (x ⬝ᵥ x) ≤ x ⬝ᵥ ((Q * C * Q) *ᵥ x) := by
    rw [hxAx_eq]; exact mul_le_mul_of_nonneg_right hrayx'.le hxxpos.le
  have hcross_bound : |((x ⬝ᵥ ((Q * C * Q) *ᵥ (Q *ᵥ e)) : ℚ) : ℝ)| ≤
      (T₀ : ℝ) * rnorm x * (Real.sqrt (r : ℝ) / (N : ℝ)) := by
    have h1 := abs_bilinear_le_trace hAsym hApsd x (Q *ᵥ e)
    have h2 : ((trace (Q * C * Q) : ℚ) : ℝ) ≤ (T₀ : ℝ) := by exact_mod_cast htrA
    have h3 : rnorm (Q *ᵥ e) ≤ Real.sqrt (r : ℝ) / (N : ℝ) := le_trans hrnormQe heRnorm
    have h4 : 0 ≤ rnorm x := rnorm_nonneg x
    calc |((x ⬝ᵥ ((Q * C * Q) *ᵥ (Q *ᵥ e)) : ℚ) : ℝ)|
        ≤ ((trace (Q * C * Q) : ℚ) : ℝ) * rnorm x * rnorm (Q *ᵥ e) := h1
      _ ≤ (T₀ : ℝ) * rnorm x * rnorm (Q *ᵥ e) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2 h4) (rnorm_nonneg _)
      _ ≤ (T₀ : ℝ) * rnorm x * (Real.sqrt (r : ℝ) / (N : ℝ)) :=
          mul_le_mul_of_nonneg_left h3 (mul_nonneg (by exact_mod_cast hT.le) h4)
  have hcrossLB2 : -((T₀ : ℝ) * rnorm x * (Real.sqrt (r : ℝ) / (N : ℝ))) ≤
      ((x ⬝ᵥ ((Q * C * Q) *ᵥ (Q *ᵥ e)) : ℚ) : ℝ) := by
    have h := neg_abs_le ((x ⬝ᵥ ((Q * C * Q) *ᵥ (Q *ᵥ e)) : ℚ) : ℝ)
    linarith [hcross_bound, h]
  have hxAx_ge_R : (θ : ℝ) / (T₀ : ℝ) * (rnorm x) ^ 2 ≤
      ((x ⬝ᵥ ((Q * C * Q) *ᵥ x) : ℚ) : ℝ) := by
    rw [rnorm_sq x]
    have h1 : ((θ / T₀ * (x ⬝ᵥ x) : ℚ) : ℝ) ≤ ((x ⬝ᵥ ((Q * C * Q) *ᵥ x) : ℚ) : ℝ) := by
      exact_mod_cast hxAx_ge
    push_cast at h1
    linarith [h1]
  have hbAb_lb_R : ((θ : ℝ) / (T₀ : ℝ) * (rnorm x) ^ 2 -
      2 * (T₀ : ℝ) * rnorm x * (Real.sqrt (r : ℝ) / (N : ℝ))) ≤
        ((b ⬝ᵥ ((Q * C * Q) *ᵥ b) : ℚ) : ℝ) := by
    have hexpand_R : ((b ⬝ᵥ ((Q * C * Q) *ᵥ b) : ℚ) : ℝ) =
        ((x ⬝ᵥ ((Q * C * Q) *ᵥ x) : ℚ) : ℝ) +
          2 * ((x ⬝ᵥ ((Q * C * Q) *ᵥ (Q *ᵥ e)) : ℚ) : ℝ) +
            (((Q *ᵥ e) ⬝ᵥ ((Q * C * Q) *ᵥ (Q *ᵥ e)) : ℚ) : ℝ) := by exact_mod_cast hbAb_expand
    rw [hexpand_R]
    have hge0 : (0:ℝ) ≤ (((Q *ᵥ e) ⬝ᵥ ((Q * C * Q) *ᵥ (Q *ᵥ e)) : ℚ) : ℝ) := by
      exact_mod_cast he'Ae'_nonneg
    linarith [hxAx_ge_R, hge0, hcrossLB2]
  have hbb_ub_R : ((b ⬝ᵥ b : ℚ) : ℝ) ≤ (rnorm x + Real.sqrt (r : ℝ) / (N : ℝ)) ^ 2 := by
    rw [← rnorm_sq b, pow_two, pow_two]
    exact mul_self_le_mul_self (rnorm_nonneg b) hbnormUB
  have hcore := selStep_decrease_core (X := rnorm x) (τ := Real.sqrt (r:ℝ)/(N:ℝ))
    (T0 := (T₀:ℝ)) (θ := (θ:ℝ)) hXge1
    (div_nonneg (Real.sqrt_nonneg _) (by positivity)) hτ1 hτ2
    (by exact_mod_cast hT) (by exact_mod_cast hθ)
  have hQratQ_R : (θ : ℝ) * ((b ⬝ᵥ b : ℚ) : ℝ) ≤
      ((b ⬝ᵥ ((Q * C * Q) *ᵥ b) : ℚ) : ℝ) * (2 * (T₀ : ℝ)) := by
    have hstep1 : ((θ : ℝ) / (T₀ : ℝ) * (rnorm x) ^ 2 -
        2 * (T₀ : ℝ) * rnorm x * (Real.sqrt (r : ℝ) / (N : ℝ))) * (2 * (T₀ : ℝ)) ≤
          ((b ⬝ᵥ ((Q * C * Q) *ᵥ b) : ℚ) : ℝ) * (2 * (T₀ : ℝ)) :=
      mul_le_mul_of_nonneg_right hbAb_lb_R (by positivity)
    have hstep3 : (θ : ℝ) * ((b ⬝ᵥ b : ℚ) : ℝ) ≤
        (θ : ℝ) * (rnorm x + Real.sqrt (r : ℝ) / (N : ℝ)) ^ 2 :=
      mul_le_mul_of_nonneg_left hbb_ub_R (by exact_mod_cast hθ.le)
    linarith [hstep1, hcore, hstep3]
  have hQratQ : θ * (b ⬝ᵥ b) ≤ (b ⬝ᵥ ((Q * C * Q) *ᵥ b)) * (2 * T₀) := by exact_mod_cast hQratQ_R
  have hbCb_eq : b ⬝ᵥ ((Q * C * Q) *ᵥ b) = b ⬝ᵥ (C *ᵥ b) :=
    dotProduct_mul_mul_eq_of_fixed (C := C) hQs hQb
  rw [hbCb_eq] at hQratQ
  have hfinalratio : θ / (2 * T₀) ≤ (b ⬝ᵥ (C *ᵥ b)) / (b ⬝ᵥ b) := by
    rw [le_div_iff₀ hbb_pos, div_mul_eq_mul_div, div_le_iff₀ (by positivity : (0:ℚ) < 2 * T₀)]
    linarith [hQratQ]
  have hselStepEq : selStep C θ N Q = some b := by
    unfold selStep
    simp only [matA_eq, vecA_eq]
    rw [if_neg (not_le.mpr hgt), hbest]
    show (if b ⬝ᵥ b = 0 then (none : Option (Fin r → ℚ)) else some b) = some b
    rw [if_neg hbnz]
  refine ⟨b, hselStepEq, ?_⟩
  have hprojEq : projRankOne Q b = Q - rk1 b := by
    ext i j
    simp only [projRankOne, rk1, Matrix.sub_apply, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul,
      dotProduct]
    ring
  rw [show matA (projRankOne Q b) = Q - rk1 b from by rw [matA_eq, hprojEq]]
  rw [trace_sub_rk1_mul Q b hsym]
  linarith [hfinalratio]

/-! ## The fuel induction (compress.md §4.4 step 4) -/

/-- **Key induction**: combines `selStep_decrease` with the potential bounds.  If the potential
`tr(QC)` is less than `F · θ/(2T₀)`, then `F` steps of fuel suffice to reach `trSq ≤ θ`. -/
theorem key_induction {r : ℕ} (C : Matrix (Fin r) (Fin r) ℚ) (hsym : ∀ i j, C i j = C j i)
    (hpsd : ∀ x : Fin r → ℚ, 0 ≤ x ⬝ᵥ (C *ᵥ x)) (T₀ θ : ℚ) (hT : 0 < T₀) (hθ : 0 < θ) (N : ℕ)
    (hN1 : 8 * ((r : ℚ) + 1) ≤ N) (hN2 : 8 * T₀ ^ 2 * ((r : ℚ) + 1) ≤ θ * N) :
    ∀ (F : ℕ) (Q : Matrix (Fin r) (Fin r) ℚ) (bs : List (Fin r → ℚ)), SelInv Q bs →
      trace (Q * C) ≤ T₀ → (F : ℚ) * (θ / (2 * T₀)) > trace (Q * C) →
        trSq ((selHS C θ N F Q bs).1 * C * (selHS C θ N F Q bs).1) ≤ θ
  | 0, Q, bs, hI, _, hcontra => by
    exfalso
    obtain ⟨hQs, hQQ⟩ := selInv_symm_idem hI
    have htrQCQ : trace (Q * C * Q) = trace (Q * C) := trace_mul_mul_eq_of_idem hQQ
    have hpsdge : (0:ℚ) ≤ trace (Q * C * Q) :=
      trace_nonneg (psd_mul_mul hQs hpsd)
    simp only [Nat.cast_zero, zero_mul] at hcontra
    linarith [htrQCQ ▸ hpsdge]
  | F + 1, Q, bs, hI, htrQC, hcontra => by
    by_cases htrSq : trSq (matA (Q * C * Q)) ≤ θ
    · have hstop : selStep C θ N Q = none := by
        simp only [selStep, htrSq, if_true]
      simp only [selHS, hstop]
      rwa [matA_eq] at htrSq
    · push_neg at htrSq
      obtain ⟨b, hb, hdec⟩ := selStep_decrease C hsym hpsd T₀ θ hT hθ N hN1 hN2 hI htrQC htrSq
      simp only [selHS, hb]
      have hI' := selStep_inv C θ N hI hb
      have hdiv0 : (0:ℚ) ≤ θ / (2 * T₀) := by positivity
      have htr' : trace (matA (projRankOne Q b) * C) ≤ T₀ := le_trans hdec (by linarith)
      have hcast : ((F + 1 : ℕ) : ℚ) = (F : ℚ) + 1 := by push_cast; ring
      rw [hcast] at hcontra
      have hexpand : ((F : ℚ) + 1) * (θ / (2 * T₀)) =
          (F : ℚ) * (θ / (2 * T₀)) + θ / (2 * T₀) := by ring
      rw [hexpand] at hcontra
      have hcontra' : (F : ℚ) * (θ / (2 * T₀)) > trace (matA (projRankOne Q b) * C) := by
        linarith [hdec]
      exact key_induction C hsym hpsd T₀ θ hT hθ N hN1 hN2 F _ _ hI' htr' hcontra'

/-- **Node `selHS_spec`** (verbatim restatement of the frozen node). -/
theorem selHS_spec {r : ℕ} (C : Matrix (Fin r) (Fin r) ℚ) (hsym : ∀ i j, C i j = C j i)
    (hpsd : ∀ x : Fin r → ℚ, 0 ≤ x ⬝ᵥ (C *ᵥ x)) (T₀ θ : ℚ) (hT : 0 < T₀) (htr : trace C ≤ T₀)
    (hθ : 0 < θ) (N : ℕ) (hN1 : 8 * ((r : ℚ) + 1) ≤ N) (hN2 : 8 * T₀ ^ 2 * ((r : ℚ) + 1) ≤ θ * N)
    (F : ℕ) (hF : 2 * T₀ ^ 2 / θ < F) :
    trSq ((selHS C θ N F 1 []).1 * C * (selHS C θ N F 1 []).1) ≤ θ := by
  have hI0 : SelInv (1 : Matrix (Fin r) (Fin r) ℚ) [] :=
    ⟨fun b hb => absurd hb List.not_mem_nil, List.Pairwise.nil, by simp⟩
  have htrQC0 : trace ((1 : Matrix (Fin r) (Fin r) ℚ) * C) ≤ T₀ := by rwa [Matrix.one_mul]
  have hFbound : (F : ℚ) * (θ / (2 * T₀)) > trace ((1 : Matrix (Fin r) (Fin r) ℚ) * C) := by
    rw [Matrix.one_mul]
    show trace C < (F : ℚ) * (θ / (2 * T₀))
    have h2 : (2 * T₀ ^ 2 / θ : ℚ) < F := hF
    rw [div_lt_iff₀ hθ] at h2
    have heq : (F : ℚ) * (θ / (2 * T₀)) = (F * θ) / (2 * T₀) := by ring
    rw [heq, lt_div_iff₀ (by positivity : (0:ℚ) < 2 * T₀)]
    nlinarith [h2, mul_le_mul_of_nonneg_right htr (by positivity : (0:ℚ) ≤ 2 * T₀)]
  exact key_induction C hsym hpsd T₀ θ hT hθ N hN1 hN2 F 1 [] hI0 htrQC0 hFbound

end CritFPTAS.CompC.N

#print axioms CritFPTAS.CompC.N.selHS_spec
#print axioms CritFPTAS.CompC.N.selStep_decrease
