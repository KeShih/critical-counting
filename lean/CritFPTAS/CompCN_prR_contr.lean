import CritFPTAS.CompCSem

/-!
# COMP-C node `prR_contr` (proof)

Frozen statement: `CompCNodes.lean` (`CompC.prR_contr`), frozen copy
`frozen/compc/CompCNodes.lean`.  Source: compress.md §4.4 Lemma D
(`Q' = Q − bbᵀ/(bᵀb)` is an orthogonal projection).  The node is restated verbatim below as
`CompC.N.prR_contr`.
-/

set_option linter.unusedSectionVars false

namespace CritFPTAS.CompC.N

open Finset Matrix
open scoped RealInnerProductSpace

/-- A symmetric idempotent rational matrix: `⟪Px, Px⟫ = ⟪x, Px⟫`. -/
theorem inner_self_of_symm_idem {r : ℕ} {P : Matrix (Fin r) (Fin r) ℚ}
    (hs : ∀ i j, P i j = P j i) (hi : P * P = P) (x : EuclideanSpace ℝ (Fin r)) :
    ⟪ratOp P x, ratOp P x⟫ = ⟪x, ratOp P x⟫ := by
  have hy : ∀ p, (ratOp P x).ofLp p = ∑ q, ((P p q : ℚ) : ℝ) * x.ofLp q := fun p => by
    simp [ratOp, Matrix.toEuclideanLin, Matrix.mulVec, dotProduct]
  have hpp : ∀ i j, ∑ k, ((P i k : ℚ) : ℝ) * ((P k j : ℚ) : ℝ) = ((P i j : ℚ) : ℝ) := by
    intro i j
    have := congrFun (congrFun hi i) j
    simp only [Matrix.mul_apply] at this
    exact_mod_cast this
  rw [LOT.inner_euclid, LOT.inner_euclid]
  -- Σ_p y_p y_p = Σ_q x_q (P y)_q = Σ_q x_q y_q
  have h1 : ∑ p, (ratOp P x).ofLp p * (ratOp P x).ofLp p =
      ∑ q, x.ofLp q * ∑ p, ((P p q : ℚ) : ℝ) * (ratOp P x).ofLp p := by
    have e : ∀ p, (ratOp P x).ofLp p * (ratOp P x).ofLp p =
        ∑ q, ((P p q : ℚ) : ℝ) * x.ofLp q * (ratOp P x).ofLp p := by
      intro p
      nth_rewrite 1 [hy p]
      rw [Finset.sum_mul]
    simp only [e]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun p _ => by ring
  have h2 : ∀ q, ∑ p, ((P p q : ℚ) : ℝ) * (ratOp P x).ofLp p = (ratOp P x).ofLp q := by
    intro q
    simp only [hy, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q' _ => ?_
    have e : ∑ p, ((P p q : ℚ) : ℝ) * (((P p q' : ℚ) : ℝ) * x.ofLp q') =
        (∑ p, ((P q p : ℚ) : ℝ) * ((P p q' : ℚ) : ℝ)) * x.ofLp q' := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [hs p q]; ring
    rw [e, hpp]
  rw [h1]
  exact Finset.sum_congr rfl fun q _ => by rw [h2]

/-- A symmetric idempotent rational matrix and its complement are contractions. -/
theorem contr_of_symm_idem {r : ℕ} {P : Matrix (Fin r) (Fin r) ℚ} (hs : ∀ i j, P i j = P j i)
    (hi : P * P = P) (x : EuclideanSpace ℝ (Fin r)) :
    ‖ratOp P x‖ ≤ ‖x‖ ∧ ‖x - ratOp P x‖ ≤ ‖x‖ := by
  have h := inner_self_of_symm_idem hs hi x
  set y := ratOp P x
  have hyy : ‖y‖ ^ 2 = ⟪x, y⟫ := by rw [← real_inner_self_eq_norm_sq, h]
  have hxy : ⟪x, y⟫ ≤ ‖x‖ * ‖y‖ := real_inner_le_norm x y
  have hy0 := norm_nonneg y
  have hx0 := norm_nonneg x
  have h1 : ‖y‖ ≤ ‖x‖ := by nlinarith
  refine ⟨h1, ?_⟩
  have h2 : ‖x - y‖ ^ 2 = ‖x‖ ^ 2 - ‖y‖ ^ 2 := by
    rw [@norm_sub_sq_real, hyy]; ring
  have h3 : ‖x - y‖ ^ 2 ≤ ‖x‖ ^ 2 := by rw [h2]; nlinarith
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) hx0 two_ne_zero).1 h3

/-- `rk1 b · rk1 b' = 0` for orthogonal `b, b'`. -/
theorem rk1_mul_rk1_of_orth {r : ℕ} {b b' : Fin r → ℚ} (h : b ⬝ᵥ b' = 0) : rk1 b * rk1 b' = 0 := by
  ext i j
  simp only [rk1, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_apply, Matrix.zero_apply,
    smul_eq_mul]
  have : (vecMulVec b b * vecMulVec b' b') i j = 0 := by
    simp only [Matrix.mul_apply, vecMulVec_apply]
    have e : ∑ k, b i * b k * (b' k * b' j) = b i * b' j * (∑ k, b k * b' k) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
    rw [e]
    have : ∑ k, b k * b' k = b ⬝ᵥ b' := rfl
    rw [this, h, mul_zero]
  rw [this]; ring

/-- `rk1 b` is idempotent for `b ≠ 0`. -/
theorem rk1_mul_self {r : ℕ} {b : Fin r → ℚ} (h : 0 < b ⬝ᵥ b) : rk1 b * rk1 b = rk1 b := by
  ext i j
  simp only [rk1, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul]
  have : (vecMulVec b b * vecMulVec b b) i j = (b ⬝ᵥ b) * vecMulVec b b i j := by
    simp only [Matrix.mul_apply, vecMulVec_apply]
    have e : ∑ k, b i * b k * (b k * b j) = (∑ k, b k * b k) * (b i * b j) := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ => by ring
    rw [e]; rfl
  rw [this]
  field_simp

/-- The sum of the rank-one projectors of a pairwise orthogonal list of nonzero vectors is
symmetric and idempotent. -/
theorem sum_rk1_symm_idem {r : ℕ} : ∀ (bs : List (Fin r → ℚ)), (∀ b ∈ bs, 0 < b ⬝ᵥ b) →
    bs.Pairwise (fun b b' => b ⬝ᵥ b' = 0) →
    (∀ i j, (bs.map rk1).sum i j = (bs.map rk1).sum j i) ∧
      (bs.map rk1).sum * (bs.map rk1).sum = (bs.map rk1).sum
  | [], _, _ => by simp
  | b :: bs, hpos, hpw => by
    rw [List.pairwise_cons] at hpw
    obtain ⟨ihs, ihi⟩ := sum_rk1_symm_idem bs (fun b' hb' => hpos b' (List.mem_cons_of_mem _ hb'))
      hpw.2
    have hb := hpos b List.mem_cons_self
    have horth : rk1 b * (bs.map rk1).sum = 0 := by
      rw [← List.sum_map_mul_left]
      refine List.sum_eq_zero fun M hM => ?_
      obtain ⟨b', hb', rfl⟩ := List.mem_map.1 hM
      exact rk1_mul_rk1_of_orth (hpw.1 b' hb')
    have horth' : (bs.map rk1).sum * rk1 b = 0 := by
      rw [← List.sum_map_mul_right]
      refine List.sum_eq_zero fun M hM => ?_
      obtain ⟨b', hb', rfl⟩ := List.mem_map.1 hM
      have h' : b' ⬝ᵥ b = 0 := by rw [dotProduct_comm]; exact hpw.1 b' hb'
      exact rk1_mul_rk1_of_orth h'
    simp only [List.map_cons, List.sum_cons]
    refine ⟨fun i j => ?_, ?_⟩
    · simp only [Matrix.add_apply, rk1, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul, ihs i j]
      ring
    · rw [add_mul, mul_add, mul_add, rk1_mul_self hb, horth, horth', ihi]
      abel

/-- **Node `prR_contr`** (verbatim restatement of the frozen node). -/
theorem prR_contr {r : ℕ} {cs : List (CutQ r)} (hcs : CutsOK cs) (j : ℕ)
    (x : EuclideanSpace ℝ (Fin r)) : ‖PrR cs j x‖ ≤ ‖x‖ ∧ ‖x - PrR cs j x‖ ≤ ‖x‖ := by
  by_cases hj : j = 0
  · subst hj
    simp [PrR, projAtQ, ratOp_one]
  · have hP : projAtQ cs j = 1 - (cs.getD (j - 1) (CutQ.none r)).Q := by
      simp [projAtQ, hj]
    have hmem : cs.getD (j - 1) (CutQ.none r) ∈ cs ∨
        cs.getD (j - 1) (CutQ.none r) = CutQ.none r := by
      rw [List.getD_eq_getElem?_getD]
      cases h : cs[j - 1]? with
      | none => right; rfl
      | some c => left; exact List.mem_of_getElem? h
    rcases hmem with hm | hm
    · obtain ⟨hpos, hpw, hQ⟩ := hcs _ hm
      have hP' : projAtQ cs j = ((cs.getD (j - 1) (CutQ.none r)).bs.map rk1).sum := by
        rw [hP, hQ]; abel
      obtain ⟨hs, hi⟩ := sum_rk1_symm_idem _ (fun b hb => (hpos b hb).1) hpw
      show ‖ratOp (projAtQ cs j) x‖ ≤ ‖x‖ ∧ ‖x - ratOp (projAtQ cs j) x‖ ≤ ‖x‖
      rw [hP']
      exact contr_of_symm_idem hs hi x
    · have h0 : projAtQ cs j = 0 := by rw [hP, hm]; simp [CutQ.none]
      show ‖ratOp (projAtQ cs j) x‖ ≤ ‖x‖ ∧ ‖x - ratOp (projAtQ cs j) x‖ ≤ ‖x‖
      rw [h0, ratOp_zero]
      simp

end CritFPTAS.CompC.N
