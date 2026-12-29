import CritFPTAS.LinOracleTBasic

/-!
# SPEC-LINORACLE, part 2: rounding a real contraction to a certified rational one

Design: `formalization/reports/LO-design.md` (part B, node B3).

Source: algorithm.md §4.1, "Shrink and round the contractions with total operator error at most
`η₀/(4B₀)`, preserving norm at most one", and AlgTRep's `ContrCert` (an *exact* rational
certificate `AᵀA + Lᵀ diag(D) L = 1`, `D ≥ 0`, is part of admissibility).

**Why a dilation.**  A rounded contraction `Ã` has `1 − ÃᵀÃ` rational and positive definite, but
its exact rational `LDLᵀ` has bit lengths that are ratios of minors — a Bareiss/Cramer analysis.
We avoid it.  Shrink by `1 − γ` and complete the column space: choose real `X₀` with
`X₀ᵀX₀ = (1−γ)I − (1−γ)²AᵀA` (positive semidefinite), so `W₀ = [(1−γ)A; X₀]` has
`W₀ᵀW₀ = (1−γ)I`; round `W₀` entrywise to the grid `1/N`, giving `[Ã; X]`.  Then
`Q = I − ÃᵀÃ − XᵀX = γI + O(n/N)` is **diagonally dominant** for `N ≥ 4n²/γ`.  On the index
`DilIdx ι = ι ⊕ ι ⊕ (ι × ι)` the block-lower-triangular dilation
`Â = [[Ã, 0, 0], [X, 0, 0], [0, 0, I]]` has `1 − ÂᵀÂ = diag(Q, I, 0)`, which has the explicit
certificate `dilL Q`, `dilD Q` (rows `e_i` with weight `Q_ii − Σ_{j≠i}|Q_ij|`, rows `e_{y,i}` with
weight `1`, rows `e_i + sgn(Q_ij) e_j` with weight `|Q_ij|/2`, indexed by the `ι × ι` block).
Because `Â` is block-lower-triangular, the projection `dilProj` onto the first block intertwines
`Â` with `Ã` (`dilProj_comm`), so the objective value of the dilated family equals that of the
`Ã` family (`valT_intertwine`).  All entries are on the grid `1/N` or `1/(2N²)` with bounded
numerators: bit length `O(log(nN))`.

Nodes (statements frozen in round 1, LO-design.md §B.3; all four proved, no `sorry`):
**B3.1 `exists_round_contr`**, **B3.2 `contrCertI_dil`**, **B3.3 `dil_sizeQ_le`**,
**B3.4 `exists_vecRound`**.  Also proved here: the coordinate lemmas, grid rounding `rnd`, the
intertwining facts `dilProj_comm`, `dilProj_vec`, `inner_dilVec`, the reindexing facts
`pullE_comm`, `pullE_vec`, `inner_reV`, `contrCert_reM`, and the assembly
**`exists_certDil`** (from B3.1–B3.3).
-/

set_option linter.unusedSectionVars false

namespace CritFPTAS

namespace LOT

open Finset Matrix
open scoped RealInnerProductSpace
open CriticalCounting.Ising.Cost (sizeQ)

/-! ## Rational data on a general finite index -/

section Coords

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A rational matrix as an operator on `EuclideanSpace ℝ ι` (`ratOp` for a general index). -/
noncomputable def ratOpI (A : Matrix ι ι ℚ) : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι :=
  LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (A.map (fun q : ℚ => (q : ℝ))))

/-- A rational vector in `EuclideanSpace ℝ ι`. -/
noncomputable def ratVecI (x : ι → ℚ) : EuclideanSpace ℝ ι := WithLp.toLp 2 (fun i => (x i : ℝ))

/-- The contraction certificate for a general index. -/
def ContrCertI (A L : Matrix ι ι ℚ) (D : ι → ℚ) : Prop :=
  Aᵀ * A + Lᵀ * Matrix.diagonal D * L = 1 ∧ ∀ i, 0 ≤ D i

theorem ratOpI_apply (A : Matrix ι ι ℚ) (y : EuclideanSpace ℝ ι) (i : ι) :
    (ratOpI A y).ofLp i = ∑ j, (A i j : ℝ) * y.ofLp j := by
  simp [ratOpI, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]

theorem ratVecI_apply (x : ι → ℚ) (i : ι) : (ratVecI x).ofLp i = (x i : ℝ) := rfl

theorem inner_euclid (x y : EuclideanSpace ℝ ι) : ⟪x, y⟫ = ∑ i, x.ofLp i * y.ofLp i := by
  simp [PiLp.inner_apply, mul_comm]

theorem norm_ratVecI_le_one {x : ι → ℚ} (h : ∑ i, x i ^ 2 ≤ 1) : ‖ratVecI x‖ ≤ 1 := by
  have h2 : ‖ratVecI x‖ ^ 2 ≤ 1 ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, one_pow]
    have : ((∑ i, x i ^ 2 : ℚ) : ℝ) ≤ 1 := by exact_mod_cast h
    simpa [ratVecI] using this
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) zero_le_one two_ne_zero).1 h2

/-- `x` lies on the grid `1/N` with numerators of absolute value `≤ N`. -/
def OnGridV (N : ℕ) (x : ι → ℚ) : Prop := ∀ i, ∃ z : ℤ, x i * N = z ∧ |z| ≤ N

/-- `A` lies on the grid `1/N` with numerators of absolute value `≤ N`. -/
def OnGrid (N : ℕ) (A : Matrix ι ι ℚ) : Prop := ∀ i j, ∃ z : ℤ, A i j * N = z ∧ |z| ≤ N

end Coords

/-! ## Reindexing to `Fin r` (the width of `CPRepT`) -/

section Reindex

variable {κ : Type*} [Fintype κ] [DecidableEq κ] {r : ℕ}

/-- Reindexed matrix. -/
def reM (e : κ ≃ Fin r) (B : Matrix κ κ ℚ) : Matrix (Fin r) (Fin r) ℚ :=
  B.submatrix e.symm e.symm

/-- Reindexed vector. -/
def reV (e : κ ≃ Fin r) (x : κ → ℚ) : Fin r → ℚ := x ∘ e.symm

theorem reM_apply (e : κ ≃ Fin r) (B : Matrix κ κ ℚ) (a b : Fin r) :
    reM e B a b = B (e.symm a) (e.symm b) := rfl

theorem reV_apply (e : κ ≃ Fin r) (x : κ → ℚ) (a : Fin r) : reV e x a = x (e.symm a) := rfl

/-- The coordinate pull-back `EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ κ`. -/
noncomputable def pullE (e : κ ≃ Fin r) :
    EuclideanSpace ℝ (Fin r) →L[ℝ] EuclideanSpace ℝ κ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun y => WithLp.toLp 2 (fun k => y.ofLp (e k))
      map_add' := fun y z => by ext i; simp
      map_smul' := fun c y => by ext i; simp }

theorem pullE_apply (e : κ ≃ Fin r) (y : EuclideanSpace ℝ (Fin r)) (k : κ) :
    (pullE e y).ofLp k = y.ofLp (e k) := rfl

theorem ratOp_eq_ratOpI (A : Matrix (Fin r) (Fin r) ℚ) : ratOp A = ratOpI A := rfl

theorem ratVec_eq_ratVecI (x : Fin r → ℚ) : ratVec x = ratVecI x := rfl

/-- **Reindexing intertwines** (proved). -/
theorem pullE_comm (e : κ ≃ Fin r) (B : Matrix κ κ ℚ) :
    pullE e ∘L ratOp (reM e B) = ratOpI B ∘L pullE e := by
  ext y k
  simp only [ContinuousLinearMap.comp_apply, pullE_apply, ratOp_eq_ratOpI, ratOpI_apply, reM,
    Matrix.submatrix_apply, Equiv.symm_apply_apply]
  conv_lhs => rw [← Equiv.sum_comp e]
  simp only [Equiv.symm_apply_apply]

theorem pullE_vec (e : κ ≃ Fin r) (x : κ → ℚ) : pullE e (ratVec (reV e x)) = ratVecI x := by
  ext k
  simp [pullE_apply, ratVec_eq_ratVecI, ratVecI_apply, reV]

theorem inner_reV (e : κ ≃ Fin r) (x : κ → ℚ) (y : EuclideanSpace ℝ (Fin r)) :
    ⟪ratVec (reV e x), y⟫ = ⟪ratVecI x, pullE e y⟫ := by
  rw [inner_euclid, inner_euclid]
  simp only [ratVec_eq_ratVecI, ratVecI_apply, reV, pullE_apply, Function.comp_apply]
  conv_lhs => rw [← Equiv.sum_comp e]
  simp only [Equiv.symm_apply_apply]

theorem sum_sq_reV (e : κ ≃ Fin r) (x : κ → ℚ) : ∑ i, reV e x i ^ 2 = ∑ k, x k ^ 2 :=
  Equiv.sum_comp e.symm (fun k => x k ^ 2)

/-- **Reindexing keeps certificates** (proved). -/
theorem contrCert_reM (e : κ ≃ Fin r) {B L : Matrix κ κ ℚ} {D : κ → ℚ}
    (h : ContrCertI B L D) : ContrCert (reM e B) (reM e L) (D ∘ e.symm) := by
  refine ⟨?_, fun i => h.2 _⟩
  have hd : Matrix.diagonal (D ∘ e.symm) = (Matrix.diagonal D).submatrix e.symm e.symm :=
    (Matrix.submatrix_diagonal_equiv D e.symm).symm
  simp only [reM, hd, Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv]
  rw [show (Bᵀ * B).submatrix e.symm e.symm + (Lᵀ * Matrix.diagonal D * L).submatrix e.symm e.symm =
    (Bᵀ * B + Lᵀ * Matrix.diagonal D * L).submatrix e.symm e.symm from rfl, h.1,
    Matrix.submatrix_one_equiv]

end Reindex

/-! ## The dilation -/

section Dilation

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The index of the dilation: the original block, the completion block, the padding block. -/
abbrev DilIdx (ι : Type*) := ι ⊕ (ι ⊕ (ι × ι))

/-- **The dilation** `Â = [[A, 0, 0], [X, 0, 0], [0, 0, I]]` (block-lower-triangular). -/
def dilMat (A X : Matrix ι ι ℚ) : Matrix (DilIdx ι) (DilIdx ι) ℚ := Matrix.of fun a b =>
  match a, b with
  | Sum.inl i, Sum.inl j => A i j
  | Sum.inr (Sum.inl i), Sum.inl j => X i j
  | Sum.inr (Sum.inr p), Sum.inr (Sum.inr q) => if p = q then 1 else 0
  | _, _ => 0

/-- The defect `Q = I − AᵀA − XᵀX` on the original block. -/
def dilQ (A X : Matrix ι ι ℚ) : Matrix ι ι ℚ := 1 - Aᵀ * A - Xᵀ * X

/-- Diagonal dominance with nonnegative diagonal. -/
def DiagDom (Q : Matrix ι ι ℚ) : Prop := ∀ i, ∑ j ∈ Finset.univ.erase i, |Q i j| ≤ Q i i

/-- The sign used by the certificate rows. -/
def sgnQ (x : ℚ) : ℚ := if 0 ≤ x then 1 else -1

/-- **The certificate rows**: `e_i` (original block), `e_{y,i}` (completion block), and
`e_i + sgn(Q_ij) e_j` for `i ≠ j` (padding block, `0` on the diagonal pairs). -/
def dilL (Q : Matrix ι ι ℚ) : Matrix (DilIdx ι) (DilIdx ι) ℚ := Matrix.of fun a b =>
  match a with
  | Sum.inl i => if b = Sum.inl i then 1 else 0
  | Sum.inr (Sum.inl i) => if b = Sum.inr (Sum.inl i) then 1 else 0
  | Sum.inr (Sum.inr (i, j)) =>
    if i = j then 0 else
      (if b = Sum.inl i then 1 else 0) + (if b = Sum.inl j then sgnQ (Q i j) else 0)

/-- **The certificate weights**: `Q_ii − Σ_{j≠i}|Q_ij|`, `1`, and `|Q_ij|/2` (`0` on the diagonal
pairs). -/
def dilD (Q : Matrix ι ι ℚ) : DilIdx ι → ℚ
  | Sum.inl i => Q i i - ∑ j ∈ Finset.univ.erase i, |Q i j|
  | Sum.inr (Sum.inl _) => 1
  | Sum.inr (Sum.inr (i, j)) => if i = j then 0 else |Q i j| / 2

/-- The start/readout vector of the dilation: `x` on the original block, `0` elsewhere. -/
def dilVec (x : ι → ℚ) : DilIdx ι → ℚ := Sum.elim x 0

/-- The projection onto the original block. -/
noncomputable def dilProj : EuclideanSpace ℝ (DilIdx ι) →L[ℝ] EuclideanSpace ℝ ι :=
  LinearMap.toContinuousLinearMap
    { toFun := fun y => WithLp.toLp 2 (fun i => y.ofLp (Sum.inl i))
      map_add' := fun y z => by ext i; simp
      map_smul' := fun c y => by ext i; simp }

theorem dilProj_apply (y : EuclideanSpace ℝ (DilIdx ι)) (i : ι) :
    (dilProj y).ofLp i = y.ofLp (Sum.inl i) := rfl

/-- **The dilation is intertwined with its first block** (proved). -/
theorem dilProj_comm (A X : Matrix ι ι ℚ) :
    dilProj ∘L ratOpI (dilMat A X) = ratOpI A ∘L dilProj := by
  ext y i
  simp only [ContinuousLinearMap.comp_apply, dilProj_apply, ratOpI_apply, Fintype.sum_sum_type,
    dilMat, Matrix.of_apply, Rat.cast_zero, zero_mul, Finset.sum_const_zero, add_zero]

theorem dilProj_vec (x : ι → ℚ) : dilProj (ratVecI (dilVec x)) = ratVecI x := by
  ext i
  simp [dilProj_apply, ratVecI_apply, dilVec]

theorem inner_dilVec (x : ι → ℚ) (y : EuclideanSpace ℝ (DilIdx ι)) :
    ⟪ratVecI (dilVec x), y⟫ = ⟪ratVecI x, dilProj y⟫ := by
  rw [inner_euclid, inner_euclid]
  simp [ratVecI_apply, dilVec, dilProj_apply, Fintype.sum_sum_type]

theorem sum_sq_dilVec (x : ι → ℚ) : ∑ a, dilVec x a ^ 2 = ∑ i, x i ^ 2 := by
  simp [dilVec, Fintype.sum_sum_type]

theorem card_dilIdx : Fintype.card (DilIdx ι) =
    Fintype.card ι + (Fintype.card ι + Fintype.card ι * Fintype.card ι) := by
  simp [Fintype.card_sum, Fintype.card_prod]

theorem dilQ_apply (A X : Matrix ι ι ℚ) (i j : ι) :
    dilQ A X i j = (1 : Matrix ι ι ℚ) i j - ∑ k, A k i * A k j - ∑ k, X k i * X k j := by
  simp [dilQ, Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply]

theorem tmul_apply_dil (B : Matrix (DilIdx ι) (DilIdx ι) ℚ) (a b : DilIdx ι) :
    (Bᵀ * B) a b = ∑ c, B c a * B c b := by
  simp [Matrix.mul_apply, Matrix.transpose_apply]

theorem tdmul_apply_dil (L : Matrix (DilIdx ι) (DilIdx ι) ℚ) (D : DilIdx ι → ℚ) (a b : DilIdx ι) :
    (Lᵀ * Matrix.diagonal D * L) a b = ∑ c, L c a * D c * L c b := by
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.transpose_apply]

theorem sgnQ_mul_abs (x : ℚ) : sgnQ x * |x| = x := by
  unfold sgnQ; split_ifs with h
  · rw [one_mul, abs_of_nonneg h]
  · rw [abs_of_neg (not_le.1 h)]; ring

theorem sgnQ_sq (x : ℚ) : sgnQ x * sgnQ x = 1 := by
  unfold sgnQ; split_ifs <;> norm_num

theorem dilQ_symm (A X : Matrix ι ι ℚ) (i j : ι) : dilQ A X j i = dilQ A X i j := by
  simp only [dilQ, Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply]
  have h1 : ∑ x, A x j * A x i = ∑ x, A x i * A x j := Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have h2 : ∑ x, X x j * X x i = ∑ x, X x i * X x j := Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [h1, h2]
  by_cases h : i = j
  · subst h; rfl
  · rw [if_neg h, if_neg (Ne.symm h)]

/-- The pair rows of the certificate. -/
theorem pair_sum (Q : Matrix ι ι ℚ) (hQ : ∀ i j, Q j i = Q i j) (i j : ι) :
    (∑ k, ∑ l, ((if k = l then 0 else (if i = k then 1 else 0) +
        if i = l then sgnQ (Q k l) else 0) * if k = l then 0 else |Q k l| / 2) *
      if k = l then 0 else (if j = k then 1 else 0) + if j = l then sgnQ (Q k l) else 0) =
      if i = j then ∑ l ∈ Finset.univ.erase i, |Q i l| else Q i j := by
  by_cases hij : i = j
  · subst hij
    have hpt : ∀ k l, ((if k = l then 0 else (if i = k then 1 else 0) +
        if i = l then sgnQ (Q k l) else 0) * if k = l then (0 : ℚ) else |Q k l| / 2) *
        (if k = l then 0 else (if i = k then 1 else 0) + if i = l then sgnQ (Q k l) else 0) =
        (if k = i then (if l ≠ i then |Q i l| / 2 else 0) else 0) +
          (if l = i then (if k ≠ i then |Q i k| / 2 else 0) else 0) := by
      intro k l
      by_cases hkl : k = l
      · subst hkl; by_cases hki : k = i <;> simp [hki]
      · by_cases hik : i = k
        · subst hik
          have hil : ¬ i = l := hkl
          simp [hkl, Ne.symm hil]
        · by_cases hil : i = l
          · subst hil
            have : sgnQ (Q k i) * sgnQ (Q k i) = 1 := sgnQ_sq _
            simp only [hkl, hik, if_false, if_true, zero_add, ne_eq, not_false_eq_true]
            rw [hQ i k]
            have : sgnQ (Q i k) * (|Q i k| / 2) * sgnQ (Q i k) = |Q i k| / 2 := by
              rw [mul_comm, ← mul_assoc, sgnQ_sq, one_mul]
            simp [this]
          · simp [hkl, hik, hil, Ne.symm hik, Ne.symm hil]
    rw [if_pos rfl, Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => hpt k l]
    simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [Finset.sum_eq_single i (fun x _ hx => by simp [hx]) (by simp)]
    simp only [if_true]
    rw [← Finset.sum_add_distrib]
    have e : ∀ x, ((if x ≠ i then |Q i x| / 2 else 0) + if x ≠ i then |Q i x| / 2 else (0 : ℚ)) =
        if x ≠ i then |Q i x| else 0 := fun x => by split_ifs <;> ring
    rw [Finset.sum_congr rfl fun x _ => e x, ← Finset.sum_filter, Finset.filter_ne']
  · have hpt : ∀ k l, ((if k = l then 0 else (if i = k then 1 else 0) +
        if i = l then sgnQ (Q k l) else 0) * if k = l then (0 : ℚ) else |Q k l| / 2) *
        (if k = l then 0 else (if j = k then 1 else 0) + if j = l then sgnQ (Q k l) else 0) =
        (if k = i then (if l = j then Q i j / 2 else 0) else 0) +
          (if k = j then (if l = i then Q i j / 2 else 0) else 0) := by
      intro k l
      by_cases hkl : k = l
      · subst hkl
        by_cases hik : k = i <;> by_cases hjk : k = j <;> simp_all
      · by_cases hik : i = k
        · subst hik
          by_cases hjl : j = l
          · subst hjl
            have : (|Q i j| / 2) * sgnQ (Q i j) = Q i j / 2 := by
              rw [div_mul_eq_mul_div, mul_comm, sgnQ_mul_abs]
            simp [hij, Ne.symm hij, this]
          · simp [hkl, hij, hjl, Ne.symm hij, Ne.symm hjl]
        · by_cases hil : i = l
          · subst hil
            by_cases hjk : j = k
            · subst hjk
              have : sgnQ (Q j i) * (|Q j i| / 2) = Q i j / 2 := by
                rw [← mul_div_assoc, sgnQ_mul_abs, hQ]
              simp [hij, Ne.symm hij, this]
            · simp [hkl, hik, hjk, Ne.symm hjk, Ne.symm hij]
          · by_cases hjk : j = k <;> by_cases hjl : j = l <;>
              simp_all [Ne.symm hik, Ne.symm hil]
    have dsum : ∀ (a b : ι) (c : ℚ),
        ∑ x, ∑ y, (if x = a then (if y = b then c else 0) else (0 : ℚ)) = c := by
      intro a b c
      rw [Finset.sum_eq_single a (fun x _ hx => by simp [hx]) (by simp)]
      simp
    rw [if_neg hij, Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => hpt k l]
    simp only [Finset.sum_add_distrib]
    rw [dsum, dsum]
    ring

/-- **B3.2 (node, proved): the dilation of a diagonally dominant defect is certified.**  Source:
LO-design.md §B.3 (the certificate replaces §4.1's "Rational triangular elimination").  Entrywise:
on the original block `Σ_rows L_{s,i} D_s L_{s,j}` is `Q_ii` for `i = j` (the weight
`Q_ii − Σ_{j≠i}|Q_ij|` plus `|Q_ij|/2` from each of the pairs `(i,j)` and `(j,i)`) and
`sgn(Q_ij)|Q_ij|/2 + sgn(Q_ji)|Q_ji|/2 = Q_ij` for `i ≠ j` (`Q` is symmetric); on the completion
block it is `I`; on the padding block and across blocks it is `0`.  Together with
`ÂᵀÂ = diag(AᵀA + XᵀX, 0, I)` the sum is `1`.  The weights are `≥ 0` by diagonal dominance. -/
theorem contrCertI_dil (A X : Matrix ι ι ℚ) (h : DiagDom (dilQ A X)) :
    ContrCertI (dilMat A X) (dilL (dilQ A X)) (dilD (dilQ A X)) := by
  have hQ : ∀ i j, dilQ A X j i = dilQ A X i j := dilQ_symm A X
  refine ⟨?_, fun a => ?_⟩
  · ext a b
    rw [Matrix.add_apply, tmul_apply_dil, tdmul_apply_dil]
    rcases a with i | i | p <;> rcases b with j | j | q <;>
      simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, dilMat, dilL, dilD, Matrix.of_apply,
        Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, if_false, mul_zero, zero_mul,
        Finset.sum_const_zero, add_zero, zero_add, Matrix.one_apply, ite_self]
    · rw [pair_sum _ hQ i j]
      simp only [mul_ite, ite_mul, mul_one, one_mul, mul_zero, zero_mul, Finset.sum_ite_eq,
        Finset.mem_univ, if_true]
      by_cases hij : i = j
      · subst hij
        simp only [if_true]
        have := dilQ_apply A X i i
        simp only [Matrix.one_apply_eq] at this
        linarith
      · simp only [hij, if_false]
        have := dilQ_apply A X i j
        simp only [Matrix.one_apply_ne hij] at this
        linarith
    all_goals first
      | done
      | (simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true];
          done)
      | (simp; done)
      | skip
    rw [← Fintype.sum_prod_type' (f := fun x y => (if ((x, y) : ι × ι) = p then (1 : ℚ) else 0) *
      if ((x, y) : ι × ι) = q then 1 else 0)]
    simp only [Prod.mk.eta, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
      if_true]
  · rcases a with i | i | ⟨i, j⟩
    · simp only [dilD]; linarith [h i]
    · simp [dilD]
    · simp only [dilD]; split_ifs <;> positivity


end Dilation

/-! ## The rounding parameters -/

/-- The grid: `N = 8(n+1)²K` (so that `4n² ≤ γN` for `γ = 1/(2K)` and `γ + n/N ≤ 1/K`). -/
def gridN (n K : ℕ) : ℕ := 8 * (n + 1) ^ 2 * K

/-- The bit bound of every stored rational at grid `N`: numerators `≤ (2n+2)N²`, denominators
dividing `2N²`. -/
def bitBN (n N : ℕ) : ℕ := Nat.size ((2 * n + 2) * N ^ 2) + Nat.size (2 * N ^ 2) + 2

/-- The bit bound at closeness `1/K`. -/
def bitB (n K : ℕ) : ℕ := bitBN n (gridN n K)

/-! ## Grid rounding -/

section Grid

/-- Rounding to the grid `1/N` (floor). -/
noncomputable def rnd (N : ℕ) (y : ℝ) : ℚ := (⌊(N : ℝ) * y⌋ : ℚ) / N

theorem rnd_mul (N : ℕ) (hN : 1 ≤ N) (y : ℝ) : rnd N y * N = ⌊(N : ℝ) * y⌋ := by
  unfold rnd
  have : (N : ℚ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  field_simp

theorem abs_floor_le (N : ℕ) {y : ℝ} (hy : |y| ≤ 1) : |⌊(N : ℝ) * y⌋| ≤ N := by
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have h1 : -(N : ℝ) ≤ N * y := by
    have := (abs_le.1 hy).1; nlinarith
  have h2 : (N : ℝ) * y ≤ N := by
    have := (abs_le.1 hy).2; nlinarith
  rw [abs_le]
  constructor
  · have : (-(N : ℤ)) ≤ ⌊(N : ℝ) * y⌋ := Int.le_floor.2 (by push_cast; exact h1)
    exact this
  · have : (⌊(N : ℝ) * y⌋ : ℝ) ≤ N := (Int.floor_le _).trans h2
    exact_mod_cast this

theorem rnd_cast (N : ℕ) (y : ℝ) : ((rnd N y : ℚ) : ℝ) = (⌊(N : ℝ) * y⌋ : ℝ) / N := by
  unfold rnd; push_cast; rfl

theorem abs_rnd_sub_le (N : ℕ) (hN : 1 ≤ N) (y : ℝ) : |((rnd N y : ℚ) : ℝ) - y| ≤ 1 / N := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  rw [rnd_cast]
  have h1 := Int.floor_le ((N : ℝ) * y)
  have h2 := Int.lt_floor_add_one ((N : ℝ) * y)
  rw [show (⌊(N : ℝ) * y⌋ : ℝ) / N - y = ((⌊(N : ℝ) * y⌋ : ℝ) - N * y) / N by
    field_simp, abs_div, abs_of_pos hNr]
  exact div_le_div_of_nonneg_right (abs_le.2 ⟨by linarith, by linarith⟩) hNr.le

theorem sizeQ_grid_le {x : ℚ} {N : ℕ} (hN : 1 ≤ N) {z : ℤ} (hz : x * N = z) (hzN : |z| ≤ N) :
    sizeQ x ≤ 2 * Nat.size N := by
  have h := CriticalCounting.Ising.Cost.sizeQ_le_of_clear (by omega : 0 < N) hz
  have h1 : z.natAbs ≤ N := by
    have : (z.natAbs : ℤ) ≤ N := by rw [Int.natCast_natAbs]; exact hzN
    exact_mod_cast this
  have := Nat.size_le_size h1
  omega

theorem size_le_bitBN (n N : ℕ) (hN : 1 ≤ N) : 2 * Nat.size N ≤ bitBN n N := by
  unfold bitBN
  have h1 : N ≤ (2 * n + 2) * N ^ 2 := by nlinarith
  have h2 : N ≤ 2 * N ^ 2 := by nlinarith
  have := Nat.size_le_size h1
  have := Nat.size_le_size h2
  omega

/-- The parameters `γ = 1/(2K)`, `N = gridN n K` satisfy the hypotheses of B3.1 and give
closeness `1/K`. -/
theorem gridN_params (n K : ℕ) (hK : 1 ≤ K) :
    1 ≤ gridN n K ∧ 4 * (n : ℝ) ^ 2 ≤ 1 / (2 * K) * (gridN n K : ℝ) ∧
      1 / (2 * (K : ℝ)) + (n : ℝ) / (gridN n K : ℝ) ≤ 1 / K := by
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hK
  have hg : ((gridN n K : ℕ) : ℝ) = 8 * ((n : ℝ) + 1) ^ 2 * K := by
    unfold gridN; push_cast; ring
  refine ⟨?_, ?_, ?_⟩
  · unfold gridN
    have : 1 ≤ (n + 1) ^ 2 := Nat.one_le_pow _ _ (Nat.succ_pos n)
    nlinarith
  · rw [hg]
    have e1 : 1 / (2 * (K : ℝ)) * (8 * ((n : ℝ) + 1) ^ 2 * K) = 4 * ((n : ℝ) + 1) ^ 2 := by
      field_simp; ring
    rw [e1]
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith
  · rw [hg]
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have h1 : (n : ℝ) / (8 * ((n : ℝ) + 1) ^ 2 * K) ≤ 1 / (8 * K) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have h2 : 1 / (2 * (K : ℝ)) + 1 / (8 * K) ≤ 1 / K := by
      rw [div_add_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) hK0]
      nlinarith
    linarith

end Grid

section Round

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem abs_mul_sub_mul_le {a b a0 b0 ε : ℝ} (ha : |a| ≤ 1) (hb0 : |b0| ≤ 1) (hea : |a - a0| ≤ ε)
    (heb : |b - b0| ≤ ε) : |a * b - a0 * b0| ≤ 2 * ε := by
  have e : a * b - a0 * b0 = a * (b - b0) + (a - a0) * b0 := by ring
  rw [e]
  have hε : 0 ≤ ε := (abs_nonneg _).trans hea
  calc |a * (b - b0) + (a - a0) * b0| ≤ |a| * |b - b0| + |a - a0| * |b0| := by
        refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_mul]
    _ ≤ 1 * ε + ε * 1 := by gcongr
    _ = 2 * ε := by ring

theorem abs_rnd_le_one (N : ℕ) (hN : 1 ≤ N) {y : ℝ} (hy : |y| ≤ 1) : |((rnd N y : ℚ) : ℝ)| ≤ 1 := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  rw [rnd_cast, abs_div, abs_of_pos hNr, div_le_one hNr]
  exact_mod_cast abs_floor_le N hy

theorem norm_mulVec_le (E : Matrix ι ι ℝ) {δ : ℝ} (hδ : 0 ≤ δ) (hE : ∀ i j, |E i j| ≤ δ)
    (x : EuclideanSpace ℝ ι) :
    ‖(WithLp.toLp 2 (E *ᵥ x.ofLp) : EuclideanSpace ℝ ι)‖ ≤ Fintype.card ι * δ * ‖x‖ := by
  have hsq : ‖(WithLp.toLp 2 (E *ᵥ x.ofLp) : EuclideanSpace ℝ ι)‖ ^ 2 ≤
      (Fintype.card ι * δ * ‖x‖) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    have hx : ‖x‖ ^ 2 = ∑ j, x.ofLp j ^ 2 := EuclideanSpace.real_norm_sq_eq x
    calc ∑ i, (E *ᵥ x.ofLp) i ^ 2 ≤ ∑ _i : ι, (∑ j, E _i j ^ 2) * ∑ j, x.ofLp j ^ 2 :=
          Finset.sum_le_sum fun i _ => by
            simp only [Matrix.mulVec, dotProduct]
            exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _
      _ ≤ ∑ _i : ι, (Fintype.card ι * δ ^ 2) * ‖x‖ ^ 2 := Finset.sum_le_sum fun i _ => by
          rw [hx]
          refine mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun _ _ => sq_nonneg _)
          calc ∑ j, E i j ^ 2 ≤ ∑ _j : ι, δ ^ 2 := Finset.sum_le_sum fun j _ => by
                rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hE i j) 2
            _ = Fintype.card ι * δ ^ 2 := by simp
      _ = (Fintype.card ι * δ * ‖x‖) ^ 2 := by simp; ring
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 hsq

/-- **B3.1 (node, proved): shrink, complete and round one contraction.**  Source: algorithm.md §4.1,
"Shrink and round the contractions with total operator error at most `η₀/(4B₀)`, preserving norm at
most one."  For a contraction `T` of `EuclideanSpace ℝ ι` (`n = |ι|`), `γ ∈ (0,1]` and a grid
`N ≥ 1` with `4n² ≤ γN` there are rational `A, X` on the grid `1/N` (numerators `≤ N`) with
`‖A − T‖ ≤ γ + n/N`, `‖A‖ ≤ 1` and `I − AᵀA − XᵀX` diagonally dominant.  Proof plan
(LO-design.md §B.3): `A₀ = (1−γ)[T]`, `X₀ᵀX₀ = (1−γ)I − A₀ᵀA₀ ⪰ 0`
(`CStarAlgebra.nonneg_iff_eq_star_mul_self`), columns of `[A₀; X₀]` have squared norm `1−γ`, so
entries are in `[−1,1]`; round with `⌊N·⌋/N`; each Gram entry moves by `≤ 4n/N`; operator norm
`≤` Frobenius `≤ n/N`. -/
theorem exists_round_contr (T : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) (hT : ‖T‖ ≤ 1)
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) {N : ℕ} (hN1 : 1 ≤ N)
    (hN : 4 * (Fintype.card ι : ℝ) ^ 2 ≤ γ * N) :
    ∃ A X : Matrix ι ι ℚ, OnGrid N A ∧ OnGrid N X ∧ DiagDom (dilQ A X) ∧
      ‖ratOpI A - T‖ ≤ γ + (Fintype.card ι : ℝ) / N ∧ ‖ratOpI A‖ ≤ 1 := by
  set n := Fintype.card ι
  have hNr : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  -- the real matrix of `T`
  set MT : Matrix ι ι ℝ := Matrix.toEuclideanLin.symm T.toLinearMap with hMT
  have hTx : ∀ x : EuclideanSpace ℝ ι, T x = WithLp.toLp 2 (MT *ᵥ x.ofLp) := fun x => by
    have : Matrix.toEuclideanLin MT = T.toLinearMap := LinearEquiv.apply_symm_apply _ _
    have h2 : Matrix.toEuclideanLin MT x = T x := congrArg (fun f => f x) this
    rw [← h2]; rfl
  have hMTx : ∀ x : ι → ℝ, ‖(WithLp.toLp 2 (MT *ᵥ x) : EuclideanSpace ℝ ι)‖ ≤
      ‖(WithLp.toLp 2 x : EuclideanSpace ℝ ι)‖ := fun x => by
    rw [← hTx]
    exact (T.le_opNorm _).trans (by nlinarith [norm_nonneg (WithLp.toLp 2 x : EuclideanSpace ℝ ι)])
  -- shrink, complete
  set A₀ : Matrix ι ι ℝ := (1 - γ) • MT with hA₀
  set Y : Matrix ι ι ℝ := (1 - γ) • (1 : Matrix ι ι ℝ) - A₀ᵀ * A₀ with hY
  have hYpsd : Y.PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun x => ?_⟩
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, hY,
        Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_one, Matrix.transpose_mul,
        Matrix.transpose_transpose]
    · rw [star_trivial]
      have hAx : A₀ *ᵥ x = (1 - γ) • (MT *ᵥ x) := by rw [hA₀, Matrix.smul_mulVec]
      have e : x ⬝ᵥ Y *ᵥ x = (1 - γ) * (x ⬝ᵥ x) - (1 - γ) ^ 2 * ((MT *ᵥ x) ⬝ᵥ (MT *ᵥ x)) := by
        rw [hY, Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec,
          dotProduct_smul, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
          Matrix.vecMul_transpose, hAx, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul,
          smul_eq_mul]
        ring
      rw [e]
      have hn1 : (MT *ᵥ x) ⬝ᵥ (MT *ᵥ x) ≤ x ⬝ᵥ x := by
        have h := hMTx x
        have h2 := pow_le_pow_left₀ (norm_nonneg _) h 2
        rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq] at h2
        simpa [dotProduct, sq] using h2
      have h0 : 0 ≤ x ⬝ᵥ x := by
        simp only [dotProduct]; exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
      have hg : 0 ≤ 1 - γ := by linarith
      nlinarith [mul_nonneg hg hγ0.le]
  open scoped MatrixOrder in
  obtain ⟨X₀, hX₀⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hYpsd.nonneg
  have hX₀' : X₀ᵀ * X₀ = Y := by rw [hX₀, Matrix.star_eq_conjTranspose]; rfl
  have hcol : A₀ᵀ * A₀ + X₀ᵀ * X₀ = (1 - γ) • (1 : Matrix ι ι ℝ) := by
    rw [hX₀', hY]; abel
  have hcol' : ∀ i, ∑ k, A₀ k i ^ 2 + ∑ k, X₀ k i ^ 2 = 1 - γ := fun i => by
    have := congrFun (congrFun hcol i) i
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply,
      Matrix.one_apply_eq, smul_eq_mul, mul_one] at this
    simpa [sq] using this
  have hA₀1 : ∀ k i, |A₀ k i| ≤ 1 := fun k i => by
    have h1 : A₀ k i ^ 2 ≤ ∑ k, A₀ k i ^ 2 :=
      Finset.single_le_sum (f := fun k => A₀ k i ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ k)
    have h2 : 0 ≤ ∑ k, X₀ k i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have := hcol' i
    rw [← sq_le_one_iff_abs_le_one]
    linarith
  have hX₀1 : ∀ k i, |X₀ k i| ≤ 1 := fun k i => by
    have h1 : X₀ k i ^ 2 ≤ ∑ k, X₀ k i ^ 2 :=
      Finset.single_le_sum (f := fun k => X₀ k i ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ k)
    have h2 : 0 ≤ ∑ k, A₀ k i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have := hcol' i
    rw [← sq_le_one_iff_abs_le_one]
    linarith
  -- round
  let A : Matrix ι ι ℚ := fun i j => rnd N (A₀ i j)
  let X : Matrix ι ι ℚ := fun i j => rnd N (X₀ i j)
  have hAg : OnGrid N A := fun i j => ⟨_, rnd_mul N hN1 _, abs_floor_le N (hA₀1 i j)⟩
  have hXg : OnGrid N X := fun i j => ⟨_, rnd_mul N hN1 _, abs_floor_le N (hX₀1 i j)⟩
  have eA : ∀ i j, |((A i j : ℚ) : ℝ) - A₀ i j| ≤ 1 / N := fun i j => abs_rnd_sub_le N hN1 _
  have eX : ∀ i j, |((X i j : ℚ) : ℝ) - X₀ i j| ≤ 1 / N := fun i j => abs_rnd_sub_le N hN1 _
  have bA : ∀ i j, |((A i j : ℚ) : ℝ)| ≤ 1 := fun i j => abs_rnd_le_one N hN1 (hA₀1 i j)
  have bX : ∀ i j, |((X i j : ℚ) : ℝ)| ≤ 1 := fun i j => abs_rnd_le_one N hN1 (hX₀1 i j)
  -- the defect is `γI` up to `4n/N`
  have hQ : ∀ i j, |((dilQ A X i j : ℚ) : ℝ) - (if i = j then γ else 0)| ≤ 4 * n / N := by
    intro i j
    have hc := congrFun (congrFun hcol i) j
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero] at hc
    rw [dilQ_apply]
    push_cast
    have e : ((1 : Matrix ι ι ℚ) i j : ℝ) - ∑ k, (A k i : ℝ) * (A k j : ℝ) -
        ∑ k, (X k i : ℝ) * (X k j : ℝ) - (if i = j then γ else 0) =
        (∑ k, (A₀ k i * A₀ k j - (A k i : ℝ) * (A k j : ℝ)) +
          ∑ k, (X₀ k i * X₀ k j - (X k i : ℝ) * (X k j : ℝ))) := by
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]
      have : ((1 : Matrix ι ι ℚ) i j : ℝ) = if i = j then 1 else 0 := by
        rw [Matrix.one_apply]; split_ifs <;> simp
      rw [this]
      split_ifs with h
      · rw [if_pos h] at hc; linarith
      · rw [if_neg h] at hc; linarith
    rw [e]
    have hk : ∀ (B B₀ : Matrix ι ι ℝ), (∀ k i, |B k i| ≤ 1) → (∀ k i, |B₀ k i| ≤ 1) →
        (∀ k i, |B k i - B₀ k i| ≤ 1 / N) →
        |∑ k, (B₀ k i * B₀ k j - B k i * B k j)| ≤ n * (2 * (1 / N)) := by
      intro B B₀ hB hB₀ hBB
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ k, |B₀ k i * B₀ k j - B k i * B k j| ≤ ∑ _k : ι, 2 * (1 / (N : ℝ)) :=
            Finset.sum_le_sum fun k _ => by
              rw [abs_sub_comm]; exact abs_mul_sub_mul_le (hB k i) (hB₀ k j) (hBB k i) (hBB k j)
        _ = n * (2 * (1 / N)) := by simp [n]
    have h1 := hk (fun k i => (A k i : ℝ)) A₀ bA hA₀1 eA
    have h2 := hk (fun k i => (X k i : ℝ)) X₀ bX hX₀1 eX
    refine (abs_add_le _ _).trans ?_
    have : (n : ℝ) * (2 * (1 / N)) + n * (2 * (1 / N)) = 4 * n / N := by ring
    linarith
  have hnN : (n : ℝ) / N ≤ γ := by
    rw [div_le_iff₀ hNr]
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · rw [h0, Nat.cast_zero]; positivity
    · have : (1 : ℝ) ≤ n := by exact_mod_cast hpos
      nlinarith
  refine ⟨A, X, hAg, hXg, fun i => ?_, ?_⟩
  · -- diagonal dominance
    have hR : ∑ j ∈ Finset.univ.erase i, |((dilQ A X i j : ℚ) : ℝ)| ≤ ((dilQ A X i i : ℚ) : ℝ) := by
      have hoff : ∀ j ∈ Finset.univ.erase i, |((dilQ A X i j : ℚ) : ℝ)| ≤ 4 * n / N := by
        intro j hj
        have := hQ i j
        rw [if_neg (Finset.ne_of_mem_erase hj).symm, sub_zero] at this
        exact this
      have hdiag := hQ i i
      rw [if_pos rfl] at hdiag
      have hd := (abs_le.1 hdiag).1
      have hsum : ∑ j ∈ Finset.univ.erase i, |((dilQ A X i j : ℚ) : ℝ)| ≤
          ((Finset.univ.erase i).card : ℝ) * (4 * n / N) := by
        have := Finset.sum_le_sum hoff
        simpa using this
      have hcard : ((Finset.univ.erase i).card : ℝ) + 1 = n := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ]
        have : 1 ≤ Fintype.card ι := Fintype.card_pos_iff.2 ⟨i⟩
        rw [Nat.cast_sub this]; push_cast; ring
      have hkey : (n : ℝ) * (4 * n / N) ≤ γ := by
        rw [show (n : ℝ) * (4 * n / N) = 4 * (n : ℝ) ^ 2 / N by ring, div_le_iff₀ hNr]
        exact hN
      have : ((Finset.univ.erase i).card : ℝ) * (4 * n / N) + 4 * n / N ≤ γ := by
        rw [show ((Finset.univ.erase i).card : ℝ) * (4 * n / N) + 4 * n / N =
          (((Finset.univ.erase i).card : ℝ) + 1) * (4 * n / N) by ring, hcard]
        exact hkey
      linarith
    exact_mod_cast hR
  · -- the operator bounds
    have hdiff : ∀ x, (ratOpI A - (1 - γ) • T) x =
        WithLp.toLp 2 ((fun i j => ((A i j : ℚ) : ℝ) - A₀ i j) *ᵥ x.ofLp) := by
      intro x
      ext i
      simp only [_root_.sub_apply, _root_.smul_apply, WithLp.ofLp_sub,
        WithLp.ofLp_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, ratOpI_apply, hTx,
        Matrix.mulVec, dotProduct, hA₀, Matrix.smul_apply, sub_mul, Finset.sum_sub_distrib,
        Finset.mul_sum, mul_assoc]
    have hop : ‖ratOpI A - (1 - γ) • T‖ ≤ n / N := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
      rw [hdiff]
      refine (norm_mulVec_le _ (by positivity) (fun i j => eA i j) x).trans (le_of_eq ?_)
      ring
    have hTγ : ‖(1 - γ) • T‖ ≤ 1 - γ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 - γ)]
      nlinarith [norm_nonneg T]
    constructor
    · have e : ratOpI A - T = (ratOpI A - (1 - γ) • T) + (-γ) • T := by
        module
      rw [e]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hγ0]
      nlinarith [norm_nonneg T]
    · have e : ratOpI A = (ratOpI A - (1 - γ) • T) + (1 - γ) • T := by abel
      rw [e]
      refine (norm_add_le _ _).trans ?_
      linarith


/-- A rational with `x·D ∈ ℤ` and `|x|·D ≤ Z` has `sizeQ x ≤ size Z + size D`. -/
theorem sizeQ_le_of_bound {x : ℚ} {D Z : ℕ} (hD : 0 < D) (hg : ∃ z : ℤ, x * D = z)
    (hZ : |x| * D ≤ Z) : sizeQ x ≤ Nat.size Z + Nat.size D := by
  obtain ⟨z, hz⟩ := hg
  have h := CriticalCounting.Ising.Cost.sizeQ_le_of_clear hD hz
  have h1 : z.natAbs ≤ Z := by
    have e : ((|z| : ℤ) : ℚ) = |x| * D := by
      rw [Int.cast_abs, ← hz, abs_mul, Nat.abs_cast]
    have : ((z.natAbs : ℤ) : ℚ) ≤ Z := by
      rw [Int.natCast_natAbs, e]; exact hZ
    exact_mod_cast this
  have := Nat.size_le_size h1
  omega

theorem grid_abs_le_one {N : ℕ} (hN1 : 1 ≤ N) {A : Matrix ι ι ℚ} (hA : OnGrid N A) (i j : ι) :
    |A i j| ≤ 1 := by
  obtain ⟨z, hz, hzN⟩ := hA i j
  have hN : (0 : ℚ) < N := by exact_mod_cast (by omega : 0 < N)
  have : |A i j| * N ≤ 1 * N := by
    rw [← Nat.abs_cast (R := ℚ) N, ← abs_mul, hz, one_mul, Nat.abs_cast]
    exact_mod_cast hzN
  exact le_of_mul_le_mul_right this hN

theorem dilQ_grid {N : ℕ} {A X : Matrix ι ι ℚ} (hA : OnGrid N A) (hX : OnGrid N X) (i j : ι) :
    ∃ z : ℤ, dilQ A X i j * (N ^ 2 : ℕ) = z := by
  choose zA hzA _ using hA
  choose zX hzX _ using hX
  refine ⟨(if i = j then (N : ℤ) ^ 2 else 0) - ∑ k, zA k i * zA k j - ∑ k, zX k i * zX k j, ?_⟩
  rw [dilQ_apply]
  push_cast
  rw [sub_mul, sub_mul, Finset.sum_mul, Finset.sum_mul]
  congr 1
  · congr 1
    · by_cases h : i = j <;> simp [h, Matrix.one_apply]
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [← hzA k i, ← hzA k j]; ring
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [← hzX k i, ← hzX k j]; ring

theorem abs_dilQ_le {N : ℕ} (hN1 : 1 ≤ N) {A X : Matrix ι ι ℚ} (hA : OnGrid N A)
    (hX : OnGrid N X) (i j : ι) : |dilQ A X i j| ≤ 2 * Fintype.card ι + 1 := by
  rw [dilQ_apply]
  have h1 : |(1 : Matrix ι ι ℚ) i j| ≤ 1 := by
    by_cases h : i = j <;> simp [h, Matrix.one_apply]
  have h2 : |∑ k, A k i * A k j| ≤ Fintype.card ι := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ k, |A k i * A k j| ≤ ∑ _k : ι, (1 : ℚ) := Finset.sum_le_sum fun k _ => by
          rw [abs_mul]
          exact mul_le_one₀ (grid_abs_le_one hN1 hA k i) (abs_nonneg _)
            (grid_abs_le_one hN1 hA k j)
      _ = Fintype.card ι := by simp
  have h3 : |∑ k, X k i * X k j| ≤ Fintype.card ι := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ k, |X k i * X k j| ≤ ∑ _k : ι, (1 : ℚ) := Finset.sum_le_sum fun k _ => by
          rw [abs_mul]
          exact mul_le_one₀ (grid_abs_le_one hN1 hX k i) (abs_nonneg _)
            (grid_abs_le_one hN1 hX k j)
      _ = Fintype.card ι := by simp
  obtain ⟨a1, b1⟩ := abs_le.1 h1
  obtain ⟨a2, b2⟩ := abs_le.1 h2
  obtain ⟨a3, b3⟩ := abs_le.1 h3
  rw [abs_le]
  constructor <;> linarith

theorem dilQ_diag_le_one (A X : Matrix ι ι ℚ) (i : ι) : dilQ A X i i ≤ 1 := by
  rw [dilQ_apply]
  have h1 : 0 ≤ ∑ k, A k i * A k i := Finset.sum_nonneg fun k _ => mul_self_nonneg _
  have h2 : 0 ≤ ∑ k, X k i * X k i := Finset.sum_nonneg fun k _ => mul_self_nonneg _
  simp only [Matrix.one_apply_eq]
  linarith

theorem sizeQ_le_two_of {x : ℚ} (h : x = 0 ∨ x = 1 ∨ x = -1) : sizeQ x ≤ 2 := by
  rcases h with rfl | rfl | rfl
  · simp
  · simp
  · rw [CriticalCounting.Ising.Cost.sizeQ_neg]; simp

theorem two_le_bitBN (n N : ℕ) : 2 ≤ bitBN n N := by unfold bitBN; omega

/-- **B3.3 (node, proved): bit lengths of the dilation and its certificate.**  Entries of `dilMat` are
grid values `z/N` (`|z| ≤ N`), `0` or `1`; entries of `dilL` are `0, ±1`; the weights `dilD` are
`(Q_ii − Σ|Q_ij|) ∈ [0, 1]` and `|Q_ij|/2 ≤ n + 1/2` with `Q·N²` integral, or `0`, `1`.  With
`sizeQ_le_of_clear` (denominator `2N²`) every value has `sizeQ ≤ bitBN n N`. -/
theorem dil_sizeQ_le {A X : Matrix ι ι ℚ} {N : ℕ} (hN1 : 1 ≤ N) (hA : OnGrid N A)
    (hX : OnGrid N X) (hdd : DiagDom (dilQ A X)) :
    (∀ a b, sizeQ (dilMat A X a b) ≤ bitBN (Fintype.card ι) N ∧
        sizeQ (dilL (dilQ A X) a b) ≤ bitBN (Fintype.card ι) N) ∧
      ∀ a, sizeQ (dilD (dilQ A X) a) ≤ bitBN (Fintype.card ι) N := by
  set n := Fintype.card ι
  have h2 := two_le_bitBN n N
  have hN0 : 0 < N := by omega
  have hNq : (0 : ℚ) < N := by exact_mod_cast hN0
  -- grid values of the matrices
  have hgrid : ∀ {B : Matrix ι ι ℚ}, OnGrid N B → ∀ i j, sizeQ (B i j) ≤ bitBN n N := by
    intro B hB i j
    obtain ⟨z, hz, hzN⟩ := hB i j
    exact (sizeQ_grid_le hN1 hz hzN).trans (size_le_bitBN n N hN1)
  -- bit bound for denominators `2N²`
  set D : ℕ := 2 * N ^ 2
  have hD0 : 0 < D := by positivity
  have hDbound : ∀ x : ℚ, (∃ z : ℤ, x * D = z) → |x| * D ≤ ((2 * n + 2) * N ^ 2 : ℕ) →
      sizeQ x ≤ bitBN n N := by
    intro x hg hZ
    have := sizeQ_le_of_bound hD0 hg hZ
    rw [show D = 2 * N ^ 2 from rfl] at this
    unfold bitBN; omega
  refine ⟨fun a b => ⟨?_, ?_⟩, fun a => ?_⟩
  · rcases a with i | i | p <;> rcases b with j | j | q
    · exact hgrid hA i j
    · simp only [dilMat, Matrix.of_apply]; rw [CriticalCounting.Ising.Cost.sizeQ_zero]; omega
    · simp only [dilMat, Matrix.of_apply]; rw [CriticalCounting.Ising.Cost.sizeQ_zero]; omega
    · exact hgrid hX i j
    · simp only [dilMat, Matrix.of_apply]; rw [CriticalCounting.Ising.Cost.sizeQ_zero]; omega
    · simp only [dilMat, Matrix.of_apply]; rw [CriticalCounting.Ising.Cost.sizeQ_zero]; omega
    · simp only [dilMat, Matrix.of_apply]; rw [CriticalCounting.Ising.Cost.sizeQ_zero]; omega
    · simp only [dilMat, Matrix.of_apply]; rw [CriticalCounting.Ising.Cost.sizeQ_zero]; omega
    · simp only [dilMat, Matrix.of_apply]
      refine (sizeQ_le_two_of ?_).trans h2
      split_ifs <;> simp
  · refine (sizeQ_le_two_of ?_).trans h2
    rcases a with i | i | ⟨i, j⟩
    · simp only [dilL, Matrix.of_apply]; split_ifs <;> simp
    · simp only [dilL, Matrix.of_apply]; split_ifs <;> simp
    · simp only [dilL, Matrix.of_apply]
      by_cases hij : i = j
      · simp [hij]
      · rw [if_neg hij]
        by_cases hb : b = Sum.inl i
        · have : b ≠ Sum.inl j := by rw [hb]; simpa using hij
          simp [hb, hij]
        · rw [if_neg hb, zero_add]
          split_ifs
          · unfold sgnQ; split_ifs <;> simp
          · simp
  · rcases a with i | i | ⟨i, j⟩
    · -- the diagonal weight
      apply hDbound
      · obtain ⟨zi, hzi⟩ := dilQ_grid hA hX i i
        choose zj hzj using fun j => dilQ_grid hA hX i j
        refine ⟨2 * (zi - ∑ j ∈ Finset.univ.erase i, |zj j|), ?_⟩
        have e1 : dilQ A X i i * (2 * (N : ℚ) ^ 2) = 2 * (zi : ℚ) := by rw [← hzi]; push_cast; ring
        have e2 : ∀ j, |dilQ A X i j| * (2 * (N : ℚ) ^ 2) = 2 * |(zj j : ℚ)| := fun j => by
          rw [← hzj j, abs_mul, abs_of_nonneg (by positivity : (0 : ℚ) ≤ ((N ^ 2 : ℕ) : ℚ))]
          push_cast; ring
        simp only [dilD, D]
        push_cast
        rw [sub_mul, Finset.sum_mul, e1, Finset.sum_congr rfl (fun j _ => e2 j), ← Finset.mul_sum]
        ring
      · have hd := hdd i
        have hle := dilQ_diag_le_one A X i
        have h0 : 0 ≤ dilD (dilQ A X) (Sum.inl i) := by simp only [dilD]; linarith
        have h1 : dilD (dilQ A X) (Sum.inl i) ≤ 1 := by
          simp only [dilD]
          have : 0 ≤ ∑ j ∈ Finset.univ.erase i, |dilQ A X i j| :=
            Finset.sum_nonneg fun _ _ => abs_nonneg _
          linarith
        rw [abs_of_nonneg h0]
        have hD : ((D : ℕ) : ℚ) ≤ (((2 * n + 2) * N ^ 2 : ℕ) : ℚ) := by
          simp only [D]; push_cast; nlinarith [sq_nonneg (N : ℚ)]
        calc dilD (dilQ A X) (Sum.inl i) * (D : ℚ) ≤ 1 * (D : ℚ) :=
              mul_le_mul_of_nonneg_right h1 (by positivity)
          _ ≤ _ := by rw [one_mul]; exact hD
    · simp only [dilD]; rw [CriticalCounting.Ising.Cost.sizeQ_one]; exact h2
    · simp only [dilD]
      split_ifs with hij
      · rw [CriticalCounting.Ising.Cost.sizeQ_zero]; omega
      · apply hDbound
        · obtain ⟨z, hz⟩ := dilQ_grid hA hX i j
          refine ⟨|z|, ?_⟩
          simp only [D]
          push_cast at hz ⊢
          rw [← hz, abs_mul, abs_of_nonneg (by positivity : (0 : ℚ) ≤ (N : ℚ) ^ 2)]
          ring
        · have hb := abs_dilQ_le hN1 hA hX i j
          rw [abs_div, abs_abs, abs_two]
          simp only [D]
          push_cast
          have : |dilQ A X i j| / 2 * (2 * (N : ℚ) ^ 2) = |dilQ A X i j| * (N : ℚ) ^ 2 := by ring
          rw [this]
          have hN2 : (0 : ℚ) ≤ (N : ℚ) ^ 2 := by positivity
          nlinarith

/-- **B3.4 (node, proved): rounding a unit vector.**  `x = ⌊N(1−γ)u⌋/N` with `γ = 1/(2K)`,
`N = gridN n K`: `Σ x_i² ≤ 1` (since `√n/N ≤ γ`), `‖x − u‖ ≤ γ + √n/N ≤ 1/K`, entries `z/N` with
`|z| ≤ N`. -/
theorem exists_vecRound (u : EuclideanSpace ℝ ι) (hu : ‖u‖ ≤ 1) {K : ℕ} (hK : 1 ≤ K) :
    ∃ x : ι → ℚ, ∑ i, x i ^ 2 ≤ 1 ∧ ‖u - ratVecI x‖ ≤ 1 / K ∧
      ∀ i, sizeQ (x i) ≤ bitB (Fintype.card ι) K := by
  set n := Fintype.card ι
  set N := gridN n K
  obtain ⟨hN1, hNγ, hclose⟩ := gridN_params n K hK
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hK
  set γ : ℝ := 1 / (2 * K) with hγ
  have hγ0 : 0 < γ := by positivity
  have hγ1 : γ ≤ 1 := by
    rw [hγ, div_le_one (by positivity)]
    have : (1 : ℝ) ≤ K := by exact_mod_cast hK
    linarith
  have hNr : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hcoord : ∀ i, |(1 - γ) * u.ofLp i| ≤ 1 := fun i => by
    rw [abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 - γ)]
    have : |u.ofLp i| ≤ 1 := by
      have := PiLp.norm_apply_le u i
      rw [Real.norm_eq_abs] at this
      linarith
    nlinarith [abs_nonneg (u.ofLp i)]
  -- the rounding error
  have hw : ‖ratVecI (fun i => rnd N ((1 - γ) * u.ofLp i)) - (1 - γ) • u‖ ≤ n / N := by
    have hsq : ‖ratVecI (fun i => rnd N ((1 - γ) * u.ofLp i)) - (1 - γ) • u‖ ^ 2 ≤ (n / N) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      calc ∑ i, ((ratVecI (fun i => rnd N ((1 - γ) * u.ofLp i)) - (1 - γ) • u).ofLp i) ^ 2
          ≤ ∑ _i : ι, (1 / (N : ℝ)) ^ 2 := Finset.sum_le_sum fun i _ => by
            simp only [WithLp.ofLp_sub, WithLp.ofLp_smul, Pi.sub_apply, Pi.smul_apply,
              smul_eq_mul, ratVecI_apply]
            have := abs_rnd_sub_le N hN1 ((1 - γ) * u.ofLp i)
            rw [← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) this 2
        _ = n * (1 / (N : ℝ)) ^ 2 := by simp [n]
        _ ≤ (n / N) ^ 2 := by
            have e : ((n : ℝ) / N) ^ 2 = (n : ℝ) ^ 2 * (1 / (N : ℝ)) ^ 2 := by ring
            rw [e]
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            rcases Nat.eq_zero_or_pos n with h0 | hpos
            · simp [h0]
            · have : (1 : ℝ) ≤ n := by exact_mod_cast hpos
              nlinarith
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 hsq
  have hnN : (n : ℝ) / N ≤ γ := by
    have : γ + n / N ≤ 2 * γ := by
      have h2 : 1 / (K : ℝ) = 2 * γ := by rw [hγ]; field_simp
      rw [← h2]; exact hclose
    linarith
  have hnorm : ‖ratVecI (fun i => rnd N ((1 - γ) * u.ofLp i))‖ ≤ 1 := by
    have e : ratVecI (fun i => rnd N ((1 - γ) * u.ofLp i)) =
        (ratVecI (fun i => rnd N ((1 - γ) * u.ofLp i)) - (1 - γ) • u) + (1 - γ) • u := by abel
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 - γ)]
    nlinarith
  refine ⟨fun i => rnd N ((1 - γ) * u.ofLp i), ?_, ?_, fun i => ?_⟩
  rotate_right
  · -- sizes
    exact (sizeQ_grid_le hN1 (rnd_mul N hN1 _) (abs_floor_le N (hcoord i))).trans
      (size_le_bitBN n N hN1)
  · have h2 : ‖ratVecI (fun i => rnd N ((1 - γ) * u.ofLp i))‖ ^ 2 ≤ 1 := by
      have := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
      simpa using this
    rw [EuclideanSpace.real_norm_sq_eq] at h2
    simp only [ratVecI_apply] at h2
    exact_mod_cast h2
  · have e : u - ratVecI (fun i => rnd N ((1 - γ) * u.ofLp i)) =
        γ • u - (ratVecI (fun i => rnd N ((1 - γ) * u.ofLp i)) - (1 - γ) • u) := by
      rw [sub_smul, one_smul]; abel
    rw [e]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hγ0]
    have : γ * ‖u‖ ≤ γ := by nlinarith [norm_nonneg u]
    linarith

/-- **B3 core (proved from B3.1 and B3.3): one certified rational dilation per contraction.**
For a contraction `T` and `K ≥ 1` there are rational `A, X` with `I − AᵀA − XᵀX` diagonally
dominant (so `dilMat A X` is certified, `contrCertI_dil`), `‖T − A‖ ≤ 1/K`, `‖A‖ ≤ 1`, and all
entries of the dilation and its certificate of bit length `≤ bitB n K`. -/
theorem exists_certDil (T : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) (hT : ‖T‖ ≤ 1)
    {K : ℕ} (hK : 1 ≤ K) :
    ∃ A X : Matrix ι ι ℚ, DiagDom (dilQ A X) ∧ ‖T - ratOpI A‖ ≤ 1 / K ∧ ‖ratOpI A‖ ≤ 1 ∧
      (∀ a b, sizeQ (dilMat A X a b) ≤ bitB (Fintype.card ι) K ∧
        sizeQ (dilL (dilQ A X) a b) ≤ bitB (Fintype.card ι) K) ∧
      ∀ a, sizeQ (dilD (dilQ A X) a) ≤ bitB (Fintype.card ι) K := by
  obtain ⟨hN1, hN, hclose⟩ := gridN_params (Fintype.card ι) K hK
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hK
  obtain ⟨A, X, hA, hX, hdd, hAT, hA1⟩ := exists_round_contr T hT (γ := 1 / (2 * K))
    (by positivity) (by
      rw [div_le_one (by positivity)]
      have : (1 : ℝ) ≤ K := by exact_mod_cast hK
      linarith) hN1 hN
  obtain ⟨hs, hsD⟩ := dil_sizeQ_le hN1 hA hX hdd
  exact ⟨A, X, hdd, by rw [norm_sub_rev]; exact hAT.trans hclose, hA1, hs, hsD⟩

end Round

end LOT

end CritFPTAS
