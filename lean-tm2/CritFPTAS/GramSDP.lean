import CritFPTAS.Gram
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Matrix.Order

/-!
# The best linear value over contraction products is the square root of a Gram program

Source: `proof/algorithm.md` §4 (the semidefinite linear oracle), packet D3 of
`paper/audit/brief.md`.

Objective prefixes are given by cores `C j i : r × r` (layer `j`, letter `i ∈ Fin m`), an initial
vector `f` and a final vector `e` (exterior dimensions one). For contraction data `(u, v, A)` in a
real inner product space `E` (`‖u‖, ‖v‖ ≤ 1`, `‖A j i‖ ≤ 1`, any width), the aggregate vectors are
`X_0[p] = f_p u`, `X_{j+1}[p] = ∑_i ∑_q C j i p q · A j i (X_j[q])`, and the objective after `k`
layers is `⟨v, ∑_p e_p X_k[p]⟩`; expanding the recursion this is the matrix-product functional
`∑_words (e^T C⋯C f) ⟨v, A⋯A u⟩` of the source.

The Gram program has variables `G_j` (`r × r`) and `H_j` (`(m·r) × (m·r)`) with
`G_0 ⪯ f fᵀ`, `H_j ⪰ 0`, `H_j[i,i] ⪯ G_j` for each letter `i`, and `G_{j+1} = V_j H_j V_jᵀ`
(`V_j = [C j 1 ⋯ C j m]`); its value is `eᵀ G_k e`.

* `mpObjective_le_sqrt_sdp`: every contraction product gives a feasible point with objective
  `≤ √(eᵀ G_k e)`.
* `sqrt_sdp_le_mpObjective`: every feasible point is attained up to `≥` by contraction data of
  width `m·r + 1`.

Hence the supremum of the objective over contraction products of arbitrary width equals the square
root of the Gram program's supremum, and is attained at width `m·r + 1` — the "polynomial width"
claim of `proof/algorithm.md` §4.1. (Rational precision and the ellipsoid method are not covered.)
-/

namespace CritFPTAS

open RealInnerProductSpace Matrix

variable {m r : ℕ}

section Objective

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Aggregate vectors of a contraction product against the objective prefixes. -/
noncomputable def agg (C : ℕ → Fin m → Matrix (Fin r) (Fin r) ℝ) (f : Fin r → ℝ)
    (A : ℕ → Fin m → E →L[ℝ] E) (u : E) : ℕ → Fin r → E
  | 0, p => f p • u
  | j + 1, p => ∑ i, ∑ q, C j i p q • A j i (agg C f A u j q)

/-- The linear objective `⟨v, ∑_p e_p X_k[p]⟩`. -/
noncomputable def mpObjective (C : ℕ → Fin m → Matrix (Fin r) (Fin r) ℝ) (f e : Fin r → ℝ)
    (k : ℕ) (A : ℕ → Fin m → E →L[ℝ] E) (u v : E) : ℝ :=
  ⟪v, ∑ p, e p • agg C f A u k p⟫

/-- Contraction data. -/
def IsContractionData (k : ℕ) (A : ℕ → Fin m → E →L[ℝ] E) (u v : E) : Prop :=
  ‖u‖ ≤ 1 ∧ ‖v‖ ≤ 1 ∧ ∀ j < k, ∀ i, ‖A j i‖ ≤ 1

end Objective

/-- Feasibility for the Gram program after `k` layers. -/
def SDPFeasible (C : ℕ → Fin m → Matrix (Fin r) (Fin r) ℝ) (f : Fin r → ℝ) (k : ℕ)
    (G : ℕ → Matrix (Fin r) (Fin r) ℝ) (H : ℕ → Matrix (Fin m × Fin r) (Fin m × Fin r) ℝ) :
    Prop :=
  (Matrix.vecMulVec f f - G 0).PosSemidef ∧
  ∀ j < k, (H j).PosSemidef ∧
    (∀ i : Fin m, (G j - Matrix.of fun q q' => H j (i, q) (i, q')).PosSemidef) ∧
    G (j + 1) = Matrix.of fun p p' =>
      ∑ a : Fin m × Fin r, ∑ b : Fin m × Fin r, C j a.1 p a.2 * H j a b * C j b.1 p' b.2

section GramSDPHelpers

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Inner product of two linear combinations of the same family. -/
private lemma gramSDP_inner_sum_smul {ι : Type*} [Fintype ι] (Y : ι → F) (c d : ι → ℝ) :
    ⟪∑ a, c a • Y a, ∑ b, d b • Y b⟫ = ∑ a, ∑ b, c a * ⟪Y a, Y b⟫ * d b := by
  rw [sum_inner]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [real_inner_smul_left, inner_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [real_inner_smul_right]
  ring

/-- The quadratic form of a Gram matrix is the squared norm of the linear combination. -/
private lemma gramSDP_dot_gram {ι : Type*} [Fintype ι] (Y : ι → F) (c : ι → ℝ) :
    c ⬝ᵥ ((Matrix.of fun a b => ⟪Y a, Y b⟫) *ᵥ c) = ‖∑ a, c a • Y a‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, gramSDP_inner_sum_smul]
  simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

/-- Gram matrices are positive semidefinite. -/
private lemma gramSDP_posSemidef_gram {ι : Type*} [Fintype ι] (Y : ι → F) :
    (Matrix.of fun a b => ⟪Y a, Y b⟫).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun c => ?_⟩
  · ext a b
    simp [Matrix.conjTranspose_apply, real_inner_comm]
  · rw [star_trivial, gramSDP_dot_gram]
    positivity

open scoped MatrixOrder in
/-- Every positive semidefinite real matrix is the Gram matrix of vectors in a Euclidean space
(of dimension one more than the index set; the extra coordinate is unused here). -/
private lemma gramSDP_exists_gram {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (hM : M.PosSemidef) :
    ∃ y : ι → EuclideanSpace ℝ (Option ι), ∀ a b, ⟪y a, y b⟫ = M a b := by
  obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hM.nonneg
  refine ⟨fun a => WithLp.toLp 2 (fun o => Option.elim o 0 (fun c => B c a)), fun a b => ?_⟩
  rw [hB, PiLp.inner_apply, Fintype.sum_option]
  simp [Matrix.mul_apply, Matrix.star_eq_conjTranspose, mul_comm]

end GramSDPHelpers

/-- Candidate aggregate vectors built from prescribed images `Y`. -/
private noncomputable def gramSDP_vec {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (C : ℕ → Fin m → Matrix (Fin r) (Fin r) ℝ) (f : Fin r → ℝ) (u : F)
    (Y : ℕ → Fin m × Fin r → F) : ℕ → Fin r → F
  | 0, p => f p • u
  | j + 1, p => ∑ i, ∑ q, C j i p q • Y j (i, q)

/-- **Upper bound.** Every contraction product (any inner product space, any width) yields a
feasible point of the Gram program whose value dominates the square of its objective. -/
theorem mpObjective_le_sqrt_sdp {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (C : ℕ → Fin m → Matrix (Fin r) (Fin r) ℝ) (f e : Fin r → ℝ) (k : ℕ)
    (A : ℕ → Fin m → E →L[ℝ] E) (u v : E) (hA : IsContractionData k A u v) :
    ∃ G H, SDPFeasible C f k G H ∧
      mpObjective C f e k A u v ≤ Real.sqrt (e ⬝ᵥ (G k *ᵥ e)) := by
  obtain ⟨hu, hv, hAc⟩ := hA
  refine ⟨fun j => Matrix.of fun p p' => ⟪agg C f A u j p, agg C f A u j p'⟫,
    fun j => Matrix.of fun a b =>
      ⟪A j a.1 (agg C f A u j a.2), A j b.1 (agg C f A u j b.2)⟫,
    ⟨?_, fun j hj => ⟨?_, fun i => ?_, ?_⟩⟩, ?_⟩
  · have hrw : Matrix.vecMulVec f f - (Matrix.of fun p p' => ⟪agg C f A u 0 p, agg C f A u 0 p'⟫)
        = (1 - ‖u‖ ^ 2) • Matrix.vecMulVec f f := by
      ext p p'
      simp only [agg, Matrix.sub_apply, Matrix.of_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
        real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, smul_eq_mul]
      ring
    rw [hrw]
    refine Matrix.PosSemidef.smul ?_ ?_
    · simpa using Matrix.posSemidef_vecMulVec_self_star f
    · have : ‖u‖ ^ 2 ≤ 1 := by
        calc ‖u‖ ^ 2 ≤ 1 ^ 2 := by gcongr
          _ = 1 := one_pow 2
      linarith
  · exact gramSDP_posSemidef_gram _
  · have hcon := (exists_contraction_iff_posSemidef (agg C f A u j)
      (fun q => A j i (agg C f A u j q))).mp ⟨A j i, hAc j hj i, fun _ => rfl⟩
    convert hcon using 1
    ext q q'
    simp only [Matrix.sub_apply, Matrix.of_apply]
  · ext p p'
    have hXs : ∀ p, agg C f A u (j + 1) p =
        ∑ a : Fin m × Fin r, C j a.1 p a.2 • A j a.1 (agg C f A u j a.2) := fun p => by
      rw [agg]
      exact (Fintype.sum_prod_type' (fun i q => C j i p q • A j i (agg C f A u j q))).symm
    simp only [Matrix.of_apply]
    rw [hXs, hXs, gramSDP_inner_sum_smul]
  · set Z := ∑ p, e p • agg C f A u k p with hZ
    show ⟪v, Z⟫ ≤ _
    rw [gramSDP_dot_gram, Real.sqrt_sq (norm_nonneg _)]
    calc ⟪v, Z⟫ ≤ ‖v‖ * ‖Z‖ := real_inner_le_norm _ _
      _ ≤ 1 * ‖Z‖ := by gcongr
      _ = ‖Z‖ := one_mul _

/-- **Attainment.** Every feasible point of the Gram program is matched (from above) by contraction
data of width `m·r + 1`. -/
theorem sqrt_sdp_le_mpObjective (C : ℕ → Fin m → Matrix (Fin r) (Fin r) ℝ) (f e : Fin r → ℝ)
    (k : ℕ) (G : ℕ → Matrix (Fin r) (Fin r) ℝ)
    (H : ℕ → Matrix (Fin m × Fin r) (Fin m × Fin r) ℝ) (hF : SDPFeasible C f k G H) :
    ∃ (A : ℕ → Fin m → EuclideanSpace ℝ (Option (Fin m × Fin r)) →L[ℝ]
          EuclideanSpace ℝ (Option (Fin m × Fin r)))
      (u v : EuclideanSpace ℝ (Option (Fin m × Fin r))),
      IsContractionData k A u v ∧ Real.sqrt (e ⬝ᵥ (G k *ᵥ e)) ≤ mpObjective C f e k A u v := by
  classical
  obtain ⟨hG0, hF⟩ := hF
  -- Gram realizations of the `H j`.
  have hYex : ∀ j, ∃ Y : Fin m × Fin r → EuclideanSpace ℝ (Option (Fin m × Fin r)),
      j < k → ∀ a b, ⟪Y a, Y b⟫ = H j a b := by
    intro j
    by_cases hj : j < k
    · obtain ⟨y, hy⟩ := gramSDP_exists_gram (H j) (hF j hj).1
      exact ⟨y, fun _ => hy⟩
    · exact ⟨0, fun h => absurd h hj⟩
  choose Y hY using hYex
  set u : EuclideanSpace ℝ (Option (Fin m × Fin r)) := EuclideanSpace.single none 1 with hu_def
  have hu : ‖u‖ = 1 := by simp [hu_def]
  set X := gramSDP_vec C f u Y with hX_def
  have hX0 : ∀ p p', ⟪X 0 p, X 0 p'⟫ = Matrix.vecMulVec f f p p' := by
    intro p p'
    simp only [hX_def, gramSDP_vec, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq, hu, Matrix.vecMulVec_apply]
    ring
  have hXs : ∀ j < k, ∀ p p', ⟪X (j + 1) p, X (j + 1) p'⟫ = G (j + 1) p p' := by
    intro j hj p p'
    have hsum : ∀ p, X (j + 1) p = ∑ a : Fin m × Fin r, C j a.1 p a.2 • Y j a := fun p => by
      simp only [hX_def, gramSDP_vec]
      exact (Fintype.sum_prod_type' (fun i q => C j i p q • Y j (i, q))).symm
    rw [hsum, hsum, gramSDP_inner_sum_smul, (hF j hj).2.2, Matrix.of_apply]
    simp only [hY j hj]
  -- The prescribed images are dominated, so contractions exist.
  have hdiff : ∀ j < k, ∀ i : Fin m,
      (Matrix.of fun q q' => ⟪X j q, X j q'⟫ - ⟪Y j (i, q), Y j (i, q')⟫).PosSemidef := by
    intro j hj i
    rcases j with _ | j
    · have hrw : (Matrix.of fun q q' => ⟪X 0 q, X 0 q'⟫ - ⟪Y 0 (i, q), Y 0 (i, q')⟫) =
          (Matrix.vecMulVec f f - G 0) + (G 0 - Matrix.of fun q q' => H 0 (i, q) (i, q')) := by
        ext q q'
        simp only [Matrix.of_apply, Matrix.add_apply, Matrix.sub_apply, hX0, hY 0 hj]
        ring
      rw [hrw]
      exact hG0.add ((hF 0 hj).2.1 i)
    · have hrw : (Matrix.of fun q q' => ⟪X (j + 1) q, X (j + 1) q'⟫ -
          ⟪Y (j + 1) (i, q), Y (j + 1) (i, q')⟫) =
          G (j + 1) - Matrix.of fun q q' => H (j + 1) (i, q) (i, q') := by
        ext q q'
        simp only [Matrix.of_apply, Matrix.sub_apply, hXs j (by omega), hY (j + 1) hj]
      rw [hrw]
      exact (hF (j + 1) hj).2.1 i
  have hAex : ∀ j (i : Fin m), ∃ B : EuclideanSpace ℝ (Option (Fin m × Fin r)) →L[ℝ]
      EuclideanSpace ℝ (Option (Fin m × Fin r)),
      j < k → ‖B‖ ≤ 1 ∧ ∀ q, B (X j q) = Y j (i, q) := by
    intro j i
    by_cases hj : j < k
    · obtain ⟨B, hB, hBx⟩ := (exists_contraction_iff_posSemidef (X j)
        (fun q => Y j (i, q))).mpr (hdiff j hj i)
      exact ⟨B, fun _ => ⟨hB, hBx⟩⟩
    · exact ⟨0, fun h => absurd h hj⟩
  choose A hA using hAex
  -- The aggregate vectors of `A` are the `X j`.
  have hagg : ∀ j ≤ k, agg C f A u j = X j := by
    intro j
    induction j with
    | zero => intro _; funext p; simp [agg, hX_def, gramSDP_vec]
    | succ j ih =>
      intro hj
      have hAj : ∀ i q, A j i (X j q) = Y j (i, q) := fun i q => (hA j i (by omega)).2 q
      funext p
      rw [agg, ih (by omega)]
      simp only [hAj]
      rfl
  set Z := ∑ p, e p • X k p with hZ_def
  have hZ : e ⬝ᵥ (G k *ᵥ e) ≤ ‖Z‖ ^ 2 := by
    have hPSD : ((Matrix.of fun p p' => ⟪X k p, X k p'⟫) - G k).PosSemidef := by
      rcases Nat.eq_zero_or_pos k with hk | hk
      · rw [hk]
        convert hG0 using 1
        ext p p'
        simp only [Matrix.sub_apply, Matrix.of_apply, hX0]
      · obtain ⟨k', hk'⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
        have hrw : (Matrix.of fun p p' => ⟪X k p, X k p'⟫) = G k := by
          ext p p'
          rw [Matrix.of_apply]
          subst hk'
          exact hXs k' (by omega) p p'
        rw [hrw, sub_self]
        exact Matrix.PosSemidef.zero
    have h := hPSD.dotProduct_mulVec_nonneg e
    rw [star_trivial, Matrix.sub_mulVec, dotProduct_sub, gramSDP_dot_gram] at h
    linarith
  refine ⟨A, u, ‖Z‖⁻¹ • Z, ⟨hu.le, ?_, fun j hj i => (hA j i hj).1⟩, ?_⟩
  · rw [norm_smul, norm_inv, norm_norm]
    rcases eq_or_ne ‖Z‖ 0 with h0 | h0
    · simp [h0]
    · rw [inv_mul_cancel₀ h0]
  · have hobj : mpObjective C f e k A u (‖Z‖⁻¹ • Z) = ‖Z‖ := by
      rw [mpObjective, hagg k le_rfl, ← hZ_def, real_inner_smul_left, real_inner_self_eq_norm_sq]
      rcases eq_or_ne ‖Z‖ 0 with h0 | h0
      · simp [h0]
      · field_simp
    rw [hobj]
    calc Real.sqrt (e ⬝ᵥ (G k *ᵥ e)) ≤ Real.sqrt (‖Z‖ ^ 2) := Real.sqrt_le_sqrt hZ
      _ = ‖Z‖ := Real.sqrt_sq (norm_nonneg _)

end CritFPTAS
