import CritFPTAS.SCTransportStmts
import CritFPTAS.SCTransportN_res
import CritFPTAS.IntegT4Spec

/-!
# SC-TRANSPORT-A node [Q5S] `q5_square`: proof from [Q5P]

`q5_square_proof hd h_q5_poly : Q5SStmt d`, where `Q5SStmt d` is the Prop form of the frozen node
`SCTransport.q5_square` (`SCTransportNodes.lean:384`; identity checked by `rfl` in `StmtCheck.lean`)
and `h_q5_poly : Q5PStmt d` is the frozen node `SCTransport.q5_poly` (`[Q5P]`, the only
`may_assume` of report §14). `q5_square_verbatim` restates the same implication with both
statements written out verbatim as in `SCTransportNodes.lean`.

Source: transport.md §3: "The spectral theorem applied to the square function proves (Q5)", with
"`Σ_{j≥0} |Q_j(z) − z^{m_j}|² ≤ C(1−z)` (`−1 ≤ z ≤ 1`)" ([Q5P]).

## Proof

`P₀ = SCGen.holdP0 G d` is real symmetric (`holdP0_transpose`), hence Hermitian; let `φ_i` be the
orthonormal eigenbasis (`Matrix.IsHermitian.eigenvectorBasis`) with eigenvalues `μ_i`.
1. `|μ_i| ≤ 1`: at a maximizer `x₀` of `|φ_i|`, `|μ_i||φ_i(x₀)| ≤ Σ_y P₀(x₀,y)|φ_i(y)| ≤ |φ_i(x₀)|`
   (`P₀ ≥ 0`, row sums one).
2. `N_j φ_i = Q_j(μ_i) φ_i` by two-step induction on the common recurrence; `P₀^m φ_i = μ_i^m φ_i`.
   So `A_j = N_j − P₀^{m_j}` acts by `a_{j,i} = Q_j(μ_i) − μ_i^{m_j}`.
3. With `c_i = ⟨φ_i, f⟩`: `⟨φ_k, A_j f⟩ = a_{j,k} c_k` (eigen-expansion plus orthonormality), hence
   by Parseval `Σ_x (A_j f)(x)² = Σ_i a_{j,i}² c_i²`, and `𝓔(f) = Σ_i (1 − μ_i) c_i²`.
4. [Q5P] at `z = μ_i` gives the summability of `j ↦ a_{j,i}²` and `Σ_j a_{j,i}² ≤ C(1 − μ_i)`.
   Per-`x` summability: `(A_j f)(x)² ≤ Σ_i a_{j,i}² c_i²`. Then swap the finite sums with `tsum`.

## Reuse

`SCTransport.holdP0_transpose`, `holdP0_nonneg`, `holdP0_rowsum` (`SCTransportN_res`);
`Walks.dot_eigen_expand` (`WalksSpectral`, root); `I4.onb_ortho`, `I4.onb_parseval`
(`IntegT4Spec`, root); Mathlib `Matrix.IsHermitian.eigenvectorBasis`, `mulVec_eigenvectorBasis`,
`Finset.exists_max_image`, `Finset.abs_sum_le_sum_abs`, `Summable.of_nonneg_of_le`,
`Summable.tsum_finsetSum`, `summable_sum`, `tsum_mul_right`, `Real.sq_sqrt`.

AI work, not human-reviewed. Imports only sorry-free modules.
-/

set_option linter.unusedSectionVars false

namespace CritFPTAS
namespace SCTransport

open Finset Matrix

/-! Helpers, in the sub-namespace `Q5SAux` to avoid name clashes at assembly. -/
namespace Q5SAux

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ}

/-- `P₀` is Hermitian (it is real symmetric). -/
lemma holdP0_isHermitian : (SCGen.holdP0 G d).IsHermitian := by
  unfold Matrix.IsHermitian
  rw [Matrix.conjTranspose_eq_transpose_of_trivial]
  exact holdP0_transpose G

/-- On an eigenvector of `P₀` with eigenvalue `μ`, `N_j` acts by `Q_j(μ)`: the matrix recurrence
of `nbMat` and the scalar recurrence of `qPoly` agree (transport.md §3, "`N_j = Q_j(P₀)`"). -/
lemma nbMat_mulVec_eigen (φ : V → ℝ) (μ : ℝ) (hφ : SCGen.holdP0 G d *ᵥ φ = μ • φ) (j : ℕ) :
    nbMat G d j *ᵥ φ = qPoly d j μ • φ := by
  suffices h : ∀ j, nbMat G d j *ᵥ φ = qPoly d j μ • φ ∧
      nbMat G d (j + 1) *ᵥ φ = qPoly d (j + 1) μ • φ from (h j).1
  intro j
  induction j with
  | zero =>
    refine ⟨?_, ?_⟩
    · simp only [nbMat, qPoly, one_mulVec, one_smul]
    · simp only [nbMat, qPoly]; exact hφ
  | succ j ih =>
    refine ⟨ih.2, ?_⟩
    have e1 : nbMat G d (j + 2) = (d : ℝ)⁻¹ •
        (((d : ℝ) + 1) • (SCGen.holdP0 G d * nbMat G d (j + 1)) - nbMat G d j) := rfl
    have e2 : qPoly d (j + 2) μ =
        (d : ℝ)⁻¹ * (((d : ℝ) + 1) * μ * qPoly d (j + 1) μ - qPoly d j μ) := rfl
    rw [show j + 1 + 1 = j + 2 from rfl, e1, e2, smul_mulVec, sub_mulVec, smul_mulVec,
      ← mulVec_mulVec, ih.2, mulVec_smul, hφ, ih.1]
    ext x
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    ring

/-- Powers act on eigenvectors by powers of the eigenvalue. -/
lemma pow_mulVec_eigen (A : Matrix V V ℝ) (φ : V → ℝ) (μ : ℝ) (hφ : A *ᵥ φ = μ • φ) (m : ℕ) :
    (A ^ m) *ᵥ φ = μ ^ m • φ := by
  induction m with
  | zero => rw [pow_zero, pow_zero, one_mulVec, one_smul]
  | succ m ih =>
    rw [pow_succ' A m, ← mulVec_mulVec, ih, mulVec_smul, hφ, smul_smul, ← pow_succ]

/-- Eigenvalues of `P₀` lie in `[−1, 1]` (`P₀ ≥ 0` with row sums one). -/
lemma eig_abs_le_one (hdeg : ∀ v, G.degree v ≤ d + 1) (φ : V → ℝ) (μ : ℝ)
    (hφ : SCGen.holdP0 G d *ᵥ φ = μ • φ) (hne : φ ≠ 0) : |μ| ≤ 1 := by
  have hV : (univ : Finset V).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty, Finset.univ_eq_empty_iff] at h
    exact hne (funext fun x => (h.false x).elim)
  obtain ⟨x₀, -, hx₀⟩ := Finset.exists_max_image univ (fun x => |φ x|) hV
  have h1 : μ * φ x₀ = ∑ y, SCGen.holdP0 G d x₀ y * φ y := by
    have := congrFun hφ x₀
    simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at this
    linarith
  have hpos : 0 < |φ x₀| := by
    refine lt_of_le_of_ne (abs_nonneg _) fun h => hne (funext fun y => ?_)
    exact abs_nonpos_iff.mp ((hx₀ y (mem_univ y)).trans h.symm.le)
  have h2 : |μ| * |φ x₀| ≤ 1 * |φ x₀| := by
    rw [← abs_mul, h1, one_mul]
    calc |∑ y, SCGen.holdP0 G d x₀ y * φ y|
        ≤ ∑ y, |SCGen.holdP0 G d x₀ y * φ y| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ y, SCGen.holdP0 G d x₀ y * |φ y| := by
          refine sum_congr rfl fun y _ => ?_
          rw [abs_mul, abs_of_nonneg (holdP0_nonneg G hdeg x₀ y)]
      _ ≤ ∑ y, SCGen.holdP0 G d x₀ y * |φ x₀| :=
          sum_le_sum fun y _ =>
            mul_le_mul_of_nonneg_left (hx₀ y (mem_univ y)) (holdP0_nonneg G hdeg x₀ y)
      _ = |φ x₀| := by rw [← sum_mul, holdP0_rowsum, one_mul]
  exact le_of_mul_le_mul_right h2 hpos

end Q5SAux

open Q5SAux in
/-- **[Q5S]** (proof of the frozen node `q5_square` from the frozen node `q5_poly`). -/
theorem q5_square_proof {d : ℕ} (hd : 2 ≤ d) (h_q5_poly : Q5PStmt d) : Q5SStmt d := by
  obtain ⟨C, hC0, hpoly⟩ := h_q5_poly
  refine ⟨C, hC0, fun V _ _ G _ hdeg f => ?_⟩
  set P := SCGen.holdP0 G d with hP
  have hH : P.IsHermitian := holdP0_isHermitian G
  set U := hH.eigenvectorBasis with hU
  set μ := hH.eigenvalues with hμ
  have hφ : ∀ i, P *ᵥ ⇑(U i) = μ i • ⇑(U i) := fun i => hH.mulVec_eigenvectorBasis i
  have hne : ∀ i, (⇑(U i) : V → ℝ) ≠ 0 := by
    intro i h
    have h1 := I4.onb_ortho U i i
    rw [if_pos rfl] at h1
    simp [h] at h1
  have hμb : ∀ i, -1 ≤ μ i ∧ μ i ≤ 1 := fun i =>
    abs_le.mp (eig_abs_le_one G hdeg _ _ (hφ i) (hne i))
  -- the action of `A_j = N_j − P₀^{m_j}` on the eigenbasis
  set a : ℕ → V → ℝ := fun j i => qPoly d j (μ i) - μ i ^ mIdx d j with ha
  have hA : ∀ j i, (nbMat G d j - P ^ mIdx d j) *ᵥ ⇑(U i) = a j i • ⇑(U i) := by
    intro j i
    rw [sub_mulVec, nbMat_mulVec_eigen G _ _ (hφ i), pow_mulVec_eigen _ _ _ (hφ i), ← sub_smul]
  set c : V → ℝ := fun i => ⇑(U i) ⬝ᵥ f with hc
  set g : ℕ → V → ℝ := fun j => (nbMat G d j - P ^ mIdx d j) *ᵥ f with hg
  have hortho : ∀ i k, ⇑(U i) ⬝ᵥ ⇑(U k) = if i = k then 1 else 0 := fun i k =>
    I4.onb_ortho U i k
  have hcoef : ∀ j k, ∑ p, U k p * g j p = a j k * c k := by
    intro j k
    have h1 := Walks.dot_eigen_expand hH (nbMat G d j - P ^ mIdx d j) (a j) (hA j) (⇑(U k)) f
    calc ∑ p, U k p * g j p = ⇑(U k) ⬝ᵥ g j := rfl
      _ = ∑ i, a j i * (⇑(U i) ⬝ᵥ ⇑(U k)) * (⇑(U i) ⬝ᵥ f) := h1
      _ = a j k * c k := by
          simp only [hortho, mul_ite, mul_one, mul_zero, ite_mul, zero_mul]
          rw [Finset.sum_ite_eq' univ k]
          simp [hc]
  -- Parseval
  have hpars : ∀ j, ∑ x, g j x ^ 2 = ∑ i, a j i ^ 2 * c i ^ 2 := by
    intro j
    rw [← I4.onb_parseval U (g j)]
    refine sum_congr rfl fun i _ => ?_
    rw [hcoef]; ring
  have hsumm_i : ∀ i, Summable (fun j => a j i ^ 2) := fun i =>
    (hpoly (μ i) (hμb i).1 (hμb i).2).1
  have hS : Summable (fun j => ∑ i, a j i ^ 2 * c i ^ 2) :=
    summable_sum fun i _ => (hsumm_i i).mul_right _
  have hsummx : ∀ x, Summable (fun j => g j x ^ 2) := fun x =>
    Summable.of_nonneg_of_le (fun j => sq_nonneg _) (fun j => by
      rw [← hpars j]
      exact single_le_sum (f := fun y => g j y ^ 2) (fun y _ => sq_nonneg _) (mem_univ x)) hS
  -- the energy in the eigenbasis
  have hE : SCGen.energyP0 G d f = ∑ i, (1 - μ i) * c i ^ 2 := by
    have h1 : ∀ i, (1 - P) *ᵥ ⇑(U i) = (1 - μ i) • ⇑(U i) := by
      intro i; rw [sub_mulVec, one_mulVec, hφ i, sub_smul, one_smul]
    have h2 := Walks.dot_eigen_expand hH (1 - P) (fun i => 1 - μ i) h1 f f
    unfold SCGen.energyP0
    rw [h2]
    refine sum_congr rfl fun i _ => ?_
    simp only [hc]; ring
  refine ⟨hsummx, ?_⟩
  have herr : ∀ x, errFn G d f x ^ 2 = ∑' j, g j x ^ 2 := fun x => by
    unfold errFn
    exact Real.sq_sqrt (tsum_nonneg fun j => sq_nonneg _)
  calc ∑ x, errFn G d f x ^ 2 = ∑ x, ∑' j, g j x ^ 2 := sum_congr rfl fun x _ => herr x
    _ = ∑' j, ∑ x, g j x ^ 2 := (Summable.tsum_finsetSum fun x _ => hsummx x).symm
    _ = ∑' j, ∑ i, a j i ^ 2 * c i ^ 2 := tsum_congr hpars
    _ = ∑ i, ∑' j, a j i ^ 2 * c i ^ 2 :=
        Summable.tsum_finsetSum fun i _ => (hsumm_i i).mul_right _
    _ = ∑ i, (∑' j, a j i ^ 2) * c i ^ 2 := sum_congr rfl fun i _ => tsum_mul_right
    _ ≤ ∑ i, (C * (1 - μ i)) * c i ^ 2 :=
        sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_right (hpoly (μ i) (hμb i).1 (hμb i).2).2 (sq_nonneg _)
    _ = C * ∑ i, (1 - μ i) * c i ^ 2 := by
        rw [mul_sum]; exact sum_congr rfl fun i _ => by ring
    _ = C * SCGen.energyP0 G d f := by rw [hE]

/-- **[Q5S]**, with the frozen statements of `q5_poly` (hypothesis) and `q5_square` (conclusion)
written out verbatim as in `SCTransportNodes.lean:376` and `:384`. -/
theorem q5_square_verbatim {d : ℕ} (hd : 2 ≤ d)
    (h_q5_poly : ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℝ, -1 ≤ z → z ≤ 1 →
      Summable (fun j : ℕ => (qPoly d j z - z ^ mIdx d j) ^ 2) ∧
        ∑' j : ℕ, (qPoly d j z - z ^ mIdx d j) ^ 2 ≤ C * (1 - z)) :
    ∃ C : ℝ, 0 ≤ C ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) → ∀ f : V → ℝ,
        (∀ x, Summable (fun j : ℕ =>
          (((nbMat G d j - SCGen.holdP0 G d ^ mIdx d j) *ᵥ f) x) ^ 2)) ∧
        ∑ x, errFn G d f x ^ 2 ≤ C * SCGen.energyP0 G d f :=
  q5_square_proof hd h_q5_poly

end SCTransport
end CritFPTAS
