import CritFPTAS.LOPercLemmas

/-!
# loperc node A6 `reg_inner_ball` (the inner ball)

Frozen statement: `LOPercNodes.lean` (`CritFPTAS.LOPerc.reg_inner_ball`, v1, line 119, sha256
`d8536ef4…`); design report `formalization/reports/LOPERC-design.md` §3–§4, §13.
`may_assume`: A2 `ccp_stack_norm` (taken as the explicit hypothesis `H_ccp_stack_norm`, whose type
is the frozen statement of A2 universally quantified over its explicit arguments, verbatim).

Source: learner.md Lemma 6, "Let `H^s_j := (ε/2) I_{N_j}`, let `H*` be feasible, let `λ ∈ (0,1]`,
and put `H^λ := (1−λ)H* + λH^s` and `ρ := λε / (2(1 + θ²))`. Suppose `Σ_j ‖H_j − H^λ_j‖²_F ≤ ρ²`.
Then `H` is feasible and `Val(H) ≥ (1−λ)Val(H*) − θ²c²ρ`".

## Proof

Write `H = (1−λ)H* + λH^s + Δ` (`ribPt`) and `Q(M, x) = xᵀMx`.

* Every layer has `‖Δ_j‖²_F ≤ ρ²` (one summand of `frobSq Δ`), hence `|Q(Δ_j, y)| ≤ ρ‖y‖²`
  (`rib_qf_abs_le`, Cauchy–Schwarz `Finset.sum_mul_sq_le_sq_mul_sq` on the index pairs), and the
  same for every diagonal block (`rib_blk_frob_le`).
* `‖V_kᵀx‖² ≤ θ²‖x‖²` (`rib_vt_bound`) from A2 (`‖V_k w‖² ≤ θ²‖w‖²`) by duality:
  `‖Vᵀx‖² = ⟨x, VVᵀx⟩ ≤ ‖x‖‖VVᵀx‖ ≤ θ‖x‖‖Vᵀx‖`.
* `G_0` does not depend on the point and `Q(G_0, x) = (fᵀx)² ≥ 0`; `Q(G_{k+1}(H), x) =
  Q(H_k, V_kᵀx)` (`rib_qf_gR_succ`), affine in `H_k`, with `Q(H^s_k, y) = (ε/2)‖y‖²`.  Hence for
  every layer (`rib_gR_lower`): `Q(G_j(H), x) ≥ (1−λ)Q(G_j(H*), x) − ρθ²‖x‖²`.
* `H_j ⪰ 0`: `Q(H_j, x) ≥ (1−λ)·0 + (λε/2 − ρ)‖x‖² ≥ 0`.
* `S_{j,i}(H) ⪰ 0`: `Q(S_{j,i}(H), x) ≥ (1−λ)Q(S_{j,i}(H*), x) + (λε/2 − ρ(1+θ²))‖x‖² ≥ 0`, the
  slack being exactly `0`.
* Value: `Val(H) = Q(G_t(H), e) ≥ (1−λ)Val(H*) − ρθ²‖e‖² ≥ (1−λ)Val(H*) − θ²c²ρ`.

The hypotheses `hnd`, `hccp` are used only through A2.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.LOPerc.N

open Matrix
open CritFPTAS.KLA
open scoped RealInnerProductSpace
open CriticalCounting.Ising.Cost

/-! ## 1. Quadratic forms -/

/-- The quadratic form as a double sum. -/
theorem rib_qf_eq_sum {ι : Type*} [Fintype ι] (M : Matrix ι ι ℝ) (x : ι → ℝ) :
    x ⬝ᵥ (M *ᵥ x) = ∑ a, ∑ b, M a b * (x a * x b) := by
  simp only [dotProduct, mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

/-- **Cauchy–Schwarz for a quadratic form**: `(xᵀMx)² ≤ ‖M‖²_F ‖x‖⁴`. -/
theorem rib_qf_sq_le {ι : Type*} [Fintype ι] (M : Matrix ι ι ℝ) (x : ι → ℝ) :
    (x ⬝ᵥ (M *ᵥ x)) ^ 2 ≤ (∑ a, ∑ b, M a b ^ 2) * (∑ a, x a ^ 2) ^ 2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (ι × ι))
    (fun p => M p.1 p.2) (fun p => x p.1 * x p.2)
  simp only [Fintype.sum_prod_type] at h
  rw [rib_qf_eq_sum]
  have e : (∑ a, x a ^ 2) ^ 2 = ∑ a, ∑ b, (x a * x b) ^ 2 := by
    rw [sq (∑ a, x a ^ 2), Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  rw [e]
  exact h

/-- `|xᵀMx| ≤ ρ‖x‖²` when `‖M‖²_F ≤ ρ²`. -/
theorem rib_qf_abs_le {ι : Type*} [Fintype ι] (M : Matrix ι ι ℝ) (x : ι → ℝ) {ρ : ℝ}
    (hρ : 0 ≤ ρ) (hM : ∑ a, ∑ b, M a b ^ 2 ≤ ρ ^ 2) : |x ⬝ᵥ (M *ᵥ x)| ≤ ρ * ∑ a, x a ^ 2 := by
  have hx : 0 ≤ ∑ a, x a ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  refine abs_le_of_sq_le_sq ?_ (mul_nonneg hρ hx)
  calc (x ⬝ᵥ (M *ᵥ x)) ^ 2 ≤ (∑ a, ∑ b, M a b ^ 2) * (∑ a, x a ^ 2) ^ 2 := rib_qf_sq_le M x
    _ ≤ ρ ^ 2 * (∑ a, x a ^ 2) ^ 2 := mul_le_mul_of_nonneg_right hM (sq_nonneg _)
    _ = (ρ * ∑ a, x a ^ 2) ^ 2 := by ring

theorem rib_qf_ge {ι : Type*} [Fintype ι] (M : Matrix ι ι ℝ) (x : ι → ℝ) {ρ : ℝ}
    (hρ : 0 ≤ ρ) (hM : ∑ a, ∑ b, M a b ^ 2 ≤ ρ ^ 2) : -(ρ * ∑ a, x a ^ 2) ≤ x ⬝ᵥ (M *ᵥ x) :=
  (abs_le.1 (rib_qf_abs_le M x hρ hM)).1

theorem rib_qf_le {ι : Type*} [Fintype ι] (M : Matrix ι ι ℝ) (x : ι → ℝ) {ρ : ℝ}
    (hρ : 0 ≤ ρ) (hM : ∑ a, ∑ b, M a b ^ 2 ≤ ρ ^ 2) : x ⬝ᵥ (M *ᵥ x) ≤ ρ * ∑ a, x a ^ 2 :=
  (abs_le.1 (rib_qf_abs_le M x hρ hM)).2

/-- The quadratic form of `αA + βB + C`. -/
theorem rib_qf_comb {ι : Type*} [Fintype ι] (α β : ℝ) (A B C : Matrix ι ι ℝ) (x : ι → ℝ) :
    x ⬝ᵥ ((fun a b => α * A a b + β * B a b + C a b : Matrix ι ι ℝ) *ᵥ x) =
      α * (x ⬝ᵥ (A *ᵥ x)) + β * (x ⬝ᵥ (B *ᵥ x)) + x ⬝ᵥ (C *ᵥ x) := by
  have e : (fun a b => α * A a b + β * B a b + C a b : Matrix ι ι ℝ) = α • A + β • B + C := by
    ext a b
    simp
  rw [e, Matrix.add_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
    dotProduct_add, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]

/-! ## 2. Blocks and the strict point -/

section Obj

variable {V : Type} [DecidableEq V] {d : ℕ}

/-- A sub-sum over one block of the `finProdFinEquiv` layout. -/
theorem rib_sum_fpf_le {m r : ℕ} (g : Fin (m * r) → ℝ) (hg : ∀ a, 0 ≤ g a) (i : Fin m) :
    ∑ q : Fin r, g (finProdFinEquiv (i, q)) ≤ ∑ a, g a := by
  rw [← finProdFinEquiv.sum_comp g, Fintype.sum_prod_type]
  exact Finset.single_le_sum (f := fun i' => ∑ q : Fin r, g (finProdFinEquiv (i', q)))
    (fun i' _ => Finset.sum_nonneg fun q _ => hg _) (Finset.mem_univ i)

/-- The Frobenius norm of a diagonal block is at most that of the matrix. -/
theorem rib_blk_frob_le (o : ObjRepT V d) (M : Matrix (Fin (nH o)) (Fin (nH o)) ℝ)
    (i : Fin o.ent.length) : ∑ q, ∑ q', blkR o M i q q' ^ 2 ≤ ∑ a, ∑ b, M a b ^ 2 :=
  calc ∑ q, ∑ q', blkR o M i q q' ^ 2 ≤ ∑ q, ∑ b, M (finProdFinEquiv (i, q)) b ^ 2 :=
        Finset.sum_le_sum fun q _ => rib_sum_fpf_le (fun b => M (finProdFinEquiv (i, q)) b ^ 2)
          (fun _ => sq_nonneg _) i
    _ ≤ ∑ a, ∑ b, M a b ^ 2 := rib_sum_fpf_le (fun a => ∑ b, M a b ^ 2)
          (fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) i

/-- `Q(H^s_j, x) = (ε/2)‖x‖²`. -/
theorem rib_qf_hs (o : ObjRepT V d) (t : ℕ) (εq : ℚ) (j : Fin t) (x : Fin (nH o) → ℝ) :
    x ⬝ᵥ (ptR (hsPt o t εq) j *ᵥ x) = (εq : ℝ) / 2 * ∑ a, x a ^ 2 := by
  rw [rib_qf_eq_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single a (fun b _ hb => by simp [ptR, hsPt, Fin.val_inj, Ne.symm hb])
    (by simp)]
  simp only [ptR, hsPt, if_true]
  push_cast
  ring

/-- `Q(H^s_j[i,i], x) = (ε/2)‖x‖²`. -/
theorem rib_qf_blk_hs (o : ObjRepT V d) (t : ℕ) (εq : ℚ) (j : Fin t) (i : Fin o.ent.length)
    (x : Fin o.r → ℝ) :
    x ⬝ᵥ (blkR o (ptR (hsPt o t εq) j) i *ᵥ x) = (εq : ℝ) / 2 * ∑ q, x q ^ 2 := by
  rw [rib_qf_eq_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Finset.sum_eq_single q (fun q' _ hq => by simp [blkR, ptR, hsPt, Fin.val_inj, Ne.symm hq])
    (by simp)]
  simp only [blkR, ptR, hsPt, if_true]
  push_cast
  ring

/-! ## 3. The layer matrices `G_j` and the constraint matrices -/

/-- `Q(G_0, x) = (fᵀx)² ≥ 0`. -/
theorem rib_qf_gR_zero_nonneg (o : ObjRepT V d) (t : ℕ) (H : PtR o t) (x : Fin o.r → ℝ) :
    0 ≤ x ⬝ᵥ (gR o t H 0 *ᵥ x) := by
  have e : x ⬝ᵥ (gR o t H 0 *ᵥ x) = (∑ p, ((o.f p : ℚ) : ℝ) * x p) ^ 2 := by
    rw [rib_qf_eq_sum, sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun p' _ => ?_
    simp only [gR]
    ring
  rw [e]
  exact sq_nonneg _

/-- `Q(G_{k+1}(H), x) = Q(H_k, V_kᵀ x)`. -/
theorem rib_qf_gR_succ (o : ObjRepT V d) (t : ℕ) (H : PtR o t) (k : ℕ) (hk : k < t)
    (x : Fin o.r → ℝ) :
    x ⬝ᵥ (gR o t H (k + 1) *ᵥ x) =
      ((vmatR o k)ᵀ *ᵥ x) ⬝ᵥ (H ⟨k, hk⟩ *ᵥ ((vmatR o k)ᵀ *ᵥ x)) := by
  have e0 : gR o t H (k + 1) =
      fun p p' => ∑ a, vmatR o k p a * ∑ b, H ⟨k, hk⟩ a b * vmatR o k p' b :=
    dif_pos hk
  have e : gR o t H (k + 1) = vmatR o k * (H ⟨k, hk⟩ * (vmatR o k)ᵀ) := by
    rw [e0]
    ext p p'
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
  rw [e, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec x (vmatR o k), ← mulVec_transpose]

/-- `Q(S_{j,i}(H), x) = Q(G_j, x) + ε‖x‖² − Q(H_j[i,i], x)`. -/
theorem rib_qf_sR (o : ObjRepT V d) (t : ℕ) (ε : ℝ) (H : PtR o t) (j : Fin t)
    (i : Fin o.ent.length) (x : Fin o.r → ℝ) :
    x ⬝ᵥ (sR o t ε H j i *ᵥ x) =
      x ⬝ᵥ (gR o t H j *ᵥ x) + ε * ∑ q, x q ^ 2 - x ⬝ᵥ (blkR o (H j) i *ᵥ x) := by
  have e : sR o t ε H j i =
      gR o t H j + ε • (1 : Matrix (Fin o.r) (Fin o.r) ℝ) - blkR o (H j) i := by
    ext q q'
    by_cases hq : q = q'
    · subst hq; simp [sR]
    · simp [sR, hq, Matrix.one_apply_ne hq]
  rw [e, Matrix.sub_mulVec, Matrix.add_mulVec, dotProduct_sub, dotProduct_add, Matrix.smul_mulVec,
    Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
  simp only [dotProduct, sq]

/-- **The `V_kᵀ` bound by duality** from `‖V w‖² ≤ θ²‖w‖²` (A2). -/
theorem rib_vt_bound {r n : ℕ} (Vm : Matrix (Fin r) (Fin n) ℝ) {θ : ℝ}
    (h : ∀ w : Fin n → ℝ, ∑ p, (∑ a, Vm p a * w a) ^ 2 ≤ θ ^ 2 * ∑ a, w a ^ 2)
    (x : Fin r → ℝ) : ∑ a, (Vmᵀ *ᵥ x) a ^ 2 ≤ θ ^ 2 * ∑ p, x p ^ 2 := by
  have hS : ∑ a, (Vmᵀ *ᵥ x) a ^ 2 = ∑ p, x p * ∑ a, Vm p a * (Vmᵀ *ᵥ x) a := by
    have e : (Vmᵀ *ᵥ x) ⬝ᵥ (Vmᵀ *ᵥ x) = x ⬝ᵥ (Vm *ᵥ (Vmᵀ *ᵥ x)) := by
      rw [dotProduct_mulVec x Vm, mulVec_transpose]
    have e2 : x ⬝ᵥ (Vm *ᵥ (Vmᵀ *ᵥ x)) = ∑ p, x p * ∑ a, Vm p a * (Vmᵀ *ᵥ x) a := rfl
    rw [← e2, ← e]
    simp only [dotProduct, sq]
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ x
    (fun p => ∑ a, Vm p a * (Vmᵀ *ᵥ x) a)
  rw [← hS] at hCS
  have hy2 := h (Vmᵀ *ᵥ x)
  have hS0 : 0 ≤ ∑ a, (Vmᵀ *ᵥ x) a ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hX0 : 0 ≤ ∑ p, x p ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h1 : (∑ a, (Vmᵀ *ᵥ x) a ^ 2) ^ 2 ≤
      (∑ p, x p ^ 2) * (θ ^ 2 * ∑ a, (Vmᵀ *ᵥ x) a ^ 2) :=
    hCS.trans (mul_le_mul_of_nonneg_left hy2 hX0)
  rcases hS0.lt_or_eq with hpos | hzero
  · refine le_of_mul_le_mul_left ?_ hpos
    calc (∑ a, (Vmᵀ *ᵥ x) a ^ 2) * (∑ a, (Vmᵀ *ᵥ x) a ^ 2)
        = (∑ a, (Vmᵀ *ᵥ x) a ^ 2) ^ 2 := by ring
      _ ≤ (∑ p, x p ^ 2) * (θ ^ 2 * ∑ a, (Vmᵀ *ᵥ x) a ^ 2) := h1
      _ = (∑ a, (Vmᵀ *ᵥ x) a ^ 2) * (θ ^ 2 * ∑ p, x p ^ 2) := by ring
  · rw [← hzero]
    exact mul_nonneg (sq_nonneg θ) hX0

/-! ## 4. The perturbed mixed point -/

/-- **The point `H = (1−λ)H* + λH^s + Δ`** of the frozen statement. -/
noncomputable def ribPt (o : ObjRepT V d) (t : ℕ) (εq : ℚ) (lam : ℝ) (Hst Δ : PtR o t) :
    PtR o t :=
  fun j a b => (1 - lam) * Hst j a b + lam * ptR (hsPt o t εq) j a b + Δ j a b

theorem rib_qf_pt (o : ObjRepT V d) (t : ℕ) (εq : ℚ) (lam : ℝ) (Hst Δ : PtR o t) (j : Fin t)
    (x : Fin (nH o) → ℝ) :
    x ⬝ᵥ (ribPt o t εq lam Hst Δ j *ᵥ x) =
      (1 - lam) * (x ⬝ᵥ (Hst j *ᵥ x)) + lam * ((εq : ℝ) / 2 * ∑ a, x a ^ 2) +
        x ⬝ᵥ (Δ j *ᵥ x) := by
  rw [← rib_qf_hs o t εq j x]
  exact rib_qf_comb (1 - lam) lam (Hst j) (ptR (hsPt o t εq) j) (Δ j) x

theorem rib_qf_blk_pt (o : ObjRepT V d) (t : ℕ) (εq : ℚ) (lam : ℝ) (Hst Δ : PtR o t)
    (j : Fin t) (i : Fin o.ent.length) (x : Fin o.r → ℝ) :
    x ⬝ᵥ (blkR o (ribPt o t εq lam Hst Δ j) i *ᵥ x) =
      (1 - lam) * (x ⬝ᵥ (blkR o (Hst j) i *ᵥ x)) + lam * ((εq : ℝ) / 2 * ∑ q, x q ^ 2) +
        x ⬝ᵥ (blkR o (Δ j) i *ᵥ x) := by
  rw [← rib_qf_blk_hs o t εq j i x]
  exact rib_qf_comb (1 - lam) lam (blkR o (Hst j) i) (blkR o (ptR (hsPt o t εq) j) i)
    (blkR o (Δ j) i) x

/-- **Every layer matrix moves by at most `ρθ²‖x‖²` below the mix.** -/
theorem rib_gR_lower (o : ObjRepT V d) (t : ℕ) (εq : ℚ) (hε : 0 ≤ (εq : ℝ)) {lam θ ρ : ℝ}
    (hlam : 0 ≤ lam) (hlam1 : lam ≤ 1) (hρ0 : 0 ≤ ρ)
    (hV : ∀ k < t, ∀ x : Fin o.r → ℝ, ∑ a, ((vmatR o k)ᵀ *ᵥ x) a ^ 2 ≤ θ ^ 2 * ∑ p, x p ^ 2)
    (Hst Δ : PtR o t) (hlay : ∀ j, ∑ a, ∑ b, Δ j a b ^ 2 ≤ ρ ^ 2) (j : ℕ) (x : Fin o.r → ℝ) :
    (1 - lam) * (x ⬝ᵥ (gR o t Hst j *ᵥ x)) - ρ * θ ^ 2 * ∑ p, x p ^ 2 ≤
      x ⬝ᵥ (gR o t (ribPt o t εq lam Hst Δ) j *ᵥ x) := by
  have hS : 0 ≤ ∑ p, x p ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hρθS : 0 ≤ ρ * θ ^ 2 * ∑ p, x p ^ 2 := mul_nonneg (mul_nonneg hρ0 (sq_nonneg θ)) hS
  cases j with
  | zero =>
    have e : gR o t (ribPt o t εq lam Hst Δ) 0 = gR o t Hst 0 := rfl
    rw [e]
    have h0 := rib_qf_gR_zero_nonneg o t Hst x
    have h1 := mul_nonneg hlam h0
    linarith
  | succ k =>
    by_cases hk : k < t
    · rw [rib_qf_gR_succ o t Hst k hk, rib_qf_gR_succ o t (ribPt o t εq lam Hst Δ) k hk,
        rib_qf_pt]
      have hy := hV k hk x
      have hΔ := rib_qf_ge (Δ ⟨k, hk⟩) ((vmatR o k)ᵀ *ᵥ x) hρ0 (hlay _)
      have hY : 0 ≤ ∑ a, ((vmatR o k)ᵀ *ᵥ x) a ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      have h1 : 0 ≤ lam * ((εq : ℝ) / 2 * ∑ a, ((vmatR o k)ᵀ *ᵥ x) a ^ 2) :=
        mul_nonneg hlam (mul_nonneg (by linarith) hY)
      have h2 : ρ * ∑ a, ((vmatR o k)ᵀ *ᵥ x) a ^ 2 ≤ ρ * (θ ^ 2 * ∑ p, x p ^ 2) :=
        mul_le_mul_of_nonneg_left hy hρ0
      nlinarith
    · have e1 : gR o t (ribPt o t εq lam Hst Δ) (k + 1) = 0 := by simp [gR, hk]
      have e2 : gR o t Hst (k + 1) = 0 := by simp [gR, hk]
      rw [e1, e2]
      simp only [Matrix.zero_mulVec, dotProduct_zero, mul_zero, zero_sub, neg_nonpos]
      exact hρθS

/-- **A6 with abstract `θ`, `ρ`** (`ρ(1 + θ²) = λε/2`). -/
theorem rib_core (o : ObjRepT V d) (t : ℕ) {εq : ℚ} (hε : 0 < (εq : ℝ)) {lam c θ ρ : ℝ}
    (hlam : 0 < lam) (hlam1 : lam ≤ 1) (hρ0 : 0 ≤ ρ)
    (hslack : ρ * (1 + θ ^ 2) = lam * (εq : ℝ) / 2)
    (hV : ∀ k < t, ∀ x : Fin o.r → ℝ, ∑ a, ((vmatR o k)ᵀ *ᵥ x) a ^ 2 ≤ θ ^ 2 * ∑ p, x p ^ 2)
    (hc : ∑ p, ((o.e p : ℚ) : ℝ) ^ 2 ≤ c ^ 2) (Hst : PtR o t) (hst : RegFeas o t εq 0 Hst)
    (Δ : PtR o t) (hlay : ∀ j, ∑ a, ∑ b, Δ j a b ^ 2 ≤ ρ ^ 2) :
    RegFeas o t εq ((1 - lam) * valR o t Hst - θ ^ 2 * c ^ 2 * ρ)
      (ribPt o t εq lam Hst Δ) := by
  have hlam0 : 0 ≤ 1 - lam := by linarith
  have hρle : ρ ≤ lam * (εq : ℝ) / 2 := by
    rw [← hslack]; nlinarith [mul_nonneg hρ0 (sq_nonneg θ)]
  refine ⟨?_, ?_, ?_⟩
  · -- `H_j ⪰ 0`
    intro j x
    rw [rib_qf_pt]
    have hS : 0 ≤ ∑ a, x a ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have h1 := mul_nonneg hlam0 (hst.1 j x)
    have h2 := rib_qf_ge (Δ j) x hρ0 (hlay j)
    have h3 := mul_le_mul_of_nonneg_right hρle hS
    nlinarith
  · -- `S_{j,i}(H) ⪰ 0`
    intro j i x
    rw [rib_qf_sR, rib_qf_blk_pt]
    have hst' := hst.2.1 j i x
    rw [rib_qf_sR] at hst'
    have hS : 0 ≤ ∑ q, x q ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hg := rib_gR_lower o t εq hε.le hlam.le hlam1 hρ0 hV Hst Δ hlay (j : ℕ) x
    have hb := rib_qf_le (blkR o (Δ j) i) x hρ0 ((rib_blk_frob_le o (Δ j) i).trans (hlay j))
    have h3 := mul_nonneg hlam0 hst'
    have hsl : ρ * θ ^ 2 * ∑ q, x q ^ 2 + ρ * ∑ q, x q ^ 2 =
        lam * (εq : ℝ) / 2 * ∑ q, x q ^ 2 := by
      rw [← hslack]; ring
    nlinarith
  · -- the value
    have hv := rib_gR_lower o t εq hε.le hlam.le hlam1 hρ0 hV Hst Δ hlay t
      (fun p => ((o.e p : ℚ) : ℝ))
    have e1 : valR o t (ribPt o t εq lam Hst Δ) =
        (fun p => ((o.e p : ℚ) : ℝ)) ⬝ᵥ
          (gR o t (ribPt o t εq lam Hst Δ) t *ᵥ (fun p => ((o.e p : ℚ) : ℝ))) := rfl
    have e2 : valR o t Hst =
        (fun p => ((o.e p : ℚ) : ℝ)) ⬝ᵥ (gR o t Hst t *ᵥ (fun p => ((o.e p : ℚ) : ℝ))) := rfl
    rw [e1, e2]
    have hc' : ρ * θ ^ 2 * ∑ p, ((o.e p : ℚ) : ℝ) ^ 2 ≤ ρ * θ ^ 2 * c ^ 2 :=
      mul_le_mul_of_nonneg_left hc (mul_nonneg hρ0 (sq_nonneg θ))
    nlinarith

end Obj

/-! ## 5. The node -/

section Node

variable {V : Type} [DecidableEq V] {d : ℕ}

/-- **[PROVED] A6 `reg_inner_ball`** from A2 `ccp_stack_norm` (explicit hypothesis, the frozen A2
statement verbatim, universally quantified).  The conclusion and the other binders are the frozen
A6 statement verbatim (learner.md Lemma 6: "Let `H^s_j := (ε/2) I_{N_j}`, let `H*` be feasible,
let `λ ∈ (0,1]`, and put `H^λ := (1−λ)H* + λH^s` and `ρ := λε / (2(1 + θ²))`. Suppose
`Σ_j ‖H_j − H^λ_j‖²_F ≤ ρ²`. Then `H` is feasible and `Val(H) ≥ (1−λ)Val(H*) − θ²c²ρ`"). -/
theorem reg_inner_ball_proof
    (H_ccp_stack_norm : ∀ (o : ObjRepT V d) (hnd : (o.ent.map Prod.fst).Nodup) (t : ℕ)
      (hccp : o.LayerCCP t) (j : ℕ) (hj : j < t) (w : Fin (nH o) → ℝ),
      ∑ p, (∑ a, vmatR o j p a * w a) ^ 2 ≤ (1 + 1 / ((t : ℝ) + 1)) ^ 2 * ∑ a, w a ^ 2)
    (o : ObjRepT V d) (hnd : (o.ent.map Prod.fst).Nodup) (t : ℕ)
    (hccp : o.LayerCCP t) {εq : ℚ} (hε : 0 < εq) {lam c : ℝ} (hlam : 0 < lam) (hlam1 : lam ≤ 1)
    (hc : ∑ p, ((o.e p : ℚ) : ℝ) ^ 2 ≤ c ^ 2) (Hst : PtR o t) (hst : RegFeas o t εq 0 Hst)
    (Δ : PtR o t)
    (hΔ : frobSq Δ ≤ (lam * εq / (2 * (1 + (1 + 1 / ((t : ℝ) + 1)) ^ 2))) ^ 2) :
    RegFeas o t εq ((1 - lam) * valR o t Hst -
        (1 + 1 / ((t : ℝ) + 1)) ^ 2 * c ^ 2 * (lam * εq / (2 * (1 + (1 + 1 / ((t : ℝ) + 1)) ^ 2))))
      (fun j a b => (1 - lam) * Hst j a b + lam * ptR (hsPt o t εq) j a b + Δ j a b) := by
  have hεR : 0 < (εq : ℝ) := by exact_mod_cast hε
  have hV : ∀ k < t, ∀ x : Fin o.r → ℝ,
      ∑ a, ((vmatR o k)ᵀ *ᵥ x) a ^ 2 ≤ (1 + 1 / ((t : ℝ) + 1)) ^ 2 * ∑ p, x p ^ 2 :=
    fun k hk x => rib_vt_bound (vmatR o k) (H_ccp_stack_norm o hnd t hccp k hk) x
  have hden : 0 < 2 * (1 + (1 + 1 / ((t : ℝ) + 1)) ^ 2) := by positivity
  have hρ0 : 0 ≤ lam * (εq : ℝ) / (2 * (1 + (1 + 1 / ((t : ℝ) + 1)) ^ 2)) := by positivity
  have hslack : lam * (εq : ℝ) / (2 * (1 + (1 + 1 / ((t : ℝ) + 1)) ^ 2)) *
      (1 + (1 + 1 / ((t : ℝ) + 1)) ^ 2) = lam * (εq : ℝ) / 2 := by
    field_simp
  have hlay : ∀ j, ∑ a, ∑ b, Δ j a b ^ 2 ≤
      (lam * (εq : ℝ) / (2 * (1 + (1 + 1 / ((t : ℝ) + 1)) ^ 2))) ^ 2 := by
    intro j
    refine le_trans ?_ hΔ
    unfold frobSq frob
    simp only [sq]
    exact Finset.single_le_sum (f := fun j => ∑ a, ∑ b, Δ j a b * Δ j a b)
      (fun j _ => Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => mul_self_nonneg _)
      (Finset.mem_univ j)
  exact rib_core o t hεR hlam hlam1 hρ0 hslack hV hc Hst hst Δ hlay

/-- The node under its frozen name (§13 convention: same name in namespace
`CritFPTAS.LOPerc.N`), with the `may_assume` node A2 as its first explicit hypothesis. -/
theorem reg_inner_ball
    (H_ccp_stack_norm : ∀ (o : ObjRepT V d) (hnd : (o.ent.map Prod.fst).Nodup) (t : ℕ)
      (hccp : o.LayerCCP t) (j : ℕ) (hj : j < t) (w : Fin (nH o) → ℝ),
      ∑ p, (∑ a, vmatR o j p a * w a) ^ 2 ≤ (1 + 1 / ((t : ℝ) + 1)) ^ 2 * ∑ a, w a ^ 2)
    (o : ObjRepT V d) (hnd : (o.ent.map Prod.fst).Nodup) (t : ℕ)
    (hccp : o.LayerCCP t) {εq : ℚ} (hε : 0 < εq) {lam c : ℝ} (hlam : 0 < lam) (hlam1 : lam ≤ 1)
    (hc : ∑ p, ((o.e p : ℚ) : ℝ) ^ 2 ≤ c ^ 2) (Hst : PtR o t) (hst : RegFeas o t εq 0 Hst)
    (Δ : PtR o t)
    (hΔ : frobSq Δ ≤ (lam * εq / (2 * (1 + (1 + 1 / ((t : ℝ) + 1)) ^ 2))) ^ 2) :
    RegFeas o t εq ((1 - lam) * valR o t Hst -
        (1 + 1 / ((t : ℝ) + 1)) ^ 2 * c ^ 2 * (lam * εq / (2 * (1 + (1 + 1 / ((t : ℝ) + 1)) ^ 2))))
      (fun j a b => (1 - lam) * Hst j a b + lam * ptR (hsPt o t εq) j a b + Δ j a b) :=
  reg_inner_ball_proof H_ccp_stack_norm o hnd t hccp hε hlam hlam1 hc Hst hst Δ hΔ

end Node

end CritFPTAS.LOPerc.N
