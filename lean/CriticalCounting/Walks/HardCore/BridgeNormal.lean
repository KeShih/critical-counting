import CriticalCounting.Walks.HardCore.BridgeAffine

/-!
# Walks/HardCore/BridgeNormal: the second solve returns a solution of the normal equations of (3.10)

Paper: *Critical Ising and hard-core counting by compressing walks* (December 2026), §3.3
(lane HC-bridge, deliverable 1(b), the rational part):

> With `c'` the coefficients of all unknowns in (3.8), compute
>   `σ² = min_{c'} {∑_{i,j} ‖E_{i,j}‖²_{2,ν_t} + 2^{-2l}‖c'‖²_2}`.                          (3.10)
> The residuals are affine in these unknowns since the predictions are fixed. This is one more
> positive definite linear solve. … With `K` from (3.6) at order `l`, using span coefficients `b`
> gives sample values `Kb` and squared norm `bᵀKb`. Dependent directions may be dropped.

HC-alg's level (`AlgLevel.lean`) forms the normal equations `checkMat β = checkRhs` of (3.10) in
span coordinates (flat unknowns `v = (i, j, k)`) and solves them with HC-solve's `solveV`
(Gaussian elimination with zero-pivot skipping).  This file proves, over `ℚ`, that the computed
`β` solves them.

## Results

* `quadMat`, `quadRhs`, `quad_expand`, `quad_resid` (generic): for `A = ∑_a w_a X_a X_aᵀ + λD` and
  `y = −∑_a w_a c_a X_a`, `∑_a w_a (c_a + X_a·z)² + λ zᵀDz = qobj(A, y, z) + ∑_a w_a c_a²`, and
  `(Az − y)_v = ∑_a w_a X_{a,v}(c_a + X_a·z) + λ(Dz)_v`.
* `flat`, `unflat`, `sum_flat`, `checkSolV_get`, `betaOf_eq`: the flat index `(i, j, k)` of
  `checkMat` and the reading `betaOf` of the solution.
* `checkMat_eq`, `checkRhs_eq`, `EQ_flat`, `pen_flat`, **`objQ_eq_qobj`**: the objective `objQ` of
  (3.10) at flat span coefficients `z` is `qobj(checkMat, checkRhs, z)` plus a constant.
* `objQ_nonneg` (weights `≥ 0`, `K` positive semidefinite), `checkMat_symm` (`K` symmetric),
  `checkMat_psd_range` (positive semidefinite, right-hand side in the range).
* **`checkSol_solves`**: `checkMat (solve checkMat checkRhs) = checkRhs` (HC-solve's
  `solve_isMin`: symmetric and bounded below).
* **`checkSol_block`**: the normal equations blockwise, `∑_k K_{k'k} g_{i'j'k} = 0`, with the
  kernel-form gradient `g_{i'j'k} = W_k ∑_{i,j} coefB_{k,i,j,i',j'} E_{kij}(β) + 2^{-2l} π_{i'j'} β_{i'j'k}`
  (`π = 0` on the dummy block `(0, 0)`); this is what `BridgeCheck.lean` turns into global
  optimality.

## Deviations

* The paper calls the solve "positive definite"; in span coordinates `checkMat` is only positive
  semidefinite (the dummy block `(0,0)` has zero rows and columns, and `K` may be singular, e.g.
  for repeated sample points).  This is the paper's "Dependent directions may be dropped", and
  HC-solve's zero-pivot rule handles it (`checkMat_psd_range`, `checkSol_solves`).
* All statements are over `ℚ` (the computed objects); weights only need to be `≥ 0` here.
-/

set_option linter.unusedSectionVars false

namespace CriticalCounting.Walks.HardCore.Alg

open Finset Matrix

/-! ### Quadratic objectives with a rank-one-sum matrix (generic, over `ℚ`) -/

section Quad

variable {n : ℕ} {α : Type*} [Fintype α]

/-- The normal-equation matrix `∑_a w_a X_a X_aᵀ + λ D`. -/
def quadMat (w : α → ℚ) (X : α → Fin n → ℚ) (lam : ℚ) (D : Fin n → Fin n → ℚ) :
    Matrix (Fin n) (Fin n) ℚ := fun v v' => ∑ a, w a * (X a v * X a v') + lam * D v v'

/-- The right-hand side `−∑_a w_a c_a X_a`. -/
def quadRhs (w : α → ℚ) (X : α → Fin n → ℚ) (c : α → ℚ) : Fin n → ℚ :=
  fun v => -∑ a, w a * (c a * X a v)

lemma sq_sum_eq (X : Fin n → ℚ) (z : Fin n → ℚ) :
    (∑ v, X v * z v) ^ 2 = ∑ v, ∑ v', z v * z v' * (X v * X v') := by
  rw [sq, sum_mul_sum]
  exact sum_congr rfl fun v _ => sum_congr rfl fun v' _ => by ring

/-- `∑_a w_a (c_a + X_a·z)² + λ zᵀDz = qobj(A, y, z) + ∑_a w_a c_a²`. -/
theorem quad_expand (w : α → ℚ) (X : α → Fin n → ℚ) (c : α → ℚ) (lam : ℚ)
    (D : Fin n → Fin n → ℚ) (z : Fin n → ℚ) :
    ∑ a, w a * (c a + ∑ v, X a v * z v) ^ 2 + lam * ∑ v, ∑ v', z v * z v' * D v v'
      = Solve.qobj (quadMat w X lam D) (quadRhs w X c) z + ∑ a, w a * c a ^ 2 := by
  unfold Solve.qobj quadMat quadRhs
  simp only [dotProduct, mulVec]
  have h1 : ∑ v, z v * ∑ v', (∑ a, w a * (X a v * X a v') + lam * D v v') * z v'
      = ∑ a, w a * (∑ v, X a v * z v) ^ 2 + lam * ∑ v, ∑ v', z v * z v' * D v v' := by
    have e1 : ∀ v, z v * ∑ v', (∑ a, w a * (X a v * X a v') + lam * D v v') * z v'
        = ∑ a, ∑ v', w a * (z v * z v' * (X a v * X a v'))
          + lam * ∑ v', z v * z v' * D v v' := by
      intro v
      simp only [add_mul, mul_add, sum_add_distrib, sum_mul, mul_sum]
      congr 1
      · rw [sum_comm]
        exact sum_congr rfl fun a _ => sum_congr rfl fun v' _ => by ring
      · exact sum_congr rfl fun v' _ => by ring
    rw [sum_congr rfl fun v _ => e1 v, sum_add_distrib, ← mul_sum]
    congr 1
    rw [sum_comm]
    refine sum_congr rfl fun a _ => ?_
    rw [sq_sum_eq, mul_sum]
    refine sum_congr rfl fun v _ => ?_
    rw [mul_sum]
  have h2 : ∑ v, (-∑ a, w a * (c a * X a v)) * z v = -∑ a, w a * (c a * ∑ v, X a v * z v) := by
    simp_rw [neg_mul, sum_neg_distrib, sum_mul, mul_sum]
    rw [sum_comm]
    exact congrArg _ (sum_congr rfl fun a _ => sum_congr rfl fun v _ => by ring)
  rw [h1, h2]
  have h3 : ∀ a, w a * (c a + ∑ v, X a v * z v) ^ 2
      = w a * c a ^ 2 + 2 * (w a * (c a * ∑ v, X a v * z v)) + w a * (∑ v, X a v * z v) ^ 2 :=
    fun a => by ring
  simp_rw [h3, sum_add_distrib, ← mul_sum]
  ring

/-- The residual of the normal equations: `(A z − y)_v = ∑_a w_a X_{a,v} (c_a + X_a·z) + λ (D z)_v`. -/
theorem quad_resid (w : α → ℚ) (X : α → Fin n → ℚ) (c : α → ℚ) (lam : ℚ)
    (D : Fin n → Fin n → ℚ) (z : Fin n → ℚ) (v : Fin n) :
    (quadMat w X lam D *ᵥ z) v - quadRhs w X c v
      = ∑ a, w a * X a v * (c a + ∑ v', X a v' * z v') + lam * ∑ v', D v v' * z v' := by
  unfold quadMat quadRhs
  simp only [mulVec, dotProduct, sub_neg_eq_add]
  have e1 : ∑ v', (∑ a, w a * (X a v * X a v') + lam * D v v') * z v'
      = ∑ a, w a * X a v * ∑ v', X a v' * z v' + lam * ∑ v', D v v' * z v' := by
    simp only [add_mul, sum_add_distrib, sum_mul, mul_sum]
    congr 1
    · rw [sum_comm]
      exact sum_congr rfl fun a _ => sum_congr rfl fun v' _ => by ring
    · exact sum_congr rfl fun v' _ => by ring
  rw [e1]
  have e2 : ∀ a, w a * X a v * (c a + ∑ v', X a v' * z v')
      = w a * (c a * X a v) + w a * X a v * ∑ v', X a v' * z v' := fun a => by ring
  simp only [e2, sum_add_distrib]
  ring

end Quad

/-! ### The flattened unknowns of (3.10) -/

section Flat

variable {d N J : ℕ}

/-- The flat index of the unknown `(i, j, k)` (block `(i, j)`, sample point `k`). -/
def flat (i : Fin (d + 1)) (j : Fin J) (k : Fin N) : Fin ((d + 1) * (J * N)) :=
  finProdFinEquiv (i, finProdFinEquiv (j, k))

@[simp] lemma blkI_flat (i : Fin (d + 1)) (j : Fin J) (k : Fin N) : blkI (flat i j k) = i := by
  simp [blkI, flat]

@[simp] lemma blkJ_flat (i : Fin (d + 1)) (j : Fin J) (k : Fin N) : blkJ (flat i j k) = j := by
  simp [blkJ, flat]

@[simp] lemma blkK_flat (i : Fin (d + 1)) (j : Fin J) (k : Fin N) : blkK (flat i j k) = k := by
  simp [blkK, flat]

lemma sum_flat {M : Type*} [AddCommMonoid M] (f : Fin ((d + 1) * (J * N)) → M) :
    ∑ v, f v = ∑ i, ∑ j, ∑ k, f (flat i j k) := by
  rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  rfl

/-- Span coefficients `β_{ijk}` read off a flat vector (`0` for `j ≥ J`). -/
def unflat (z : Fin ((d + 1) * (J * N)) → ℚ) : Fin (d + 1) → ℕ → Fin N → ℚ :=
  fun i j k => if hj : j < J then z (flat i ⟨j, hj⟩ k) else 0

lemma unflat_flat (z : Fin ((d + 1) * (J * N)) → ℚ) (i : Fin (d + 1)) (j : Fin J) (k : Fin N) :
    unflat z i j k = z (flat i j k) := by
  simp [unflat, j.isLt]

lemma betaOf_eq (βV : Vector ℚ ((d + 1) * (J * N))) :
    betaOf J βV = unflat (fun v => βV[v]) := rfl

lemma checkSolV_get (l : ℕ) (b0 : ℚ) (W : Fin N → ℚ) (Kl : Fin N → Fin N → ℚ)
    (x : Fin N → Fin (d + 1) → ℚ) (v : Fin ((d + 1) * (J * N))) :
    (checkSolV J l b0 W Kl x)[v]
      = Solve.solve _ (checkMat J l W Kl x) (checkRhs J b0 W Kl x) v := by
  have e : (fun v v' => (tab2 (checkMat J l W Kl x))[v][v']) = checkMat J l W Kl x :=
    funext fun a => funext fun b => tab2_get _ a b
  unfold checkSolV
  simp only [tab1_get]
  exact congrArg (fun A => (Solve.solveV _ A (checkRhs J b0 W Kl x))[v]) e

/-- The penalty matrix of (3.10) on the flat unknowns. -/
def Dm (J : ℕ) (Kl : Fin N → Fin N → ℚ) :
    Fin ((d + 1) * (J * N)) → Fin ((d + 1) * (J * N)) → ℚ := fun v v' =>
  if blkI v = blkI v' ∧ blkJ v = blkJ v' ∧ ¬((blkJ v : ℕ) = 0 ∧ (blkI v : ℕ) = 0)
    then Kl (blkK v) (blkK v') else 0

variable (l : ℕ) (b0 : ℚ) (W : Fin N → ℚ) (Kl : Fin N → Fin N → ℚ)
  (x : Fin N → Fin (d + 1) → ℚ)

lemma checkMat_eq : checkMat J l W Kl x =
    quadMat (fun a : Fin N × Fin (d + 1) × Fin J => W a.1)
      (fun a v => checkX J Kl x a.1 a.2.1 a.2.2 v) ((2⁻¹ : ℚ) ^ (2 * l)) (Dm J Kl) := by
  funext v v'
  simp only [checkMat, quadMat, Dm, Fintype.sum_prod_type]

lemma checkRhs_eq : checkRhs J b0 W Kl x =
    quadRhs (fun a : Fin N × Fin (d + 1) × Fin J => W a.1)
      (fun a v => checkX J Kl x a.1 a.2.1 a.2.2 v)
      (fun a => constB J b0 (x a.1) a.2.1 a.2.2) := by
  funext v
  simp only [checkRhs, quadRhs, Fintype.sum_prod_type]

lemma lin_flat (z : Fin ((d + 1) * (J * N)) → ℚ) (k : Fin N) (i : Fin (d + 1)) (j : Fin J) :
    ∑ v, checkX J Kl x k i j v * z v
      = ∑ i', ∑ j' ∈ range J, coefB J (x k) i j i' j' * ∑ k', unflat z i' j' k' * Kl k k' := by
  rw [sum_flat]
  refine sum_congr rfl fun i' _ => ?_
  rw [← Fin.sum_univ_eq_sum_range
    (fun j' => coefB J (x k) i j i' j' * ∑ k', unflat z i' j' k' * Kl k k')]
  refine sum_congr rfl fun j' _ => ?_
  simp only [checkX, blkI_flat, blkJ_flat, blkK_flat, unflat_flat, mul_sum]
  exact sum_congr rfl fun k' _ => by ring

lemma EQ_flat (hJ : 0 < J) (z : Fin ((d + 1) * (J * N)) → ℚ) (k : Fin N) (i : Fin (d + 1))
    (j : Fin J) :
    EQ J b0 Kl x (unflat z) k i j = constB J b0 (x k) i j + ∑ v, checkX J Kl x k i j v * z v := by
  rw [EQ_eq_EG, EG_affine hJ _ _ _ _ j.isLt, lin_flat]
  rfl

lemma pen_flat (z : Fin ((d + 1) * (J * N)) → ℚ) :
    ∑ i : Fin (d + 1), ∑ j ∈ range J, (if j = 0 ∧ (i : ℕ) = 0 then 0
        else ∑ k, ∑ k', unflat z i j k * unflat z i j k' * Kl k k')
      = ∑ v, ∑ v', z v * z v' * Dm J Kl v v' := by
  rw [sum_flat]
  refine sum_congr rfl fun i _ => ?_
  rw [← Fin.sum_univ_eq_sum_range (fun j => if j = 0 ∧ (i : ℕ) = 0 then 0
        else ∑ k, ∑ k', unflat z i j k * unflat z i j k' * Kl k k')]
  refine sum_congr rfl fun j _ => ?_
  split_ifs with hd
  · refine (sum_eq_zero fun k _ => ?_).symm
    rw [sum_flat]
    refine sum_eq_zero fun i' _ => sum_eq_zero fun j' _ => sum_eq_zero fun k' _ => ?_
    simp [Dm, hd]
  · refine sum_congr rfl fun k _ => ?_
    rw [sum_flat]
    simp only [Dm, blkI_flat, blkJ_flat, blkK_flat, unflat_flat, hd, not_false_eq_true,
      and_true, mul_ite, mul_zero, ite_and]
    rw [sum_eq_single i (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
    rw [sum_eq_single j (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
    simp

/-- The objective (3.10) at flat span coefficients `z`, as a sum of squares of affine forms. -/
lemma objQ_flat (hJ : 0 < J) (z : Fin ((d + 1) * (J * N)) → ℚ) :
    objQ J l b0 W Kl x (unflat z)
      = ∑ a : Fin N × Fin (d + 1) × Fin J, W a.1 *
          (constB J b0 (x a.1) a.2.1 a.2.2 + ∑ v, checkX J Kl x a.1 a.2.1 a.2.2 v * z v) ^ 2
        + (2⁻¹ : ℚ) ^ (2 * l) * ∑ v, ∑ v', z v * z v' * Dm J Kl v v' := by
  unfold objQ
  rw [pen_flat]
  congr 1
  conv_rhs => rw [Fintype.sum_prod_type, sum_comm, Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  rw [← Fin.sum_univ_eq_sum_range (fun j => ∑ k, W k * EQ J b0 Kl x (unflat z) k i j ^ 2)]
  refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
  rw [EQ_flat b0 Kl x hJ]

/-- **(3.10) is the quadratic `qobj` of the normal equations plus a constant.** -/
theorem objQ_eq_qobj (hJ : 0 < J) (z : Fin ((d + 1) * (J * N)) → ℚ) :
    objQ J l b0 W Kl x (unflat z)
      = Solve.qobj (checkMat J l W Kl x) (checkRhs J b0 W Kl x) z
        + ∑ a : Fin N × Fin (d + 1) × Fin J, W a.1 * constB J b0 (x a.1) a.2.1 a.2.2 ^ 2 := by
  rw [objQ_flat l b0 W Kl x hJ, checkMat_eq, checkRhs_eq, quad_expand]

lemma objQ_nonneg (hW : ∀ k, 0 ≤ W k) (hK : ∀ b : Fin N → ℚ, 0 ≤ ∑ k, ∑ k', b k * b k' * Kl k k')
    (β : Fin (d + 1) → ℕ → Fin N → ℚ) : 0 ≤ objQ J l b0 W Kl x β := by
  unfold objQ
  refine add_nonneg (sum_nonneg fun i _ => sum_nonneg fun j _ => sum_nonneg fun k _ =>
    mul_nonneg (hW k) (sq_nonneg _)) (mul_nonneg (by positivity) (sum_nonneg fun i _ =>
      sum_nonneg fun j _ => ?_))
  split_ifs
  · exact le_rfl
  · exact hK _

lemma checkMat_symm (hKs : ∀ k k', Kl k k' = Kl k' k) :
    ∀ v v', checkMat J l W Kl x v v' = checkMat J l W Kl x v' v := by
  intro v v'
  unfold checkMat
  congr 1
  · exact sum_congr rfl fun k _ => sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  · congr 1
    by_cases hc : blkI v = blkI v' ∧ blkJ v = blkJ v'
    · obtain ⟨h1, h2⟩ := hc
      simp only [h1, h2, true_and]
      rw [hKs]
    · rw [if_neg (fun h => hc ⟨h.1, h.2.1⟩), if_neg (fun h => hc ⟨h.1.symm, h.2.1.symm⟩)]

/-- **(b) The second solve solves the normal equations of (3.10)**: `checkMat` is symmetric, and
the quadratic is bounded below (it is (3.10) minus a constant, a sum of weighted squares plus a
Gram penalty), so HC-solve's `solve_isMin` applies. -/
theorem checkSol_solves (hJ : 0 < J) (hW : ∀ k, 0 ≤ W k) (hKs : ∀ k k', Kl k k' = Kl k' k)
    (hK : ∀ b : Fin N → ℚ, 0 ≤ ∑ k, ∑ k', b k * b k' * Kl k k') :
    checkMat J l W Kl x *ᵥ Solve.solve _ (checkMat J l W Kl x) (checkRhs J b0 W Kl x)
      = checkRhs J b0 W Kl x := by
  refine (Solve.solve_isMin _ (checkMat_symm l W Kl x hKs) _
    (-∑ a : Fin N × Fin (d + 1) × Fin J, W a.1 * constB J b0 (x a.1) a.2.1 a.2.2 ^ 2)
    fun z => ?_).1
  have h1 := objQ_nonneg (J := J) l b0 W Kl x hW hK (unflat z)
  rw [objQ_eq_qobj l b0 W Kl x hJ] at h1
  linarith

/-- `checkMat` is positive semidefinite and `checkRhs` lies in its range (equivalent, for a
symmetric matrix, to the boundedness below used in `checkSol_solves`; HC-solve's
`bddBelow_iff`). -/
theorem checkMat_psd_range (hJ : 0 < J) (hW : ∀ k, 0 ≤ W k) (hKs : ∀ k k', Kl k k' = Kl k' k)
    (hK : ∀ b : Fin N → ℚ, 0 ≤ ∑ k, ∑ k', b k * b k' * Kl k k') :
    (∀ z, 0 ≤ z ⬝ᵥ (checkMat J l W Kl x *ᵥ z)) ∧ ∃ z, checkMat J l W Kl x *ᵥ z = checkRhs J b0 W Kl x :=
  (Solve.bddBelow_iff (checkMat_symm l W Kl x hKs) _).mp
    ⟨-∑ a : Fin N × Fin (d + 1) × Fin J, W a.1 * constB J b0 (x a.1) a.2.1 a.2.2 ^ 2, fun z => by
      have h1 := objQ_nonneg (J := J) l b0 W Kl x hW hK (unflat z)
      rw [objQ_eq_qobj l b0 W Kl x hJ] at h1
      linarith⟩

/-- **The normal equations of (3.10), blockwise**: with `β` the computed span coefficients and
`g_{i'j'k} = W_k ∑_{i,j} coefB_{k,i,j,i',j'} E_{kij}(β) + 2^{-2l} π_{i'j'} β_{i'j'k}`
(`π = 0` on the dummy block `(0,0)`), `K g_{i'j'} = 0` for every block. -/
theorem checkSol_block (hJ : 0 < J) (hW : ∀ k, 0 ≤ W k) (hKs : ∀ k k', Kl k k' = Kl k' k)
    (hK : ∀ b : Fin N → ℚ, 0 ≤ ∑ k, ∑ k', b k * b k' * Kl k k')
    (i' : Fin (d + 1)) (j' : Fin J) (k' : Fin N) :
    ∑ k, Kl k' k * (W k * ∑ i, ∑ j : Fin J, coefB J (x k) i j i' j' *
        EQ J b0 Kl x (unflat (Solve.solve _ (checkMat J l W Kl x) (checkRhs J b0 W Kl x))) k i j
      + (2⁻¹ : ℚ) ^ (2 * l) * (if (j' : ℕ) = 0 ∧ (i' : ℕ) = 0 then 0 else 1) *
        unflat (Solve.solve _ (checkMat J l W Kl x) (checkRhs J b0 W Kl x)) i' j' k) = 0 := by
  set z := Solve.solve _ (checkMat J l W Kl x) (checkRhs J b0 W Kl x) with hz
  have hsol := checkSol_solves l b0 W Kl x hJ hW hKs hK
  rw [← hz] at hsol
  have hD : ∑ v, Dm J Kl (flat i' j' k') v * z v
      = (if (j' : ℕ) = 0 ∧ (i' : ℕ) = 0 then 0 else 1) * ∑ k'', Kl k' k'' * unflat z i' j' k'' := by
    rw [sum_flat]
    simp only [Dm, blkI_flat, blkJ_flat, blkK_flat, unflat_flat]
    by_cases hd : (j' : ℕ) = 0 ∧ (i' : ℕ) = 0
    · simp [hd]
    · simp only [hd, not_false_eq_true, and_true, one_mul, ite_mul, zero_mul, ite_and]
      rw [sum_eq_single i' (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
      rw [sum_eq_single j' (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
      simp
  have hX : ∀ k i (j : Fin J), checkX J Kl x k i j (flat i' j' k') = coefB J (x k) i j i' j' * Kl k k' := by
    intro k i j; simp [checkX]
  have hr := quad_resid (fun a : Fin N × Fin (d + 1) × Fin J => W a.1)
    (fun a v => checkX J Kl x a.1 a.2.1 a.2.2 v) (fun a => constB J b0 (x a.1) a.2.1 a.2.2)
    ((2⁻¹ : ℚ) ^ (2 * l)) (Dm J Kl) z (flat i' j' k')
  rw [← checkMat_eq, ← checkRhs_eq, hsol, sub_self, Fintype.sum_prod_type, hD] at hr
  simp only [Fintype.sum_prod_type, hX] at hr
  have hE : ∀ k i (j : Fin J), constB J b0 (x k) i j + ∑ v, checkX J Kl x k i j v * z v
      = EQ J b0 Kl x (unflat z) k i j := fun k i j => (EQ_flat b0 Kl x hJ z k i j).symm
  simp only [hE] at hr
  refine Eq.trans ?_ hr.symm
  simp only [mul_add, sum_add_distrib, mul_sum]
  congr 1
  · refine sum_congr rfl fun k _ => sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [hKs k k']; ring
  · exact sum_congr rfl fun k _ => by ring

end Flat

end CriticalCounting.Walks.HardCore.Alg
