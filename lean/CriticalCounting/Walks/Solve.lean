import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases

/-!
# Walks/Solve: exact Gaussian elimination for the kernel fits

Paper: *Critical Ising and hard-core counting by compressing walks* (December 2026).

§3.1, after (3.4):
> This is one positive definite linear solve. ... With `K` the matrix in (3.6) on the sample and
> `W` its positive diagonal weight matrix, solve `(K + 2^{-2h} W^{-1}) b = r_t`.

§3.3, after (3.10):
> The residuals are affine in these unknowns since the predictions are fixed. This is one more
> positive definite linear solve. Each coefficient vector can be restricted to the span of the
> sample feature vectors, since the orthogonal part only adds a penalty. With `K` from (3.6) at
> order `l`, using span coefficients `b` gives sample values `Kb` and squared norm `bᵀKb`.
> Dependent directions may be dropped.

Python reference: `walks.py` (`solve`: elimination with nonzero pivots) and `hard_core.py`
(`horner_min`: "A zero pivot of a positive semidefinite form has an all-zero row" — skipped).

## The algorithm

`solve n A y` (any field with decidable equality; executed over `ℚ`) is recursive Gaussian
elimination on the leading entry `p = A 0 0`:

* `p = 0` (**zero-pivot skipping**, dropping a dependent direction): set `x₀ = 0` and solve the
  system obtained by deleting row and column `0`;
* `p ≠ 0`: solve the Schur complement system `S x' = y'` with
  `S i l = A (i+1) (l+1) − A (i+1) 0 / p · A 0 (l+1)`, `y' i = y (i+1) − A (i+1) 0 / p · y 0`,
  and back-substitute `x₀ = (y 0 − ∑_l A 0 (l+1) x'_l) / p`.

The executable form `solveV` returns a `Vector` and stores the Schur complement and the reduced
right-hand side in `Vector`s, so that compiled code computes each entry once (a function-valued
recursion would be eta-expanded by the compiler and recompute exponentially often);
`solve n A y = fun i => (solveV n A y)[i]` is the form used in statements. Executable code must
bind `solveV n A y` once and index the `Vector`: the compiler eta-expands `solve` (checked on the
IR), so each application `solve n A y i` reruns the whole elimination.

## Results

* `solve_posDef`: if `xᵀAx > 0` for all `x ≠ 0` (no symmetry assumed), `A (solve A y) = y`.
* `solve_isMin`: for **symmetric** `A`, if the quadratic `f(x) = xᵀAx − 2yᵀx` is bounded below,
  then `A (solve A y) = y` and `solve A y` is a global minimiser of `f`. This covers every
  penalised least-squares objective (a sum of squares is bounded below by `0`), with dependent
  directions dropped automatically by the zero-pivot rule.
* `solve_psd`: symmetric positive semidefinite `A` and `y = A z` (`y` in the range):
  `A (solve A y) = y`.
* `bddBelow_iff`: for symmetric `A`, `f` is bounded below iff `A` is positive semidefinite and
  `y` lies in the range of `A`.
* `psd_needs_symm`: symmetry cannot be dropped in the semidefinite case: for
  `A = [[0, 1], [−1, 0]]` (so `xᵀAx = 0` for all `x`) and `y = A (0, 1) = (1, 0)`, zero-pivot
  skipping returns `x = 0` and `A x ≠ y`.
* Quadratic minimisation (deliverable 2): `qobj_eq_add`, `qobj_min`, `qobj_min_value`: for
  symmetric PSD `A` and any solution `A z = y`, `f(x) + c = f(z) + c + (x − z)ᵀA(x − z)`, so `z`
  is a global minimiser, with minimum value `c − yᵀz`.

## Deviations

* Matrices are indexed by `Fin n` (the paper's sample index set, listed in some order).
* Positive definiteness is the paper's "positive definite" in the elementary form
  `∀ x ≠ 0, 0 < xᵀAx` (not Mathlib's `Matrix.PosDef`, whose statement uses finitely supported
  vectors and requires Hermitian matrices); symmetry is assumed only where needed.
* The paper does not specify the elimination; we use no pivoting except the zero-pivot skip,
  which is exactly right for symmetric positive semidefinite matrices (`horner_min`); for
  non-symmetric semidefinite forms it can fail (`psd_needs_symm`).
-/

set_option linter.unusedSectionVars false

namespace CriticalCounting.Walks.Solve

open Matrix Finset

section Def

variable {K : Type*} [Field K] [DecidableEq K]

/-- The Schur complement of the leading entry `p = A 0 0`. -/
def schur {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) K) : Matrix (Fin n) (Fin n) K :=
  fun i l => A i.succ l.succ - A i.succ 0 / A 0 0 * A 0 l.succ

/-- The reduced right-hand side. -/
def schurRhs {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) K) (y : Fin (n + 1) → K) :
    Fin n → K :=
  fun i => y i.succ - A i.succ 0 / A 0 0 * y 0

/-- Back substitution for the leading unknown. -/
def backVal {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) K) (y : Fin (n + 1) → K)
    (x' : Fin n → K) : K :=
  (y 0 - ∑ l, A 0 l.succ * x' l) / A 0 0

/-- **Exact Gaussian elimination with zero-pivot skipping** (the executable form: the Schur
complement, the reduced right-hand side and the solution are stored in `Vector`s, so that each
entry is computed once). -/
def solveV : (n : ℕ) → Matrix (Fin n) (Fin n) K → (Fin n → K) → Vector K n
  | 0, _, _ => Vector.ofFn fun _ => 0
  | n + 1, A, y =>
    if A 0 0 = 0 then
      let x' := solveV n (fun i j => A i.succ j.succ) (fun i => y i.succ)
      Vector.ofFn (Fin.cons 0 fun l => x'[l])
    else
      let S := Vector.ofFn fun i => Vector.ofFn fun l => schur A i l
      let y' := Vector.ofFn fun i => schurRhs A y i
      let x' := solveV n (fun i l => S[i][l]) (fun i => y'[i])
      Vector.ofFn (Fin.cons (backVal A y fun l => x'[l]) fun l => x'[l])

/-- The solution as a function (for statements; executable code should bind `solveV` once). -/
def solve (n : ℕ) (A : Matrix (Fin n) (Fin n) K) (y : Fin n → K) : Fin n → K :=
  fun i => (solveV n A y)[i]

theorem solve_succ_of_eq {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) K)
    (y : Fin (n + 1) → K) (h : A 0 0 = 0) :
    solve (n + 1) A y = Fin.cons 0 (solve n (A.submatrix Fin.succ Fin.succ) (fun i => y i.succ)) := by
  funext i
  refine Fin.cases ?_ (fun i => ?_) i
  · simp [solve, solveV, h]
  · simp [solve, solveV, h]; rfl

theorem solve_succ_of_ne {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) K)
    (y : Fin (n + 1) → K) (h : A 0 0 ≠ 0) :
    solve (n + 1) A y = Fin.cons (backVal A y (solve n (schur A) (schurRhs A y)))
      (solve n (schur A) (schurRhs A y)) := by
  funext i
  refine Fin.cases ?_ (fun i => ?_) i
  · simp only [solve, solveV, if_neg h, Fin.getElem_fin, Vector.getElem_ofFn]; rfl
  · simp only [solve, solveV, if_neg h, Fin.getElem_fin, Vector.getElem_ofFn]; rfl

end Def

/-! ### Row identities for one elimination step -/

section Step

variable {K : Type*} [Field K] [DecidableEq K] {n : ℕ}

lemma mulVec_cons_zero (A : Matrix (Fin (n + 1)) (Fin (n + 1)) K) (x₀ : K) (x' : Fin n → K) :
    (A *ᵥ (Fin.cons x₀ x' : Fin (n + 1) → K)) 0 = A 0 0 * x₀ + ∑ l, A 0 l.succ * x' l := by
  simp [mulVec, dotProduct, Fin.sum_univ_succ]

lemma mulVec_cons_succ (A : Matrix (Fin (n + 1)) (Fin (n + 1)) K) (x₀ : K) (x' : Fin n → K)
    (i : Fin n) :
    (A *ᵥ (Fin.cons x₀ x' : Fin (n + 1) → K)) i.succ
      = A i.succ 0 * x₀ + ∑ l, A i.succ l.succ * x' l := by
  simp [mulVec, dotProduct, Fin.sum_univ_succ]

/-- The leading row is solved by the back-substituted value. -/
theorem pivot_row_zero (A : Matrix (Fin (n + 1)) (Fin (n + 1)) K) (y : Fin (n + 1) → K)
    (hp : A 0 0 ≠ 0) (x' : Fin n → K) :
    (A *ᵥ (Fin.cons (backVal A y x') x' : Fin (n + 1) → K)) 0 = y 0 := by
  rw [mulVec_cons_zero, backVal]
  field_simp
  ring

/-- The other rows reduce to the Schur complement system. -/
theorem pivot_row_succ (A : Matrix (Fin (n + 1)) (Fin (n + 1)) K) (y : Fin (n + 1) → K)
    (hp : A 0 0 ≠ 0) (x' : Fin n → K) (i : Fin n) :
    (A *ᵥ (Fin.cons (backVal A y x') x' : Fin (n + 1) → K)) i.succ - y i.succ
      = (schur A *ᵥ x') i - schurRhs A y i := by
  rw [mulVec_cons_succ, backVal]
  have e : (schur A *ᵥ x') i
      = ∑ l, A i.succ l.succ * x' l - A i.succ 0 / A 0 0 * ∑ l, A 0 l.succ * x' l := by
    simp only [mulVec, dotProduct, schur, sub_mul, sum_sub_distrib, mul_sum]
    congr 1
    exact sum_congr rfl fun l _ => by ring
  rw [e, schurRhs]
  field_simp
  ring

lemma skip_row_succ (A : Matrix (Fin (n + 1)) (Fin (n + 1)) K) (x' : Fin n → K) (i : Fin n) :
    (A *ᵥ (Fin.cons 0 x' : Fin (n + 1) → K)) i.succ
      = (A.submatrix Fin.succ Fin.succ *ᵥ x') i := by
  rw [mulVec_cons_succ]; simp [mulVec, dotProduct]

lemma skip_row_zero (A : Matrix (Fin (n + 1)) (Fin (n + 1)) K) (x' : Fin n → K) :
    (A *ᵥ (Fin.cons 0 x' : Fin (n + 1) → K)) 0 = ∑ l, A 0 l.succ * x' l := by
  rw [mulVec_cons_zero]; simp

/-! #### Quadratic forms -/

/-- `xᵀAx` for `x = (x₀, x')`. -/
lemma qf_cons (A : Matrix (Fin (n + 1)) (Fin (n + 1)) K) (x₀ : K) (x' : Fin n → K) :
    (Fin.cons x₀ x' : Fin (n + 1) → K) ⬝ᵥ (A *ᵥ (Fin.cons x₀ x' : Fin (n + 1) → K))
      = A 0 0 * x₀ ^ 2 + x₀ * ∑ l, A 0 l.succ * x' l + x₀ * ∑ i, x' i * A i.succ 0
        + x' ⬝ᵥ (A.submatrix Fin.succ Fin.succ *ᵥ x') := by
  rw [dotProduct, Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, mulVec_cons_zero, mulVec_cons_succ]
  have e1 : ∑ i, x' i * (A i.succ 0 * x₀ + ∑ l, A i.succ l.succ * x' l)
      = x₀ * ∑ i, x' i * A i.succ 0 + x' ⬝ᵥ (A.submatrix Fin.succ Fin.succ *ᵥ x') := by
    simp only [dotProduct, mulVec, submatrix_apply, mul_add, sum_add_distrib, mul_sum]
    congr 1
    exact sum_congr rfl fun i _ => by ring
  rw [e1]
  ring

/-- `yᵀx` for `y = (y₀, y')`, `x = (x₀, x')`. -/
lemma dot_cons (y₀ x₀ : K) (y' x' : Fin n → K) :
    (Fin.cons y₀ y' : Fin (n + 1) → K) ⬝ᵥ (Fin.cons x₀ x' : Fin (n + 1) → K)
      = y₀ * x₀ + y' ⬝ᵥ x' := by
  simp [dotProduct, Fin.sum_univ_succ]

/-- `x'ᵀ S x'` for the Schur complement. -/
lemma qf_schur (A : Matrix (Fin (n + 1)) (Fin (n + 1)) K) (x' : Fin n → K) :
    x' ⬝ᵥ (schur A *ᵥ x')
      = x' ⬝ᵥ (A.submatrix Fin.succ Fin.succ *ᵥ x')
        - (∑ i, x' i * A i.succ 0) * (∑ l, A 0 l.succ * x' l) / A 0 0 := by
  simp only [dotProduct, mulVec, schur, submatrix_apply, sub_mul, sum_sub_distrib, mul_sub]
  congr 1
  rw [sum_mul, sum_div]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum, mul_sum, sum_div]
  exact sum_congr rfl fun l _ => by ring

lemma dot_schurRhs (A : Matrix (Fin (n + 1)) (Fin (n + 1)) K) (y : Fin (n + 1) → K)
    (x' : Fin n → K) :
    schurRhs A y ⬝ᵥ x'
      = (fun i => y i.succ) ⬝ᵥ x' - y 0 / A 0 0 * ∑ i, x' i * A i.succ 0 := by
  simp only [dotProduct, schurRhs, sub_mul, sum_sub_distrib, mul_sum]
  congr 1
  exact sum_congr rfl fun i _ => by ring

end Step

/-! ### Positive definite systems -/

section Ordered

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [DecidableEq K]

/-- The Schur complement of a positive definite matrix (no symmetry needed) is positive
definite: with `a = ∑ A₀ₗ x'ₗ`, `b = ∑ x'ᵢ Aᵢ₀`, `x₀ = −(a+b)/(2p)` one has
`x'ᵀ S x' = xᵀ A x + (a − b)² / (4p)`. -/
theorem schur_posDef {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) K)
    (hA : ∀ x, x ≠ 0 → 0 < x ⬝ᵥ (A *ᵥ x)) :
    0 < A 0 0 ∧ ∀ x', x' ≠ 0 → 0 < x' ⬝ᵥ (schur A *ᵥ x') := by
  have hp : 0 < A 0 0 := by
    have h := hA (Fin.cons 1 0) (fun h => by simpa using congrFun h 0)
    rw [qf_cons] at h
    simpa [dotProduct, mulVec] using h
  refine ⟨hp, fun x' hx' => ?_⟩
  set a := ∑ l, A 0 l.succ * x' l
  set b := ∑ i, x' i * A i.succ 0
  set D := x' ⬝ᵥ (A.submatrix Fin.succ Fin.succ *ᵥ x')
  set t := -(a + b) / (2 * A 0 0)
  have h1 := hA (Fin.cons t x') (fun h => hx' (funext fun i => by
    simpa using congrFun h i.succ))
  rw [qf_cons] at h1
  rw [qf_schur]
  have key : D - b * a / A 0 0
      = (A 0 0 * t ^ 2 + t * a + t * b + D) + (a - b) ^ 2 / (4 * A 0 0) := by
    simp only [t]
    field_simp
    ring
  have h2 : 0 ≤ (a - b) ^ 2 / (4 * A 0 0) := by positivity
  linarith

/-- **Deliverable 1 (positive definite case).** If `xᵀAx > 0` for every `x ≠ 0`, elimination
never meets a zero pivot and `A (solve A y) = y`. -/
theorem solve_posDef : ∀ {n : ℕ} (A : Matrix (Fin n) (Fin n) K),
    (∀ x, x ≠ 0 → 0 < x ⬝ᵥ (A *ᵥ x)) → ∀ y, A *ᵥ solve n A y = y
  | 0, _, _, _ => funext fun i => i.elim0
  | n + 1, A, hA, y => by
    obtain ⟨hp, hS⟩ := schur_posDef A hA
    have ih := solve_posDef (schur A) hS (schurRhs A y)
    rw [solve_succ_of_ne A y hp.ne']
    funext i
    refine Fin.cases ?_ (fun i => ?_) i
    · exact pivot_row_zero A y hp.ne' _
    · have := pivot_row_succ A y hp.ne' (solve n (schur A) (schurRhs A y)) i
      rw [ih] at this
      exact sub_eq_zero.mp (this.trans (sub_self _))

/-! ### Bounded-below quadratics (positive semidefinite case) -/

/-- The quadratic objective `f(x) = xᵀAx − 2yᵀx`. -/
def qobj {n : ℕ} (A : Matrix (Fin n) (Fin n) K) (y x : Fin n → K) : K :=
  x ⬝ᵥ (A *ᵥ x) - 2 * (y ⬝ᵥ x)

lemma eq_zero_of_bdd_linear {α β m : K} (h : ∀ t, m ≤ α * t + β) : α = 0 := by
  by_contra hα
  have := h ((m - β - 1) / α)
  rw [mul_div_cancel₀ _ hα] at this
  linarith

lemma nonneg_of_bdd_quad {a b m : K} (h : ∀ t, m ≤ a * t ^ 2 + b * t) : 0 ≤ a := by
  by_contra ha
  rw [not_le] at ha
  set s := (|m| + 1) / (-a) + 1 with hs_def
  have hs1 : 1 ≤ s := by
    have : 0 ≤ (|m| + 1) / (-a) := div_nonneg (by positivity) (by linarith)
    linarith
  have h1 := h s
  have h2 := h (-s)
  have h3 : m ≤ a * s ^ 2 := by nlinarith
  have h4 : a * s ^ 2 ≤ a * s := by
    have : s ≤ s ^ 2 := by nlinarith
    exact mul_le_mul_of_nonpos_left this ha.le
  have ha' : a ≠ 0 := ha.ne
  have h5 : a * s = -(|m| + 1) + a := by
    rw [hs_def]; field_simp
  have h6 : -|m| ≤ m := neg_abs_le m
  linarith

lemma dot_mulVec_comm {n : ℕ} {A : Matrix (Fin n) (Fin n) K} (hs : ∀ i j, A i j = A j i)
    (x z : Fin n → K) : z ⬝ᵥ (A *ᵥ x) = x ⬝ᵥ (A *ᵥ z) := by
  simp only [dotProduct, mulVec, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [hs j i]; ring

lemma qobj_cons {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) K) (y : Fin (n + 1) → K)
    (x₀ : K) (x' : Fin n → K) :
    qobj A y (Fin.cons x₀ x')
      = A 0 0 * x₀ ^ 2 + x₀ * ∑ l, A 0 l.succ * x' l + x₀ * ∑ i, x' i * A i.succ 0
        - 2 * y 0 * x₀ + qobj (A.submatrix Fin.succ Fin.succ) (fun i => y i.succ) x' := by
  have hy : y = Fin.cons (y 0) (fun i => y i.succ) := (Fin.cons_self_tail y).symm
  rw [qobj, qf_cons, hy, dot_cons, ← hy, qobj]
  ring

/-- Completing the square at a nonzero pivot, for symmetric `A`. -/
lemma qobj_complete {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) K) (y : Fin (n + 1) → K)
    (hs : ∀ i j, A i j = A j i) (hp : A 0 0 ≠ 0) (x₀ : K) (x' : Fin n → K) :
    qobj A y (Fin.cons x₀ x')
      = A 0 0 * (x₀ - backVal A y x') ^ 2 + qobj (schur A) (schurRhs A y) x' - y 0 ^ 2 / A 0 0 := by
  rw [qobj_cons]
  have hab : ∑ i, x' i * A i.succ 0 = ∑ l, A 0 l.succ * x' l :=
    sum_congr rfl fun i _ => by rw [hs]; ring
  have e : qobj (schur A) (schurRhs A y) x'
      = qobj (A.submatrix Fin.succ Fin.succ) (fun i => y i.succ) x'
        - (∑ l, A 0 l.succ * x' l) ^ 2 / A 0 0 + 2 * y 0 * (∑ l, A 0 l.succ * x' l) / A 0 0 := by
    rw [qobj, qobj, qf_schur, dot_schurRhs, hab]
    field_simp
    ring
  rw [e, hab, backVal]
  field_simp
  ring

/-- **Bounded-below quadratics.** For symmetric `A`, if `f(x) = xᵀAx − 2yᵀx` is bounded below,
then elimination with zero-pivot skipping returns a solution of `A x = y`, and this solution
minimises `f`. -/
theorem solve_isMin : ∀ {n : ℕ} (A : Matrix (Fin n) (Fin n) K), (∀ i j, A i j = A j i) →
    ∀ (y : Fin n → K) (m : K), (∀ x, m ≤ qobj A y x) →
    A *ᵥ solve n A y = y ∧ ∀ x, qobj A y (solve n A y) ≤ qobj A y x
  | 0, _, _, _, _, _ => ⟨funext fun i => i.elim0, fun x => le_of_eq (by
      simp [qobj, dotProduct])⟩
  | n + 1, A, hs, y, m, hb => by
    by_cases hp : A 0 0 = 0
    · -- zero pivot: the leading row vanishes and `y 0 = 0`
      have hy0 : y 0 = 0 := by
        have : (-2 * y 0) = 0 := eq_zero_of_bdd_linear (β := 0) (m := m) fun t => by
          have h := hb (Fin.cons t 0)
          rw [qobj_cons] at h
          simpa [hp, qobj, dotProduct, mulVec, mul_comm] using h
        linarith
      have hrow : ∀ l : Fin n, A 0 l.succ = 0 := by
        intro l
        have : 2 * A 0 l.succ = 0 := eq_zero_of_bdd_linear
          (β := A l.succ l.succ - 2 * y l.succ) (m := m) fun t => by
          have h := hb (Fin.cons t (Pi.single l 1))
          rw [qobj_cons] at h
          simp only [hp, hy0, qobj] at h
          have e1 : ∑ l', A 0 l'.succ * (Pi.single l (1 : K) : Fin n → K) l' = A 0 l.succ := by
            simp [Pi.single_apply]
          have e2 : ∑ i, (Pi.single l (1 : K) : Fin n → K) i * A i.succ 0 = A 0 l.succ := by
            simp [Pi.single_apply, hs l.succ 0]
          have e3 : (Pi.single l (1 : K) : Fin n → K) ⬝ᵥ
              (A.submatrix Fin.succ Fin.succ *ᵥ (Pi.single l (1 : K) : Fin n → K))
              = A l.succ l.succ := by
            simp [dotProduct, mulVec, Pi.single_apply]
          have e4 : (fun i => y i.succ) ⬝ᵥ (Pi.single l (1 : K) : Fin n → K) = y l.succ := by
            simp [dotProduct, Pi.single_apply]
          rw [e1, e2, e3, e4] at h
          linarith
        linarith
      have hcol : ∀ i : Fin n, A i.succ 0 = 0 := fun i => by rw [hs]; exact hrow i
      have hred : ∀ x₀ x', qobj A y (Fin.cons x₀ x')
          = qobj (A.submatrix Fin.succ Fin.succ) (fun i => y i.succ) x' := by
        intro x₀ x'
        rw [qobj_cons]; simp [hp, hy0, hrow, hcol]
      have ih := solve_isMin (A.submatrix Fin.succ Fin.succ) (fun i j => hs _ _)
        (fun i => y i.succ) m (fun x' => (hred 0 x') ▸ hb _)
      rw [solve_succ_of_eq A y hp]
      refine ⟨?_, ?_⟩
      · funext i
        refine Fin.cases ?_ (fun i => ?_) i
        · rw [skip_row_zero]; simp [hrow, hy0]
        · rw [skip_row_succ, ih.1]
      · intro x
        rw [hred, ← Fin.cons_self_tail x, hred]
        exact ih.2 _
    · -- nonzero pivot
      have hp0 : 0 ≤ A 0 0 := nonneg_of_bdd_quad (b := -2 * y 0) (m := m) fun t => by
        have h := hb (Fin.cons t 0)
        rw [qobj_cons] at h
        simp [qobj, dotProduct, mulVec] at h
        linarith
      have hpos : 0 < A 0 0 := lt_of_le_of_ne hp0 (Ne.symm hp)
      have hSs : ∀ i j, schur A i j = schur A j i := by
        intro i j; simp only [schur]; rw [hs i.succ j.succ, hs i.succ 0, hs 0 j.succ]; ring
      have hSb : ∀ x', m + y 0 ^ 2 / A 0 0 ≤ qobj (schur A) (schurRhs A y) x' := by
        intro x'
        have h := hb (Fin.cons (backVal A y x') x')
        rw [qobj_complete A y hs hp] at h
        simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
          mul_zero, zero_add] at h
        linarith
      have ih := solve_isMin (schur A) hSs (schurRhs A y) _ hSb
      rw [solve_succ_of_ne A y hp]
      refine ⟨?_, ?_⟩
      · funext i
        refine Fin.cases ?_ (fun i => ?_) i
        · exact pivot_row_zero A y hp _
        · have := pivot_row_succ A y hp (solve n (schur A) (schurRhs A y)) i
          rw [ih.1] at this
          exact sub_eq_zero.mp (this.trans (sub_self _))
      · intro x
        rw [← Fin.cons_self_tail x, qobj_complete A y hs hp, qobj_complete A y hs hp]
        have h1 := ih.2 (Fin.tail x)
        have h2 : 0 ≤ A 0 0 * (x 0 - backVal A y (Fin.tail x)) ^ 2 := by positivity
        simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
          mul_zero, zero_add]
        linarith

/-! ### Quadratic minimisation (deliverable 2) -/

/-- Expansion around a solution of `A z = y` (symmetric `A`). -/
theorem qobj_eq_add {n : ℕ} {A : Matrix (Fin n) (Fin n) K} (hs : ∀ i j, A i j = A j i)
    {y z : Fin n → K} (hz : A *ᵥ z = y) (x : Fin n → K) :
    qobj A y x = qobj A y z + (x - z) ⬝ᵥ (A *ᵥ (x - z)) := by
  have h1 : z ⬝ᵥ (A *ᵥ x) = x ⬝ᵥ y := by rw [dot_mulVec_comm hs, hz]
  simp only [qobj, mulVec_sub, sub_dotProduct, dotProduct_sub, h1, hz]
  rw [dotProduct_comm y x, dotProduct_comm y z]
  ring

/-- The value at a solution: `f(z) = −yᵀz`. -/
theorem qobj_min_value {n : ℕ} {A : Matrix (Fin n) (Fin n) K} {y z : Fin n → K}
    (hz : A *ᵥ z = y) : qobj A y z = -(y ⬝ᵥ z) := by
  rw [qobj, hz, dotProduct_comm z y]; ring

/-- **Deliverable 2.** For symmetric positive semidefinite `A` and any solution `A z = y`, `z`
minimises `f(x) + c = xᵀAx − 2yᵀx + c`, with minimum value `c − yᵀz`. -/
theorem qobj_min {n : ℕ} {A : Matrix (Fin n) (Fin n) K} (hs : ∀ i j, A i j = A j i)
    (hpsd : ∀ x, 0 ≤ x ⬝ᵥ (A *ᵥ x)) {y z : Fin n → K} (hz : A *ᵥ z = y) (c : K) :
    (∀ x, qobj A y z + c ≤ qobj A y x + c) ∧ qobj A y z + c = c - y ⬝ᵥ z := by
  refine ⟨fun x => ?_, by rw [qobj_min_value hz]; ring⟩
  rw [qobj_eq_add hs hz x]
  linarith [hpsd (x - z)]

/-- **Deliverable 1 (positive semidefinite case, dependent directions dropped).** For symmetric
positive semidefinite `A` and `y = A z` in the range of `A`, `A (solve A y) = y`; moreover
`solve A y` minimises `f`. -/
theorem solve_psd {n : ℕ} {A : Matrix (Fin n) (Fin n) K} (hs : ∀ i j, A i j = A j i)
    (hpsd : ∀ x, 0 ≤ x ⬝ᵥ (A *ᵥ x)) {y z : Fin n → K} (hz : A *ᵥ z = y) :
    A *ᵥ solve n A y = y ∧ ∀ x, qobj A y (solve n A y) ≤ qobj A y x :=
  solve_isMin A hs y (qobj A y z) fun x => by
    have := (qobj_min hs hpsd hz 0).1 x
    simpa using this

/-- For symmetric `A`, the quadratic `xᵀAx − 2yᵀx` is bounded below iff `A` is positive
semidefinite and `y` lies in the range of `A`. -/
theorem bddBelow_iff {n : ℕ} {A : Matrix (Fin n) (Fin n) K} (hs : ∀ i j, A i j = A j i)
    (y : Fin n → K) :
    (∃ m, ∀ x, m ≤ qobj A y x) ↔ (∀ x, 0 ≤ x ⬝ᵥ (A *ᵥ x)) ∧ ∃ z, A *ᵥ z = y := by
  constructor
  · rintro ⟨m, hm⟩
    refine ⟨fun x => ?_, ⟨_, (solve_isMin A hs y m hm).1⟩⟩
    refine nonneg_of_bdd_quad (b := -2 * (y ⬝ᵥ x)) (m := m) fun t => ?_
    have h := hm (t • x)
    simp only [qobj, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul] at h
    linarith
  · rintro ⟨hpsd, z, hz⟩
    exact ⟨qobj A y z, fun x => by simpa using (qobj_min hs hpsd hz 0).1 x⟩

end Ordered

/-- **Symmetry is needed for zero-pivot skipping.** `A = [[0, 1], [−1, 0]]` is positive
semidefinite as a quadratic form (`xᵀAx = 0`) and `y = A (0, 1)` is in its range, but the
elimination skips both zero pivots and returns `0`, which does not solve `A x = y`. -/
theorem psd_needs_symm :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℚ) (y z : Fin 2 → ℚ), (∀ x, 0 ≤ x ⬝ᵥ (A *ᵥ x)) ∧
      A *ᵥ z = y ∧ A *ᵥ solve 2 A y ≠ y := by
  refine ⟨!![0, 1; -1, 0], ![1, 0], ![0, 1], fun x => ?_, ?_, ?_⟩
  · simp [dotProduct, mulVec, Fin.sum_univ_two]
    nlinarith
  · funext i; fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two]
  · intro h
    have h0 : solve 2 (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℚ) ![(1 : ℚ), 0] = 0 := by
      rw [solve_succ_of_eq _ _ (by simp)]
      rw [solve_succ_of_eq _ _ (by simp)]
      funext i; fin_cases i <;> simp
    have := congrFun h 0
    rw [h0, mulVec_zero] at this
    simp at this

end CriticalCounting.Walks.Solve
