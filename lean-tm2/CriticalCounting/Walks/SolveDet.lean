import CriticalCounting.Walks.Solve
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# Walks/SolveDet: elimination entries are ratios of minors

Paper: *Critical Ising and hard-core counting by compressing walks* (December 2026), §3.3,
"Arithmetic":
> Clearing denominators and bounding minors gives polynomial bit length in the listed sizes for
> all solves.

This file proves the determinant identities behind that sentence, for the elimination `solve`
of `Walks/Solve.lean` exactly as implemented (zero-pivot skipping included), over any field.

* `aug A y`: the augmented matrix `[A | y]`, columns `Option (Fin n)` (`none` is the right-hand
  side). `schurR M c₀`: the Schur complement of a pivot `M 0 c₀` in a rectangular matrix (all
  columns kept); `aug_schur`, `aug_skip`: one elimination step and one skip, on `[A | y]`.
* `det_cons_schurR` (**one-step Sylvester identity**): for every choice of rows `r` and columns
  `c` (any maps, repetitions allowed), the bordered minor of `M` equals the pivot times the minor
  of the Schur complement.
* `LevelOf Big₀ M q D`: `D ≠ 0`, and for every square minor of `M` of size `m`, `D` times it is a
  minor of `Big₀` of size `m + q`. It holds for `[A | y]` at every recursion level of `solve`,
  with `q` the number of pivots taken so far and `D` their product (`LevelOf.pivot`,
  `LevelOf.submatrix`, `levelOf_self`). In particular every entry of every level is
  (minor of size `q+1`)/(minor of size `q`) of the input `[A₀ | y₀]` (`LevelOf.entry`,
  `LevelOf.den`).
* `solve_pivots` (structure of the output, any input): there is an injective list `R` of pivot
  rows with `det A[R,R] ≠ 0` such that the rows `R` of `A x = y` hold and `x` vanishes off `R`.
* `solve_cramer` (Cramer's rule for the output): `det A[R,R] · x_i` is a minor of `[A | y]` of
  size `|R|` (or `x_i = 0`).

## Deviations

* The paper only asserts the bound; the elimination order (leading pivot, zero pivots skipped) is
  ours (`Walks/Solve.lean`). Minors are taken along arbitrary maps `Fin m → rows`,
  `Fin m → columns`; non-injective maps give zero minors.
-/

set_option linter.unusedSectionVars false

namespace CriticalCounting.Walks.Solve

open Matrix Finset

variable {K : Type*} [Field K] [DecidableEq K]

/-! ### Augmented matrix and rectangular Schur complements -/

/-- The augmented matrix `[A | y]`; column `none` is the right-hand side. -/
def aug {n : ℕ} (A : Matrix (Fin n) (Fin n) K) (y : Fin n → K) :
    Matrix (Fin n) (Option (Fin n)) K :=
  fun i c => match c with
    | none => y i
    | some j => A i j

@[simp] lemma aug_none {n : ℕ} (A : Matrix (Fin n) (Fin n) K) (y : Fin n → K) (i : Fin n) :
    aug A y i none = y i := rfl

@[simp] lemma aug_some {n : ℕ} (A : Matrix (Fin n) (Fin n) K) (y : Fin n → K) (i j : Fin n) :
    aug A y i (some j) = A i j := rfl

/-- Schur complement of the pivot `M 0 c₀` in a rectangular matrix (all columns kept). -/
def schurR {n : ℕ} {γ : Type*} (M : Matrix (Fin (n + 1)) γ K) (c₀ : γ) : Matrix (Fin n) γ K :=
  fun i c => M i.succ c - M i.succ c₀ / M 0 c₀ * M 0 c

lemma aug_schur {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) K) (y : Fin (n + 1) → K) :
    aug (schur A) (schurRhs A y) = (schurR (aug A y) (some 0)).submatrix id (Option.map Fin.succ) := by
  ext i c; cases c <;> rfl

lemma aug_skip {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) K) (y : Fin (n + 1) → K) :
    aug (A.submatrix Fin.succ Fin.succ) (fun i => y i.succ)
      = (aug A y).submatrix Fin.succ (Option.map Fin.succ) := by
  ext i c; cases c <;> rfl

/-- **One-step Sylvester identity.** Bordering any minor of the Schur complement by the pivot row
and column gives a minor of `M` equal to the pivot times the original minor. -/
theorem det_cons_schurR {n m : ℕ} {γ : Type*} (M : Matrix (Fin (n + 1)) γ K) (c₀ : γ)
    (hp : M 0 c₀ ≠ 0) (r : Fin m → Fin n) (c : Fin m → γ) :
    (M.submatrix (Fin.cons 0 (Fin.succ ∘ r) : Fin (m + 1) → Fin (n + 1))
        (Fin.cons c₀ c : Fin (m + 1) → γ)).det
      = M 0 c₀ * ((schurR M c₀).submatrix r c).det := by
  set N := M.submatrix (Fin.cons 0 (Fin.succ ∘ r) : Fin (m + 1) → Fin (n + 1))
    (Fin.cons c₀ c : Fin (m + 1) → γ) with hN
  set coef : Fin (m + 1) → K := Fin.cons 0 (fun i => -(M (r i).succ c₀ / M 0 c₀)) with hcoef
  set N' : Matrix (Fin (m + 1)) (Fin (m + 1)) K := fun i j => N i j + coef i * N 0 j with hN'
  have h1 : N'.det = N.det := det_eq_of_forall_row_eq_smul_add_const coef 0 rfl (fun i j => rfl)
  rw [← h1, det_succ_column_zero, Fin.sum_univ_succ]
  have hz : ∀ i : Fin m, N' i.succ 0 = 0 := by
    intro i
    simp only [hN', hN, hcoef, submatrix_apply, Fin.cons_succ, Fin.cons_zero, Function.comp_apply]
    field_simp
    ring
  simp only [hz, mul_zero, zero_mul, sum_const_zero, add_zero]
  have hsub : N'.submatrix (Fin.succAbove 0) Fin.succ = (schurR M c₀).submatrix r c := by
    ext i j
    rw [submatrix_apply, Fin.succAbove_zero]
    simp only [hN', hN, hcoef, submatrix_apply, Fin.cons_succ, Fin.cons_zero,
      Function.comp_apply, schurR]
    ring
  rw [hsub]
  simp [hN', hN, hcoef]

/-! ### Minor invariant along the recursion -/

/-- `D ≠ 0`, and `D` times every square minor of `M` of size `m` is a minor of `Big₀` of size
`m + q`. -/
def LevelOf {N n : ℕ} {γ₀ γ : Type*} (Big₀ : Matrix (Fin N) γ₀ K) (M : Matrix (Fin n) γ K)
    (q : ℕ) (D : K) : Prop :=
  D ≠ 0 ∧ ∀ (m : ℕ) (r : Fin m → Fin n) (c : Fin m → γ),
    ∃ (r' : Fin (m + q) → Fin N) (c' : Fin (m + q) → γ₀),
      D * (M.submatrix r c).det = (Big₀.submatrix r' c').det

section Level

variable {N : ℕ} {γ₀ : Type*} {Big₀ : Matrix (Fin N) γ₀ K}

lemma exists_minor_cast {a b : ℕ} (hab : a = b) (r : Fin b → Fin N) (c : Fin b → γ₀) :
    ∃ (r' : Fin a → Fin N) (c' : Fin a → γ₀),
      (Big₀.submatrix r' c').det = (Big₀.submatrix r c).det := by
  subst hab; exact ⟨r, c, rfl⟩

lemma levelOf_self : LevelOf Big₀ Big₀ 0 (1 : K) :=
  ⟨one_ne_zero, fun _ r c => ⟨r, c, one_mul _⟩⟩

lemma LevelOf.submatrix {n n' : ℕ} {γ γ' : Type*} {M : Matrix (Fin n) γ K} {q : ℕ} {D : K}
    (h : LevelOf Big₀ M q D) (f : Fin n' → Fin n) (g : γ' → γ) :
    LevelOf Big₀ (M.submatrix f g) q D :=
  ⟨h.1, fun m r c => by
    obtain ⟨r', c', e⟩ := h.2 m (f ∘ r) (g ∘ c)
    exact ⟨r', c', by rw [submatrix_submatrix]; exact e⟩⟩

lemma LevelOf.pivot {n : ℕ} {γ : Type*} {M : Matrix (Fin (n + 1)) γ K} {q : ℕ} {D : K}
    (h : LevelOf Big₀ M q D) (c₀ : γ) (hp : M 0 c₀ ≠ 0) :
    LevelOf Big₀ (schurR M c₀) (q + 1) (D * M 0 c₀) :=
  ⟨mul_ne_zero h.1 hp, fun m r c => by
    obtain ⟨r', c', e⟩ := h.2 (m + 1) (Fin.cons 0 (Fin.succ ∘ r)) (Fin.cons c₀ c)
    obtain ⟨r'', c'', e'⟩ := exists_minor_cast (Big₀ := Big₀) (a := m + (q + 1)) (by omega) r' c'
    refine ⟨r'', c'', ?_⟩
    rw [e', ← e, det_cons_schurR M c₀ hp]
    ring⟩

/-- The common denominator `D` of a level is itself a minor (of size `q`). -/
lemma LevelOf.den {n : ℕ} {γ : Type*} {M : Matrix (Fin n) γ K} {q : ℕ} {D : K}
    (h : LevelOf Big₀ M q D) :
    ∃ (r' : Fin q → Fin N) (c' : Fin q → γ₀), D = (Big₀.submatrix r' c').det := by
  obtain ⟨r', c', e⟩ := h.2 0 Fin.elim0 Fin.elim0
  obtain ⟨r'', c'', e'⟩ := exists_minor_cast (Big₀ := Big₀) (a := q) (by omega) r' c'
  exact ⟨r'', c'', by rw [e', ← e]; simp⟩

/-- `D` times an entry of a level is a minor of size `q + 1`. -/
lemma LevelOf.entry {n : ℕ} {γ : Type*} {M : Matrix (Fin n) γ K} {q : ℕ} {D : K}
    (h : LevelOf Big₀ M q D) (i : Fin n) (c : γ) :
    ∃ (r' : Fin (q + 1) → Fin N) (c' : Fin (q + 1) → γ₀),
      D * M i c = (Big₀.submatrix r' c').det := by
  obtain ⟨r', c', e⟩ := h.2 1 (fun _ => i) (fun _ => c)
  obtain ⟨r'', c'', e'⟩ := exists_minor_cast (Big₀ := Big₀) (a := q + 1) (by omega) r' c'
  exact ⟨r'', c'', by rw [e', ← e, det_fin_one]; rfl⟩

lemma LevelOf.skip {n : ℕ} {A : Matrix (Fin (n + 1)) (Fin (n + 1)) K} {y : Fin (n + 1) → K}
    {q : ℕ} {D : K} (h : LevelOf Big₀ (aug A y) q D) :
    LevelOf Big₀ (aug (A.submatrix Fin.succ Fin.succ) (fun i => y i.succ)) q D := by
  rw [aug_skip]; exact h.submatrix _ _

lemma LevelOf.step {n : ℕ} {A : Matrix (Fin (n + 1)) (Fin (n + 1)) K} {y : Fin (n + 1) → K}
    {q : ℕ} {D : K} (h : LevelOf Big₀ (aug A y) q D) (hp : A 0 0 ≠ 0) :
    LevelOf Big₀ (aug (schur A) (schurRhs A y)) (q + 1) (D * A 0 0) := by
  rw [aug_schur]; exact (h.pivot (some 0) hp).submatrix _ _

end Level

/-! ### Structure of the output: pivot rows and Cramer's rule -/

/-- **Pivot rows.** For any input, there is an injective list `R` of rows with
`det A[R,R] ≠ 0` such that the equations of the rows `R` hold and the output vanishes off `R`. -/
theorem solve_pivots : ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) K) (y : Fin n → K),
    ∃ (q : ℕ) (R : Fin q → Fin n), Function.Injective R ∧ (A.submatrix R R).det ≠ 0 ∧
      (∀ a, (A *ᵥ solve n A y) (R a) = y (R a)) ∧ ∀ s, s ∉ Set.range R → solve n A y s = 0
  | 0, A, y => ⟨0, Fin.elim0, fun a => a.elim0, by simp, fun a => a.elim0, fun s => s.elim0⟩
  | n + 1, A, y => by
    by_cases hp : A 0 0 = 0
    · obtain ⟨q, R, hinj, hdet, hrow, hz⟩ :=
        solve_pivots n (A.submatrix Fin.succ Fin.succ) (fun i => y i.succ)
      refine ⟨q, Fin.succ ∘ R, (Fin.succ_injective _).comp hinj, ?_, fun a => ?_, fun s hs => ?_⟩
      · rwa [← submatrix_submatrix]
      · rw [solve_succ_of_eq A y hp, Function.comp_apply, skip_row_succ, hrow]
      · rw [solve_succ_of_eq A y hp]
        refine Fin.cases (by simp) (fun s' hs' => ?_) s hs
        rw [Fin.cons_succ]
        exact hz s' fun ⟨a, ha⟩ => hs' ⟨a, by simp [ha]⟩
    · obtain ⟨q, R, hinj, hdet, hrow, hz⟩ :=
        solve_pivots n (schur A) (schurRhs A y)
      have hR : Function.Injective (Fin.cons 0 (Fin.succ ∘ R) : Fin (q + 1) → Fin (n + 1)) :=
        Fin.cons_injective_iff.mpr ⟨fun ⟨a, ha⟩ => Fin.succ_ne_zero _ ha,
          (Fin.succ_injective _).comp hinj⟩
      refine ⟨q + 1, Fin.cons 0 (Fin.succ ∘ R), hR, ?_, fun a => ?_, fun s hs => ?_⟩
      · rw [det_cons_schurR A 0 hp R (Fin.succ ∘ R)]
        refine mul_ne_zero hp ?_
        have : (schurR A 0).submatrix R (Fin.succ ∘ R) = (schur A).submatrix R R := by
          ext i j; rfl
        rwa [this]
      · rw [solve_succ_of_ne A y hp]
        refine Fin.cases ?_ (fun a => ?_) a
        · simp only [Fin.cons_zero]; exact pivot_row_zero A y hp _
        · simp only [Fin.cons_succ, Function.comp_apply]
          have := pivot_row_succ A y hp (solve n (schur A) (schurRhs A y)) (R a)
          rw [hrow a, sub_self] at this
          exact sub_eq_zero.mp this
      · rw [solve_succ_of_ne A y hp]
        refine Fin.cases (fun h => absurd ⟨0, by simp⟩ h) (fun s' hs' => ?_) s hs
        rw [Fin.cons_succ]
        exact hz s' fun ⟨a, ha⟩ => hs' ⟨a.succ, by simp [ha]⟩

/-- A sum over `Fin n` of a function vanishing off the range of an injective `R` is the sum
over `R`. -/
lemma sum_range_inj {n q : ℕ} {R : Fin q → Fin n} (hR : Function.Injective R) (f : Fin n → K)
    (hf : ∀ s, s ∉ Set.range R → f s = 0) : ∑ s, f s = ∑ a, f (R a) := by
  rw [← sum_image (s := univ) (fun a _ b _ h => hR h)]
  refine (sum_subset (subset_univ _) fun s _ hs => hf s ?_).symm
  rintro ⟨a, rfl⟩
  exact hs (mem_image_of_mem R (mem_univ a))

/-- **Cramer's rule for the output.** With the pivot rows `R`, `det A[R,R] · x_i` is a minor of
`[A | y]` of size `|R|` (column `i` of `A[R,R]` replaced by `y`), or `x_i = 0`. -/
theorem solve_cramer (n : ℕ) (A : Matrix (Fin n) (Fin n) K) (y : Fin n → K) :
    ∃ (q : ℕ) (R : Fin q → Fin n), (A.submatrix R R).det ≠ 0 ∧
      ((aug A y).submatrix R (some ∘ R)).det = (A.submatrix R R).det ∧
      ∀ i, solve n A y i = 0 ∨ ∃ c : Fin q → Option (Fin n),
        (A.submatrix R R).det * solve n A y i = ((aug A y).submatrix R c).det := by
  obtain ⟨q, R, hinj, hdet, hrow, hz⟩ := solve_pivots n A y
  set x := solve n A y
  refine ⟨q, R, hdet, rfl, fun i => ?_⟩
  by_cases hi : i ∈ Set.range R
  · right
    obtain ⟨a, rfl⟩ := hi
    refine ⟨Function.update (some ∘ R) a none, ?_⟩
    -- the pivot subsystem `A[R,R] (x ∘ R) = y ∘ R`
    have hsys : A.submatrix R R *ᵥ (x ∘ R) = y ∘ R := by
      funext b
      rw [Function.comp_apply, ← hrow b, mulVec, mulVec, dotProduct, dotProduct,
        sum_range_inj hinj (fun s => A (R b) s * x s) (fun s hs => by rw [hz s hs, mul_zero])]
      rfl
    have hcr : (A.submatrix R R).cramer (y ∘ R) = (A.submatrix R R).det • (x ∘ R) := by
      rw [← hsys, cramer_eq_adjugate_mulVec, mulVec_mulVec, adjugate_mul, smul_mulVec,
        one_mulVec]
    have h1 := congrFun hcr a
    rw [cramer_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply] at h1
    rw [← h1]
    congr 1
    ext b j
    by_cases hj : j = a
    · subst hj; simp
    · simp [hj]
  · left; exact hz i hi

end CriticalCounting.Walks.Solve
