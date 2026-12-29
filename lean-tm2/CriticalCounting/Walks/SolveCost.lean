import CriticalCounting.Walks.SolveBits

/-!
# Walks/SolveCost: the elimination in the `TimeM` cost model

Paper: *Critical Ising and hard-core counting by compressing walks* (December 2026), §3.3,
"Arithmetic": "Clearing denominators and bounding minors gives polynomial bit length in the
listed sizes for all solves."

`solveM n A y : TimeM (Fin n → ℚ)` mirrors `solve` (`Walks/Solve.lean`) operation by operation
in the cost model of `Ising/Cost/TimeM.lean`:

* reading entry `(i, j)` of a stored matrix costs `i + j + 2`, entry `i` of a stored vector
  `i + 1` (`readM`, `readV`); every table built is stored (`tabM`, one structural step per cell);
* the zero test of the pivot is a charged rational comparison (`isZeroQ`);
* every rational `+ − × ÷` is charged `(sizeQ a + sizeQ b + 1)²` (`addQ`, `subQ`, `mulQ`,
  `divQ`); the dot product of the back substitution is a `sumL` (suffix sums, the `Finset.sum`
  order).

Results.
* `solveM_val`: `(solveM n A y).val = solve n A y`.
* `solveM_time_le`: if all rationals of the elimination (entries of every level, of every
  intermediate solution, every back-substitution suffix sum) have `sizeQ ≤ σ` (the invariant
  `ElimInv` of `Walks/SolveBits.lean`), then `time ≤ n · levelBound n σ` with
  `levelBound n σ = 16 (n+1)² ((5σ+2)² + 4n + 6)`.
* **`solveM_time_scaled`**: for integer-scaled input `[A | y]` (`Scaled L B`, `B ≥ 1`, `L ≥ 1`)
  of size `N`,
  `time ≤ N · 16 (N+1)² ((5σ+2)² + 4N + 6)` with `σ = 6N(size N + size B) + size N + 2 size L + 12`,
  a polynomial in `N` and the input bit sizes `size B`, `size L`.
* **`solveM_time_input`**: for arbitrary rational input whose entries have `sizeQ ≤ s`,
  `time ≤ N · levelBound N σ` with `σ = 6N(size N + S + s + 1) + size N + 2S + 12`,
  `S = N((N+1)s + 1) + 1`; i.e. `O(N³ σ²) = O(N⁹ s²)` up to logarithmic factors in `N`.
* Multipliers `A(i+1,0)/p` and products `mult · A(0,l+1)` are not listed in `ElimInv`; their
  sizes (`≤ 2σ`, `≤ 3σ`) follow from `sizeQ_div_le`, `sizeQ_mul_le` inside the proofs.

Deviations / caveats.
* As for every `TimeM` mirror, this is a cost model of an evaluation strategy; the value theorem
  ties it to the pure `solve`.
* The skip branch copies the submatrix (charged), although the pure code uses a view.
-/

set_option linter.unusedSectionVars false

namespace CriticalCounting.Walks.Solve

open Matrix Finset CriticalCounting.Ising.Cost TimeM

/-! ### Primitives -/

/-- Read entry `(i, j)` of a stored matrix (row access, then column access). -/
def readM {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℚ) (i : Fin n) (j : Fin m) : TimeM ℚ :=
  charge (A i j) (i.val + j.val + 2)

/-- Read entry `i` of a stored vector. -/
def readV {α : Type} {n : ℕ} (v : Fin n → α) (i : Fin n) : TimeM α := charge (v i) (i.val + 1)

/-- Zero test of a rational (a charged comparison with `0`). -/
def isZeroQ (p : ℚ) : TimeM Bool := charge (decide (p = 0)) ((sizeQ p + sizeQ 0 + 1) ^ 2)

/-- Tabulate `f` on `Fin n` into a stored list (one step per cell). -/
def tabM {α : Type} (n : ℕ) (f : Fin n → TimeM α) (d : α) : TimeM (Fin n → α) := do
  let l ← mapL f (List.finRange n)
  pure fun i => l.getD i d

@[simp] lemma readM_val {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℚ) (i j) : (readM A i j).val = A i j :=
  rfl
@[simp] lemma readV_val {α : Type} {n : ℕ} (v : Fin n → α) (i) : (readV v i).val = v i := rfl
@[simp] lemma isZeroQ_val (p : ℚ) : (isZeroQ p).val = decide (p = 0) := rfl

lemma tabM_val {α : Type} (n : ℕ) (f : Fin n → TimeM α) (d : α) :
    (tabM n f d).val = fun i => (f i).val := by
  funext i
  simp [tabM, List.getD_eq_getElem?_getD]

lemma sum_map_le' {α : Type} (l : List α) (g : α → ℕ) (c : ℕ) (h : ∀ a ∈ l, g a ≤ c) :
    (l.map g).sum ≤ l.length * c := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    have := h a List.mem_cons_self
    have := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    omega

lemma tabM_time_le {α : Type} (n : ℕ) (f : Fin n → TimeM α) (d : α) (c : ℕ)
    (h : ∀ i, (f i).time ≤ c) : (tabM n f d).time ≤ n * c + n + 1 := by
  simp only [tabM, time_bind, mapL_time, time_pure, add_zero]
  have := sum_map_le' (List.finRange n) (fun i => (f i).time) c (fun i _ => h i)
  rw [List.length_finRange] at this
  rw [List.length_finRange]
  omega

/-! ### The pieces of one elimination step -/

section Pieces

variable {n : ℕ}

/-- The multipliers `A (i+1) 0 / p`. -/
def multM (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ) (p : ℚ) : TimeM (Fin n → ℚ) :=
  tabM n (fun i => do let a ← readM A i.succ 0; divQ a p) 0

/-- The Schur complement, from the multipliers. -/
def schurM (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ) (m : Fin n → ℚ) :
    TimeM (Matrix (Fin n) (Fin n) ℚ) :=
  tabM n (fun i => tabM n (fun l => do
    let a ← readM A i.succ l.succ
    let b ← readM A 0 l.succ
    let c ← readV m i
    let t ← mulQ c b
    subQ a t) 0) (fun _ => 0)

/-- The reduced right-hand side, from the multipliers. -/
def rhsM (y : Fin (n + 1) → ℚ) (m : Fin n → ℚ) : TimeM (Fin n → ℚ) := do
  let y0 ← readV y 0
  tabM n (fun i => do
    let a ← readV y i.succ
    let c ← readV m i
    let t ← mulQ c y0
    subQ a t) 0

/-- One term `A 0 (l+1) · x'_l` of the back-substitution dot product. -/
def dotTerm (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ) (x' : Fin n → ℚ) (l : Fin n) : TimeM ℚ := do
  let a ← readM A 0 l.succ
  let b ← readV x' l
  mulQ a b

/-- The back-substitution dot product `∑_l A 0 (l+1) x'_l`. -/
def dotM (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ) (x' : Fin n → ℚ) : TimeM ℚ :=
  sumL (dotTerm A x') (List.finRange n)

/-- Copy of the submatrix without row and column `0` (zero pivot). -/
def subM (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ) : TimeM (Matrix (Fin n) (Fin n) ℚ) :=
  tabM n (fun i => tabM n (fun l => readM A i.succ l.succ) 0) (fun _ => 0)

/-- Copy of the tail of the right-hand side (zero pivot). -/
def tailM (y : Fin (n + 1) → ℚ) : TimeM (Fin n → ℚ) := tabM n (fun i => readV y i.succ) 0

/-- Store the output `(x₀, x')`. -/
def consM (x₀ : ℚ) (x' : Fin n → ℚ) : TimeM (Fin (n + 1) → ℚ) :=
  tabM (n + 1) (fun i => readV (Fin.cons x₀ x' : Fin (n + 1) → ℚ) i) 0

lemma multM_val (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ) (p : ℚ) :
    (multM A p).val = fun i => A i.succ 0 / p := by
  simp [multM, tabM_val, divQ]

lemma schurM_val (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ) :
    (schurM A (fun i => A i.succ 0 / A 0 0)).val = schur A := by
  simp only [schurM, tabM_val]
  funext i l
  simp [mulQ, subQ, schur]

lemma rhsM_val (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ) (y : Fin (n + 1) → ℚ) :
    (rhsM y (fun i => A i.succ 0 / A 0 0)).val = schurRhs A y := by
  simp only [rhsM, val_bind, readV_val, tabM_val]
  funext i
  simp [mulQ, subQ, schurRhs]

lemma dotM_val (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ) (x' : Fin n → ℚ) :
    (dotM A x').val = ∑ l, A 0 l.succ * x' l := by
  simp [dotM, dotTerm, mulQ, Fin.sum_univ_def]

lemma subM_val (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ) :
    (subM A).val = A.submatrix Fin.succ Fin.succ := by
  simp only [subM, tabM_val]; rfl

lemma tailM_val (y : Fin (n + 1) → ℚ) : (tailM y).val = fun i => y i.succ := by
  simp only [tailM, tabM_val]; rfl

lemma consM_val (x₀ : ℚ) (x' : Fin n → ℚ) : (consM x₀ x').val = Fin.cons x₀ x' := by
  simp only [consM, tabM_val]; rfl

/-! #### Time of the pieces -/

lemma subM_time (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ) :
    (subM A).time ≤ n * (n * (2 * n + 2) + n + 1) + n + 1 := by
  refine tabM_time_le _ _ _ _ fun i => tabM_time_le _ _ _ _ fun l => ?_
  simp only [readM, time_charge, Fin.val_succ]
  omega

lemma tailM_time (y : Fin (n + 1) → ℚ) : (tailM y).time ≤ n * (n + 1) + n + 1 :=
  tabM_time_le _ _ _ _ fun i => by simp only [readV, time_charge, Fin.val_succ]; omega

lemma consM_time (x₀ : ℚ) (x' : Fin n → ℚ) :
    (consM x₀ x').time ≤ (n + 1) * (n + 1) + (n + 1) + 1 :=
  tabM_time_le _ _ _ _ fun i => by simp only [readV, time_charge]; omega

variable {σ : ℕ}

lemma multM_time (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ) (hA : ∀ i j, sizeQ (A i j) ≤ σ) :
    (multM A (A 0 0)).time ≤ n * (n + 2 + (2 * σ + 1) ^ 2) + n + 1 := by
  refine tabM_time_le _ _ _ _ fun i => ?_
  simp only [time_bind, readM, time_charge, val_charge, divQ, Fin.val_succ, Fin.val_zero]
  have h1 := hA i.succ 0
  have h2 := hA 0 0
  have : (sizeQ (A i.succ 0) + sizeQ (A 0 0) + 1) ^ 2 ≤ (2 * σ + 1) ^ 2 :=
    Nat.pow_le_pow_left (by omega) 2
  omega

lemma schurM_time (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ) (hA : ∀ i j, sizeQ (A i j) ≤ σ) :
    (schurM A (fun i => A i.succ 0 / A 0 0)).time
      ≤ n * (n * (4 * n + 4 + 2 * (4 * σ + 1) ^ 2) + n + 1) + n + 1 := by
  refine tabM_time_le _ _ _ _ fun i => tabM_time_le _ _ _ _ fun l => ?_
  simp only [time_bind, readM, readV, time_charge, val_charge, mulQ, subQ, Fin.val_succ,
    Fin.val_zero]
  have hm : sizeQ (A i.succ 0 / A 0 0) ≤ 2 * σ :=
    (sizeQ_div_le _ _).trans (by have := hA i.succ 0; have := hA 0 0; omega)
  have ht : sizeQ (A i.succ 0 / A 0 0 * A 0 l.succ) ≤ 3 * σ :=
    (sizeQ_mul_le _ _).trans (by have := hA 0 l.succ; omega)
  have h1 : (sizeQ (A i.succ 0 / A 0 0) + sizeQ (A 0 l.succ) + 1) ^ 2 ≤ (4 * σ + 1) ^ 2 :=
    Nat.pow_le_pow_left (by have := hA 0 l.succ; omega) 2
  have h2 : (sizeQ (A i.succ l.succ) + sizeQ (A i.succ 0 / A 0 0 * A 0 l.succ) + 1) ^ 2
      ≤ (4 * σ + 1) ^ 2 :=
    Nat.pow_le_pow_left (by have := hA i.succ l.succ; omega) 2
  have hi := i.isLt
  have hl := l.isLt
  omega

lemma rhsM_time (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ) (y : Fin (n + 1) → ℚ)
    (hA : ∀ i j, sizeQ (A i j) ≤ σ) (hy : ∀ i, sizeQ (y i) ≤ σ) :
    (rhsM y (fun i => A i.succ 0 / A 0 0)).time
      ≤ 1 + (n * (2 * n + 1 + 2 * (4 * σ + 1) ^ 2) + n + 1) := by
  simp only [rhsM, time_bind, readV, time_charge, val_charge]
  refine Nat.add_le_add (by simp) (tabM_time_le _ _ _ _ fun i => ?_)
  simp only [time_bind, time_charge, val_charge, mulQ, subQ, Fin.val_succ]
  have hm : sizeQ (A i.succ 0 / A 0 0) ≤ 2 * σ :=
    (sizeQ_div_le _ _).trans (by have := hA i.succ 0; have := hA 0 0; omega)
  have ht : sizeQ (A i.succ 0 / A 0 0 * y 0) ≤ 3 * σ :=
    (sizeQ_mul_le _ _).trans (by have := hy 0; omega)
  have h1 : (sizeQ (A i.succ 0 / A 0 0) + sizeQ (y 0) + 1) ^ 2 ≤ (4 * σ + 1) ^ 2 :=
    Nat.pow_le_pow_left (by have := hy 0; omega) 2
  have h2 : (sizeQ (y i.succ) + sizeQ (A i.succ 0 / A 0 0 * y 0) + 1) ^ 2 ≤ (4 * σ + 1) ^ 2 :=
    Nat.pow_le_pow_left (by have := hy i.succ; omega) 2
  have hi := i.isLt
  omega

lemma dotM_time (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ) (x' : Fin n → ℚ)
    (hA : ∀ i j, sizeQ (A i j) ≤ σ) (hx : ∀ i, sizeQ (x' i) ≤ σ)
    (hs : ∀ j, sizeQ (((List.finRange n).drop j).map fun l => A 0 l.succ * x' l).sum ≤ σ) :
    (dotM A x').time ≤ n * (2 * n + 2 + (2 * σ + 1) ^ 2) + n * (4 * σ + 1) ^ 2 := by
  have hval : ∀ l, (dotTerm A x' l).val = A 0 l.succ * x' l := fun l => rfl
  have hsz : ∀ l ∈ List.finRange n, sizeQ (dotTerm A x' l).val ≤ 2 * σ := by
    intro l _
    rw [hval]
    have h1 := hA 0 l.succ
    have h2 := hx l
    exact (sizeQ_mul_le _ _).trans (by omega)
  have hsuf : ∀ j, sizeQ (((List.finRange n).drop j).map fun l => (dotTerm A x' l).val).sum
      ≤ 2 * σ := by
    intro j
    simp only [hval]
    exact (hs j).trans (by omega)
  have h := sumL_time_le (dotTerm A x') (List.finRange n) (2 * σ) hsz hsuf
  have hterm : ∀ l ∈ List.finRange n, (dotTerm A x' l).time ≤ 2 * n + 2 + (2 * σ + 1) ^ 2 := by
    intro l _
    simp only [dotTerm, time_bind, readM, readV, time_charge, val_charge, mulQ, Fin.val_succ,
      Fin.val_zero]
    have h1 : (sizeQ (A 0 l.succ) + sizeQ (x' l) + 1) ^ 2 ≤ (2 * σ + 1) ^ 2 :=
      Nat.pow_le_pow_left (by have := hA 0 l.succ; have := hx l; omega) 2
    have hl := l.isLt
    omega
  have hsum := sum_map_le' _ _ _ hterm
  rw [List.length_finRange] at h hsum
  have e : (2 * (2 * σ) + 1) ^ 2 = (4 * σ + 1) ^ 2 := by ring
  rw [e] at h
  unfold dotM
  omega

end Pieces

/-! ### The monadic elimination -/

/-- **`TimeM` mirror of `solve`.** -/
def solveM : (n : ℕ) → Matrix (Fin n) (Fin n) ℚ → (Fin n → ℚ) → TimeM (Fin n → ℚ)
  | 0, _, _ => pure fun _ => 0
  | n + 1, A, y => do
    let p ← readM A 0 0
    let z ← isZeroQ p
    if z then do
      let A' ← subM A
      let y' ← tailM y
      let x' ← solveM n A' y'
      consM 0 x'
    else do
      let m ← multM A p
      let S ← schurM A m
      let y' ← rhsM y m
      let x' ← solveM n S y'
      let d ← dotM A x'
      let y0 ← readV y 0
      let s ← subQ y0 d
      let x0 ← divQ s p
      consM x0 x'

theorem solveM_val_eq {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ) (y : Fin (n + 1) → ℚ)
    (hp : A 0 0 = 0) :
    (solveM (n + 1) A y).val
      = Fin.cons 0 (solveM n (A.submatrix Fin.succ Fin.succ) (fun i => y i.succ)).val := by
  have h : (isZeroQ ((readM A 0 0).val)).val = true := by simp [hp]
  simp only [solveM, val_bind]
  rw [h, if_pos rfl]
  simp only [val_bind, subM_val, tailM_val, consM_val]

theorem solveM_val_ne {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ) (y : Fin (n + 1) → ℚ)
    (hp : A 0 0 ≠ 0) :
    (solveM (n + 1) A y).val
      = Fin.cons ((y 0 - ∑ l, A 0 l.succ * (solveM n (schur A) (schurRhs A y)).val l) / A 0 0)
        (solveM n (schur A) (schurRhs A y)).val := by
  have h : (isZeroQ ((readM A 0 0).val)).val = false := by simp [hp]
  simp only [solveM, val_bind]
  rw [h]
  simp only [Bool.false_eq_true, if_false, val_bind, readM_val]
  simp only [multM_val, schurM_val, rhsM_val]
  rw [consM_val, dotM_val]
  rfl

/-- **Value theorem.** -/
theorem solveM_val (n : ℕ) : ∀ (A : Matrix (Fin n) (Fin n) ℚ) (y : Fin n → ℚ),
    (solveM n A y).val = solve n A y := by
  induction n with
  | zero => intro A y; funext i; exact i.elim0
  | succ n ih =>
    intro A y
    by_cases hp : A 0 0 = 0
    · rw [solveM_val_eq A y hp, ih, solve_succ_of_eq A y hp]
    · rw [solveM_val_ne A y hp, ih, solve_succ_of_ne A y hp, backVal]

/-- Cost of one level of size `n + 1` (and an upper bound for smaller levels). -/
def levelBound (n σ : ℕ) : ℕ := 16 * (n + 1) ^ 2 * ((5 * σ + 2) ^ 2 + 4 * n + 6)

lemma levelBound_mono {n n' σ : ℕ} (h : n ≤ n') : levelBound n σ ≤ levelBound n' σ := by
  unfold levelBound
  have h1 : (n + 1) ^ 2 ≤ (n' + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have h2 : (5 * σ + 2) ^ 2 + 4 * n + 6 ≤ (5 * σ + 2) ^ 2 + 4 * n' + 6 := by omega
  exact Nat.mul_le_mul (Nat.mul_le_mul_left 16 h1) h2

/-- **Time bound** under the size invariant. -/
theorem solveM_time_le {σ : ℕ} : ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℚ) (y : Fin n → ℚ),
    ElimInv (fun x => sizeQ x ≤ σ) (fun x => sizeQ x ≤ σ) n A y →
    (solveM n A y).time ≤ n * levelBound n σ
  | 0, _, _, _ => by simp [solveM]
  | n + 1, A, y, ⟨hA, hy, _, h4, h5⟩ => by
    set E := (5 * σ + 2) ^ 2 + 4 * n + 6 with hE
    have hσ2 : (σ + 2) ^ 2 ≤ (5 * σ + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have hσ3 : (2 * σ + 1) ^ 2 ≤ (5 * σ + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have hσ4 : (4 * σ + 1) ^ 2 ≤ (5 * σ + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have hlev : levelBound n σ ≤ levelBound (n + 1) σ := levelBound_mono (by omega)
    have hLB : 16 * (n + 1) ^ 2 * E ≤ levelBound (n + 1) σ := by
      unfold levelBound
      exact Nat.mul_le_mul (Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left (by omega) 2))
        (by omega)
    have hz : (isZeroQ (A 0 0)).time ≤ E := by
      simp only [isZeroQ, time_charge, sizeQ_zero]
      have := Nat.pow_le_pow_left (show sizeQ (A 0 0) + 1 + 1 ≤ σ + 2 by have := hA 0 0; omega) 2
      omega
    have hsq : (n + 1) ^ 2 = n * n + 2 * n + 1 := by ring
    by_cases hp : A 0 0 = 0
    · have ih := solveM_time_le n (subM A).val (tailM y).val (by
        rw [subM_val, tailM_val]; exact h4 hp)
      simp only [solveM, time_bind, readM_val, isZeroQ_val, hp, decide_true, if_true]
      have t1 := subM_time A
      have t2 := tailM_time y
      have t3 := consM_time 0 ((solveM n (subM A).val (tailM y).val).val)
      simp only [readM, time_charge, Fin.val_zero]
      have hz' := hz
      rw [hp] at hz'
      have hb : 2 + E + (n * (n * (2 * n + 2) + n + 1) + n + 1) + (n * (n + 1) + n + 1)
          + ((n + 1) * (n + 1) + (n + 1) + 1) ≤ levelBound (n + 1) σ := by
        refine le_trans ?_ hLB
        rw [hsq]
        have : 2 * n + 2 ≤ E := by omega
        nlinarith
      have := Nat.mul_le_mul_left n hlev
      rw [Nat.succ_mul]
      omega
    · obtain ⟨hs, hrec⟩ := h5 hp
      have hx' : ∀ i, sizeQ (solve n (schur A) (schurRhs A y) i) ≤ σ := by
        intro i
        cases n with
        | zero => exact i.elim0
        | succ n => exact hrec.2.2.1 i
      simp only [solveM, time_bind, readM_val, isZeroQ_val, hp, decide_false,
        Bool.false_eq_true, if_false, multM_val, schurM_val, rhsM_val, solveM_val, readV_val,
        dotM_val]
      have ih := solveM_time_le n (schur A) (schurRhs A y) hrec
      have t1 := multM_time A hA
      have t2 := schurM_time A hA
      have t3 := rhsM_time A y hA hy
      have t4 := dotM_time A (solve n (schur A) (schurRhs A y)) hA hx' hs
      have t5 := consM_time ((y 0 - ∑ l, A 0 l.succ * solve n (schur A) (schurRhs A y) l) / A 0 0)
        (solve n (schur A) (schurRhs A y))
      have hdot : sizeQ (∑ l, A 0 l.succ * solve n (schur A) (schurRhs A y) l) ≤ σ := by
        have := hs 0
        rwa [List.drop_zero, ← Fin.sum_univ_def] at this
      have t6 : (subQ (y 0) (∑ l, A 0 l.succ * solve n (schur A) (schurRhs A y) l)).time ≤ E := by
        simp only [subQ, time_charge]
        have := Nat.pow_le_pow_left (show sizeQ (y 0) + sizeQ (∑ l, A 0 l.succ *
          solve n (schur A) (schurRhs A y) l) + 1 ≤ 5 * σ + 2 by have := hy 0; omega) 2
        omega
      have t7 : (divQ (y 0 - ∑ l, A 0 l.succ * solve n (schur A) (schurRhs A y) l)
          (A 0 0)).time ≤ E := by
        simp only [divQ, time_charge]
        have hs1 := sizeQ_sub_le (y 0) (∑ l, A 0 l.succ * solve n (schur A) (schurRhs A y) l)
        have := Nat.pow_le_pow_left (show sizeQ (y 0 - ∑ l, A 0 l.succ *
          solve n (schur A) (schurRhs A y) l) + sizeQ (A 0 0) + 1 ≤ 5 * σ + 2 by
            have := hy 0; have := hA 0 0; omega) 2
        omega
      simp only [readM, readV, time_charge, Fin.val_zero, subQ, divQ, val_charge] at t6 t7 ⊢
      have hb : 2 + E + (n * (n + 2 + (2 * σ + 1) ^ 2) + n + 1)
          + (n * (n * (4 * n + 4 + 2 * (4 * σ + 1) ^ 2) + n + 1) + n + 1)
          + (1 + (n * (2 * n + 1 + 2 * (4 * σ + 1) ^ 2) + n + 1))
          + (n * (2 * n + 2 + (2 * σ + 1) ^ 2) + n * (4 * σ + 1) ^ 2)
          + 1 + E + E + ((n + 1) * (n + 1) + (n + 1) + 1) ≤ levelBound (n + 1) σ := by
        refine le_trans ?_ hLB
        rw [hsq]
        have e1 : n + 2 + (2 * σ + 1) ^ 2 ≤ E := by omega
        have e2 : 4 * n + 4 + 2 * (4 * σ + 1) ^ 2 ≤ 2 * E := by omega
        have e3 : 2 * n + 1 + 2 * (4 * σ + 1) ^ 2 ≤ 2 * E := by omega
        have e4 : 2 * n + 2 + (2 * σ + 1) ^ 2 ≤ E := by omega
        have e5 : (4 * σ + 1) ^ 2 ≤ E := by omega
        have m1 := Nat.mul_le_mul_left n e1
        have m2 := Nat.mul_le_mul_left n (Nat.mul_le_mul_left n e2)
        have m3 := Nat.mul_le_mul_left n e3
        have m4 := Nat.mul_le_mul_left n e4
        have m5 := Nat.mul_le_mul_left n e5
        have hE1 : 1 ≤ E := by omega
        nlinarith
      have := Nat.mul_le_mul_left n hlev
      rw [Nat.succ_mul]
      omega

/-- **Polynomial time for integer-scaled input.** If every entry of `[A | y]` times `L ≥ 1` is an
integer of absolute value at most `B ≥ 1`, the elimination of size `N` costs at most
`N · 16 (N+1)² ((5σ+2)² + 4N + 6)` with `σ = 6N(size N + size B) + size N + 2 size L + 12`. -/
theorem solveM_time_scaled {N L B : ℕ} (A : Matrix (Fin N) (Fin N) ℚ) (y : Fin N → ℚ)
    (hs : Scaled L B (aug A y)) (hB : 1 ≤ B) (hL : 0 < L) :
    (solveM N A y).time ≤ N * levelBound N
      (6 * N * (Nat.size N + Nat.size B) + Nat.size N + 2 * Nat.size L + 12) := by
  have h := solveM_time_le N A y ((elimInv_size A y hs hB hL).mono
    (fun x hx => hx.trans (solveSize_le N B L)) (fun x hx => hx.trans (solveSize_le N B L)))
  exact h

lemma levelBound_mono_right {n σ σ' : ℕ} (h : σ ≤ σ') : levelBound n σ ≤ levelBound n σ' := by
  unfold levelBound
  have h1 : (5 * σ + 2) ^ 2 ≤ (5 * σ' + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  exact Nat.mul_le_mul_left _ (by omega)

/-- **Polynomial time in the input bit size.** If every entry of `[A | y]` (size `N`) has bit
size `sizeQ ≤ s`, the elimination costs at most `N · levelBound N σ` with
`σ = 6N(size N + S + s + 1) + size N + 2S + 12`, `S = N((N+1)s + 1) + 1`
(clearing by the product of all denominators, `scaled_denProd`). -/
theorem solveM_time_input {N s : ℕ} (A : Matrix (Fin N) (Fin N) ℚ) (y : Fin N → ℚ)
    (hs : ∀ i c, sizeQ (aug A y i c) ≤ s) :
    (solveM N A y).time ≤ N * levelBound N
      (6 * N * (Nat.size N + ((N * ((N + 1) * s + 1) + 1) + s + 1)) + Nat.size N
        + 2 * (N * ((N + 1) * s + 1) + 1) + 12) := by
  have hL := denProd_pos (aug A y)
  have hsc := scaled_denProd (aug A y) hs
  have hB : 1 ≤ 2 ^ s * denProd (aug A y) :=
    Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by positivity) hL.ne')
  have h := solveM_time_scaled A y hsc hB hL
  have hSL : Nat.size (denProd (aug A y)) ≤ N * ((N + 1) * s + 1) + 1 := by
    have := size_denProd_le (aug A y) hs
    simpa [Fintype.card_option, Fintype.card_fin] using this
  have hSB : Nat.size (2 ^ s * denProd (aug A y)) ≤ (N * ((N + 1) * s + 1) + 1) + s + 1 := by
    have := size_mul_le (2 ^ s) (denProd (aug A y))
    rw [Nat.size_pow] at this
    omega
  refine h.trans (Nat.mul_le_mul_left N (levelBound_mono_right ?_))
  have := Nat.mul_le_mul_left (6 * N) (Nat.add_le_add_left hSB (Nat.size N))
  omega

end CriticalCounting.Walks.Solve
