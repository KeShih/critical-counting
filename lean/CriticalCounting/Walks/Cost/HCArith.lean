import CriticalCounting.Walks.Cost.HCPoly

/-!
# Walks/Cost/HCArith: cost of `evalFQ` (the evaluation of `F`), of `topRatioQ` and of `b₀`

Paper: *Critical Ising and hard-core counting by compressing walks* (December 2026), §3.3
"Arithmetic":

> To evaluate `F(q)` within `τ`, construct `C, S, b₀` at tolerance `τ/(8Δ)`, using a dyadic
> lower approximation for the square root. Solve `S(u) = b₀ ∏_i C(q_i)^{-1}` on `[0,2]` by
> bisection to within `τ/2`. … For the top ratio approximate each `sech` by `1/C` within
> `θ/(16Δ)` before squaring and round the ratio within `θ/2`, since `λ ≤ 4`. Rounding each
> response anew bounds its bit length.

Monadic mirrors with value theorems: `fTolM` (`fTol`), `invProdM`, `testM`,
**`evalFQM` (`evalFQ`)**.  (The top ratio, `λ_c`, `b₀` and `evalF` are in `HCArithTop.lean`.)
The mirror of `evalFQ` computes the target `b₀ ∏ C(q_i)^{-1}` once (the pure `fTest` recomputes it
in every bisection test; the values agree).

## Bit lengths

* `sizeQ_evalFQ_le`: `sizeQ (evalFQ lam τ q) ≤ 2 sizeQ τ + 17` (the output is
  `fIndex / 2^{fGrid τ}` with `fIndex < 2·2^{fGrid τ}`: "rounding each response anew bounds its
  bit length").
* `sizeQ_lowerSqrt_le`: `lowerSqrt x tol` (hence `b₀`) has size `≤ sizeQ x + 3 sizeQ tol + 17`.

## Time bounds (explicit)

* **`evalFQM_time_le`**: for `k` inputs of size `≤ Sq`, `sizeQ τ ≤ St`, `sizeQ lam ≤ Sl`:
  `(evalFQM lam τ q).time ≤ tEvalF k Sq St Sl` (a polynomial in `k, Sq, St, Sl`; the series
  order is `m ≤ 2(St + size(k+1) + 5) + 10` and the bisection grid exponent `e ≤ St + 6`).

## Deviations

* `evalFQM` evaluates the target once (see above).  Otherwise the mirrors follow the pure
  definitions operation by operation.
* Lean note: value lemmas used by `simp` here are proved by non-`rfl` terms (`val_bind'` etc.):
  with the `rfl`-lemma `val_bind` the kernel compares whole `TimeM` structures including their
  time fields and tries to evaluate `gridExp` (well-founded recursion), which times out.
-/

namespace CriticalCounting.Walks.Cost

open CriticalCounting.Ising.Cost TimeM Finset
open CriticalCounting.Walks.HardCore CriticalCounting.Walks.HardCore.Arith
open scoped Nat

/-! ## Value lemmas with non-`rfl` proofs

`simp` uses `rfl`-lemmas such as `val_bind` by definitional unfolding; the kernel then compares
whole `TimeM` structures, *including their time fields*, and tries to evaluate `gridExp`
(well-founded recursion) inside them, which times out.  Rewriting with the following copies
(proved by a non-`rfl` term) avoids this. -/

theorem val_bind' {α β : Type} (m : TimeM α) (f : α → TimeM β) : (m >>= f).val = (f m.val).val :=
  Eq.symm (Eq.symm rfl)
theorem time_bind' {α β : Type} (m : TimeM α) (f : α → TimeM β) :
    (m >>= f).time = m.time + (f m.val).time := Eq.symm (Eq.symm rfl)
theorem mulN_v (a b : ℕ) : (mulN a b).val = a * b := Eq.symm (Eq.symm rfl)
theorem addN_v (a b : ℕ) : (addN a b).val = a + b := Eq.symm (Eq.symm rfl)
theorem mulQ_v (a b : ℚ) : (mulQ a b).val = a * b := Eq.symm (Eq.symm rfl)
theorem divQ_v (a b : ℚ) : (divQ a b).val = a / b := Eq.symm (Eq.symm rfl)
theorem addQ_v (a b : ℚ) : (addQ a b).val = a + b := Eq.symm (Eq.symm rfl)
theorem subQ_v (a b : ℚ) : (subQ a b).val = a - b := Eq.symm (Eq.symm rfl)
theorem castQ_v (n : ℕ) : (castQ n).val = (n : ℚ) := Eq.symm (Eq.symm rfl)
theorem pow2N_v (e : ℕ) : (pow2N e).val = 2 ^ e := Eq.symm (Eq.symm rfl)
theorem leQ_v (a b : ℚ) : (hc_leQ a b).val = decide (a ≤ b) := Eq.symm (Eq.symm rfl)
theorem pure_v {α : Type} (a : α) : (pure a : TimeM α).val = a := Eq.symm (Eq.symm rfl)

/-! ## Monotonicity of the series bounds -/

theorem capP_mono {J J' m m' S S' : ℕ} (hJ : J ≤ J') (hm : m ≤ m') (hS : S ≤ S') :
    capP J m S ≤ capP J' m' S' := by
  unfold capP
  have h1 := size_mono (Nat.factorial_le hJ)
  have h2 := size_mono (Nat.succ_le_succ hm)
  gcongr

theorem tTerm_mono {J J' S S' : ℕ} (hJ : J ≤ J') (hS : S ≤ S') : tTerm J S ≤ tTerm J' S' := by
  unfold tTerm
  have h1 := size_mono (Nat.factorial_le hJ)
  gcongr

theorem tPoly_mono {J J' m m' S S' : ℕ} (hJ : J ≤ J') (hm : m ≤ m') (hS : S ≤ S') :
    tPoly J m S ≤ tPoly J' m' S' := by
  unfold tPoly
  have h1 := tTerm_mono hJ hS
  have h2 := capP_mono hJ hm hS
  gcongr

theorem tLowerSqrt_mono {X X' : ℕ} (h : X ≤ X') : tLowerSqrt X ≤ tLowerSqrt X' := by
  unfold tLowerSqrt; gcongr

/-! ## Sizes -/

theorem sizeQ_lowerSqrt_le (x tol : ℚ) : sizeQ (lowerSqrt x tol) ≤ sizeQ x + 3 * sizeQ tol + 17 := by
  unfold lowerSqrt
  set e := gridExp tol
  have he : e ≤ sizeQ tol + 3 := gridExp_le_sizeQ tol
  have h1 := sizeQ_div_le ((Nat.sqrt ⌊x * ((2 : ℚ) ^ e) ^ 2⌋₊ : ℕ) : ℚ) ((2 : ℚ) ^ e)
  have h2 := sizeQ_natCast (Nat.sqrt ⌊x * ((2 : ℚ) ^ e) ^ 2⌋₊)
  have h3 : Nat.size (Nat.sqrt ⌊x * ((2 : ℚ) ^ e) ^ 2⌋₊) ≤ Nat.size ⌊x * ((2 : ℚ) ^ e) ^ 2⌋₊ :=
    size_mono (Nat.sqrt_le_self _)
  have h4 := size_natFloor_le (x * ((2 : ℚ) ^ e) ^ 2)
  have h5 := sizeQ_mul_le x (((2 : ℚ) ^ e) ^ 2)
  have h6 : sizeQ (((2 : ℚ) ^ e) ^ 2) ≤ 2 * e + 4 := by
    rw [← pow_mul, sizeQ_two_pow]; omega
  have h7 := sizeQ_two_pow e
  omega

theorem sizeQ_fTol_le (k : ℕ) (τ : ℚ) : sizeQ (fTol k τ) ≤ sizeQ τ + Nat.size (k + 1) + 5 := by
  unfold fTol
  have e : (8 * ((k : ℚ) + 1)) = ((8 * (k + 1) : ℕ) : ℚ) := by push_cast; ring
  rw [e]
  have h1 := sizeQ_div_le τ ((8 * (k + 1) : ℕ) : ℚ)
  rw [sizeQ_natCast] at h1
  have h2 := size_mul_le 8 (k + 1)
  have h3 : Nat.size 8 = 4 := by decide
  omega

theorem fGrid_le (τ : ℚ) : fGrid τ ≤ sizeQ τ + 6 := by
  unfold fGrid
  have h1 := gridExp_le_sizeQ (τ / 2)
  have h2 := sizeQ_div_le τ 2
  rw [sizeQ_two] at h2
  omega

theorem fOrder_le (k : ℕ) (τ : ℚ) : fOrder k τ ≤ 2 * (sizeQ τ + Nat.size (k + 1) + 5) + 10 := by
  unfold fOrder truncOrder
  have h1 := gridExp_le_sizeQ (fTol k τ)
  have h2 := sizeQ_fTol_le k τ
  omega

theorem sizeQ_evalFQ_le (lam τ : ℚ) {k : ℕ} (q : Fin k → ℚ) :
    sizeQ (evalFQ lam τ q) ≤ 2 * sizeQ τ + 17 := by
  unfold evalFQ
  have h1 := sizeQ_div_le (fIndex lam τ q : ℚ) ((2 : ℚ) ^ fGrid τ)
  have h2 := sizeQ_natCast (fIndex lam τ q)
  have h3 := sizeQ_two_pow (fGrid τ)
  have h4 : Nat.size (fIndex lam τ q) ≤ fGrid τ + 1 := by
    rw [Nat.size_le]
    have := fIndex_lt lam τ q
    rw [pow_succ]; omega
  have h5 := fGrid_le τ
  omega

/-! ## The evaluation of `F` -/

/-- `fTol k τ = τ/(8(k+1))`. -/
def fTolM (k : ℕ) (τ : ℚ) : TimeM ℚ := do
  let kq ← castQ k
  let k1 ← addQ kq 1
  let a ← mulQ 8 k1
  divQ τ a

@[simp] theorem fTolM_val (k : ℕ) (τ : ℚ) : (fTolM k τ).val = fTol k τ := by
  simp [fTolM, castQ, addQ, mulQ, divQ, fTol]

theorem fTolM_time_le (k : ℕ) (τ : ℚ) :
    (fTolM k τ).time ≤ (Nat.size k + 1) + (Nat.size k + 5) ^ 2 + (Nat.size (k + 1) + 7) ^ 2 +
      (sizeQ τ + Nat.size (k + 1) + 6) ^ 2 := by
  simp only [fTolM, time_bind, castQ, addQ, mulQ, divQ, time_charge, val_charge, sizeN]
  have h1 := sizeQ_natCast k
  have e1 : ((k : ℚ) + 1) = ((k + 1 : ℕ) : ℚ) := by push_cast; ring
  have h2 := sizeQ_natCast (k + 1)
  have e2 : (8 * ((k + 1 : ℕ) : ℚ)) = ((8 * (k + 1) : ℕ) : ℚ) := by push_cast; ring
  have h3 := sizeQ_natCast (8 * (k + 1))
  have h4 := size_mul_le 8 (k + 1)
  have h8 : Nat.size 8 = 4 := by decide
  have h8' : sizeQ (8 : ℚ) = 5 := by decide
  rw [e1, e2, h1, h2, h3, h8', sizeQ_one]
  have e3 : (Nat.size k + 1 + 2 + 1) ^ 2 ≤ (Nat.size k + 5) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have e4 : (5 + (Nat.size (k + 1) + 1) + 1) ^ 2 ≤ (Nat.size (k + 1) + 7) ^ 2 :=
    Nat.pow_le_pow_left (by omega) 2
  have e5 : (sizeQ τ + (Nat.size (8 * (k + 1)) + 1) + 1) ^ 2 ≤ (sizeQ τ + Nat.size (k + 1) + 6) ^ 2 :=
    Nat.pow_le_pow_left (by omega) 2
  omega

/-- `∏_i C(q_i)^{-1}`. -/
def invProdM (m : ℕ) {k : ℕ} (q : Fin k → ℚ) : TimeM ℚ :=
  prodL (fun i => do
    let c ← CpolyQM m (q i)
    divQ 1 c) (List.finRange k)

theorem invProdM_val (m : ℕ) {k : ℕ} (q : Fin k → ℚ) :
    (invProdM m q).val = ∏ i, (CpolyQ m (q i))⁻¹ := by
  rw [invProdM, prodL_val, Fin.prod_univ_def]
  congr 1
  apply List.map_congr_left
  intro i _
  rw [val_bind, ← CpolyQM_val]
  simp [divQ]

/-- The bisection test `S(j/2^e) ≤ T`. -/
def testM (m _e : ℕ) (B T : ℚ) (j : ℕ) : TimeM Bool := do
  let jq ← castQ j
  let x ← divQ jq B
  let sv ← SpolyQM m x
  hc_leQ sv T

theorem testM_val (m e : ℕ) (T : ℚ) (j : ℕ) :
    (testM m e ((2 : ℚ) ^ e) T j).val = decide (SpolyQ m ((j : ℚ) / 2 ^ e) ≤ T) := by
  simp only [testM, val_bind, castQ, divQ, val_charge, hc_leQ]
  rw [SpolyQM_val]

/-- **The rational evaluation of `F`** (`evalFQ`), with the target computed once. -/
def evalFQM (lam τ : ℚ) {k : ℕ} (q : Fin k → ℚ) : TimeM ℚ := do
  let tol ← fTolM k τ
  let g ← gridExpM tol
  let g2 ← mulN 2 g
  let m ← addN 4 g2
  let b ← lowerSqrtM lam tol
  let P ← invProdM m q
  let T ← mulQ b P
  let τ2 ← divQ τ 2
  let e ← gridExpM τ2
  let B ← pow2Q e
  let Be ← pow2N e
  let hiB ← mulN 2 Be
  let idx ← bisectM (testM m e B T) (e + 1) 0 hiB
  let iq ← castQ idx
  divQ iq B

theorem evalFQ_eq (lam τ : ℚ) {k : ℕ} (q : Fin k → ℚ) : evalFQ lam τ q =
    (bisect (fTest lam τ q) (gridExp (τ / 2) + 1) 0 (2 * 2 ^ gridExp (τ / 2)) : ℚ) /
      2 ^ gridExp (τ / 2) := rfl

@[simp] theorem evalFQM_val (lam τ : ℚ) {k : ℕ} (q : Fin k → ℚ) :
    (evalFQM lam τ q).val = evalFQ lam τ q := by
  simp only [evalFQM, val_bind', fTolM_val, gridExpM_val, lowerSqrtM_val, invProdM_val, pow2Q_val,
    mulN_v, addN_v, mulQ_v, divQ_v, pow2N_v, castQ_v]
  rw [bisectM_val]
  have ht : (fun j => (testM (4 + 2 * gridExp (fTol k τ)) (gridExp (τ / 2)) ((2 : ℚ) ^ gridExp (τ / 2))
      (lowerSqrt lam (fTol k τ) * ∏ i, (CpolyQ (4 + 2 * gridExp (fTol k τ)) (q i))⁻¹) j).val) =
      fTest lam τ q := by
    funext j
    rw [testM_val]
    exact decide_eq_decide.mpr Iff.rfl
  rw [ht, evalFQ_eq]

/-- The time bound of `evalFQ` (`k` inputs of size `≤ Sq`, `τ` of size `≤ St`, `λ` of size
`≤ Sl`). -/
def tEvalF (k Sq St Sl : ℕ) : ℕ :=
  let Stol := St + Nat.size (k + 1) + 5
  let m := 2 * Stol + 10
  let e := St + 6
  let SC := capP (2 * m) m Sq
  let Sb := Sl + 3 * Stol + 17
  let SP := k * (SC + 2) + 2
  ((Nat.size k + 1) + (Nat.size k + 5) ^ 2 + (Nat.size (k + 1) + 7) ^ 2 +
      (St + Nat.size (k + 1) + 6) ^ 2) +
    3 * (Stol + 5) ^ 2 + (2 * Stol + 8) ^ 2 + (Stol + 2 * Stol + 14) +
    tLowerSqrt (Sl + Stol) +
    k * (tPoly (2 * m) m Sq + (SC + 3) ^ 2 + (2 * (k * (SC + 2) + 2) + 1) ^ 2) +
    (Sb + SP + 1) ^ 2 + (St + 4) ^ 2 + 3 * (St + 8) ^ 2 + (2 * e + 3) + (e + 1) + (e + 4) ^ 2 +
    (e + 1) * ((e + 3) + (2 * e + 6) ^ 2 + tPoly (2 * m + 1) m (2 * e + 5) +
      (capP (2 * m + 1) m (2 * e + 5) + Sb + SP + 1) ^ 2 + 6 * (e + 5) ^ 2) +
    (e + 3) + (2 * e + 6) ^ 2

theorem bisect_le (P : ℕ → Bool) : ∀ n lo hi, lo ≤ hi → bisect P n lo hi ≤ hi
  | 0, lo, hi, h => h
  | n + 1, lo, hi, h => by
    simp only [bisect]
    split_ifs
    · exact h
    · exact bisect_le P n _ hi (by omega)
    · exact (bisect_le P n lo _ (by omega)).trans (by omega)

theorem size_two_mul_two_pow (e : ℕ) : Nat.size (2 * 2 ^ e) = e + 2 := by
  rw [← pow_succ', size_two_pow]

theorem testM_time_le (m e : ℕ) (T : ℚ) {j : ℕ} (hj : j ≤ 2 * 2 ^ e) {M' E ST : ℕ}
    (hm : m ≤ M') (he : e ≤ E) (hT : sizeQ T ≤ ST) :
    (testM m e ((2 : ℚ) ^ e) T j).time ≤ (E + 3) + (2 * E + 6) ^ 2 +
      tPoly (2 * M' + 1) M' (2 * E + 5) + (capP (2 * M' + 1) M' (2 * E + 5) + ST + 1) ^ 2 := by
  simp only [testM, time_bind', castQ_v, divQ_v, SpolyQM_val]
  have hsj : Nat.size j ≤ e + 2 := (size_mono hj).trans (size_two_mul_two_pow e).le
  have hjq := sizeQ_natCast j
  have hB := sizeQ_two_pow e
  have hx := sizeQ_div_le (j : ℚ) ((2 : ℚ) ^ e)
  have h1 : (castQ j).time ≤ E + 3 := by show sizeN j + 1 ≤ E + 3; unfold sizeN; omega
  have h2 : (divQ (j : ℚ) ((2 : ℚ) ^ e)).time ≤ (2 * E + 6) ^ 2 := by
    show (sizeQ (j : ℚ) + sizeQ ((2 : ℚ) ^ e) + 1) ^ 2 ≤ (2 * E + 6) ^ 2
    exact Nat.pow_le_pow_left (by omega) 2
  have h3 : (SpolyQM m ((j : ℚ) / 2 ^ e)).time ≤ tPoly (2 * M' + 1) M' (2 * E + 5) :=
    (polyM_time_le (fun r => 2 * r + 1) m _ (J := 2 * m + 1) (fun r hr => by omega)
      (le_refl _)).trans (tPoly_mono (by omega) hm (by omega))
  have h4 : sizeQ (SpolyQ m ((j : ℚ) / 2 ^ e)) ≤ capP (2 * M' + 1) M' (2 * E + 5) := by
    have := sizeQ_poly_le (fun r => 2 * r + 1) m ((j : ℚ) / 2 ^ e) (J := 2 * m + 1)
      (fun r hr => by omega)
    refine le_trans ?_ ((this.trans (capP_mono (by omega) hm (by omega))))
    rw [← SpolyQM_val, polyM_val]
  have h5 : (hc_leQ (SpolyQ m ((j : ℚ) / 2 ^ e)) T).time ≤
      (capP (2 * M' + 1) M' (2 * E + 5) + ST + 1) ^ 2 := by
    show (sizeQ (SpolyQ m ((j : ℚ) / 2 ^ e)) + sizeQ T + 1) ^ 2 ≤ _
    exact Nat.pow_le_pow_left (by omega) 2
  omega

theorem evalFQM_time_le (lam τ : ℚ) {k : ℕ} (q : Fin k → ℚ) {Sq St Sl : ℕ}
    (hq : ∀ i, sizeQ (q i) ≤ Sq) (hτ : sizeQ τ ≤ St) (hl : sizeQ lam ≤ Sl) :
    (evalFQM lam τ q).time ≤ tEvalF k Sq St Sl := by
  simp only [evalFQM, time_bind', fTolM_val, gridExpM_val, lowerSqrtM_val, invProdM_val, pow2Q_val,
    mulN_v, addN_v, mulQ_v, divQ_v, pow2N_v, castQ_v, bisectM_val]
  unfold tEvalF
  dsimp only
  have hStol : sizeQ (fTol k τ) ≤ St + Nat.size (k + 1) + 5 :=
    (sizeQ_fTol_le k τ).trans (by omega)
  have hg : gridExp (fTol k τ) ≤ St + Nat.size (k + 1) + 5 + 3 :=
    (gridExp_le_sizeQ _).trans (by omega)
  have hM : 4 + 2 * gridExp (fTol k τ) ≤ 2 * (St + Nat.size (k + 1) + 5) + 10 := by omega
  have hE : gridExp (τ / 2) ≤ St + 6 := (fGrid_le τ).trans (by omega)
  -- the pieces
  have pA : (fTolM k τ).time ≤ (Nat.size k + 1) + (Nat.size k + 5) ^ 2 + (Nat.size (k + 1) + 7) ^ 2 +
      (St + Nat.size (k + 1) + 6) ^ 2 := by
    have h1 := fTolM_time_le k τ
    have h2 : (sizeQ τ + Nat.size (k + 1) + 6) ^ 2 ≤ (St + Nat.size (k + 1) + 6) ^ 2 :=
      Nat.pow_le_pow_left (by omega) 2
    omega
  have pB : (gridExpM (fTol k τ)).time ≤ 3 * (St + Nat.size (k + 1) + 5 + 5) ^ 2 :=
    (gridExpM_time_le _).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2))
  have pC : (mulN 2 (gridExp (fTol k τ))).time ≤ (2 * (St + Nat.size (k + 1) + 5) + 8) ^ 2 := by
    show (sizeN 2 + sizeN (gridExp (fTol k τ)) + 1) ^ 2 ≤ _
    have : sizeN (gridExp (fTol k τ)) ≤ gridExp (fTol k τ) := size_le_self _
    have h2 : sizeN 2 = 2 := by decide
    exact Nat.pow_le_pow_left (by omega) 2
  have pD : (addN 4 (2 * gridExp (fTol k τ))).time ≤
      (St + Nat.size (k + 1) + 5) + 2 * (St + Nat.size (k + 1) + 5) + 14 := by
    show sizeN 4 + sizeN (2 * gridExp (fTol k τ)) + 1 ≤ _
    have : sizeN (2 * gridExp (fTol k τ)) ≤ 2 * gridExp (fTol k τ) := size_le_self _
    have h4 : sizeN 4 = 3 := by decide
    omega
  have pE : (lowerSqrtM lam (fTol k τ)).time ≤ tLowerSqrt (Sl + (St + Nat.size (k + 1) + 5)) :=
    (lowerSqrtM_time_le _ _).trans (tLowerSqrt_mono (by omega))
  -- the product
  obtain ⟨M', hM'⟩ : ∃ x, x = 2 * (St + Nat.size (k + 1) + 5) + 10 := ⟨_, rfl⟩
  obtain ⟨SC, hSC⟩ : ∃ x, x = capP (2 * M') M' Sq := ⟨_, rfl⟩
  have hMM : 4 + 2 * gridExp (fTol k τ) ≤ M' := by omega
  have hCs : ∀ i, sizeQ (CpolyQ (4 + 2 * gridExp (fTol k τ)) (q i)) ≤ SC := by
    intro i
    have := sizeQ_poly_le (fun r => 2 * r) (4 + 2 * gridExp (fTol k τ)) (q i)
      (J := 2 * (4 + 2 * gridExp (fTol k τ))) (fun r hr => by omega)
    rw [← CpolyQM_val, polyM_val, hSC]
    exact this.trans (capP_mono (by omega) hMM (hq i))
  have pF : (invProdM (4 + 2 * gridExp (fTol k τ)) q).time ≤
      k * (tPoly (2 * M') M' Sq + (SC + 3) ^ 2 + (2 * (k * (SC + 2) + 2) + 1) ^ 2) := by
    unfold invProdM
    have := prodL_time_le (fun i => (do
        let c ← CpolyQM (4 + 2 * gridExp (fTol k τ)) (q i)
        divQ 1 c : TimeM ℚ)) (List.finRange k) (S := SC + 2)
      (c := tPoly (2 * M') M' Sq + (SC + 3) ^ 2) (fun i _ => by
        simp only [time_bind', CpolyQM_val]
        have h1 : (CpolyQM (4 + 2 * gridExp (fTol k τ)) (q i)).time ≤ tPoly (2 * M') M' Sq :=
          (polyM_time_le (fun r => 2 * r) _ (q i) (J := 2 * (4 + 2 * gridExp (fTol k τ)))
            (fun r hr => by omega) (hq i)).trans (tPoly_mono (by omega) hMM le_rfl)
        have h2 : (divQ 1 (CpolyQ (4 + 2 * gridExp (fTol k τ)) (q i))).time ≤ (SC + 3) ^ 2 := by
          show (sizeQ 1 + sizeQ (CpolyQ (4 + 2 * gridExp (fTol k τ)) (q i)) + 1) ^ 2 ≤ _
          have := hCs i
          rw [sizeQ_one]
          exact Nat.pow_le_pow_left (by omega) 2
        omega) (fun i _ => by
        simp only [val_bind', CpolyQM_val, divQ_v]
        have := sizeQ_div_le 1 (CpolyQ (4 + 2 * gridExp (fTol k τ)) (q i))
        have := hCs i
        rw [sizeQ_one] at *
        omega)
    rwa [List.length_finRange] at this
  have hPs : sizeQ (∏ i, (CpolyQ (4 + 2 * gridExp (fTol k τ)) (q i))⁻¹) ≤ k * (SC + 2) + 2 := by
    rw [Fin.prod_univ_def]
    have := sizeQ_list_prod_le ((List.finRange k).map fun i =>
      (CpolyQ (4 + 2 * gridExp (fTol k τ)) (q i))⁻¹) (S := SC + 2) (fun x hx => by
        obtain ⟨i, -, rfl⟩ := List.mem_map.mp hx
        have := sizeQ_inv_le (CpolyQ (4 + 2 * gridExp (fTol k τ)) (q i))
        have := hCs i
        omega)
    simpa using this
  have hbs := sizeQ_lowerSqrt_le lam (fTol k τ)
  obtain ⟨Sb, hSb⟩ : ∃ x, x = Sl + 3 * (St + Nat.size (k + 1) + 5) + 17 := ⟨_, rfl⟩
  obtain ⟨SP, hSP⟩ : ∃ x, x = k * (SC + 2) + 2 := ⟨_, rfl⟩
  have pG : (mulQ (lowerSqrt lam (fTol k τ)) (∏ i, (CpolyQ (4 + 2 * gridExp (fTol k τ)) (q i))⁻¹)).time
      ≤ (Sb + SP + 1) ^ 2 := by
    show (sizeQ (lowerSqrt lam (fTol k τ)) +
      sizeQ (∏ i, (CpolyQ (4 + 2 * gridExp (fTol k τ)) (q i))⁻¹) + 1) ^ 2 ≤ _
    exact Nat.pow_le_pow_left (by omega) 2
  have hTs : sizeQ (lowerSqrt lam (fTol k τ) * ∏ i, (CpolyQ (4 + 2 * gridExp (fTol k τ)) (q i))⁻¹)
      ≤ Sb + SP := by
    have := sizeQ_mul_le (lowerSqrt lam (fTol k τ))
      (∏ i, (CpolyQ (4 + 2 * gridExp (fTol k τ)) (q i))⁻¹)
    omega
  -- the bisection
  have pH : (divQ τ 2).time ≤ (St + 4) ^ 2 := by
    show (sizeQ τ + sizeQ 2 + 1) ^ 2 ≤ _
    rw [sizeQ_two]; exact Nat.pow_le_pow_left (by omega) 2
  have pI : (gridExpM (τ / 2)).time ≤ 3 * (St + 8) ^ 2 := by
    have := sizeQ_div_le τ 2
    rw [sizeQ_two] at this
    exact (gridExpM_time_le _).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2))
  have pJ : (pow2Q (gridExp (τ / 2))).time ≤ 2 * (St + 6) + 3 := by rw [pow2Q_time]; omega
  have pK : (pow2N (gridExp (τ / 2))).time ≤ (St + 6) + 1 := by
    show gridExp (τ / 2) + 1 ≤ _; omega
  have pL : (mulN 2 (2 ^ gridExp (τ / 2))).time ≤ (St + 6 + 4) ^ 2 := by
    show (sizeN 2 + sizeN (2 ^ gridExp (τ / 2)) + 1) ^ 2 ≤ _
    have h1 : sizeN (2 ^ gridExp (τ / 2)) = gridExp (τ / 2) + 1 := size_two_pow _
    have h2 : sizeN 2 = 2 := by decide
    exact Nat.pow_le_pow_left (by omega) 2
  have pM := bisectM_time_le (testM (4 + 2 * gridExp (fTol k τ)) (gridExp (τ / 2))
      ((2 : ℚ) ^ gridExp (τ / 2))
      (lowerSqrt lam (fTol k τ) * ∏ i, (CpolyQ (4 + 2 * gridExp (fTol k τ)) (q i))⁻¹))
    (Hb := 2 * 2 ^ gridExp (τ / 2))
    (c := (St + 6 + 3) + (2 * (St + 6) + 6) ^ 2 + tPoly (2 * M' + 1) M' (2 * (St + 6) + 5) +
      (capP (2 * M' + 1) M' (2 * (St + 6) + 5) + (Sb + SP) + 1) ^ 2)
    (fun j hj => testM_time_le _ _ _ hj hMM hE hTs) (gridExp (τ / 2) + 1) 0 _ le_rfl (Nat.zero_le _)
  rw [size_two_mul_two_pow] at pM
  have pM' : (gridExp (τ / 2) + 1) * ((St + 6 + 3) + (2 * (St + 6) + 6) ^ 2 +
      tPoly (2 * M' + 1) M' (2 * (St + 6) + 5) +
      (capP (2 * M' + 1) M' (2 * (St + 6) + 5) + (Sb + SP) + 1) ^ 2 +
      6 * (gridExp (τ / 2) + 2 + 3) ^ 2) ≤ (St + 6 + 1) * ((St + 6 + 3) + (2 * (St + 6) + 6) ^ 2 +
      tPoly (2 * M' + 1) M' (2 * (St + 6) + 5) +
      (capP (2 * M' + 1) M' (2 * (St + 6) + 5) + Sb + SP + 1) ^ 2 + 6 * (St + 6 + 5) ^ 2) := by
    have : (gridExp (τ / 2) + 2 + 3) ^ 2 ≤ (St + 6 + 5) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    rw [show capP (2 * M' + 1) M' (2 * (St + 6) + 5) + (Sb + SP) + 1 =
      capP (2 * M' + 1) M' (2 * (St + 6) + 5) + Sb + SP + 1 by ring]
    gcongr
  -- the output
  have hidx := bisect_le (fun j => (testM (4 + 2 * gridExp (fTol k τ)) (gridExp (τ / 2))
      ((2 : ℚ) ^ gridExp (τ / 2))
      (lowerSqrt lam (fTol k τ) * ∏ i, (CpolyQ (4 + 2 * gridExp (fTol k τ)) (q i))⁻¹) j).val)
    (gridExp (τ / 2) + 1) 0 (2 * 2 ^ gridExp (τ / 2)) (Nat.zero_le _)
  have hidxs := (size_mono hidx).trans (size_two_mul_two_pow (gridExp (τ / 2))).le
  obtain ⟨idx, hidx_def⟩ : ∃ x, x = bisect (fun j => (testM (4 + 2 * gridExp (fTol k τ))
      (gridExp (τ / 2)) ((2 : ℚ) ^ gridExp (τ / 2))
      (lowerSqrt lam (fTol k τ) * ∏ i, (CpolyQ (4 + 2 * gridExp (fTol k τ)) (q i))⁻¹) j).val)
    (gridExp (τ / 2) + 1) 0 (2 * 2 ^ gridExp (τ / 2)) := ⟨_, rfl⟩
  rw [← hidx_def] at hidxs
  have pN : (castQ idx).time ≤ St + 6 + 3 := by show sizeN idx + 1 ≤ _; unfold sizeN; omega
  have pO : (divQ (idx : ℚ) ((2 : ℚ) ^ gridExp (τ / 2))).time ≤ (2 * (St + 6) + 6) ^ 2 := by
    show (sizeQ (idx : ℚ) + sizeQ ((2 : ℚ) ^ gridExp (τ / 2)) + 1) ^ 2 ≤ _
    rw [sizeQ_natCast, sizeQ_two_pow]
    exact Nat.pow_le_pow_left (by omega) 2
  -- assemble
  subst hidx_def hSP hSb hSC hM'
  refine (Nat.add_le_add pA (Nat.add_le_add pB (Nat.add_le_add pC (Nat.add_le_add pD
    (Nat.add_le_add pE (Nat.add_le_add pF (Nat.add_le_add pG (Nat.add_le_add pH
    (Nat.add_le_add pI (Nat.add_le_add pJ (Nat.add_le_add pK (Nat.add_le_add pL
    (Nat.add_le_add (pM.trans pM') (Nat.add_le_add pN pO)))))))))))))).trans ?_
  linarith

end CriticalCounting.Walks.Cost
