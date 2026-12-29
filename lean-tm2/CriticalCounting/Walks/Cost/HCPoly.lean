import CriticalCounting.Walks.Cost.HCRun
import CriticalCounting.Walks.HardCore.ArithEval
import Mathlib.Data.Nat.Factorial.BigOperators

/-!
# Walks/Cost/HCPoly: cost of the rational building blocks of §3.3 "Arithmetic"

Paper: *Critical Ising and hard-core counting by compressing walks* (December 2026), §3.2–§3.3:

> Choose a dyadic `b₀ ∈ [0, √λ]` within `τ` of `√λ`. … `C(x) = ∑_{r=0}^m x^{2r}/(2r)!`,
> `S(x) = ∑_{r=0}^m x^{2r+1}/(2r+1)!`. … All calculations can use rationals. To evaluate `F(q)`
> within `τ`, construct `C, S, b₀` at tolerance `τ/(8Δ)`, using a dyadic lower approximation for
> the square root. Solve `S(u) = b₀ ∏_i C(q_i)^{-1}` on `[0,2]` by bisection to within `τ/2`.

Monadic mirrors with value theorems and explicit time bounds:
* `factN` (`j!`), `pow2N`/`pow2Q` (`2^e`), `gridExpM` (`gridExp`), `roundDownM` (`roundDown`),
  `lowerSqrtM` (`lowerSqrt`), `polyM` (the truncated series `∑_{r ≤ m} x^{f r}/(f r)!`, with
  `CpolyQM`, `SpolyQM`), `bisectM` (`bisect`).

## Bit lengths of the series (clearing denominators)

For `x = p/q` and exponents `f r ≤ J`, every term and every partial sum of the series lies on the
grid `(q^J J!, (m+1)(|p|+1)^J)` (`term_grid`, `poly_grid`), so its size is at most
`capP J m (sizeQ x) = 2(size(m+1) + J(sizeQ x + 1) + size(J!) + 3)` (`gsz_poly_le`).
-/

namespace CriticalCounting.Walks.Cost

open CriticalCounting.Ising.Cost TimeM Finset
open CriticalCounting.Walks.HardCore.Arith
open scoped Nat

/-! ## Natural-number helpers -/

/-- `j!` by successive multiplications. -/
def factN : ℕ → TimeM ℕ
  | 0 => pure 1
  | j + 1 => do
    let f ← factN j
    mulN f (j + 1)

@[simp] theorem factN_val : ∀ j, (factN j).val = j !
  | 0 => rfl
  | j + 1 => by simp [factN, factN_val j, mulN, Nat.factorial_succ, mul_comm]

theorem factN_time_le : ∀ j, (factN j).time ≤ j * (2 * Nat.size (j !) + 1) ^ 2
  | 0 => by simp [factN]
  | j + 1 => by
    simp only [factN, time_bind, factN_val, mulN, time_charge]
    have ih := factN_time_le j
    have h1 : Nat.size (j !) ≤ Nat.size ((j + 1)!) := size_mono (Nat.factorial_le (by omega))
    have h2 : Nat.size (j + 1) ≤ Nat.size ((j + 1)!) := size_mono (Nat.self_le_factorial _)
    have h3 : j * (2 * Nat.size (j !) + 1) ^ 2 ≤ j * (2 * Nat.size ((j + 1)!) + 1) ^ 2 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2)
    have h4 : (sizeN (j !) + sizeN (j + 1) + 1) ^ 2 ≤ (2 * Nat.size ((j + 1)!) + 1) ^ 2 :=
      Nat.pow_le_pow_left (by unfold sizeN; omega) 2
    rw [Nat.succ_mul]; omega

theorem size_two_pow (e : ℕ) : Nat.size (2 ^ e) = e + 1 := by
  rw [Nat.size_pow]

/-- `2^e` as a rational. -/
def pow2Q (e : ℕ) : TimeM ℚ := do
  let n ← pow2N e
  castQ n

@[simp] theorem pow2Q_val (e : ℕ) : (pow2Q e).val = (2 : ℚ) ^ e := by
  simp [pow2Q, pow2N, castQ]

theorem pow2Q_time (e : ℕ) : (pow2Q e).time = 2 * e + 3 := by
  simp only [pow2Q, time_bind, pow2N, time_charge, val_charge, castQ, sizeN, size_two_pow]
  omega

theorem sizeQ_two_pow (e : ℕ) : sizeQ ((2 : ℚ) ^ e) = e + 2 := by
  have : ((2 : ℚ) ^ e) = ((2 ^ e : ℕ) : ℚ) := by push_cast; rfl
  rw [this, sizeQ_natCast, size_two_pow]

/-! ## The dyadic grid, rounding, square roots -/

/-- `gridExp tol = clog₂ ⌈1/tol⌉₊`. -/
def gridExpM (tol : ℚ) : TimeM ℕ := do
  let i ← divQ 1 tol
  let c ← ceilQ i
  clog2 c

@[simp] theorem gridExpM_val (tol : ℚ) : (gridExpM tol).val = gridExp tol := by
  simp [gridExpM, divQ, ceilQ, clog2, gridExp]

theorem gridExpM_time_le (tol : ℚ) : (gridExpM tol).time ≤ 3 * (sizeQ tol + 5) ^ 2 := by
  simp only [gridExpM, time_bind, divQ, ceilQ, clog2, time_charge, val_charge]
  have h1 := sizeQ_div_le 1 tol
  rw [sizeQ_one] at h1
  have h2 := size_ceil_le (1 / tol)
  have e1 : (sizeQ 1 + sizeQ tol + 1) ^ 2 ≤ (sizeQ tol + 5) ^ 2 :=
    Nat.pow_le_pow_left (by rw [sizeQ_one]; omega) 2
  have e2 : (sizeQ (1 / tol) + 1) ^ 2 ≤ (sizeQ tol + 5) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have e3 : (sizeN ⌈1 / tol⌉₊ + 1) ^ 2 ≤ (sizeQ tol + 5) ^ 2 :=
    Nat.pow_le_pow_left (by unfold sizeN; omega) 2
  omega

/-- `gridExp tol ≤ sizeQ tol + 3`. -/
theorem gridExp_le_sizeQ (tol : ℚ) : gridExp tol ≤ sizeQ tol + 3 := by
  have h1 := gridExp_le_size tol
  have h2 := size_ceil_le tol⁻¹
  have h3 := sizeQ_inv_le tol
  omega

/-- `roundDown x δ = ⌊x 2^e⌋ / 2^e`. -/
def roundDownM (x δ : ℚ) : TimeM ℚ := do
  let e ← gridExpM δ
  let B ← pow2Q e
  let y ← mulQ x B
  let z ← floorQ y
  let zq ← castZ z
  divQ zq B

@[simp] theorem roundDownM_val (x δ : ℚ) : (roundDownM x δ).val = roundDown x δ := by
  simp [roundDownM, mulQ, floorQ, castZ, divQ, roundDown]

/-- The size of `⌊y⌋` is at most `sizeQ y + 1`. -/
theorem size_floor_le (y : ℚ) : Nat.size (⌊y⌋).natAbs ≤ sizeQ y + 1 := by
  have h1 : (⌊y⌋).natAbs ≤ y.num.natAbs + 1 := by
    have hf : ⌊y⌋ = y.num / (y.den : ℤ) := Rat.floor_def'
    rw [hf]
    have := Int.natAbs_ediv_le_natAbs y.num (y.den : ℤ)
    omega
  have h2 := size_add_le y.num.natAbs 1
  rw [size_one] at h2
  have h3 := size_den_pos y
  unfold sizeQ
  have := size_mono h1
  omega

theorem sizeQ_intCast (z : ℤ) : sizeQ (z : ℚ) = Nat.size z.natAbs + 1 := by
  simp [sizeQ]

theorem roundDownM_time_le (x δ : ℚ) :
    (roundDownM x δ).time ≤ 3 * (sizeQ δ + 5) ^ 2 + (2 * (sizeQ δ + 3) + 3) +
      (sizeQ x + sizeQ δ + 6) ^ 2 + (sizeQ x + sizeQ δ + 6) ^ 2 + (sizeQ x + sizeQ δ + 7) +
      (2 * sizeQ x + 2 * sizeQ δ + 15) ^ 2 := by
  simp only [roundDownM, time_bind, gridExpM_val, pow2Q_val, mulQ, floorQ, castZ, divQ,
    time_charge, val_charge, pow2Q_time]
  have h1 := gridExpM_time_le δ
  have he := gridExp_le_sizeQ δ
  have hB := sizeQ_two_pow (gridExp δ)
  have hy := sizeQ_mul_le x ((2 : ℚ) ^ gridExp δ)
  have hz := size_floor_le (x * 2 ^ gridExp δ)
  have hzq := sizeQ_intCast ⌊x * 2 ^ gridExp δ⌋
  have e1 : (sizeQ x + sizeQ ((2 : ℚ) ^ gridExp δ) + 1) ^ 2 ≤ (sizeQ x + sizeQ δ + 6) ^ 2 :=
    Nat.pow_le_pow_left (by omega) 2
  have e2 : (sizeQ (x * 2 ^ gridExp δ) + 1) ^ 2 ≤ (sizeQ x + sizeQ δ + 6) ^ 2 :=
    Nat.pow_le_pow_left (by omega) 2
  have e3 : (sizeQ ((⌊x * 2 ^ gridExp δ⌋ : ℤ) : ℚ) + sizeQ ((2 : ℚ) ^ gridExp δ) + 1) ^ 2 ≤
      (2 * sizeQ x + 2 * sizeQ δ + 15) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  omega

/-- `lowerSqrt x tol = isqrt(⌊x 4^e⌋₊) / 2^e`. -/
def lowerSqrtM (x tol : ℚ) : TimeM ℚ := do
  let e ← gridExpM tol
  let B ← pow2Q e
  let B2 ← mulQ B B
  let y ← mulQ x B2
  let N ← natFloorQ y
  let r ← sqrtN N
  let rq ← castQ r
  divQ rq B

@[simp] theorem lowerSqrtM_val (x tol : ℚ) : (lowerSqrtM x tol).val = lowerSqrt x tol := by
  simp [lowerSqrtM, mulQ, natFloorQ, sqrtN, castQ, divQ, lowerSqrt, sq]

theorem size_natFloor_le (y : ℚ) : Nat.size ⌊y⌋₊ ≤ sizeQ y + 1 := by
  have h1 : ⌊y⌋₊ ≤ ⌈y⌉₊ := Nat.floor_le_ceil y
  exact (size_mono h1).trans (size_ceil_le y)

/-- The time bound of `lowerSqrt` in terms of `X = sizeQ x + sizeQ tol`. -/
def tLowerSqrt (X : ℕ) : ℕ :=
  3 * (X + 5) ^ 2 + (2 * (X + 3) + 3) + (2 * X + 13) ^ 2 + (3 * X + 19) ^ 2 + (3 * X + 19) ^ 2 +
    (3 * X + 20) ^ 3 + (3 * X + 21) + (5 * X + 30) ^ 2

theorem lowerSqrtM_time_le (x tol : ℚ) :
    (lowerSqrtM x tol).time ≤ tLowerSqrt (sizeQ x + sizeQ tol) := by
  simp only [lowerSqrtM, time_bind, gridExpM_val, pow2Q_val, mulQ, natFloorQ, sqrtN, castQ, divQ,
    time_charge, val_charge, pow2Q_time]
  have h1 := gridExpM_time_le tol
  have he := gridExp_le_sizeQ tol
  set e := gridExp tol
  have hB := sizeQ_two_pow e
  have hB2 := sizeQ_mul_le ((2 : ℚ) ^ e) ((2 : ℚ) ^ e)
  have hy := sizeQ_mul_le x ((2 : ℚ) ^ e * 2 ^ e)
  have hN := size_natFloor_le (x * (2 ^ e * 2 ^ e))
  have hr : Nat.size (Nat.sqrt ⌊x * (2 ^ e * 2 ^ e)⌋₊) ≤ Nat.size ⌊x * (2 ^ e * 2 ^ e)⌋₊ :=
    size_mono (Nat.sqrt_le_self _)
  have hrq := sizeQ_natCast (Nat.sqrt ⌊x * (2 ^ e * 2 ^ e)⌋₊)
  unfold tLowerSqrt
  have e1 : (sizeQ ((2 : ℚ) ^ e) + sizeQ ((2 : ℚ) ^ e) + 1) ^ 2 ≤ (2 * (sizeQ x + sizeQ tol) + 13) ^ 2 :=
    Nat.pow_le_pow_left (by omega) 2
  have e2 : (sizeQ x + sizeQ ((2 : ℚ) ^ e * 2 ^ e) + 1) ^ 2 ≤ (3 * (sizeQ x + sizeQ tol) + 19) ^ 2 :=
    Nat.pow_le_pow_left (by omega) 2
  have e3 : (sizeQ (x * (2 ^ e * 2 ^ e)) + 1) ^ 2 ≤ (3 * (sizeQ x + sizeQ tol) + 19) ^ 2 :=
    Nat.pow_le_pow_left (by omega) 2
  have e4 : (sizeN ⌊x * (2 ^ e * 2 ^ e)⌋₊ + 1) ^ 3 ≤ (3 * (sizeQ x + sizeQ tol) + 20) ^ 3 :=
    Nat.pow_le_pow_left (by unfold sizeN; omega) 3
  have e5 : sizeN (Nat.sqrt ⌊x * (2 ^ e * 2 ^ e)⌋₊) + 1 ≤ 3 * (sizeQ x + sizeQ tol) + 21 := by
    unfold sizeN; omega
  have e6 : (sizeQ ((Nat.sqrt ⌊x * (2 ^ e * 2 ^ e)⌋₊ : ℕ) : ℚ) + sizeQ ((2 : ℚ) ^ e) + 1) ^ 2 ≤
      (5 * (sizeQ x + sizeQ tol) + 30) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have e7 : (sizeQ tol + 5) ^ 2 ≤ (sizeQ x + sizeQ tol + 5) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  simp only [sizeN] at *
  omega

/-! ## Truncated series -/

/-- One term `x^j / j!`. -/
def termM (x : ℚ) (j : ℕ) : TimeM ℚ := do
  let p ← powQ x j
  let f ← factN j
  let fq ← castQ f
  divQ p fq

@[simp] theorem termM_val (x : ℚ) (j : ℕ) : (termM x j).val = x ^ j / (j ! : ℚ) := by
  simp [termM, castQ, divQ]

/-- The time bound of one term with exponent `≤ J` and `sizeQ x ≤ S`. -/
def tTerm (J S : ℕ) : ℕ :=
  J * ((J + 1) * S + 3) ^ 2 + J * (2 * Nat.size (J !) + 1) ^ 2 + (Nat.size (J !) + 1) +
    (J * S + Nat.size (J !) + 4) ^ 2

theorem termM_time_le (x : ℚ) {j J S : ℕ} (hj : j ≤ J) (hS : sizeQ x ≤ S) :
    (termM x j).time ≤ tTerm J S := by
  simp only [termM, time_bind, powQ_val, factN_val, castQ, divQ, time_charge, val_charge]
  have h1 := powQ_time x j
  have h1' : j * ((j + 1) * sizeQ x + 3) ^ 2 ≤ J * ((J + 1) * S + 3) ^ 2 :=
    Nat.mul_le_mul hj (Nat.pow_le_pow_left (by gcongr) 2)
  have hF : Nat.size (j !) ≤ Nat.size (J !) := size_mono (Nat.factorial_le hj)
  have h2 := factN_time_le j
  have h2' : j * (2 * Nat.size (j !) + 1) ^ 2 ≤ J * (2 * Nat.size (J !) + 1) ^ 2 :=
    Nat.mul_le_mul hj (Nat.pow_le_pow_left (by omega) 2)
  have h3 := sizeQ_pow_le x j
  have h3' : j * sizeQ x ≤ J * S := Nat.mul_le_mul hj hS
  have h4 := sizeQ_natCast (j !)
  have h5 : (sizeQ (x ^ j) + sizeQ ((j ! : ℕ) : ℚ) + 1) ^ 2 ≤ (J * S + Nat.size (J !) + 4) ^ 2 :=
    Nat.pow_le_pow_left (by omega) 2
  unfold tTerm sizeN at *
  omega

theorem sum_range_eq_list (m : ℕ) (f : ℕ → ℚ) :
    ∑ r ∈ range (m + 1), f r = ((List.range (m + 1)).map f).sum := by
  rw [Finset.sum, Finset.range_val, Multiset.range, Multiset.map_coe, Multiset.sum_coe]

/-- The truncated series `∑_{r ≤ m} x^{f r}/(f r)!`. -/
def polyM (f : ℕ → ℕ) (m : ℕ) (x : ℚ) : TimeM ℚ := sumL (fun r => termM x (f r)) (List.range (m + 1))

@[simp] theorem polyM_val (f : ℕ → ℕ) (m : ℕ) (x : ℚ) :
    (polyM f m x).val = ∑ r ∈ range (m + 1), x ^ (f r) / ((f r)! : ℚ) := by
  rw [sum_range_eq_list]; simp [polyM]

/-- `C(x)`. -/
abbrev CpolyQM (m : ℕ) (x : ℚ) : TimeM ℚ := polyM (fun r => 2 * r) m x
/-- `S(x)`. -/
abbrev SpolyQM (m : ℕ) (x : ℚ) : TimeM ℚ := polyM (fun r => 2 * r + 1) m x

theorem CpolyQM_val (m : ℕ) (x : ℚ) : (CpolyQM m x).val = CpolyQ m x := by
  simp [CpolyQ]

theorem SpolyQM_val (m : ℕ) (x : ℚ) : (SpolyQM m x).val = SpolyQ m x := by
  simp [SpolyQ]

/-- `x` itself on its grid. -/
theorem self_grid (x : ℚ) : OnGrid x.den (x.num.natAbs + 1) x := by
  refine ⟨x.num, Rat.mul_den_eq_num x, ?_⟩
  have h1 : |x| ≤ |(x.num : ℚ)| := by
    have hx : x = x.num / x.den := (Rat.num_div_den x).symm
    rw [hx, abs_div]
    have hd : (1 : ℚ) ≤ |(x.den : ℚ)| := by
      rw [Nat.abs_cast]; exact_mod_cast x.den_pos
    have : |(x.num : ℚ)| / |(x.den : ℚ)| ≤ |(x.num : ℚ)| :=
      div_le_self (abs_nonneg _) hd
    simpa [Rat.num_div_den] using this
  refine h1.trans ?_
  have e : ((x.num.natAbs : ℕ) : ℚ) = |(x.num : ℚ)| := by
    rw [Nat.cast_natAbs, Int.cast_abs]
  push_cast
  linarith

theorem pow_grid (x : ℚ) : ∀ j, OnGrid (x.den ^ j) ((x.num.natAbs + 1) ^ j) (x ^ j)
  | 0 => by simpa using (OnGrid.natCast (D := 1) (B := 1) (n := 1) le_rfl)
  | j + 1 => by
    rw [pow_succ, pow_succ, pow_succ]
    exact (pow_grid x j).mul (self_grid x)

theorem term_grid (x : ℚ) {j J : ℕ} (hj : j ≤ J) :
    OnGrid (x.den ^ J * J !) ((x.num.natAbs + 1) ^ J) (x ^ j / (j ! : ℚ)) := by
  have h1 := (pow_grid x j).div_nat (Nat.factorial_pos j)
  have hdvd : x.den ^ j * j ! ∣ x.den ^ J * J ! :=
    Nat.mul_dvd_mul (pow_dvd_pow _ hj) (Nat.factorial_dvd_factorial hj)
  exact (h1.of_dvd hdvd).mono (Nat.pow_le_pow_right (by omega) hj)

/-- The size cap of the series. -/
def capP (J m S : ℕ) : ℕ := 2 * (Nat.size (m + 1) + J * (S + 1) + Nat.size (J !) + 3)

theorem gsz_poly_le (x : ℚ) (J m : ℕ) :
    gsz (x.den ^ J * J !) ((m + 1) * (x.num.natAbs + 1) ^ J) ≤ capP J m (sizeQ x) := by
  unfold gsz capP
  have h1 := size_mul_le ((m + 1) * (x.num.natAbs + 1) ^ J) (x.den ^ J * J !)
  have h2 := size_mul_le (m + 1) ((x.num.natAbs + 1) ^ J)
  have h3 := size_pow_le (x.num.natAbs + 1) J
  have h4 := size_add_le x.num.natAbs 1
  have h5 := size_mul_le (x.den ^ J) (J !)
  have h6 := size_pow_le x.den J
  rw [size_one] at h4
  have h7 : J * Nat.size (x.num.natAbs + 1) ≤ J * (Nat.size x.num.natAbs + 1 + 1) :=
    Nat.mul_le_mul_left _ h4
  have h8 : J * (Nat.size x.num.natAbs + 1 + 1) + J * Nat.size x.den ≤ J * (sizeQ x + 1) + J := by
    unfold sizeQ; ring_nf; omega
  have h9 : J * Nat.size x.den + J ≤ J * (sizeQ x + 1) := by
    have : Nat.size x.den ≤ sizeQ x := by unfold sizeQ; omega
    nlinarith
  omega

/-- The time bound of a series with `m + 1` terms of exponent `≤ J`. -/
def tPoly (J m S : ℕ) : ℕ := (m + 1) * (tTerm J S + (2 * capP J m S + 1) ^ 2)

theorem polyM_time_le (f : ℕ → ℕ) (m : ℕ) (x : ℚ) {J S : ℕ} (hf : ∀ r ≤ m, f r ≤ J)
    (hS : sizeQ x ≤ S) : (polyM f m x).time ≤ tPoly J m S := by
  have hD : 0 < x.den ^ J * J ! := Nat.mul_pos (by have := x.den_pos; positivity) (Nat.factorial_pos J)
  have := sumL_time_grid (fun r => termM x (f r)) (List.range (m + 1)) hD (c := tTerm J S)
    (B := (x.num.natAbs + 1) ^ J)
    (fun r hr => termM_time_le x (hf r (by simp at hr; omega)) hS)
    (fun r hr => by rw [termM_val]; exact term_grid x (hf r (by simp at hr; omega)))
  rw [List.length_range] at this
  refine this.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.pow_le_pow_left ?_ 2) _))
  have h1 := gsz_poly_le x J m
  have h2 : capP J m (sizeQ x) ≤ capP J m S := by unfold capP; gcongr
  omega

/-- Every value of the series has size at most `capP J m (sizeQ x)`. -/
theorem sizeQ_poly_le (f : ℕ → ℕ) (m : ℕ) (x : ℚ) {J : ℕ} (hf : ∀ r ≤ m, f r ≤ J) :
    sizeQ (∑ r ∈ range (m + 1), x ^ (f r) / ((f r)! : ℚ)) ≤ capP J m (sizeQ x) := by
  have hD : 0 < x.den ^ J * J ! := Nat.mul_pos (by have := x.den_pos; positivity) (Nat.factorial_pos J)
  rw [sum_range_eq_list]
  have := OnGrid.list_sum (l := (List.range (m + 1)).map fun r => x ^ (f r) / ((f r)! : ℚ))
    (D := x.den ^ J * J !) (B := (x.num.natAbs + 1) ^ J) (fun y hy => by
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hy
      exact term_grid x (hf r (by simp at hr; omega)))
  rw [List.length_map, List.length_range] at this
  exact (this.sizeQ_le hD).trans (gsz_poly_le x J m)

/-! ## Bisection -/

/-- `bisect` with a monadic test. -/
def bisectM (Pm : ℕ → TimeM Bool) : ℕ → ℕ → ℕ → TimeM ℕ
  | 0, lo, _ => pure lo
  | n + 1, lo, hi => do
    let lo1 ← addN lo 1
    let c ← leN hi lo1
    if c then pure lo else do
      let s ← addN lo hi
      let mid ← divN s 2
      let b ← Pm mid
      if b then bisectM Pm n mid hi else bisectM Pm n lo mid

theorem bisectM_val (Pm : ℕ → TimeM Bool) :
    ∀ n lo hi, (bisectM Pm n lo hi).val = bisect (fun j => (Pm j).val) n lo hi
  | 0, lo, hi => rfl
  | n + 1, lo, hi => by
    unfold bisectM bisect
    by_cases h : hi ≤ lo + 1
    · simp [h, addN, leN]
    · simp only [h, val_bind, addN, leN, divN, val_charge, decide_false, Bool.false_eq_true,
        if_false]
      split <;> simp [bisectM_val Pm n, *]

/-- Bisection on `[lo, hi] ⊆ [0, Hb]` with tests of cost `≤ c`. -/
theorem bisectM_time_le (Pm : ℕ → TimeM Bool) {c Hb : ℕ} (hc : ∀ j, j ≤ Hb → (Pm j).time ≤ c) :
    ∀ n lo hi, hi ≤ Hb → lo ≤ hi →
      (bisectM Pm n lo hi).time ≤ n * (c + 6 * (Nat.size Hb + 3) ^ 2)
  | 0, lo, hi, _, _ => by simp [bisectM]
  | n + 1, lo, hi, hH, hlo => by
    have hHb := Nat.lt_size_self Hb
    have hsH : Nat.size hi ≤ Nat.size Hb := size_mono hH
    have hsL : Nat.size lo ≤ Nat.size Hb := size_mono (hlo.trans hH)
    have hsL1 : Nat.size (lo + 1) ≤ Nat.size Hb + 1 := by
      rw [Nat.size_le, pow_succ]; have := (hlo.trans hH).trans_lt hHb; omega
    have hsum : Nat.size (lo + hi) ≤ Nat.size Hb + 1 := by
      rw [Nat.size_le, pow_succ]
      have := hH.trans_lt hHb; have := (hlo.trans hH).trans_lt hHb; omega
    have h1 : Nat.size 1 = 1 := size_one
    have h2 : Nat.size 2 = 2 := by decide
    have hmid : (lo + hi) / 2 ≤ hi := by omega
    have hmid' : lo ≤ (lo + hi) / 2 := by omega
    have hP := hc ((lo + hi) / 2) (hmid.trans hH)
    have e1 : (Nat.size (lo + hi) + Nat.size 2 + 1) ^ 2 ≤ (Nat.size Hb + 4) ^ 2 :=
      Nat.pow_le_pow_left (by omega) 2
    have e2 : (Nat.size Hb + 4) ^ 2 + 5 * Nat.size Hb + 5 ≤ 6 * (Nat.size Hb + 3) ^ 2 := by
      nlinarith
    have ihT := bisectM_time_le Pm hc n ((lo + hi) / 2) hi hH hmid
    have ihF := bisectM_time_le Pm hc n lo ((lo + hi) / 2) (hmid.trans hH) hmid'
    simp only [bisectM, time_bind, addN, leN_time, leN_val, time_charge, val_charge]
    by_cases h : hi ≤ lo + 1
    · simp only [h, decide_true, if_true, time_pure, sizeN]
      rw [Nat.succ_mul]; omega
    · simp only [h, decide_false, Bool.false_eq_true, if_false, time_bind, divN, time_charge,
        val_charge, sizeN]
      cases hb : (Pm ((lo + hi) / 2)).val
      · simp only [Bool.false_eq_true, if_false]; rw [Nat.succ_mul]; omega
      · simp only [if_true]; rw [Nat.succ_mul]; omega

end CriticalCounting.Walks.Cost
