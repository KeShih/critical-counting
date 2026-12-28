import CritFPTAS.Imports
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Tactic.Module

/-!
# Near positivity of even nonbacktracking operators (walks.md (T3), green.tex Lemma `lem:even`)

Source: `proof/walks.md` §1 (T3) and `paper/parts/green.tex` Lemma `lem:even`:
`K_{2l} ⪰ -C_d θ^{2l} I` for `K_l = J (C J)^{l-1}`, `C = ρ U Uᵀ - b I`, `b = 1/d`, `ρ = 1 + b`.

## Route (different from the source, elementary)

The source proves (T3) by a generating function, a pole subtraction and Cauchy estimates.
We use instead:

1. **An exact operator identity** (`KK_eq_shape`). With `H = Uᵀ J U`,
   `J (C J)^m = α_m J + β_m I + J U A₁ Uᵀ J + J U A₂ Uᵀ + U A₃ Uᵀ J + U A₄ Uᵀ`
   where `A_i` are matrices on vertex functions defined by a recursion in `H`.
   Only `Uᵀ U = I`, `J² = I`, `Jᵀ = J` and `ρ - b = 1` are used.
2. **Eigen-expansion.** On an eigenvector `φ` of `H` with eigenvalue `s` the `A_i` act by scalars,
   which are explicit in terms of the sequence `hk b (ρ s)`
   (`hk(k+2) = τ hk(k+1) - b hk(k) + [k even] b^k`, `hk 0 = hk 1 = 0`).
   For `m = 2j+1` the quadratic form becomes `-b^{2j+1}‖x‖²` plus a sum over eigenvectors of
   `ρ · F_{2j}(a_i, -b c_i)` where `F_k(a,e) = hk(k+2) a² + 2 hk(k+1) a e + hk(k) e²`.
3. **Scalar Hankel bound** (`hankel_lower`): `F_k(a,e) ≥ -(3/b)(k+2)² (√b)^k (a²+e²)` for even `k`
   and every real `τ`. For real roots (`τ² ≥ 4b`, reduced to `τ ≥ 0` by the symmetry
   `τ ↦ -τ`) the defect `F_k - qq(k+1)a² - qq(k)(λa²+2ae)` satisfies the recursion
   `T(k+1) = λ T(k) + qq(k) (λ a + e)²` with nonnegative coefficients, so it is `≥ 0`
   (this is the positive pole term of the source). For complex roots the energy
   `uu(k+1)² - τ uu(k+1) uu(k) + b uu(k)² = b^k` bounds everything by `(k+2)² (√b)^k`.

No bound on the spectrum of `H` is needed: the scalar bound holds for every real `τ`.
-/

namespace CritFPTAS
namespace Walks

open Finset

/-! ### The scalar sequences -/

/-- `hk b τ`: `hk 0 = hk 1 = 0`, `hk (k+2) = τ hk(k+1) - b hk(k) + [k even] b^k`.
Its generating function is `z²/((1-b²z²)(1-τz+bz²))`. -/
noncomputable def hk (b τ : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => 0
  | (k + 2) => τ * hk b τ (k + 1) - b * hk b τ k + if Even k then b ^ k else 0

@[simp] lemma hk_zero (b τ : ℝ) : hk b τ 0 = 0 := rfl
@[simp] lemma hk_one (b τ : ℝ) : hk b τ 1 = 0 := rfl
lemma hk_succ_succ (b τ : ℝ) (k : ℕ) :
    hk b τ (k + 2) = τ * hk b τ (k + 1) - b * hk b τ k + if Even k then b ^ k else 0 := rfl

/-- The Hankel form `F_k(a,e)`. -/
noncomputable def hankelF (b τ : ℝ) (k : ℕ) (a e : ℝ) : ℝ :=
  hk b τ (k + 2) * a ^ 2 + 2 * hk b τ (k + 1) * a * e + hk b τ k * e ^ 2

/-- Symmetry `τ ↦ -τ`: `hk b (-τ) k = (-1)^k hk b τ k`. -/
lemma hk_neg (b τ : ℝ) (k : ℕ) : hk b (-τ) k = (-1) ^ k * hk b τ k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    match k, ih with
    | 0, _ => simp
    | 1, _ => simp
    | (k + 2), ih =>
      rw [hk_succ_succ, hk_succ_succ, ih (k + 1) (by omega), ih k (by omega)]
      have e1 : (-1 : ℝ) ^ (k + 1) = -(-1) ^ k := by rw [pow_succ]; ring
      have e2 : (-1 : ℝ) ^ (k + 2) = (-1) ^ k := by rw [pow_succ, pow_succ]; ring
      rw [e1, e2]
      split_ifs with h
      · rw [h.neg_one_pow]; ring
      · ring

lemma hankelF_neg (b τ : ℝ) (j : ℕ) (a e : ℝ) :
    hankelF b (-τ) (2 * j) a e = hankelF b τ (2 * j) a (-e) := by
  unfold hankelF
  rw [hk_neg, hk_neg, hk_neg]
  have h0 : (-1 : ℝ) ^ (2 * j) = 1 := by rw [pow_mul]; norm_num
  have h1 : (-1 : ℝ) ^ (2 * j + 1) = -1 := by rw [pow_succ, h0]; norm_num
  have h2 : (-1 : ℝ) ^ (2 * j + 2) = 1 := by rw [pow_succ, h1]; norm_num
  rw [h0, h1, h2]; ring

/-! ### Real roots -/

section realroots

variable {b τ lam nu : ℝ}

/-- `qq 0 = 0`, `qq (i+1) = ν qq(i) + [i even] b^i`. -/
noncomputable def qq (b nu : ℝ) : ℕ → ℝ
  | 0 => 0
  | (i + 1) => nu * qq b nu i + if Even i then b ^ i else 0

lemma hk_succ_eq (hsum : lam + nu = τ) (hprod : lam * nu = b) (j : ℕ) :
    hk b τ (j + 1) = lam * hk b τ j + qq b nu j := by
  induction j with
  | zero => simp [qq]
  | succ j ih =>
    rw [hk_succ_succ, qq]
    linear_combination nu * ih - hk b τ (j + 1) * hsum + hk b τ j * hprod

lemma qq_nonneg (hb : 0 ≤ b) (hnu : 0 ≤ nu) (i : ℕ) : 0 ≤ qq b nu i := by
  induction i with
  | zero => simp [qq]
  | succ i ih =>
    rw [qq]
    have : 0 ≤ (if Even i then b ^ i else 0) := by split_ifs <;> positivity
    positivity

lemma qq_le (hb : 0 ≤ b) (hb1 : b ≤ 1) (hnu : 0 ≤ nu) (hnub : nu ≤ Real.sqrt b) (i : ℕ) :
    Real.sqrt b * qq b nu i ≤ i * Real.sqrt b ^ i := by
  have hs0 : 0 ≤ Real.sqrt b := Real.sqrt_nonneg b
  have hs1 : Real.sqrt b ≤ 1 := Real.sqrt_le_one.mpr hb1
  have hsq : Real.sqrt b ^ 2 = b := Real.sq_sqrt hb
  induction i with
  | zero => simp [qq]
  | succ i ih =>
    rw [qq]
    have hq := qq_nonneg hb hnu i
    have hterm : Real.sqrt b * (if Even i then b ^ i else 0) ≤ Real.sqrt b ^ (i + 1) := by
      split_ifs
      · have : b ^ i = Real.sqrt b ^ (2 * i) := by rw [pow_mul, hsq]
        rw [this, ← pow_succ']
        exact pow_le_pow_of_le_one hs0 hs1 (by omega)
      · rw [mul_zero]; positivity
    have h1 : Real.sqrt b * (nu * qq b nu i) ≤ Real.sqrt b * (i * Real.sqrt b ^ i) := by
      calc Real.sqrt b * (nu * qq b nu i) = nu * (Real.sqrt b * qq b nu i) := by ring
        _ ≤ Real.sqrt b * (i * Real.sqrt b ^ i) :=
          mul_le_mul hnub ih (by positivity) hs0
    push_cast
    calc Real.sqrt b * (nu * qq b nu i + if Even i then b ^ i else 0)
        = Real.sqrt b * (nu * qq b nu i) + Real.sqrt b * (if Even i then b ^ i else 0) := by ring
      _ ≤ Real.sqrt b * (i * Real.sqrt b ^ i) + Real.sqrt b ^ (i + 1) := add_le_add h1 hterm
      _ = (i + 1) * Real.sqrt b ^ (i + 1) := by ring

/-- The positivity recursion: the defect `T(k)` is nonnegative. -/
lemma hankel_defect_nonneg (hsum : lam + nu = τ) (hprod : lam * nu = b) (hb : 0 ≤ b)
    (hlam : 0 ≤ lam) (hnu : 0 ≤ nu) (a e : ℝ) (k : ℕ) :
    0 ≤ hankelF b τ k a e - qq b nu (k + 1) * a ^ 2 - qq b nu k * (lam * a ^ 2 + 2 * a * e) := by
  induction k with
  | zero =>
    simp [hankelF, qq, hk_succ_succ]
  | succ k ih =>
    have h1 := hk_succ_eq hsum hprod k
    have h2 := hk_succ_eq hsum hprod (k + 1)
    have h3 := hk_succ_eq hsum hprod (k + 2)
    have hq := qq_nonneg hb hnu k
    have key : hankelF b τ (k + 1) a e - qq b nu (k + 1 + 1) * a ^ 2 -
        qq b nu (k + 1) * (lam * a ^ 2 + 2 * a * e) =
        lam * (hankelF b τ k a e - qq b nu (k + 1) * a ^ 2 -
          qq b nu k * (lam * a ^ 2 + 2 * a * e)) + qq b nu k * (lam * a + e) ^ 2 := by
      unfold hankelF
      rw [show k + 1 + 2 = k + 3 by ring, show k + 1 + 1 = k + 2 by ring] at *
      rw [h3, h2, h1]
      ring
    rw [key]
    have := mul_nonneg hlam ih
    positivity

/-- Real roots: `F_k(a,e) ≥ -qq(k)(a²+e²)`. -/
lemma hankel_lower_real (hsum : lam + nu = τ) (hprod : lam * nu = b) (hb : 0 ≤ b)
    (hlam : 0 ≤ lam) (hnu : 0 ≤ nu) (a e : ℝ) (k : ℕ) :
    -(qq b nu k * (a ^ 2 + e ^ 2)) ≤ hankelF b τ k a e := by
  have h := hankel_defect_nonneg hsum hprod hb hlam hnu a e k
  have hq := qq_nonneg hb hnu k
  have hq1 := qq_nonneg hb hnu (k + 1)
  have : -(a ^ 2 + e ^ 2) ≤ lam * a ^ 2 + 2 * a * e := by
    nlinarith [sq_nonneg (a + e), mul_nonneg hlam (sq_nonneg a)]
  nlinarith [mul_nonneg hq1 (sq_nonneg a), mul_le_mul_of_nonneg_left this hq]

end realroots

/-! ### Complex roots -/

section complexroots

/-- `uu 0 = 0`, `uu 1 = 1`, `uu (k+2) = τ uu(k+1) - b uu(k)` (second kind Chebyshev, scaled). -/
noncomputable def uu (b τ : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => 1
  | (k + 2) => τ * uu b τ (k + 1) - b * uu b τ k

lemma uu_energy (b τ : ℝ) (k : ℕ) :
    uu b τ (k + 1) ^ 2 - τ * uu b τ (k + 1) * uu b τ k + b * uu b τ k ^ 2 = b ^ k := by
  induction k with
  | zero => simp [uu]
  | succ k ih =>
    have h : uu b τ (k + 2) = τ * uu b τ (k + 1) - b * uu b τ k := rfl
    rw [show k + 1 + 1 = k + 2 from rfl, h, pow_succ b k, ← ih]; ring

lemma uu_bound {b τ : ℝ} (hb : 0 ≤ b) (hτ : τ ^ 2 ≤ 4 * b) (k : ℕ) :
    Real.sqrt b * |uu b τ k| ≤ k * Real.sqrt b ^ k := by
  have hs0 : 0 ≤ Real.sqrt b := Real.sqrt_nonneg b
  have hsq : Real.sqrt b ^ 2 = b := Real.sq_sqrt hb
  induction k with
  | zero => simp [uu]
  | succ k ih =>
    -- |uu(k+1) - τ uu(k)/2| ≤ (√b)^k
    have hE := uu_energy b τ k
    have hdev : (uu b τ (k + 1) - τ / 2 * uu b τ k) ^ 2 ≤ (Real.sqrt b ^ k) ^ 2 := by
      have hb' : (Real.sqrt b ^ k) ^ 2 = b ^ k := by rw [← pow_mul, mul_comm, pow_mul, hsq]
      rw [hb', ← hE]
      nlinarith [sq_nonneg (uu b τ k), mul_nonneg (sub_nonneg.2 hτ) (sq_nonneg (uu b τ k))]
    have hdev' : |uu b τ (k + 1) - τ / 2 * uu b τ k| ≤ Real.sqrt b ^ k :=
      abs_le_of_sq_le_sq' hdev (by positivity) |> fun h => abs_le.2 h
    have hτ2 : |τ / 2| ≤ Real.sqrt b := by
      rw [abs_div, abs_two]
      have : |τ| ≤ 2 * Real.sqrt b := by
        rw [← Real.sqrt_sq_eq_abs]
        calc Real.sqrt (τ ^ 2) ≤ Real.sqrt (4 * b) := Real.sqrt_le_sqrt hτ
          _ = 2 * Real.sqrt b := by
            rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
              Real.sqrt_sq (by norm_num)]
      linarith
    have htri : |uu b τ (k + 1)| ≤ Real.sqrt b * |uu b τ k| + Real.sqrt b ^ k := by
      calc |uu b τ (k + 1)| = |τ / 2 * uu b τ k + (uu b τ (k + 1) - τ / 2 * uu b τ k)| := by
            ring_nf
        _ ≤ |τ / 2 * uu b τ k| + |uu b τ (k + 1) - τ / 2 * uu b τ k| := abs_add_le _ _
        _ ≤ Real.sqrt b * |uu b τ k| + Real.sqrt b ^ k := by
          rw [abs_mul]
          exact add_le_add (mul_le_mul_of_nonneg_right hτ2 (abs_nonneg _)) hdev'
    calc Real.sqrt b * |uu b τ (k + 1)|
        ≤ Real.sqrt b * (Real.sqrt b * |uu b τ k| + Real.sqrt b ^ k) :=
          mul_le_mul_of_nonneg_left htri hs0
      _ = Real.sqrt b * (Real.sqrt b * |uu b τ k|) + Real.sqrt b ^ (k + 1) := by ring
      _ ≤ Real.sqrt b * (k * Real.sqrt b ^ k) + Real.sqrt b ^ (k + 1) := by
          gcongr
      _ = ((k + 1 : ℕ) : ℝ) * Real.sqrt b ^ (k + 1) := by push_cast; ring

lemma hk_eq_uu (b τ : ℝ) (k : ℕ) : hk b τ (k + 2) = b ^ 2 * hk b τ k + uu b τ (k + 1) := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    match k, ih with
    | 0, _ => simp [hk_succ_succ, uu]
    | 1, _ => simp [hk_succ_succ, uu]
    | (k + 2), ih =>
      have h1 := ih (k + 1) (by omega)
      have h0 := ih k (by omega)
      have h2 := hk_succ_succ b τ k
      have h3 : uu b τ (k + 3) = τ * uu b τ (k + 2) - b * uu b τ (k + 1) := rfl
      have hev : Even (k + 2) ↔ Even k := by
        constructor
        · intro h; exact (Nat.even_add.1 h).2 even_two
        · intro h; exact h.add even_two
      have hite : (if Even (k + 2) then b ^ (k + 2) else 0) =
          b ^ 2 * (if Even k then b ^ k else 0) := by
        simp only [hev]; split_ifs <;> ring
      rw [show k + 2 + 2 = (k + 2) + 2 from rfl, hk_succ_succ b τ (k + 2)]
      rw [show k + 2 + 1 = k + 3 from rfl, show k + 1 + 2 = k + 3 from rfl] at *
      rw [show k + 1 + 1 = k + 2 from rfl] at h1
      linear_combination τ * h1 - b * h0 + hite - b ^ 2 * h2 - h3

lemma hk_bound {b τ : ℝ} (hb : 0 ≤ b) (hb2 : b ≤ 1 / 2) (hτ : τ ^ 2 ≤ 4 * b) (k : ℕ) :
    b * |hk b τ k| ≤ k ^ 2 * Real.sqrt b ^ k := by
  have hs0 : 0 ≤ Real.sqrt b := Real.sqrt_nonneg b
  have hsq : Real.sqrt b ^ 2 = b := Real.sq_sqrt hb
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    match k, ih with
    | 0, _ => simp
    | 1, _ => simp
    | (k + 2), ih =>
      rw [hk_eq_uu]
      have h1 := ih k (by omega)
      have h2 := uu_bound hb hτ (k + 1)
      have hsplit : b * |b ^ 2 * hk b τ k + uu b τ (k + 1)|
          ≤ b ^ 2 * (b * |hk b τ k|) + Real.sqrt b * (Real.sqrt b * |uu b τ (k + 1)|) := by
        calc b * |b ^ 2 * hk b τ k + uu b τ (k + 1)|
            ≤ b * (|b ^ 2 * hk b τ k| + |uu b τ (k + 1)|) :=
              mul_le_mul_of_nonneg_left (abs_add_le _ _) hb
          _ = b ^ 2 * (b * |hk b τ k|) + Real.sqrt b * (Real.sqrt b * |uu b τ (k + 1)|) := by
              rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ b ^ 2)]
              rw [← mul_assoc (Real.sqrt b), ← sq, hsq]; ring
      refine hsplit.trans ?_
      have hpow : Real.sqrt b ^ (k + 2) = b * Real.sqrt b ^ k := by
        rw [pow_add, hsq, mul_comm]
      have hpow1 : Real.sqrt b ^ (k + 1 + 1) = b * Real.sqrt b ^ k := by
        rw [show k + 1 + 1 = k + 2 by ring, hpow]
      calc b ^ 2 * (b * |hk b τ k|) + Real.sqrt b * (Real.sqrt b * |uu b τ (k + 1)|)
          ≤ b ^ 2 * (k ^ 2 * Real.sqrt b ^ k) +
              Real.sqrt b * (((k + 1 : ℕ) : ℝ) * Real.sqrt b ^ (k + 1)) := by
            gcongr
        _ = b * Real.sqrt b ^ k * (b * k ^ 2 + (k + 1)) := by
            push_cast
            rw [show Real.sqrt b * ((k + 1) * Real.sqrt b ^ (k + 1)) =
              (k + 1) * Real.sqrt b ^ (k + 1 + 1) by ring, hpow1]
            ring
        _ ≤ b * Real.sqrt b ^ k * ((k + 2 : ℕ) : ℝ) ^ 2 := by
            gcongr
            push_cast
            nlinarith [sq_nonneg (k : ℝ)]
        _ = ((k + 2 : ℕ) : ℝ) ^ 2 * Real.sqrt b ^ (k + 2) := by rw [hpow]; ring

end complexroots

/-! ### The scalar bound -/

/-- **Scalar Hankel bound.** For `0 < b ≤ 1/2`, every real `τ` and every even `k`,
`F_k(a,e) ≥ -(3/b)(k+2)²(√b)^k (a²+e²)`. -/
theorem hankel_lower {b : ℝ} (hb : 0 < b) (hb2 : b ≤ 1 / 2) (τ : ℝ) (j : ℕ) (a e : ℝ) :
    -(3 / b * ((2 * j + 2 : ℕ) : ℝ) ^ 2 * Real.sqrt b ^ (2 * j) * (a ^ 2 + e ^ 2)) ≤
      hankelF b τ (2 * j) a e := by
  have hs0 : 0 ≤ Real.sqrt b := Real.sqrt_nonneg b
  have hs1 : Real.sqrt b ≤ 1 := Real.sqrt_le_one.mpr (by linarith)
  have hsq : Real.sqrt b ^ 2 = b := Real.sq_sqrt hb.le
  set M : ℝ := ((2 * j + 2 : ℕ) : ℝ) ^ 2 * Real.sqrt b ^ (2 * j) with hM
  rw [show 3 / b * ((2 * j + 2 : ℕ) : ℝ) ^ 2 * Real.sqrt b ^ (2 * j) = 3 / b * M by
    rw [hM]; ring]
  have hM0 : 0 ≤ M := by positivity
  have hae : 0 ≤ a ^ 2 + e ^ 2 := by positivity
  rcases lt_or_ge (τ ^ 2) (4 * b) with hc | hc
  · -- complex roots
    have hτ : τ ^ 2 ≤ 4 * b := hc.le
    have hbound : ∀ m, m ≤ 2 * j + 2 → 2 * j ≤ m → |hk b τ m| ≤ M / b := by
      intro m hm1 hm2
      rw [le_div_iff₀ hb, mul_comm]
      refine (hk_bound hb.le hb2 hτ m).trans ?_
      rw [hM]
      have hm1' : (m : ℝ) ≤ ((2 * j + 2 : ℕ) : ℝ) := by exact_mod_cast hm1
      exact mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hm1' 2)
        (pow_le_pow_of_le_one hs0 hs1 hm2) (by positivity) (by positivity)
    have h2 := hbound (2 * j + 2) le_rfl (by omega)
    have h1 := hbound (2 * j + 1) (by omega) (by omega)
    have h0 := hbound (2 * j) (by omega) le_rfl
    have k2 : -(|hk b τ (2 * j + 2)| * (a ^ 2 + e ^ 2)) ≤ hk b τ (2 * j + 2) * a ^ 2 := by
      nlinarith [neg_abs_le (hk b τ (2 * j + 2)), abs_nonneg (hk b τ (2 * j + 2)),
        sq_nonneg a, sq_nonneg e, mul_nonneg (abs_nonneg (hk b τ (2 * j + 2))) (sq_nonneg e)]
    have k0 : -(|hk b τ (2 * j)| * (a ^ 2 + e ^ 2)) ≤ hk b τ (2 * j) * e ^ 2 := by
      nlinarith [neg_abs_le (hk b τ (2 * j)), abs_nonneg (hk b τ (2 * j)),
        sq_nonneg a, sq_nonneg e, mul_nonneg (abs_nonneg (hk b τ (2 * j))) (sq_nonneg a)]
    have k1 : -(|hk b τ (2 * j + 1)| * (a ^ 2 + e ^ 2)) ≤ 2 * hk b τ (2 * j + 1) * a * e := by
      have hx : |2 * a * e| ≤ a ^ 2 + e ^ 2 := by
        rw [abs_le]; constructor <;> nlinarith [sq_nonneg (a + e), sq_nonneg (a - e)]
      have h' : |hk b τ (2 * j + 1) * (2 * a * e)| ≤ |hk b τ (2 * j + 1)| * (a ^ 2 + e ^ 2) := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left hx (abs_nonneg _)
      have := neg_abs_le (hk b τ (2 * j + 1) * (2 * a * e))
      nlinarith
    have hsum : (|hk b τ (2 * j + 2)| + |hk b τ (2 * j + 1)| + |hk b τ (2 * j)|) *
        (a ^ 2 + e ^ 2) ≤ 3 / b * M * (a ^ 2 + e ^ 2) := by
      apply mul_le_mul_of_nonneg_right _ hae
      have : 3 / b * M = M / b + M / b + M / b := by ring
      linarith
    unfold hankelF
    nlinarith
  · -- real roots; reduce to τ ≥ 0
    have hτ : 4 * b ≤ τ ^ 2 := hc
    have main : ∀ t : ℝ, 0 ≤ t → 4 * b ≤ t ^ 2 → ∀ a e : ℝ,
        -(3 / b * M * (a ^ 2 + e ^ 2)) ≤ hankelF b t (2 * j) a e := by
      intro t ht htb a e
      set D := t ^ 2 - 4 * b with hD
      have hD0 : 0 ≤ D := by linarith
      have hsD : Real.sqrt D ^ 2 = D := Real.sq_sqrt hD0
      have hsDt : Real.sqrt D ≤ t :=
        (Real.sqrt_le_sqrt (by linarith : D ≤ t ^ 2)).trans (Real.sqrt_sq ht).le
      set lam := (t + Real.sqrt D) / 2
      set nu := (t - Real.sqrt D) / 2
      have hsum : lam + nu = t := by simp only [lam, nu]; ring
      have hprod : lam * nu = b := by
        simp only [lam, nu]; nlinarith [hsD]
      have hlam : 0 ≤ lam := by simp only [lam]; positivity
      have hnu : 0 ≤ nu := by simp only [nu]; linarith
      have hnl : nu ≤ lam := by simp only [lam, nu]; linarith [Real.sqrt_nonneg D]
      have hnub : nu ≤ Real.sqrt b := by
        apply Real.le_sqrt_of_sq_le
        nlinarith
      have hr := hankel_lower_real hsum hprod hb.le hlam hnu a e (2 * j)
      have hq := qq_le hb.le (by linarith) hnu hnub (2 * j)
      have hq0 := qq_nonneg hb.le hnu (2 * j)
      have hae' : 0 ≤ a ^ 2 + e ^ 2 := by positivity
      have hqM : qq b nu (2 * j) ≤ 3 / b * M := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hb]
        have h1 : qq b nu (2 * j) * b = Real.sqrt b * (Real.sqrt b * qq b nu (2 * j)) := by
          rw [← mul_assoc, ← sq, hsq, mul_comm]
        rw [h1]
        calc Real.sqrt b * (Real.sqrt b * qq b nu (2 * j))
            ≤ 1 * (((2 * j : ℕ) : ℝ) * Real.sqrt b ^ (2 * j)) :=
              mul_le_mul hs1 hq (by positivity) zero_le_one
          _ ≤ 3 * M := by
              rw [hM, one_mul]
              have hj : ((2 * j : ℕ) : ℝ) ≤ 3 * ((2 * j + 2 : ℕ) : ℝ) ^ 2 := by
                push_cast; nlinarith
              have := mul_le_mul_of_nonneg_right hj (by positivity : 0 ≤ Real.sqrt b ^ (2 * j))
              linarith
      nlinarith [mul_le_mul_of_nonneg_right hqM hae']
    rcases le_or_gt 0 τ with h0 | h0
    · exact main τ h0 hτ a e
    · have := main (-τ) (by linarith) (by nlinarith) a (-e)
      rw [show τ = -(-τ) by ring, hankelF_neg]
      simpa using this

/-! ### The operator identity -/

section operator

open Matrix

variable {P V : Type*} [Fintype P] [Fintype V] [DecidableEq P] [DecidableEq V]

/-- `C = ρ U Uᵀ - b I` (walks.md §1; `C` chooses a port other than the arrival port, uniformly,
when `U` is the normalized vertex embedding). -/
noncomputable def Cop (U : Matrix P V ℝ) (b ρ : ℝ) : Matrix P P ℝ := ρ • (U * Uᵀ) - b • 1

/-- `Kop m = J (C J)^m`; this is `K_{m+1}` in the notation of walks.md §1. -/
noncomputable def Kop (J : Matrix P P ℝ) (U : Matrix P V ℝ) (b ρ : ℝ) (m : ℕ) : Matrix P P ℝ :=
  J * (Cop U b ρ * J) ^ m

/-- Data of the shape `α J + β I + J U A₁ Uᵀ J + J U A₂ Uᵀ + U A₃ Uᵀ J + U A₄ Uᵀ`. -/
structure ShapeData (V : Type*) where
  α : ℝ
  β : ℝ
  A₁ : Matrix V V ℝ
  A₂ : Matrix V V ℝ
  A₃ : Matrix V V ℝ
  A₄ : Matrix V V ℝ

/-- The matrix of a shape. -/
noncomputable def ShapeData.mat (J : Matrix P P ℝ) (U : Matrix P V ℝ) (t : ShapeData V) :
    Matrix P P ℝ :=
  t.α • J + t.β • 1 + J * U * t.A₁ * Uᵀ * J + J * U * t.A₂ * Uᵀ + U * t.A₃ * Uᵀ * J +
    U * t.A₄ * Uᵀ

/-- One application of `J C` on shapes, with `H = Uᵀ J U`. -/
noncomputable def ShapeData.step (H : Matrix V V ℝ) (b ρ : ℝ) (t : ShapeData V) : ShapeData V where
  α := -b * t.β
  β := -b * t.α
  A₁ := ρ • (t.α • 1 + H * t.A₁) + t.A₃
  A₂ := ρ • (t.β • 1 + H * t.A₂) + t.A₄
  A₃ := (-b) • t.A₁
  A₄ := (-b) • t.A₂

/-- The shapes of `J (C J)^m`. -/
noncomputable def shapeSeq (H : Matrix V V ℝ) (b ρ : ℝ) : ℕ → ShapeData V
  | 0 => ⟨1, 0, 0, 0, 0, 0⟩
  | (m + 1) => (shapeSeq H b ρ m).step H b ρ

variable (J : Matrix P P ℝ) (U : Matrix P V ℝ) (b ρ : ℝ)

lemma JC_mul_shape (hJJ : J * J = 1) (hUU : Uᵀ * U = 1) (hρ : ρ - b = 1) (t : ShapeData V) :
    J * Cop U b ρ * t.mat J U = (t.step (Uᵀ * J * U) b ρ).mat J U := by
  have e1 : J * Cop U b ρ * J = ρ • (J * U * Uᵀ * J) - b • 1 := by
    simp only [Cop, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, hJJ, Matrix.mul_assoc]
  have e2 : J * Cop U b ρ = ρ • (J * U * Uᵀ) - b • J := by
    simp only [Cop, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, Matrix.mul_assoc]
  have hCU : Cop U b ρ * U = U := by
    simp only [Cop, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_assoc, hUU,
      Matrix.mul_one]
    rw [← sub_smul, hρ, one_smul]
  have e3 : ∀ A : Matrix V V ℝ, J * Cop U b ρ * (J * U * A * Uᵀ * J) =
      ρ • (J * U * ((Uᵀ * J * U) * A) * Uᵀ * J) - b • (U * A * Uᵀ * J) := by
    intro A
    simp only [Cop, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc J J, hJJ, Matrix.one_mul]
  have e4 : ∀ A : Matrix V V ℝ, J * Cop U b ρ * (J * U * A * Uᵀ) =
      ρ • (J * U * ((Uᵀ * J * U) * A) * Uᵀ) - b • (U * A * Uᵀ) := by
    intro A
    simp only [Cop, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc J J, hJJ, Matrix.one_mul]
  have e5 : ∀ A : Matrix V V ℝ, J * Cop U b ρ * (U * A * Uᵀ * J) = J * U * A * Uᵀ * J := by
    intro A
    rw [show U * A * Uᵀ * J = U * (A * Uᵀ * J) by simp only [Matrix.mul_assoc],
      Matrix.mul_assoc J, ← Matrix.mul_assoc (Cop U b ρ), hCU]
    simp only [Matrix.mul_assoc]
  have e6 : ∀ A : Matrix V V ℝ, J * Cop U b ρ * (U * A * Uᵀ) = J * U * A * Uᵀ := by
    intro A
    rw [show U * A * Uᵀ = U * (A * Uᵀ) by simp only [Matrix.mul_assoc],
      Matrix.mul_assoc J, ← Matrix.mul_assoc (Cop U b ρ), hCU]
    simp only [Matrix.mul_assoc]
  have lhs : J * Cop U b ρ * t.mat J U =
      t.α • (J * Cop U b ρ * J) + t.β • (J * Cop U b ρ) +
      J * Cop U b ρ * (J * U * t.A₁ * Uᵀ * J) + J * Cop U b ρ * (J * U * t.A₂ * Uᵀ) +
      J * Cop U b ρ * (U * t.A₃ * Uᵀ * J) + J * Cop U b ρ * (U * t.A₄ * Uᵀ) := by
    simp only [ShapeData.mat, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one]
  rw [lhs, e1, e3, e4, e5, e6, e2]
  simp only [ShapeData.step, ShapeData.mat, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.mul_one]
  module

lemma Kop_eq_shape (hJJ : J * J = 1) (hUU : Uᵀ * U = 1) (hρ : ρ - b = 1) (m : ℕ) :
    Kop J U b ρ m = (shapeSeq (Uᵀ * J * U) b ρ m).mat J U := by
  induction m with
  | zero => simp [Kop, shapeSeq, ShapeData.mat]
  | succ m ih =>
    rw [shapeSeq, ← JC_mul_shape J U b ρ hJJ hUU hρ, ← ih, Kop, Kop, pow_succ']
    simp only [Matrix.mul_assoc]

/-- On an eigenvector of `H`, the shape matrices act by explicit scalars. -/
lemma shapeSeq_eigen (H : Matrix V V ℝ) (φ : V → ℝ) (sv : ℝ) (hφ : H *ᵥ φ = sv • φ) (m : ℕ) :
    (shapeSeq H b ρ m).α = (if Even m then b ^ m else 0) ∧
    (shapeSeq H b ρ m).β = (if Even m then 0 else -b ^ m) ∧
    (shapeSeq H b ρ m).A₁ *ᵥ φ = (ρ * hk b (ρ * sv) (m + 1)) • φ ∧
    (shapeSeq H b ρ m).A₂ *ᵥ φ = (-b * ρ * hk b (ρ * sv) m) • φ ∧
    (shapeSeq H b ρ m).A₃ *ᵥ φ = (-b * ρ * hk b (ρ * sv) m) • φ ∧
    (shapeSeq H b ρ m).A₄ *ᵥ φ = (b ^ 2 * ρ * hk b (ρ * sv) (m - 1)) • φ := by
  induction m with
  | zero => simp [shapeSeq]
  | succ m ih =>
    obtain ⟨hα, hβ, h1, h2, h3, h4⟩ := ih
    have hev : Even (m + 1) ↔ ¬ Even m := Nat.even_add_one
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [shapeSeq, ShapeData.step, hβ, hev]
      split_ifs <;> ring
    · simp only [shapeSeq, ShapeData.step, hα, hev]
      split_ifs <;> ring
    · simp only [shapeSeq, ShapeData.step, Matrix.add_mulVec, Matrix.smul_mulVec,
        ← Matrix.mulVec_mulVec, h1, h3, Matrix.mulVec_smul, hφ, Matrix.one_mulVec, hα]
      rw [show m + 1 + 1 = m + 2 from rfl, hk_succ_succ]
      ext k
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      split_ifs <;> ring
    · simp only [shapeSeq, ShapeData.step, Matrix.add_mulVec, Matrix.smul_mulVec,
        ← Matrix.mulVec_mulVec, h2, h4, Matrix.mulVec_smul, hφ, Matrix.one_mulVec, hβ]
      ext k
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      cases m with
      | zero => simp
      | succ m =>
        rw [show m + 1 + 1 = m + 2 from rfl, hk_succ_succ, show m + 1 - 1 = m from rfl]
        have hev' : Even (m + 1) ↔ ¬ Even m := Nat.even_add_one
        simp only [hev']
        split_ifs <;> ring
    · simp only [shapeSeq, ShapeData.step, Matrix.smul_mulVec, h1, smul_smul]
      congr 1; ring
    · simp only [shapeSeq, ShapeData.step, Matrix.smul_mulVec, h2, smul_smul,
        show m + 1 - 1 = m from rfl]
      congr 1; ring

lemma shapeSeq_αβ (H : Matrix V V ℝ) (m : ℕ) :
    (shapeSeq H b ρ m).α = (if Even m then b ^ m else 0) ∧
    (shapeSeq H b ρ m).β = (if Even m then 0 else -b ^ m) := by
  induction m with
  | zero => simp [shapeSeq]
  | succ m ih =>
    obtain ⟨hα, hβ⟩ := ih
    have hev : Even (m + 1) ↔ ¬ Even m := Nat.even_add_one
    refine ⟨?_, ?_⟩
    · simp only [shapeSeq, ShapeData.step, hβ, hev]
      split_ifs <;> ring
    · simp only [shapeSeq, ShapeData.step, hα, hev]
      split_ifs <;> ring

omit [DecidableEq V] in
/-- The quadratic form of a shape. -/
lemma dot_shape_mat (hJT : Jᵀ = J) (t : ShapeData V) (x : P → ℝ) :
    x ⬝ᵥ (t.mat J U *ᵥ x) = t.α * (x ⬝ᵥ (J *ᵥ x)) + t.β * (x ⬝ᵥ x) +
      (Uᵀ *ᵥ (J *ᵥ x)) ⬝ᵥ (t.A₁ *ᵥ (Uᵀ *ᵥ (J *ᵥ x))) +
      (Uᵀ *ᵥ (J *ᵥ x)) ⬝ᵥ (t.A₂ *ᵥ (Uᵀ *ᵥ x)) +
      (Uᵀ *ᵥ x) ⬝ᵥ (t.A₃ *ᵥ (Uᵀ *ᵥ (J *ᵥ x))) +
      (Uᵀ *ᵥ x) ⬝ᵥ (t.A₄ *ᵥ (Uᵀ *ᵥ x)) := by
  have tJ : ∀ y z : P → ℝ, y ⬝ᵥ (J *ᵥ z) = (J *ᵥ y) ⬝ᵥ z := by
    intro y z
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hJT]
  have tU : ∀ (y : P → ℝ) (z : V → ℝ), y ⬝ᵥ (U *ᵥ z) = (Uᵀ *ᵥ y) ⬝ᵥ z := by
    intro y z
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  simp only [ShapeData.mat, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_add, dotProduct_smul, smul_eq_mul, ← Matrix.mulVec_mulVec]
  rw [tJ x (U *ᵥ _), tU, tJ x (U *ᵥ _), tU, tU, tU]

omit [DecidableEq P] in
/-- `‖Uᵀ y‖ ≤ ‖y‖` when `Uᵀ U = I`. -/
lemma dot_Ut_le (hUU : Uᵀ * U = 1) (y : P → ℝ) :
    (Uᵀ *ᵥ y) ⬝ᵥ (Uᵀ *ᵥ y) ≤ y ⬝ᵥ y := by
  set z := Uᵀ *ᵥ y
  have h1 : y ⬝ᵥ (U *ᵥ z) = z ⬝ᵥ z := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  have h2 : (U *ᵥ z) ⬝ᵥ (U *ᵥ z) = z ⬝ᵥ z := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hUU,
      Matrix.one_mulVec]
  have h3 : 0 ≤ (y - U *ᵥ z) ⬝ᵥ (y - U *ᵥ z) :=
    Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have h4 : (y - U *ᵥ z) ⬝ᵥ (y - U *ᵥ z) = y ⬝ᵥ y - z ⬝ᵥ z := by
    rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, h1, h2, dotProduct_comm (U *ᵥ z) y, h1]
    ring
  linarith

lemma dot_J (hJJ : J * J = 1) (hJT : Jᵀ = J) (x : P → ℝ) :
    (J *ᵥ x) ⬝ᵥ (J *ᵥ x) = x ⬝ᵥ x := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hJT, Matrix.mulVec_mulVec, hJJ,
    Matrix.one_mulVec]

/-- Eigen-expansion of a bilinear form for a matrix acting diagonally on an orthonormal
eigenbasis of a symmetric matrix. -/
lemma dot_eigen_expand {H : Matrix V V ℝ} (hH : H.IsHermitian) (A : Matrix V V ℝ) (c : V → ℝ)
    (hA : ∀ i, A *ᵥ (hH.eigenvectorBasis i).ofLp = c i • (hH.eigenvectorBasis i).ofLp)
    (v w : V → ℝ) :
    v ⬝ᵥ (A *ᵥ w) = ∑ i, c i * ((hH.eigenvectorBasis i).ofLp ⬝ᵥ v) *
      ((hH.eigenvectorBasis i).ofLp ⬝ᵥ w) := by
  set φ : V → V → ℝ := fun i => (hH.eigenvectorBasis i).ofLp with hφdef
  set W : Matrix V V ℝ := (hH.eigenvectorUnitary : Matrix V V ℝ)
  have hW : ∀ k i, W k i = φ i k := fun k i => hH.eigenvectorUnitary_apply k i
  have hWW : W * Wᵀ = 1 := by
    have := (Matrix.mem_unitaryGroup_iff).1 hH.eigenvectorUnitary.2
    rwa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at this
  have expand : ∀ u : V → ℝ, u = ∑ i, (φ i ⬝ᵥ u) • φ i := by
    intro u
    have : u = W *ᵥ (Wᵀ *ᵥ u) := by rw [Matrix.mulVec_mulVec, hWW, Matrix.one_mulVec]
    conv_lhs => rw [this]
    ext k
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, hW, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  have hAw : A *ᵥ w = ∑ i, ((φ i ⬝ᵥ w) * c i) • φ i := by
    conv_lhs => rw [expand w]
    rw [Matrix.mulVec_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.mulVec_smul, hA i, smul_smul]
  rw [hAw, dotProduct_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [dotProduct_smul, smul_eq_mul, dotProduct_comm v (φ i)]
  ring

/-- **(T3), explicit form.** For `0 < b ≤ 1/2`, `ρ = 1 + b`, a symmetric involution `J` and an
isometry `U` (`Uᵀ U = I`): `K_{2j+2} = J (C J)^{2j+1}` satisfies
`⟨x, K_{2j+2} x⟩ ≥ -(b^{2j+1} + (6ρ/b)(2j+2)² b^j) ‖x‖²`. -/
theorem even_nb_lower (hb : 0 < b) (hb2 : b ≤ 1 / 2) (hρ : ρ = 1 + b) (hJJ : J * J = 1)
    (hJT : Jᵀ = J) (hUU : Uᵀ * U = 1) (j : ℕ) (x : P → ℝ) :
    -((b ^ (2 * j + 1) + 6 * ρ / b * ((2 * j + 2 : ℕ) : ℝ) ^ 2 * Real.sqrt b ^ (2 * j)) *
      (x ⬝ᵥ x)) ≤ x ⬝ᵥ (Kop J U b ρ (2 * j + 1) *ᵥ x) := by
  have hρb : ρ - b = 1 := by rw [hρ]; ring
  set H : Matrix V V ℝ := Uᵀ * J * U with hHdef
  have hHT : Hᵀ = H := by
    rw [hHdef, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hJT,
      Matrix.mul_assoc]
  have hH : H.IsHermitian := by
    unfold Matrix.IsHermitian; rw [Matrix.conjTranspose_eq_transpose_of_trivial]; exact hHT
  set φ : V → V → ℝ := fun i => (hH.eigenvectorBasis i).ofLp with hφdef
  have hφ : ∀ i, H *ᵥ φ i = hH.eigenvalues i • φ i := fun i => hH.mulVec_eigenvectorBasis i
  set m := 2 * j + 1 with hm
  have hodd : ¬ Even m := by rw [hm, Nat.not_even_iff_odd]; exact odd_two_mul_add_one j
  set t := shapeSeq H b ρ m
  have E := fun i => shapeSeq_eigen b ρ H (φ i) (hH.eigenvalues i) (hφ i) m
  have hα : t.α = 0 := by rw [(shapeSeq_αβ b ρ H m).1]; simp [hodd]
  have hβ : t.β = -b ^ m := by rw [(shapeSeq_αβ b ρ H m).2]; simp [hodd]
  set a := Uᵀ *ᵥ (J *ᵥ x) with ha
  set c := Uᵀ *ᵥ x with hc
  set τ : V → ℝ := fun i => ρ * hH.eigenvalues i
  set ai : V → ℝ := fun i => φ i ⬝ᵥ a
  set ci : V → ℝ := fun i => φ i ⬝ᵥ c
  have q1 := dot_eigen_expand hH t.A₁ (fun i => ρ * hk b (τ i) (m + 1)) (fun i => (E i).2.2.1) a a
  have q2 := dot_eigen_expand hH t.A₂ (fun i => -b * ρ * hk b (τ i) m) (fun i => (E i).2.2.2.1) a c
  have q3 := dot_eigen_expand hH t.A₃ (fun i => -b * ρ * hk b (τ i) m)
    (fun i => (E i).2.2.2.2.1) c a
  have q4 := dot_eigen_expand hH t.A₄ (fun i => b ^ 2 * ρ * hk b (τ i) (m - 1))
    (fun i => (E i).2.2.2.2.2) c c
  have na := dot_eigen_expand hH 1 (fun _ => 1) (fun i => by rw [Matrix.one_mulVec, one_smul]) a a
  have nc := dot_eigen_expand hH 1 (fun _ => 1) (fun i => by rw [Matrix.one_mulVec, one_smul]) c c
  rw [Matrix.one_mulVec] at na nc
  have hform : x ⬝ᵥ (Kop J U b ρ m *ᵥ x) = -b ^ m * (x ⬝ᵥ x) +
      ∑ i, ρ * hankelF b (τ i) (2 * j) (ai i) (-b * ci i) := by
    rw [Kop_eq_shape J U b ρ hJJ hUU hρb, dot_shape_mat J U hJT, hα, hβ, ← ha, ← hc,
      q1, q2, q3, q4, zero_mul, zero_add]
    rw [add_assoc, add_assoc, add_assoc, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [hankelF, hm, show 2 * j + 1 + 1 = 2 * j + 2 from rfl,
      show 2 * j + 1 - 1 = 2 * j from rfl, ai, ci]
    ring
  set M : ℝ := ((2 * j + 2 : ℕ) : ℝ) ^ 2 * Real.sqrt b ^ (2 * j) with hM
  have hM0 : 0 ≤ M := by positivity
  have hρ0 : 0 ≤ ρ := by rw [hρ]; linarith
  have hterm : ∀ i, -(ρ * (3 / b * M) * (ai i ^ 2 + ci i ^ 2)) ≤
      ρ * hankelF b (τ i) (2 * j) (ai i) (-b * ci i) := by
    intro i
    have h := hankel_lower hb hb2 (τ i) j (ai i) (-b * ci i)
    rw [show 3 / b * ((2 * j + 2 : ℕ) : ℝ) ^ 2 * Real.sqrt b ^ (2 * j) = 3 / b * M by
      rw [hM]; ring] at h
    have hb1 : (-b * ci i) ^ 2 ≤ ci i ^ 2 := by
      rw [mul_pow, neg_sq]
      have : b ^ 2 ≤ 1 := by nlinarith
      nlinarith [sq_nonneg (ci i)]
    have hk0 : 0 ≤ 3 / b * M := by positivity
    have h' : -(3 / b * M * (ai i ^ 2 + ci i ^ 2)) ≤ hankelF b (τ i) (2 * j) (ai i) (-b * ci i) :=
      le_trans (by nlinarith [mul_le_mul_of_nonneg_left hb1 hk0]) h
    nlinarith [mul_le_mul_of_nonneg_left h' hρ0]
  have hsumlow : -(ρ * (3 / b * M) * (a ⬝ᵥ a + c ⬝ᵥ c)) ≤
      ∑ i, ρ * hankelF b (τ i) (2 * j) (ai i) (-b * ci i) := by
    have : a ⬝ᵥ a + c ⬝ᵥ c = ∑ i, (ai i ^ 2 + ci i ^ 2) := by
      rw [na, nc, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [ai, ci]; ring
    rw [this, Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_le_sum fun i _ => hterm i
  have haa : a ⬝ᵥ a ≤ x ⬝ᵥ x := (dot_Ut_le U hUU (J *ᵥ x)).trans (dot_J J hJJ hJT x).le
  have hcc : c ⬝ᵥ c ≤ x ⬝ᵥ x := dot_Ut_le U hUU x
  have hxx : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun i _ => mul_self_nonneg _
  rw [hform]
  have hK : 0 ≤ ρ * (3 / b * M) := by positivity
  have : ρ * (3 / b * M) * (a ⬝ᵥ a + c ⬝ᵥ c) ≤ ρ * (3 / b * M) * (2 * (x ⬝ᵥ x)) :=
    mul_le_mul_of_nonneg_left (by linarith) hK
  have e6 : 6 * ρ / b * ((2 * j + 2 : ℕ) : ℝ) ^ 2 * Real.sqrt b ^ (2 * j) =
      2 * (ρ * (3 / b * M)) := by rw [hM]; ring
  rw [e6]
  nlinarith

end operator

end Walks
end CritFPTAS
