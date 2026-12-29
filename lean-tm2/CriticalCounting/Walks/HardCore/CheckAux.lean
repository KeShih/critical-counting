import CriticalCounting.Walks.HardCore.CheckPoly

/-!
# Walks/HardCore/CheckAux: the algebra behind (3.9)

Paper: *Critical Ising and hard-core counting by compressing walks* (December 2026), §3.2, proof
of (3.9):

> To prove this, multiply (3.8) by `x_i^j/j!` and sum in `j`. The result is `b_{i−1} − C(q_i) b_i`
> for the first `d` rows and `b_d − S(p)` for the last. For `j < J`, `|x|^j/j! ≤ 2 C(x)` by
> comparing each odd term with its two even neighbors. Divide each row by `C(x_i) ≥ 1`.
> Accumulating the errors gives
>   `‖(S(p) − b₀ ∏_i C(q_i)^{-1})/C(p)‖_{2,ω} ≤ 2(d+1) J m_ω`.

This file proves the pointwise part of that sentence and the `L²` tools used to integrate it:

* `Check.sum_tele` — the telescoping identity behind "multiply by `x^j/j!` and sum in `j`";
* `Check.row_sum_lt`, `Check.row_sum_last` — the row sums `b_{i−1} − C(q_i) b_i` and `b_d − S(p)`
  (zero-based: row `i < d` gives `b_i − C(x_i) b_{i+1}`);
* `Check.abs_sub_prod_inv_le` — "divide each row by `C(x_i) ≥ 1`; accumulate";
* `Check.pointwise_G` — the pointwise form
  `|S(p) − b₀ ∏ C(q_i)^{-1}| / C(p) ≤ 2 ∑_{i,j} |E_{i,j}|`;
* `Check.abs_prod_sub_prod_le` — `|∏ a_i − ∏ b_i| ≤ ∑ |a_i − b_i|` for factors in `[−1, 1]`;
* weighted `L²` tools (`Check.l2_add_le`, `Check.l2_sum_le`, `Check.l2_mono`, `Check.l2_const`, …),
  kept in the namespace `Check` so that they do not clash with the same facts in `Hist.lean`.

## Deviations

* Zero-based rows as in `Rows.lean`.
* The pointwise inequality is proved with the paper's constant `2` (from `|x|^j/j! ≤ 2C(x)`);
  `CheckPoly.lean` has the sharper constant `1`, which is not used.
-/

open Finset Real
open scoped Nat

namespace CriticalCounting.Walks.HardCore.Check

open CriticalCounting

/-! ### Weighted `L²` tools -/

section L2

variable {Ω : Type*} [Fintype Ω]

lemma l2_nonneg (ω f : Ω → ℝ) : 0 ≤ l2 ω f := sqrt_nonneg _

lemma l2_sq {ω : Ω → ℝ} (hω : ∀ o, 0 ≤ ω o) (f : Ω → ℝ) :
    l2 ω f ^ 2 = ∑ o, ω o * f o ^ 2 :=
  sq_sqrt (sum_nonneg fun o _ => mul_nonneg (hω o) (sq_nonneg _))

lemma sum_mul_le {ω : Ω → ℝ} (hω : ∀ o, 0 ≤ ω o) (f g : Ω → ℝ) :
    ∑ o, ω o * (f o * g o) ≤ l2 ω f * l2 ω g := by
  have h := Real.sum_mul_le_sqrt_mul_sqrt univ (fun o => √(ω o) * f o) (fun o => √(ω o) * g o)
  simp only [mul_pow, sq_sqrt (hω _)] at h
  refine le_trans (le_of_eq ?_) h
  refine sum_congr rfl fun o _ => ?_
  rw [show √(ω o) * f o * (√(ω o) * g o) = (√(ω o) * √(ω o)) * (f o * g o) by ring,
    mul_self_sqrt (hω o)]

/-- Minkowski. -/
lemma l2_add_le {ω : Ω → ℝ} (hω : ∀ o, 0 ≤ ω o) (f g : Ω → ℝ) :
    l2 ω (fun o => f o + g o) ≤ l2 ω f + l2 ω g := by
  have hcs := sum_mul_le hω f g
  calc l2 ω (fun o => f o + g o) ≤ √((l2 ω f + l2 ω g) ^ 2) := by
        apply sqrt_le_sqrt
        have e : ∑ o, ω o * (f o + g o) ^ 2
            = ∑ o, ω o * f o ^ 2 + 2 * ∑ o, ω o * (f o * g o) + ∑ o, ω o * g o ^ 2 := by
          rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
          exact sum_congr rfl fun o _ => by ring
        rw [e, ← l2_sq hω f, ← l2_sq hω g]
        nlinarith [hcs]
    _ = l2 ω f + l2 ω g := sqrt_sq (add_nonneg (l2_nonneg _ _) (l2_nonneg _ _))

lemma l2_zero (ω : Ω → ℝ) : l2 ω (fun _ => 0) = 0 := by simp [l2]

/-- Minkowski for finite sums. -/
lemma l2_sum_le {ω : Ω → ℝ} (hω : ∀ o, 0 ≤ ω o) {ι : Type*} (s : Finset ι)
    (f : ι → Ω → ℝ) : l2 ω (fun o => ∑ k ∈ s, f k o) ≤ ∑ k ∈ s, l2 ω (f k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [l2_zero]
  | insert a s ha ih =>
    simp only [sum_insert ha]
    exact le_trans (l2_add_le hω (f a) _) (by linarith)

lemma l2_mono {ω : Ω → ℝ} (hω : ∀ o, 0 ≤ ω o) {f g : Ω → ℝ} (h : ∀ o, |f o| ≤ |g o|) :
    l2 ω f ≤ l2 ω g := by
  unfold l2
  apply sqrt_le_sqrt
  refine sum_le_sum fun o _ => mul_le_mul_of_nonneg_left ?_ (hω o)
  rw [← sq_abs (f o), ← sq_abs (g o)]
  exact pow_le_pow_left₀ (abs_nonneg _) (h o) 2

lemma l2_abs (ω f : Ω → ℝ) : l2 ω (fun o => |f o|) = l2 ω f := by
  unfold l2; simp only [sq_abs]

lemma l2_const_mul {ω : Ω → ℝ} (c : ℝ) (f : Ω → ℝ) :
    l2 ω (fun o => c * f o) = |c| * l2 ω f := by
  unfold l2
  rw [← sqrt_sq (abs_nonneg c), ← sqrt_mul (sq_nonneg _), mul_sum]
  congr 1
  refine sum_congr rfl fun o _ => ?_
  rw [sq_abs]; ring

lemma l2_const {ω : Ω → ℝ} (c : ℝ) :
    l2 ω (fun _ => c) = |c| * √(∑ o, ω o) := by
  have h := l2_const_mul c (fun _ => 1) (ω := ω)
  simp only [mul_one] at h
  rw [h]
  unfold l2
  simp

end L2

/-! ### Telescoping the rows -/

/-- Multiply the residuals `u_j − x/(j+1) u_{j+1} − c_j` by `x^j/j!` and sum over `j < n`. -/
lemma sum_tele (x : ℝ) (u c : ℕ → ℝ) (n : ℕ) :
    ∑ j ∈ range n, x ^ j / (j ! : ℝ) * (u j - x / ((j : ℝ) + 1) * u (j + 1) - c j) =
      u 0 - x ^ n / (n ! : ℝ) * u n - ∑ j ∈ range n, x ^ j / (j ! : ℝ) * c j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih, sum_range_succ, Nat.factorial_succ, pow_succ]
    have hf : (0 : ℝ) < (n ! : ℝ) := by positivity
    push_cast
    field_simp
    ring

/-- The even part of the exponential sum up to `2m`: `∑_{j ≤ 2m, j even} x^j/j! = C(x)`. -/
lemma sum_even (m : ℕ) (x : ℝ) :
    ∑ j ∈ range (2 * m + 1), x ^ j / (j ! : ℝ) * (if Even j then 1 else 0) = Cpoly m x := by
  induction m with
  | zero => simp [Cpoly]
  | succ m ih =>
    rw [show 2 * (m + 1) + 1 = 2 * m + 1 + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih,
      Cpoly_succ]
    have h1 : ¬ Even (2 * m + 1) := Nat.not_even_iff_odd.mpr (odd_two_mul_add_one m)
    have h2 : Even (2 * m + 1 + 1) := by rw [Nat.even_add_one]; exact h1
    rw [if_neg h1, if_pos h2, show 2 * m + 1 + 1 = 2 * m + 2 by ring]
    ring

/-- The odd part: `∑_{j ≤ 2m, j odd} x^j/j! + x^{2m+1}/(2m+1)! = S(x)`. -/
lemma sum_odd (m : ℕ) (x : ℝ) :
    ∑ j ∈ range (2 * m + 1), x ^ j / (j ! : ℝ) * (if Even j then 0 else 1) +
      x ^ (2 * m + 1) / ((2 * m + 1)! : ℝ) = Spoly m x := by
  induction m with
  | zero => simp [Spoly]
  | succ m ih =>
    rw [show 2 * (m + 1) + 1 = 2 * m + 1 + 1 + 1 by ring, sum_range_succ, sum_range_succ,
      Spoly_succ, ← ih]
    have h1 : ¬ Even (2 * m + 1) := Nat.not_even_iff_odd.mpr (odd_two_mul_add_one m)
    have h2 : Even (2 * m + 1 + 1) := by rw [Nat.even_add_one]; exact h1
    rw [if_neg h1, if_pos h2, show 2 * m + 1 + 1 + 1 = 2 * m + 3 by ring]
    ring

/-- Row sum for the rows `i < d` (paper's rows `1 ≤ i ≤ d`): `b_i − C(x_i) b_{i+1}`. -/
lemma row_sum_lt {d m : ℕ} (x : Fin (d + 1) → ℝ) (u : Fin (d + 1) → ℕ → ℝ) (b : ℕ → ℝ)
    (i : Fin (d + 1)) (hi : (i : ℕ) < d) (hu0 : u i 0 = b i) (huJ : u i (2 * m + 1) = 0) :
    ∑ j ∈ range (2 * m + 1), x i ^ j / (j ! : ℝ) * rowRes d x u b i j =
      b i - Cpoly m (x i) * b (i + 1) := by
  have e : ∀ j, rowRes d x u b i j =
      u i j - x i / ((j : ℝ) + 1) * u i (j + 1) - b (i + 1) * (if Even j then 1 else 0) := by
    intro j
    unfold rowRes
    rw [if_pos hi]
    split_ifs <;> ring
  simp_rw [e]
  rw [sum_tele, hu0, huJ]
  have : ∑ j ∈ range (2 * m + 1), x i ^ j / (j ! : ℝ) * (b (i + 1) * (if Even j then 1 else 0))
      = b (i + 1) * ∑ j ∈ range (2 * m + 1), x i ^ j / (j ! : ℝ) * (if Even j then 1 else 0) := by
    rw [mul_sum]; exact sum_congr rfl fun j _ => by ring
  rw [this, sum_even]
  ring

/-- Row sum for the last row: `b_d − S(p)`. -/
lemma row_sum_last {d m : ℕ} (x : Fin (d + 1) → ℝ) (u : Fin (d + 1) → ℕ → ℝ) (b : ℕ → ℝ)
    (hu0 : u (Fin.last d) 0 = b d) (huJ : u (Fin.last d) (2 * m + 1) = 1) :
    ∑ j ∈ range (2 * m + 1), x (Fin.last d) ^ j / (j ! : ℝ) * rowRes d x u b (Fin.last d) j =
      b d - Spoly m (x (Fin.last d)) := by
  have e : ∀ j, rowRes d x u b (Fin.last d) j =
      u (Fin.last d) j - x (Fin.last d) / ((j : ℝ) + 1) * u (Fin.last d) (j + 1) -
        (if Even j then 0 else 1) := by
    intro j
    unfold rowRes
    rw [if_neg (by simp)]
  simp_rw [e]
  rw [sum_tele, hu0, huJ, ← sum_odd m (x (Fin.last d))]
  ring

/-- Each row sum is at most `2 C(x_i) ∑_j |E_{i,j}|` in absolute value. -/
lemma abs_row_sum_le {m : ℕ} (x : ℝ) (E : ℕ → ℝ) :
    |∑ j ∈ range (2 * m + 1), x ^ j / (j ! : ℝ) * E j| ≤
      Cpoly m x * (2 * ∑ j ∈ range (2 * m + 1), |E j|) := by
  refine le_trans (abs_sum_le_sum_abs _ _) ?_
  rw [mul_sum, mul_sum]
  refine sum_le_sum fun j hj => ?_
  have hj' : j ≤ 2 * m := Nat.lt_succ_iff.mp (mem_range.mp hj)
  rw [abs_mul, abs_div, abs_pow, Nat.abs_cast]
  have := pow_div_factorial_le_two_Cpoly hj' x
  have h0 : 0 ≤ |E j| := abs_nonneg _
  nlinarith

/-! ### Accumulating the rows -/

/-- "Divide each row by `C(x_i) ≥ 1`" and accumulate: if `|b_k − c_k b_{k+1}| ≤ c_k r_k` with
`c_k ≥ 1` then `|b_n − b_0 ∏_{k<n} c_k^{-1}| ≤ ∑_{k<n} r_k`. -/
lemma abs_sub_prod_inv_le (b c r : ℕ → ℝ) (hc : ∀ k, 1 ≤ c k) (n : ℕ)
    (hrec : ∀ k < n, |b k - c k * b (k + 1)| ≤ c k * r k) :
    |b n - b 0 * ∏ k ∈ range n, (c k)⁻¹| ≤ ∑ k ∈ range n, r k := by
  induction n with
  | zero => simp
  | succ n ih =>
    have ih' := ih fun k hk => hrec k (by omega)
    have hn := hrec n (by omega)
    have hcn : 0 < c n := lt_of_lt_of_le one_pos (hc n)
    rw [prod_range_succ, sum_range_succ]
    have e : b (n + 1) - b 0 * ((∏ k ∈ range n, (c k)⁻¹) * (c n)⁻¹) =
        ((b n - b 0 * ∏ k ∈ range n, (c k)⁻¹) - (b n - c n * b (n + 1))) / c n := by
      field_simp; ring
    rw [e, abs_div, abs_of_pos hcn, div_le_iff₀ hcn]
    have h1 := abs_sub (b n - b 0 * ∏ k ∈ range n, (c k)⁻¹) (b n - c n * b (n + 1))
    have h2 : |b n - b 0 * ∏ k ∈ range n, (c k)⁻¹| ≤ (∑ k ∈ range n, r k) * c n := by
      have : 0 ≤ ∑ k ∈ range n, r k := le_trans (abs_nonneg _) ih'
      nlinarith [hc n]
    nlinarith

/-- `|∏ a_i − ∏ b_i| ≤ ∑ |a_i − b_i|` when all factors lie in `[−1, 1]`. -/
lemma abs_prod_sub_prod_le {ι : Type*} (s : Finset ι) (a b : ι → ℝ)
    (ha : ∀ i ∈ s, |a i| ≤ 1) (hb : ∀ i ∈ s, |b i| ≤ 1) :
    |∏ i ∈ s, a i - ∏ i ∈ s, b i| ≤ ∑ i ∈ s, |a i - b i| := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [prod_insert hj, prod_insert hj, sum_insert hj]
    have ih' := ih (fun i hi => ha i (mem_insert_of_mem hi)) (fun i hi => hb i (mem_insert_of_mem hi))
    have haj := ha j (mem_insert_self j s)
    have hbs : |∏ i ∈ s, b i| ≤ 1 := by
      rw [abs_prod]
      exact prod_le_one₀ (fun i _ => abs_nonneg _) (fun i hi => hb i (mem_insert_of_mem hi))
    have e : a j * ∏ i ∈ s, a i - b j * ∏ i ∈ s, b i =
        a j * (∏ i ∈ s, a i - ∏ i ∈ s, b i) + (a j - b j) * ∏ i ∈ s, b i := by ring
    rw [e]
    refine le_trans (abs_add_le _ _) ?_
    rw [abs_mul, abs_mul]
    have h1 : |a j| * |∏ i ∈ s, a i - ∏ i ∈ s, b i| ≤ |∏ i ∈ s, a i - ∏ i ∈ s, b i| :=
      mul_le_of_le_one_left (abs_nonneg _) haj
    have h2 : |a j - b j| * |∏ i ∈ s, b i| ≤ |a j - b j| :=
      mul_le_of_le_one_right (abs_nonneg _) hbs
    linarith

/-- **Pointwise accumulation.** With `u_{i,0} = b_i` and `u_{i,J} = 1_{i = last}`,
`|S(p) − b₀ ∏_{i<d} C(x_i)^{-1}| / C(p) ≤ 2 ∑_{i ≤ d} ∑_{j < J} |E_{i,j}|`. -/
theorem pointwise_G {d m : ℕ} (x : Fin (d + 1) → ℝ) (u : Fin (d + 1) → ℕ → ℝ) (b : ℕ → ℝ)
    (hu0 : ∀ i, u i 0 = b i) (huJ : ∀ i, u i (2 * m + 1) = if i = Fin.last d then 1 else 0) :
    |Spoly m (x (Fin.last d)) - b 0 * ∏ i : Fin d, (Cpoly m (x i.castSucc))⁻¹| /
        Cpoly m (x (Fin.last d)) ≤
      2 * ∑ i : Fin (d + 1), ∑ j ∈ range (2 * m + 1), |rowRes d x u b i j| := by
  -- extend `x` to `ℕ`
  set xx : ℕ → ℝ := fun k => if h : k < d + 1 then x ⟨k, h⟩ else 0 with hxx
  set R : Fin (d + 1) → ℝ := fun i => ∑ j ∈ range (2 * m + 1), |rowRes d x u b i j| with hR
  set rr : ℕ → ℝ := fun k => if h : k < d + 1 then 2 * R ⟨k, h⟩ else 0 with hrr
  have hR0 : ∀ i, 0 ≤ R i := fun i => sum_nonneg fun j _ => abs_nonneg _
  have hc : ∀ k, 1 ≤ Cpoly m (xx k) := fun k => one_le_Cpoly m _
  -- the rows `k < d`
  have hrec : ∀ k < d, |b k - Cpoly m (xx k) * b (k + 1)| ≤ Cpoly m (xx k) * rr k := by
    intro k hk
    have hk1 : k < d + 1 := by omega
    have hxk : xx k = x ⟨k, hk1⟩ := by rw [hxx]; exact dif_pos hk1
    have hrk : rr k = 2 * R ⟨k, hk1⟩ := by rw [hrr]; exact dif_pos hk1
    have hne : (⟨k, hk1⟩ : Fin (d + 1)) ≠ Fin.last d := by
      intro h; rw [Fin.ext_iff] at h; simp at h; omega
    have hJ : u ⟨k, hk1⟩ (2 * m + 1) = 0 := by rw [huJ, if_neg hne]
    have hs := row_sum_lt (m := m) x u b ⟨k, hk1⟩ hk (hu0 _) hJ
    have hb := abs_row_sum_le (m := m) (x ⟨k, hk1⟩) (fun j => rowRes d x u b ⟨k, hk1⟩ j)
    rw [hs] at hb
    rw [hxk, hrk]
    simpa [hR] using hb
  have hacc := abs_sub_prod_inv_le b (fun k => Cpoly m (xx k)) rr hc d hrec
  have hprod : ∏ k ∈ range d, (Cpoly m (xx k))⁻¹ = ∏ i : Fin d, (Cpoly m (x i.castSucc))⁻¹ := by
    rw [← Fin.prod_univ_eq_prod_range (fun k => (Cpoly m (xx k))⁻¹) d]
    refine prod_congr rfl fun i _ => ?_
    have : (i : ℕ) < d + 1 := by omega
    simp only [hxx, dif_pos this]
    rfl
  rw [hprod] at hacc
  -- the last row
  have hlast := row_sum_last (m := m) x u b (by rw [hu0]; rfl) (by rw [huJ, if_pos rfl])
  have hbl := abs_row_sum_le (m := m) (x (Fin.last d)) (fun j => rowRes d x u b (Fin.last d) j)
  rw [hlast] at hbl
  -- combine
  have hCp := one_le_Cpoly m (x (Fin.last d))
  have hCp0 : 0 < Cpoly m (x (Fin.last d)) := by linarith
  rw [div_le_iff₀ hCp0]
  have hsum_rr : ∑ k ∈ range d, rr k ≤ 2 * ∑ i : Fin (d + 1), R i - 2 * R (Fin.last d) := by
    rw [Fin.sum_univ_castSucc]
    have : ∑ k ∈ range d, rr k = ∑ i : Fin d, 2 * R i.castSucc := by
      rw [← Fin.sum_univ_eq_sum_range rr d]
      refine sum_congr rfl fun i _ => ?_
      have : (i : ℕ) < d + 1 := by omega
      simp only [hrr, dif_pos this]
      rfl
    rw [this, ← mul_sum]
    linarith
  have hlast_le : |b d - Spoly m (x (Fin.last d))| ≤
      Cpoly m (x (Fin.last d)) * (2 * R (Fin.last d)) := by simpa [hR] using hbl
  have htri : |Spoly m (x (Fin.last d)) - b 0 * ∏ i : Fin d, (Cpoly m (x i.castSucc))⁻¹| ≤
      |b d - Spoly m (x (Fin.last d))| + |b d - b 0 * ∏ i : Fin d, (Cpoly m (x i.castSucc))⁻¹| := by
    have := abs_sub_le (Spoly m (x (Fin.last d))) (b d)
      (b 0 * ∏ i : Fin d, (Cpoly m (x i.castSucc))⁻¹)
    rw [abs_sub_comm (Spoly m (x (Fin.last d))) (b d)] at this
    exact this
  have hRl := hR0 (Fin.last d)
  have hsum0 : 0 ≤ ∑ k ∈ range d, rr k := le_trans (abs_nonneg _) hacc
  have hRsum : ∑ i : Fin (d + 1), R i = ∑ i : Fin (d + 1), ∑ j ∈ range (2 * m + 1),
      |rowRes d x u b i j| := rfl
  rw [← hRsum]
  nlinarith

end CriticalCounting.Walks.HardCore.Check
