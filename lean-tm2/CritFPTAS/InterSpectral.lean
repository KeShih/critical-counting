import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# The spectral estimate (10) of `intersection.md` §4, with an explicit constant

`intersection.md` §4 bounds `‖M C M‖ ≤ ρ_d < 1` for the "segment" kernel
`C_{iα,jβ} = ½ d^{-|i-j|} 1_{i ≠ j}` on the external ports `(i, α)` (`α < d - 1`) of the internal
vertices of `P`, and any nonnegative `M` whose row and column sums satisfy `a_i + b_i ≤ 1` (the
forward or backward parts `R_±` of the excursion kernel). The note argues by compactness; here the
argument is made quantitative:

* `ip_C_lower`: `⟨y, C y⟩ ≥ -β ‖y‖²`, `β = (d-1)/(d+1)` (the Toeplitz kernel `d^{-|i-j|}` is
  `≥ (d-1)/(d+1)` as a quadratic form, `toeplitz_lower`, by an AR(1) induction; then port sums);
* `ip_C_upper`, `norm_C_le` (Schur test: row sums `≤ 1`);
* `key_op`: for symmetric `C` with spectrum in `[-β, 1]` (as quadratic forms),
  `‖C u‖² ≤ (1-β) ⟨u, C u⟩ + β ‖u‖²`, i.e. `(I - C)(C + β) ≥ 0`, proved with the Cauchy–Schwarz
  inequality of the positive semidefinite form `I - C`;
* `mcm_bound`: `(3 + β) ⟨z, M C M x⟩² ≤ 2 (1 + β) ‖z‖² ‖x‖²`;
* `spectral_estimate`: for the segment kernel, `(2d+1) ⟨z, M C M x⟩² ≤ 2d ‖z‖² ‖x‖²`, i.e.
  `ρ_d = (2d/(2d+1))^{1/2}`;
* `sign_changes_le` (last paragraph of §4): for distinct positions, the direction changes of
  successive comparisons are at most twice the number of steps of size `> 1`.

Not yet used: `few_changes` still needs the factorization of the walk mass into the kernels
`C R_±` and the sum over sign sequences.
-/

namespace CritFPTAS.InterSpectral

open Finset

variable {ι : Type*} [Fintype ι]

/-- The standard inner product. -/
def ip (x y : ι → ℝ) : ℝ := ∑ i, x i * y i

/-- `A x`. -/
def app (A : ι → ι → ℝ) (x : ι → ℝ) : ι → ℝ := fun i => ∑ j, A i j * x j

theorem ip_comm (x y : ι → ℝ) : ip x y = ip y x := by
  unfold ip; exact sum_congr rfl fun i _ => mul_comm _ _

theorem ip_self_nonneg (x : ι → ℝ) : 0 ≤ ip x x := sum_nonneg fun i _ => mul_self_nonneg _

theorem ip_app_symm (A : ι → ι → ℝ) (hA : ∀ i j, A i j = A j i) (x y : ι → ℝ) :
    ip x (app A y) = ip (app A x) y := by
  unfold ip app
  simp_rw [mul_sum, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [hA i j]; ring

/-- Weighted Cauchy–Schwarz: if `w_j² ≤ q_j r_j` with `q, r ≥ 0`, then
`(Σ w)² ≤ (Σ q)(Σ r)`. -/
theorem sq_sum_le_of_sq_le {κ : Type*} (s : Finset κ) (w q r : κ → ℝ) (hq : ∀ j, 0 ≤ q j)
    (hr : ∀ j, 0 ≤ r j) (h : ∀ j, w j ^ 2 ≤ q j * r j) :
    (∑ j ∈ s, w j) ^ 2 ≤ (∑ j ∈ s, q j) * ∑ j ∈ s, r j := by
  have hpt : ∀ j (t : ℝ), 0 ≤ q j * (t * t) + 2 * w j * t + r j := by
    intro j t
    rcases (hq j).eq_or_lt with h0 | h0
    · have : w j = 0 := by
        have := h j; rw [← h0, zero_mul] at this
        exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 (le_antisymm this (sq_nonneg _))
      rw [← h0, this]; simp [hr j]
    · have : 0 ≤ q j * (q j * (t * t) + 2 * w j * t + r j) := by
        nlinarith [sq_nonneg (q j * t + w j), h j]
      exact (mul_nonneg_iff_of_pos_left h0).1 this
  have hd := discrim_le_zero (a := ∑ j ∈ s, q j) (b := 2 * ∑ j ∈ s, w j) (c := ∑ j ∈ s, r j)
    (fun t => by
      have := sum_nonneg (s := s) fun j _ => hpt j t
      rw [sum_add_distrib, sum_add_distrib, ← sum_mul, ← sum_mul, ← mul_sum] at this
      linarith)
  unfold discrim at hd
  nlinarith

/-- **Schur test**: for a symmetric nonnegative kernel with row sums at most one,
`2 |⟨x, A y⟩| ≤ ‖x‖² + ‖y‖²`. -/
theorem schur (A : ι → ι → ℝ) (h0 : ∀ i j, 0 ≤ A i j) (hA : ∀ i j, A i j = A j i)
    (hrow : ∀ i, ∑ j, A i j ≤ 1) (x y : ι → ℝ) :
    2 * |ip x (app A y)| ≤ ip x x + ip y y := by
  unfold ip app
  simp_rw [mul_sum]
  have hpt : ∀ i j, 2 * |x i * (A i j * y j)| ≤ A i j * (x i * x i) + A i j * (y j * y j) := by
    intro i j
    have h1 : 2 * |x i * y j| ≤ x i * x i + y j * y j := by
      rw [abs_mul]
      nlinarith [sq_nonneg (|x i| - |y j|), abs_mul_abs_self (x i), abs_mul_abs_self (y j)]
    rw [show x i * (A i j * y j) = A i j * (x i * y j) by ring, abs_mul, abs_of_nonneg (h0 i j)]
    nlinarith [h0 i j]
  have e1 : ∑ i, ∑ j, (A i j * (x i * x i) + A i j * (y j * y j)) =
      ∑ i, (∑ j, A i j) * (x i * x i) + ∑ j, (∑ i, A j i) * (y j * y j) := by
    simp only [sum_add_distrib]
    congr 1
    · exact sum_congr rfl fun i _ => (sum_mul _ _ _).symm
    · rw [sum_comm]
      refine sum_congr rfl fun j _ => ?_
      rw [sum_mul]
      exact sum_congr rfl fun i _ => by rw [hA]
  calc 2 * |∑ i, ∑ j, x i * (A i j * y j)| ≤ 2 * ∑ i, ∑ j, |x i * (A i j * y j)| := by
        gcongr
        exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => abs_sum_le_sum_abs _ _)
    _ = ∑ i, ∑ j, 2 * |x i * (A i j * y j)| := by rw [mul_sum]; simp_rw [mul_sum]
    _ ≤ ∑ i, ∑ j, (A i j * (x i * x i) + A i j * (y j * y j)) :=
        sum_le_sum fun i _ => sum_le_sum fun j _ => hpt i j
    _ = ∑ i, (∑ j, A i j) * (x i * x i) + ∑ j, (∑ i, A j i) * (y j * y j) := e1
    _ ≤ ∑ i, x i * x i + ∑ j, y j * y j := by
        apply add_le_add
        · exact sum_le_sum fun i _ => mul_le_of_le_one_left (mul_self_nonneg _) (hrow i)
        · exact sum_le_sum fun j _ => mul_le_of_le_one_left (mul_self_nonneg _) (hrow j)

theorem ip_lin_left (v w y : ι → ℝ) (t : ℝ) :
    ip (fun i => v i + t * w i) y = ip v y + t * ip w y := by
  unfold ip; rw [mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun i _ => by ring

theorem ip_lin_right (y v w : ι → ℝ) (t : ℝ) :
    ip y (fun i => v i + t * w i) = ip y v + t * ip y w := by
  rw [ip_comm, ip_lin_left, ip_comm v, ip_comm w]

theorem app_lin (A : ι → ι → ℝ) (v w : ι → ℝ) (t : ℝ) :
    app A (fun i => v i + t * w i) = fun i => app A v i + t * app A w i := by
  funext i; unfold app; rw [mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun j _ => by ring

/-- **The operator inequality** `(I - C)(C + β) ≥ 0` for a symmetric `C` with `-β ≤ C ≤ I` as
quadratic forms: `‖C u‖² ≤ (1 - β) ⟨u, C u⟩ + β ‖u‖²`. -/
theorem key_op (C : ι → ι → ℝ) (hC : ∀ i j, C i j = C j i) (β : ℝ) (hβ : 0 ≤ β)
    (hup : ∀ v, ip v (app C v) ≤ ip v v) (hlo : ∀ v, -β * ip v v ≤ ip v (app C v))
    (u : ι → ℝ) :
    ip (app C u) (app C u) ≤ (1 - β) * ip u (app C u) + β * ip u u := by
  -- the positive semidefinite form `b(v, w) = ⟨v, (I - C) w⟩`
  set bf : (ι → ℝ) → (ι → ℝ) → ℝ := fun v w => ip v w - ip v (app C w) with hbf
  have hsym : ∀ v w, bf w v = bf v w := by
    intro v w
    simp only [hbf]
    rw [ip_comm w v, ip_app_symm C hC w v, ip_comm (app C w) v]
  have hpsd : ∀ v, 0 ≤ bf v v := fun v => by simp only [hbf]; linarith [hup v]
  have hexp : ∀ (v w : ι → ℝ) (t : ℝ), bf (fun i => v i + t * w i) (fun i => v i + t * w i) =
      bf v v + 2 * t * bf v w + t * t * bf w w := by
    intro v w t
    have h1 := hsym v w
    simp only [hbf] at h1 ⊢
    rw [app_lin, ip_lin_left, ip_lin_right, ip_lin_right, ip_lin_left, ip_lin_right,
      ip_lin_right]
    linear_combination t * h1
  have hcs : ∀ v w, bf v w ^ 2 ≤ bf v v * bf w w := by
    intro v w
    have hd := discrim_le_zero (a := bf w w) (b := 2 * bf v w) (c := bf v v) (fun t => by
      have := hpsd (fun i => v i + t * w i)
      rw [hexp] at this
      linarith)
    unfold discrim at hd
    nlinarith
  set w : ι → ℝ := fun i => u i + (-1) * app C u i with hw
  have e1 : ip w w = ip u w + (-1) * ip (app C u) w := ip_lin_left u (app C u) w (-1)
  have e2 : ip u (app C w) = ip (app C u) w := ip_app_symm C hC u w
  have e3 : ip u w = ip u u + (-1) * ip u (app C u) := ip_lin_right u u (app C u) (-1)
  have e4 : ip (app C u) w = ip (app C u) u + (-1) * ip (app C u) (app C u) :=
    ip_lin_right (app C u) u (app C u) (-1)
  have e5 : ip (app C u) u = ip u (app C u) := ip_comm _ _
  have hww : ip w w = bf u w := by
    simp only [hbf]; linarith
  have hbww : bf w w ≤ (1 + β) * ip w w := by
    simp only [hbf]; linarith [hlo w]
  have hw0 : 0 ≤ ip w w := ip_self_nonneg w
  have hbuu := hpsd u
  have hmain : ip w w ≤ (1 + β) * bf u u := by
    have h1 := hcs u w
    rw [← hww] at h1
    rcases hw0.eq_or_lt with h0 | h0
    · rw [← h0]; positivity
    · have h2 : ip w w ^ 2 ≤ bf u u * ((1 + β) * ip w w) :=
        h1.trans (mul_le_mul_of_nonneg_left hbww hbuu)
      nlinarith
  have hwexp : ip w w = ip u u - 2 * ip u (app C u) + ip (app C u) (app C u) := by
    linarith
  simp only [hbf] at hmain
  nlinarith

/-- **The two-sided bound** (`intersection.md` (10), first and second inequality, made
quantitative): if `C` is symmetric with `‖C u‖² ≤ (1-β) ⟨u, Cu⟩ + β ‖u‖²` (`0 ≤ β < 1`) and
`M ≥ 0` has row sums `a_i` and column sums `b_i` with `a_i + b_i ≤ 1`, then
`(3 + β) ⟨z, M C M x⟩² ≤ 2 (1 + β) ‖z‖² ‖x‖²`. -/
theorem mcm_bound (C M : ι → ι → ℝ) (β : ℝ) (hβ0 : 0 ≤ β)
    (hβ1 : β < 1)
    (hkey : ∀ u, ip (app C u) (app C u) ≤ (1 - β) * ip u (app C u) + β * ip u u)
    (hM0 : ∀ i j, 0 ≤ M i j) (hab : ∀ i, ∑ j, M i j + ∑ j, M j i ≤ 1) (x z : ι → ℝ) :
    (3 + β) * (ip z (app M (app C (app M x)))) ^ 2 ≤ 2 * (1 + β) * ip z z * ip x x := by
  set a : ι → ℝ := fun i => ∑ j, M i j with ha
  set b : ι → ℝ := fun j => ∑ i, M i j with hb
  have ha0 : ∀ i, 0 ≤ a i := fun i => sum_nonneg fun j _ => hM0 i j
  have hb0 : ∀ i, 0 ≤ b i := fun i => sum_nonneg fun j _ => hM0 j i
  have hab' : ∀ i, a i + b i ≤ 1 := hab
  have ha1 : ∀ i, a i ≤ 1 := fun i => by linarith [hab' i, hb0 i]
  have hb1 : ∀ i, b i ≤ 1 := fun i => by linarith [hab' i, ha0 i]
  set u := app M x with hu
  set v := app C u with hv
  set wv : ι → ℝ := fun j => ∑ i, M i j * z i with hwv
  set p : ι → ℝ := fun i => ∑ j, M i j * x j ^ 2 with hp
  set q : ι → ℝ := fun j => ∑ i, M i j * z i ^ 2 with hq
  have hp0 : ∀ i, 0 ≤ p i := fun i => sum_nonneg fun j _ => mul_nonneg (hM0 i j) (sq_nonneg _)
  have hq0 : ∀ j, 0 ≤ q j := fun j => sum_nonneg fun i _ => mul_nonneg (hM0 i j) (sq_nonneg _)
  -- `⟨z, M v⟩ = ⟨Mᵀ z, v⟩`
  have E1 : ip z (app M v) = ∑ j, wv j * v j := by
    unfold ip app
    simp only [hwv, mul_sum, sum_mul]
    rw [sum_comm]
    exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by ring
  -- Cauchy–Schwarz with the row and column sums
  have hu2 : ∀ i, u i ^ 2 ≤ a i * p i := fun i =>
    sq_sum_le_of_sq_le univ (fun j => M i j * x j) (fun j => M i j) (fun j => M i j * x j ^ 2)
      (fun j => hM0 i j) (fun j => mul_nonneg (hM0 i j) (sq_nonneg _))
      (fun j => le_of_eq (by ring))
  have hw2 : ∀ j, wv j ^ 2 ≤ b j * q j := fun j =>
    sq_sum_le_of_sq_le univ (fun i => M i j * z i) (fun i => M i j) (fun i => M i j * z i ^ 2)
      (fun i => hM0 i j) (fun i => mul_nonneg (hM0 i j) (sq_nonneg _))
      (fun i => le_of_eq (by ring))
  set X := ∑ i, p i with hX
  have hXb : X = ∑ j, b j * x j ^ 2 := by
    rw [hX]; simp only [hp, hb, sum_mul]; rw [sum_comm]
  have hXx : X ≤ ip x x := by
    rw [hXb]; unfold ip
    exact sum_le_sum fun j _ => by
      rw [← sq]; exact mul_le_of_le_one_left (sq_nonneg _) (hb1 j)
  have hQz : ∑ j, q j ≤ ip z z := by
    have : ∑ j, q j = ∑ i, a i * z i ^ 2 := by
      simp only [hq, ha, sum_mul]; rw [sum_comm]
    rw [this]; unfold ip
    exact sum_le_sum fun i _ => by
      rw [← sq]; exact mul_le_of_le_one_left (sq_nonneg _) (ha1 i)
  set Nb := ∑ j, b j * v j ^ 2 with hNb
  have E2 : (∑ j, wv j * v j) ^ 2 ≤ (∑ j, q j) * Nb :=
    sq_sum_le_of_sq_le univ (fun j => wv j * v j) q (fun j => b j * v j ^ 2) hq0
      (fun j => mul_nonneg (hb0 j) (sq_nonneg _))
      (fun j => by
        rw [mul_pow]
        calc wv j ^ 2 * v j ^ 2 ≤ b j * q j * v j ^ 2 :=
              mul_le_mul_of_nonneg_right (hw2 j) (sq_nonneg _)
          _ = q j * (b j * v j ^ 2) := by ring)
  -- the key estimate `(3 + β) Nb ≤ 2 (1 + β) X`
  set Y := ∑ i, a i * p i with hY
  have hUY : ip u u ≤ Y := by
    unfold ip; exact sum_le_sum fun i _ => by rw [← sq]; exact hu2 i
  have hYX : Y ≤ X := sum_le_sum fun i _ => mul_le_of_le_one_left (hp0 i) (ha1 i)
  have hNv : Nb ≤ ip v v := by
    unfold ip; exact sum_le_sum fun j _ => by
      rw [← sq]; exact mul_le_of_le_one_left (sq_nonneg _) (hb1 j)
  -- `e = v - u`
  have hE : (1 - β) * ∑ j, (v j - u j) ^ 2 ≤ (1 + β) * (ip u u - ip v v) := by
    have h1 := hkey u
    have hexp : ∑ j, (v j - u j) ^ 2 = ip v v - 2 * ip u v + ip u u := by
      unfold ip
      rw [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun j _ => by ring
    rw [hexp]
    nlinarith
  have hN2 : Nb ≤ 2 * (X - Y) + 2 * ∑ j, (v j - u j) ^ 2 := by
    have hpt : ∀ j, b j * v j ^ 2 ≤ 2 * ((1 - a j) * p j) + 2 * (v j - u j) ^ 2 := by
      intro j
      have h1 : b j * v j ^ 2 ≤ 2 * (b j * u j ^ 2) + 2 * (b j * (v j - u j) ^ 2) := by
        nlinarith [mul_nonneg (hb0 j) (sq_nonneg (v j - 2 * u j))]
      have h2 : b j * u j ^ 2 ≤ (1 - a j) * p j := by
        calc b j * u j ^ 2 ≤ b j * (a j * p j) := mul_le_mul_of_nonneg_left (hu2 j) (hb0 j)
          _ ≤ (1 - a j) * p j := by
              have : b j * a j ≤ 1 - a j := by nlinarith [hab' j, ha1 j, ha0 j, hb0 j]
              nlinarith [hp0 j]
      have h3 : b j * (v j - u j) ^ 2 ≤ (v j - u j) ^ 2 :=
        mul_le_of_le_one_left (sq_nonneg _) (hb1 j)
      linarith
    calc Nb ≤ ∑ j, (2 * ((1 - a j) * p j) + 2 * (v j - u j) ^ 2) := sum_le_sum fun j _ => hpt j
      _ = 2 * (X - Y) + 2 * ∑ j, (v j - u j) ^ 2 := by
          rw [sum_add_distrib, ← mul_sum, ← mul_sum]
          congr 2
          rw [hX, hY, ← sum_sub_distrib]
          · exact sum_congr rfl fun j _ => by ring
  have hkeyN : (3 + β) * Nb ≤ 2 * (1 + β) * X := by
    have hu0 : 0 ≤ ip u u := ip_self_nonneg u
    nlinarith
  -- conclusion
  have hQ0 : 0 ≤ ∑ j, q j := sum_nonneg fun j _ => hq0 j
  have hN0 : 0 ≤ Nb := sum_nonneg fun j _ => mul_nonneg (hb0 j) (sq_nonneg _)
  rw [E1]
  calc (3 + β) * (∑ j, wv j * v j) ^ 2 ≤ (3 + β) * ((∑ j, q j) * Nb) :=
        mul_le_mul_of_nonneg_left E2 (by linarith)
    _ = (∑ j, q j) * ((3 + β) * Nb) := by ring
    _ ≤ (∑ j, q j) * (2 * (1 + β) * X) := mul_le_mul_of_nonneg_left hkeyN hQ0
    _ ≤ ip z z * (2 * (1 + β) * ip x x) := by
        have hX0 : 0 ≤ X := sum_nonneg fun i _ => hp0 i
        apply mul_le_mul hQz _ (by positivity) (ip_self_nonneg z)
        exact mul_le_mul_of_nonneg_left hXx (by positivity)
    _ = 2 * (1 + β) * ip z z * ip x x := by ring

/-! ## The segment kernel -/

/-- Distance of positions. -/
def pdist (i j : ℕ) : ℕ := if j ≤ i then i - j else j - i

theorem pdist_comm (i j : ℕ) : pdist i j = pdist j i := by unfold pdist; split_ifs <;> omega

/-- Geometric bound for any finite set of exponents. -/
theorem sum_pow_le_geom (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) (T : Finset ℕ) :
    ∑ t ∈ T, r ^ t ≤ 1 / (1 - r) := by
  obtain ⟨N, hN⟩ : ∃ N, T ⊆ range N := ⟨T.sup id + 1, fun t ht => by
    rw [mem_range]; exact Nat.lt_succ_of_le (le_sup (f := id) ht)⟩
  calc ∑ t ∈ T, r ^ t ≤ ∑ t ∈ range N, r ^ t :=
        sum_le_sum_of_subset_of_nonneg hN (fun _ _ _ => pow_nonneg hr0 _)
    _ ≤ 1 / (1 - r) := by
        rw [le_div_iff₀ (by linarith)]
        have := geom_sum_mul r N
        have hp : 0 ≤ r ^ N := pow_nonneg hr0 _
        nlinarith

/-- For a fixed position, the other positions on one side contribute at most `r/(1-r)`. -/
theorem sum_side_le (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) (m i : ℕ) (side : ℕ → Prop)
    [DecidablePred side] (hinj : ∀ j j', side j → side j' → j ≠ i → j' ≠ i →
      pdist i j = pdist i j' → j = j') :
    ∑ j ∈ (range m).filter (fun j => j ≠ i ∧ side j), r ^ pdist i j ≤ r / (1 - r) := by
  set S := (range m).filter (fun j => j ≠ i ∧ side j)
  have h1 : ∀ j ∈ S, r ^ pdist i j = r * r ^ (pdist i j - 1) := by
    intro j hj
    have hji := (mem_filter.1 hj).2.1
    have : 1 ≤ pdist i j := by unfold pdist; split_ifs <;> omega
    rw [← pow_succ']; congr 1; omega
  rw [sum_congr rfl h1, ← mul_sum]
  have hinj' : Set.InjOn (fun j => pdist i j - 1) S := by
    intro j hj j' hj' he
    obtain ⟨-, h1, h2⟩ := mem_filter.1 hj
    obtain ⟨-, h1', h2'⟩ := mem_filter.1 hj'
    have a1 : 1 ≤ pdist i j := by unfold pdist; split_ifs <;> omega
    have a2 : 1 ≤ pdist i j' := by unfold pdist; split_ifs <;> omega
    exact hinj j j' h2 h2' h1 h1' (by simp only at he; omega)
  rw [← sum_image hinj']
  have := sum_pow_le_geom r hr0 hr1 (S.image (fun j => pdist i j - 1))
  calc r * ∑ t ∈ S.image (fun j => pdist i j - 1), r ^ t ≤ r * (1 / (1 - r)) :=
        mul_le_mul_of_nonneg_left this hr0
    _ = r / (1 - r) := by ring

theorem sum_off_le (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) (m i : ℕ) :
    ∑ j ∈ (range m).filter (fun j => j ≠ i), r ^ pdist i j ≤ 2 * r / (1 - r) := by
  have hsplit : ∑ j ∈ (range m).filter (fun j => j ≠ i), r ^ pdist i j =
      ∑ j ∈ (range m).filter (fun j => j ≠ i ∧ j < i), r ^ pdist i j +
        ∑ j ∈ (range m).filter (fun j => j ≠ i ∧ ¬ j < i), r ^ pdist i j := by
    rw [← sum_filter_add_sum_filter_not ((range m).filter (fun j => j ≠ i)) (fun j => j < i),
      filter_filter, filter_filter]
  rw [hsplit]
  have h1 := sum_side_le r hr0 hr1 m i (fun j => j < i) (fun j j' _ _ _ _ he => by
    unfold pdist at he; split_ifs at he <;> omega)
  have h2 := sum_side_le r hr0 hr1 m i (fun j => ¬ j < i) (fun j j' _ _ _ _ he => by
    unfold pdist at he; split_ifs at he <;> omega)
  have : r / (1 - r) + r / (1 - r) = 2 * r / (1 - r) := by ring
  linarith

/-- **Lower bound for the Toeplitz form** `Σ r^{|i-j|} U_i U_j` (an AR(1) induction):
`≥ (1-r)/(1+r) ‖U‖² + r (Σ_j r^j U_j)²`. -/
theorem toeplitz_lower (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∀ (m : ℕ) (U : Fin m → ℝ),
      (1 - r) / (1 + r) * ∑ i : Fin m, U i ^ 2 + r * (∑ j : Fin m, r ^ (j : ℕ) * U j) ^ 2 ≤
        ∑ i : Fin m, ∑ j : Fin m, r ^ pdist i j * (U i * U j) := by
  intro m
  induction m with
  | zero => intro U; simp
  | succ m ih =>
    intro U
    set V : Fin m → ℝ := fun i => U i.succ with hV
    set Z := ∑ j : Fin m, r ^ (j : ℕ) * V j with hZ
    have hT : ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), r ^ pdist i j * (U i * U j) =
        U 0 ^ 2 + 2 * r * U 0 * Z + ∑ i : Fin m, ∑ j : Fin m, r ^ pdist i j * (V i * V j) := by
      rw [Fin.sum_univ_succ]
      simp_rw [Fin.sum_univ_succ (f := fun j : Fin (m + 1) => r ^ pdist _ j * (U _ * U j))]
      have p1 : ∀ j : Fin m, pdist ((0 : Fin (m + 1)) : ℕ) (j.succ : ℕ) = (j : ℕ) + 1 := by
        intro j; simp [pdist]
      have p2 : ∀ i : Fin m, pdist (i.succ : ℕ) ((0 : Fin (m + 1)) : ℕ) = (i : ℕ) + 1 := by
        intro i; simp [pdist]
      have p3 : ∀ i j : Fin m, pdist (i.succ : ℕ) (j.succ : ℕ) = pdist i j := by
        intro i j; simp only [Fin.val_succ]; unfold pdist; split_ifs <;> omega
      have p0 : pdist ((0 : Fin (m + 1)) : ℕ) ((0 : Fin (m + 1)) : ℕ) = 0 := by simp [pdist]
      simp only [p0, p1, p2, p3, pow_zero, one_mul, sum_add_distrib]
      rw [hZ, mul_sum]
      have e1 : ∑ i : Fin m, r ^ ((i : ℕ) + 1) * (U i.succ * U 0) =
          ∑ i : Fin m, r * U 0 * (r ^ (i : ℕ) * V i) := by
        refine sum_congr rfl fun i _ => ?_; rw [hV, pow_succ]; ring
      have e2 : ∑ j : Fin m, r ^ ((j : ℕ) + 1) * (U 0 * U j.succ) =
          ∑ j : Fin m, r * U 0 * (r ^ (j : ℕ) * V j) := by
        refine sum_congr rfl fun j _ => ?_; rw [hV, pow_succ]; ring
      have e4 : ∑ i : Fin m, 2 * r * U 0 * (r ^ (i : ℕ) * V i) =
          ∑ i : Fin m, r * U 0 * (r ^ (i : ℕ) * V i) + ∑ i : Fin m, r * U 0 * (r ^ (i : ℕ) * V i) := by
        rw [← sum_add_distrib]; exact sum_congr rfl fun i _ => by ring
      rw [e1, e2, e4]
      have e3 : ∑ i : Fin m, ∑ j : Fin m, r ^ pdist i j * (U i.succ * U j.succ) =
          ∑ i : Fin m, ∑ j : Fin m, r ^ pdist i j * (V i * V j) := rfl
      rw [e3]
      ring
    have hS : ∑ i : Fin (m + 1), U i ^ 2 = U 0 ^ 2 + ∑ i : Fin m, V i ^ 2 := Fin.sum_univ_succ _
    have hZU : ∑ j : Fin (m + 1), r ^ (j : ℕ) * U j = U 0 + r * Z := by
      rw [Fin.sum_univ_succ, hZ, mul_sum]
      simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_succ, pow_succ]
      congr 1
      exact sum_congr rfl fun j _ => by rw [hV]; ring
    rw [hT, hS, hZU]
    have hih := ih V
    rw [← hZ] at hih
    have hkey : 0 ≤ r * (1 - r) / (1 + r) * (U 0 + (1 + r) * Z) ^ 2 := by
      apply mul_nonneg _ (sq_nonneg _)
      apply div_nonneg (mul_nonneg hr0 (by linarith)) (by linarith)
    have hid : r * (1 - r) / (1 + r) * (U 0 + (1 + r) * Z) ^ 2 =
        (1 - (1 - r) / (1 + r) - r) * U 0 ^ 2 + 2 * r * (1 - r) * U 0 * Z +
          r * (1 - r ^ 2) * Z ^ 2 := by
      field_simp
      ring
    nlinarith

/-- The segment kernel `C_{iα,jβ} = ½ d^{-|i-j|} 1_{i ≠ j}` on `m` positions with `q` ports each
(`intersection.md` §4: `q = d - 1` external ports at every internal vertex of `P`). -/
noncomputable def segC (d m q : ℕ) : (Fin m × Fin q) → (Fin m × Fin q) → ℝ :=
  fun x y => if x.1 = y.1 then 0 else 1 / 2 * ((d : ℝ)⁻¹) ^ pdist x.1 y.1

theorem segC_symm (d m q : ℕ) (x y : Fin m × Fin q) : segC d m q x y = segC d m q y x := by
  unfold segC
  rw [pdist_comm]
  by_cases h : x.1 = y.1
  · rw [if_pos h, if_pos h.symm]
  · rw [if_neg h, if_neg (Ne.symm h)]

theorem segC_nonneg (d m q : ℕ) (x y : Fin m × Fin q) : 0 ≤ segC d m q x y := by
  unfold segC; split_ifs <;> positivity

theorem segC_row (d m q : ℕ) (hd : 2 ≤ d) (hq : q ≤ d - 1) (x : Fin m × Fin q) :
    ∑ y, segC d m q x y ≤ 1 := by
  set r : ℝ := (d : ℝ)⁻¹ with hr
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := by rw [hr]; exact inv_lt_one_of_one_lt₀ (by linarith)
  rw [Fintype.sum_prod_type]
  have hinner : ∀ j : Fin m, ∑ β : Fin q, segC d m q x (j, β) =
      q * (1 / 2 * (if (x.1 : ℕ) = j then 0 else r ^ pdist x.1 j)) := by
    intro j
    simp only [segC, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    congr 1
    by_cases h : x.1 = j
    · rw [if_pos h, if_pos (congrArg Fin.val h)]; ring
    · rw [if_neg h, if_neg (fun h' => h (Fin.ext h'))]
  rw [sum_congr rfl fun j _ => hinner j, ← mul_sum, ← mul_sum]
  have hfin : ∑ j : Fin m, (if (x.1 : ℕ) = j then 0 else r ^ pdist x.1 j) =
      ∑ j ∈ (range m).filter (fun j => j ≠ (x.1 : ℕ)), r ^ pdist x.1 j := by
    rw [Fin.sum_univ_eq_sum_range (fun j => if (x.1 : ℕ) = j then 0 else r ^ pdist x.1 j) m,
      sum_filter]
    exact sum_congr rfl fun j _ => by
      by_cases h : (x.1 : ℕ) = j
      · rw [if_pos h, if_neg (by omega)]
      · rw [if_neg h, if_pos (by omega)]
  rw [hfin]
  have h2 := sum_off_le r hr0 hr1 m x.1
  have hqR : (q : ℝ) ≤ d - 1 := by
    have : (q : ℝ) ≤ ((d - 1 : ℕ) : ℝ) := by exact_mod_cast hq
    rw [Nat.cast_sub (by omega)] at this; simpa using this
  have hrr : 2 * r / (1 - r) = 2 / (d - 1) := by
    rw [hr]; field_simp
  rw [hrr] at h2
  have hS0 : 0 ≤ ∑ j ∈ (range m).filter (fun j => j ≠ (x.1 : ℕ)), r ^ pdist x.1 j :=
    sum_nonneg fun _ _ => pow_nonneg hr0 _
  calc (q : ℝ) * (1 / 2 * ∑ j ∈ (range m).filter (fun j => j ≠ (x.1 : ℕ)), r ^ pdist x.1 j)
      ≤ (d - 1) * (1 / 2 * (2 / (d - 1))) := by
        apply mul_le_mul hqR _ (by positivity) (by linarith)
        exact mul_le_mul_of_nonneg_left h2 (by norm_num)
    _ = 1 := by
        have : (d : ℝ) - 1 ≠ 0 := by linarith
        field_simp

/-- The segment kernel is `≥ -q/(d+1)` as a quadratic form. -/
theorem segC_lower (d m q : ℕ) (hd : 2 ≤ d) (u : Fin m × Fin q → ℝ) :
    -((q : ℝ) / (d + 1)) * ip u u ≤ ip u (app (segC d m q) u) := by
  set r : ℝ := (d : ℝ)⁻¹ with hr
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := by rw [hr]; exact inv_lt_one_of_one_lt₀ (by linarith)
  set U : Fin m → ℝ := fun i => ∑ α, u (i, α) with hU
  -- the form in terms of the port sums
  have hform : ip u (app (segC d m q) u) =
      1 / 2 * (∑ i : Fin m, ∑ j : Fin m, r ^ pdist i j * (U i * U j) - ∑ i, U i ^ 2) := by
    unfold ip app
    have hc : ∀ i j : Fin m, (if i = j then (0 : ℝ) else 1 / 2 * r ^ pdist i j) =
        1 / 2 * (r ^ pdist i j - if i = j then 1 else 0) := by
      intro i j
      by_cases h : i = j
      · subst h; simp [pdist]
      · rw [if_neg h, if_neg h, sub_zero]
    simp only [Fintype.sum_prod_type, segC, ← hr]
    simp_rw [hc]
    have e : ∀ i : Fin m, ∑ α : Fin q, u (i, α) * ∑ j : Fin m, ∑ β : Fin q,
        1 / 2 * (r ^ pdist i j - if i = j then 1 else 0) * u (j, β) =
        ∑ j : Fin m, 1 / 2 * (r ^ pdist i j - if i = j then 1 else 0) * (U i * U j) := by
      intro i
      simp only [hU, mul_sum, sum_mul]
      rw [sum_comm]
      refine sum_congr rfl fun j _ => ?_
      rw [sum_comm]
      exact sum_congr rfl fun β _ => sum_congr rfl fun α _ => by ring
    rw [sum_congr rfl fun i _ => e i]
    have e2 : ∀ i : Fin m, ∑ j : Fin m, 1 / 2 * (r ^ pdist i j - if i = j then 1 else 0) *
        (U i * U j) = 1 / 2 * (∑ j : Fin m, r ^ pdist i j * (U i * U j) - U i ^ 2) := by
      intro i
      have h1 : ∑ j : Fin m, 1 / 2 * (r ^ pdist i j - if i = j then 1 else 0) * (U i * U j) =
          ∑ j : Fin m, (1 / 2 * (r ^ pdist i j * (U i * U j)) -
            1 / 2 * ((if i = j then (1 : ℝ) else 0) * (U i * U j))) :=
        sum_congr rfl fun j _ => by ring
      have h2 : ∑ j : Fin m, (if i = j then (1 : ℝ) else 0) * (U i * U j) = U i ^ 2 := by
        rw [sum_eq_single i]
        · simp [sq]
        · intro j _ hj; simp [Ne.symm hj]
        · simp
      rw [h1, sum_sub_distrib, ← mul_sum, ← mul_sum, h2]
      ring
    rw [sum_congr rfl fun i _ => e2 i, ← mul_sum, sum_sub_distrib]
  have hT := toeplitz_lower r hr0 hr1 m U
  have hZ : 0 ≤ r * (∑ j : Fin m, r ^ (j : ℕ) * U j) ^ 2 := mul_nonneg hr0 (sq_nonneg _)
  have hUq : ∑ i, U i ^ 2 ≤ q * ip u u := by
    unfold ip
    rw [Fintype.sum_prod_type, mul_sum]
    refine sum_le_sum fun i _ => ?_
    have := sq_sum_le_of_sq_le univ (fun α => u (i, α)) (fun _ => (1 : ℝ)) (fun α => u (i, α) ^ 2)
      (fun _ => zero_le_one) (fun _ => sq_nonneg _) (fun α => by rw [one_mul])
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at this
    simpa [sq] using this
  have hU0 : 0 ≤ ∑ i, U i ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have hrd : r / (1 + r) = 1 / (d + 1) := by rw [hr]; field_simp
  have hcoef : (1 - r) / (1 + r) - 1 = -2 * (1 / (d + 1)) := by
    rw [← hrd]; field_simp; ring
  rw [hform]
  have h1 : (1 - r) / (1 + r) * ∑ i, U i ^ 2 ≤ ∑ i : Fin m, ∑ j : Fin m, r ^ pdist i j * (U i * U j) := by
    linarith
  have h2 : -(1 / ((d : ℝ) + 1)) * ∑ i, U i ^ 2 ≤
      1 / 2 * (∑ i : Fin m, ∑ j : Fin m, r ^ pdist i j * (U i * U j) - ∑ i, U i ^ 2) := by
    have : 1 / 2 * ((1 - r) / (1 + r) * ∑ i, U i ^ 2 - ∑ i, U i ^ 2) =
        -(1 / ((d : ℝ) + 1)) * ∑ i, U i ^ 2 := by
      rw [show (1 - r) / (1 + r) * ∑ i, U i ^ 2 - ∑ i, U i ^ 2 =
        ((1 - r) / (1 + r) - 1) * ∑ i, U i ^ 2 by ring, hcoef]
      ring
    linarith
  have h3 : -((q : ℝ) / (d + 1)) * ip u u ≤ -(1 / ((d : ℝ) + 1)) * ∑ i, U i ^ 2 := by
    have hd1 : (0 : ℝ) < d + 1 := by linarith
    have h4 := mul_le_mul_of_nonneg_left hUq (le_of_lt (one_div_pos.2 hd1))
    have e : 1 / ((d : ℝ) + 1) * (q * ip u u) = q / (d + 1) * ip u u := by ring
    linarith
  linarith

/-- **The spectral estimate (10)** of `intersection.md` §4 with `ρ_d² = 2d/(2d+1)`: for the
segment kernel `C` on `m` positions with `d - 1` ports each, and any nonnegative `M` whose row sum
plus column sum is at most one at every port, `‖M C M‖ ≤ (2d/(2d+1))^{1/2}`. -/
theorem spectral_estimate (d m : ℕ) (hd : 2 ≤ d)
    (M : (Fin m × Fin (d - 1)) → (Fin m × Fin (d - 1)) → ℝ) (hM0 : ∀ i j, 0 ≤ M i j)
    (hab : ∀ i, ∑ j, M i j + ∑ j, M j i ≤ 1) (x z : Fin m × Fin (d - 1) → ℝ) :
    (2 * d + 1) * (ip z (app M (app (segC d m (d - 1)) (app M x)))) ^ 2 ≤
      2 * d * ip z z * ip x x := by
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  set β : ℝ := ((d : ℝ) - 1) / (d + 1) with hβ
  have hβ0 : 0 ≤ β := by rw [hβ]; apply div_nonneg <;> linarith
  have hβ1 : β < 1 := by rw [hβ, div_lt_one (by linarith)]; linarith
  have hq : (((d - 1 : ℕ) : ℝ)) = (d : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
  have hup : ∀ v, ip v (app (segC d m (d - 1)) v) ≤ ip v v := by
    intro v
    have := schur (segC d m (d - 1)) (segC_nonneg d m (d - 1)) (segC_symm d m (d - 1))
      (segC_row d m (d - 1) hd le_rfl) v v
    have h := le_abs_self (ip v (app (segC d m (d - 1)) v))
    linarith
  have hlo : ∀ v, -β * ip v v ≤ ip v (app (segC d m (d - 1)) v) := by
    intro v
    have := segC_lower d m (d - 1) hd v
    rw [hq] at this
    exact this
  have hkey := key_op (segC d m (d - 1)) (segC_symm d m (d - 1)) β hβ0 hup hlo
  have hmcm := mcm_bound (segC d m (d - 1)) M β hβ0 hβ1 hkey hM0 hab x z
  have e1 : 3 + β = 2 * (2 * d + 1) / (d + 1) := by rw [hβ]; field_simp; ring
  have e2 : 2 * (1 + β) = 2 * (2 * d) / (d + 1) := by rw [hβ]; field_simp; ring
  rw [e1, e2] at hmcm
  have hd1 : (0 : ℝ) < d + 1 := by linarith
  have hpos : (0 : ℝ) < 2 / (d + 1) := by positivity
  have : 2 / ((d : ℝ) + 1) * ((2 * d + 1) * (ip z (app M (app (segC d m (d - 1)) (app M x)))) ^ 2)
      ≤ 2 / ((d : ℝ) + 1) * (2 * d * ip z z * ip x x) := by
    have e3 : 2 / ((d : ℝ) + 1) * ((2 * d + 1) * (ip z (app M (app (segC d m (d - 1))
        (app M x)))) ^ 2) = 2 * (2 * d + 1) / (d + 1) *
        (ip z (app M (app (segC d m (d - 1)) (app M x)))) ^ 2 := by ring
    have e4 : 2 / ((d : ℝ) + 1) * (2 * d * ip z z * ip x x) =
        2 * (2 * d) / (d + 1) * ip z z * ip x x := by ring
    rw [e3, e4]; exact hmcm
  exact le_of_mul_le_mul_left this hpos

/-! ## Few gaps force few direction changes (`intersection.md` §4, last paragraph) -/

/-- For distinct positions `π_0, …, π_{k-1}`, the number of `i` at which the comparison of
successive positions changes direction (`π_i < π_{i+1}` versus `π_{i+1} < π_{i+2}`) is at most
twice the number of `i` with `|π_i - π_{i+1}| > 1`: two successive steps of size one in opposite
directions would return to `π_i`. -/
theorem sign_changes_le (k : ℕ) (π : Fin k → ℕ) (hπ : Function.Injective π) :
    (univ.filter (fun i : Fin k => ∃ h : i.val + 2 < k,
      (π i < π ⟨i.val + 1, by omega⟩ ↔ ¬ π ⟨i.val + 1, by omega⟩ < π ⟨i.val + 2, h⟩))).card ≤
    2 * (univ.filter (fun i : Fin k => ∃ h : i.val + 1 < k,
      1 < Int.natAbs ((π i : ℤ) - (π ⟨i.val + 1, h⟩ : ℤ)))).card := by
  set Sc := univ.filter (fun i : Fin k => ∃ h : i.val + 2 < k,
      (π i < π ⟨i.val + 1, by omega⟩ ↔ ¬ π ⟨i.val + 1, by omega⟩ < π ⟨i.val + 2, h⟩)) with hSc
  set Sg := univ.filter (fun i : Fin k => ∃ h : i.val + 1 < k,
      1 < Int.natAbs ((π i : ℤ) - (π ⟨i.val + 1, h⟩ : ℤ))) with hSg
  -- each direction change is next to a large step
  let f : Fin k → Fin k := fun i =>
    if h : i.val + 1 < k then
      (if 1 < Int.natAbs ((π i : ℤ) - (π ⟨i.val + 1, h⟩ : ℤ)) then i else ⟨i.val + 1, h⟩)
    else i
  have hmaps : ∀ i ∈ Sc, f i ∈ Sg := by
    intro i hi
    obtain ⟨h2, hch⟩ := (mem_filter.1 hi).2
    have h1 : i.val + 1 < k := by omega
    simp only [f]
    rw [dif_pos h1]
    by_cases hb : 1 < Int.natAbs ((π i : ℤ) - (π ⟨i.val + 1, h1⟩ : ℤ))
    · rw [if_pos hb]
      exact mem_filter.2 ⟨mem_univ _, h1, hb⟩
    · rw [if_neg hb]
      refine mem_filter.2 ⟨mem_univ _, h2, ?_⟩
      show 1 < Int.natAbs ((π ⟨i.val + 1, h1⟩ : ℤ) - (π ⟨i.val + 2, h2⟩ : ℤ))
      by_contra hb'
      have hne1 : π i ≠ π ⟨i.val + 1, h1⟩ := fun h => by
        have := hπ h; simp [Fin.ext_iff] at this
      have hne2 : π ⟨i.val + 1, h1⟩ ≠ π ⟨i.val + 2, h2⟩ := fun h => by
        have := hπ h; simp [Fin.ext_iff] at this
      have hne3 : π i ≠ π ⟨i.val + 2, h2⟩ := fun h => by
        have := hπ h; simp [Fin.ext_iff] at this
      omega
  have hfib : ∀ a ∈ Sc.image f, (Sc.filter (fun x => f x = a)).card ≤ 2 := by
    intro a _
    have hsub : Sc.filter (fun x => f x = a) ⊆
        (univ.filter (fun x : Fin k => x.val = a.val ∨ x.val + 1 = a.val)) := by
      intro x hx
      obtain ⟨-, hfx⟩ := mem_filter.1 hx
      refine mem_filter.2 ⟨mem_univ _, ?_⟩
      simp only [f] at hfx
      split_ifs at hfx with h1 h2
      · left; rw [hfx]
      · right; rw [← hfx]
      · left; rw [hfx]
    refine (card_le_card hsub).trans ?_
    have : univ.filter (fun x : Fin k => x.val = a.val ∨ x.val + 1 = a.val) ⊆
        ({a} ∪ (if h : 0 < a.val then {⟨a.val - 1, by omega⟩} else ∅) : Finset (Fin k)) := by
      intro x hx
      obtain ⟨-, hx⟩ := mem_filter.1 hx
      rcases hx with hx | hx
      · exact mem_union_left _ (mem_singleton.2 (Fin.ext hx))
      · apply mem_union_right
        rw [dif_pos (by omega)]
        exact mem_singleton.2 (Fin.ext (by simp; omega))
    refine (card_le_card this).trans ((card_union_le _ _).trans ?_)
    rw [card_singleton]
    split_ifs <;> simp
  have h1 := card_le_mul_card_image Sc 2 hfib
  have h2 : Sc.image f ⊆ Sg := fun a ha => by
    obtain ⟨i, hi, rfl⟩ := mem_image.1 ha
    exact hmaps i hi
  have := card_le_card h2
  omega

end CritFPTAS.InterSpectral
