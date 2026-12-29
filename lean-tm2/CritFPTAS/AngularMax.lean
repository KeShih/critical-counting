import CritFPTAS.IdealStability
import CritFPTAS.PoweredContraction
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Products of angular weights from any starting time (`proof/angles.md` §§1–2, Theorem 2)

First node of the HYP-M chain (`proof/scale.md` Lemma 1 applies the same argument to truncated local
weights). On a deletion tree the angular weight of a move is `w = d√(occ·occ_child)` at a live child
and `0` at a failed one, where `occ = 1 - z`. By `angular_contraction`, `E_ℓ w² ≤ 1` at every live
row. Theorem 2 of angles.md: the running maximum over starting times `R_t = max_{s≤t} W_{s,t}` of the
products `W_{s,t} = ∏_{s≤k<t} w_k` has a second moment bounded uniformly in the graph and in `t`, and
so does its sum over rows with a failed slot.

The source proof (angles.md §§1–2): `ψ(r) = (r-1)_+²`, `R_{t+1} = max(1, R_t w_t)`,
`E ψ(r w) - ψ(r) ≤ -r²D + 2r(1-m)` with `D = 1 - E w²`, `m = E w`; above a threshold the drift is
nonpositive because `1 - m ≤ C D` (Lemma 1); below it the drift is bounded by `C Var(w)`, whose total
expectation is bounded by telescoping a bounded potential (the variance budget). Coordinates may be
changed (e.g. occupancies instead of angles) as long as the frozen statements below are proved.
-/

namespace CritFPTAS

/-! ### Local analytic facts (angles.md Lemma 1)

Route of the proofs below. `am_local`: at a row with child occupancies `p_i = t_i²` and parent
occupancy `P = τ²`, the weights `g_i = dτt_i` satisfy `κ‖p - 1/d‖² ≤ ∑(1 - g_i²)` and
`∑(g_i - 1)² ≤ K ∑(1 - g_i²)` (`angular_contraction` + `sq_weight_sub_one_le`); this gives the mean
deficit. For the variance budget we use the angle `y = arsinh √(p/(1-p))` (so `√p = tanh y`), in
which the recursion is `F(y) = arsinh(√λ_c ∏ sech y_i)` with `∂_i F = -g_i/d`. A single mean value
point on `r ↦ F(y₀ + r(y - y₀))` and `am_alg` give `∑(z_i + X)² ≤ K'∑(z_i² - X²)` with
`z_i = y_i - y₀`, `X = F(y) - y₀` (`am_core`), so the potential `Φ = (y - y₀)²` increases in
expectation by at least `Var/K₂` (also across orders, since the reference `y₀ - X` is common to all
orders). Remark (heuristic, not formalized): the total deficit `∑ D_t` should not be bounded
uniformly (on a complete `d`-ary tree the centered angle at height `h` is of order `h^{-1/2}`, so
`∑ D_t ≈ log log n`); hence the variance is charged to the potential, not to `D`.
-/

/-- Local contraction facts in the `(T, t)` form, `T = √P`, `t_i = √p_i`. -/
theorem am_local {d : ℕ} (hd : 2 ≤ d) : ∃ κ K : ℝ, 0 < κ ∧ 0 ≤ K ∧
    ∀ (τ : ℝ) (t : Fin d → ℝ), 0 ≤ τ → (∀ i, 0 ≤ t i) →
      (∀ i, t i ^ 2 ≤ lamc d / (1 + lamc d)) →
      τ ^ 2 = parentOcc (lamc d) (fun i => t i ^ 2) →
      κ * ∑ i, (t i ^ 2 - 1 / d) ^ 2 ≤ ∑ i, (1 - ((d : ℝ) * τ * t i) ^ 2) ∧
      ∑ i, ((d : ℝ) * τ * t i - 1) ^ 2 ≤ K * ∑ i, (1 - ((d : ℝ) * τ * t i) ^ 2) := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hdpos : (0 : ℝ) < d := by linarith
  have hd1 : (0 : ℝ) < d - 1 := by linarith
  have hl := lamc_pos hd
  set pbar := lamc d / (1 + lamc d) with hpbar
  have hpb0 : 0 ≤ pbar := by positivity
  have hpb1 : pbar < 1 := by rw [hpbar, div_lt_one (by linarith)]; linarith
  obtain ⟨M, hM0, hM⟩ := sq_weight_sub_one_le hd hpb0 hpb1
  set A : ℝ := 1 + lamc d with hA
  set κ : ℝ := ((d : ℝ) / (d - 1)) ^ d / 6 / (A ^ d + lamc d) with hκdef
  have hκ : 0 < κ := by positivity
  refine ⟨κ, M / κ, hκ, by positivity, ?_⟩
  intro τ t hτ ht0 htb hτP
  set p : Fin d → ℝ := fun i => t i ^ 2 with hp
  have hp0 : ∀ i, 0 ≤ p i := fun i => sq_nonneg _
  have hpb : ∀ i, p i ≤ pbar := htb
  have hp1 : ∀ i, p i < 1 := fun i => lt_of_le_of_lt (hpb i) hpb1
  have hang := angular_contraction hd p hp0 hp1
  have hU : 0 < ∏ i, (1 - p i)⁻¹ := Finset.prod_pos fun i _ => inv_pos.2 (by linarith [hp1 i])
  have hUA : ∏ i, (1 - p i)⁻¹ ≤ A ^ d := by
    calc ∏ i, (1 - p i)⁻¹ ≤ ∏ _i : Fin d, A := by
          apply Finset.prod_le_prod₀ (fun i _ => (inv_pos.2 (by linarith [hp1 i])).le)
          intro i _
          have h1 : 0 < 1 - p i := by linarith [hp1 i]
          rw [inv_le_comm₀ h1 (by positivity)]
          have : 1 - pbar = A⁻¹ := by rw [hpbar, hA]; field_simp; ring
          linarith [hpb i]
      _ = A ^ d := by simp
  set Q := ∑ i, (p i - 1 / d) ^ 2 with hQ
  have hQ0 : 0 ≤ Q := Finset.sum_nonneg fun i _ => sq_nonneg _
  set P := parentOcc (lamc d) p with hP
  have hdef : κ * Q ≤ ((d : ℝ) / (d - 1)) ^ d / 6 * Q / ((∏ i, (1 - p i)⁻¹) + lamc d) := by
    simp only [hκdef]
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have : 0 ≤ ((d : ℝ) / (d - 1)) ^ d / 6 * Q := by positivity
    nlinarith
  have hE : d * P * ∑ i, p i ≤ 1 - κ * Q := by
    have : d * P * ∑ i, p i +
        ((d : ℝ) / (d - 1)) ^ d / 6 * Q / ((∏ i, (1 - p i)⁻¹) + lamc d) ≤ 1 := by
      simpa [parentOcc, hQ, hP] using hang
    linarith
  have hw2 : ∀ i, ((d : ℝ) * τ * t i) ^ 2 = (d : ℝ) ^ 2 * P * p i := by
    intro i
    have : ((d : ℝ) * τ * t i) ^ 2 = (d : ℝ) ^ 2 * τ ^ 2 * t i ^ 2 := by ring
    rw [this, hτP]
  have hsum : ∑ i, (1 - ((d : ℝ) * τ * t i) ^ 2) = d * (1 - d * P * ∑ i, p i) := by
    simp only [hw2, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum]
    ring
  have hfirst : κ * Q ≤ ∑ i, (1 - ((d : ℝ) * τ * t i) ^ 2) := by
    rw [hsum]
    nlinarith [mul_nonneg hκ.le hQ0]
  refine ⟨hfirst, ?_⟩
  have hterm : ∀ i, ((d : ℝ) * τ * t i - 1) ^ 2 ≤ M * Q := by
    intro i
    have hw0 : 0 ≤ (d : ℝ) * τ * t i := by have := ht0 i; positivity
    have h1 : ((d : ℝ) * τ * t i - 1) ^ 2 ≤ (((d : ℝ) * τ * t i) ^ 2 - 1) ^ 2 := by
      have : ((d : ℝ) * τ * t i) ^ 2 - 1 = ((d : ℝ) * τ * t i - 1) * ((d : ℝ) * τ * t i + 1) := by
        ring
      rw [this, mul_pow]
      have : 1 ≤ ((d : ℝ) * τ * t i + 1) ^ 2 := by nlinarith
      nlinarith [sq_nonneg ((d : ℝ) * τ * t i - 1)]
    calc _ ≤ (((d : ℝ) * τ * t i) ^ 2 - 1) ^ 2 := h1
      _ = ((d : ℝ) ^ 2 * P * p i - 1) ^ 2 := by rw [hw2]
      _ ≤ M * Q := hM p hp0 hpb i
  calc ∑ i, ((d : ℝ) * τ * t i - 1) ^ 2 ≤ ∑ _i : Fin d, M * Q :=
        Finset.sum_le_sum fun i _ => hterm i
    _ = d * (M * Q) := by simp
    _ ≤ M / κ * ∑ i, (1 - ((d : ℝ) * τ * t i) ^ 2) := by
        rw [hsum]
        have h2 : κ * Q ≤ 1 - d * P * ∑ i, p i := by linarith
        rw [div_mul_eq_mul_div, le_div_iff₀ hκ]
        nlinarith [mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ d * M)]


/-- The algebraic core of the variance bound: if `X d = -∑ z_i g_i`, `∑ g_i² ≤ d` and
`∑ (g_i - 1)² ≤ K ∑ (1 - g_i²)`, then `∑ (z_i + X)² ≤ (2 + 2K) ∑ (z_i² - X²)`. -/
theorem am_alg {d : ℕ} (hdpos : (0 : ℝ) < d) (z g : Fin d → ℝ) (X K : ℝ) (hK : 0 ≤ K)
    (hX : X * d = -∑ i, z i * g i) (hG : ∑ i, g i ^ 2 ≤ d)
    (hE : ∑ i, (g i - 1) ^ 2 ≤ K * ∑ i, (1 - g i ^ 2)) :
    ∑ i, (z i + X) ^ 2 ≤ (2 + 2 * K) * ∑ i, (z i ^ 2 - X ^ 2) := by
  have hCS : (∑ i, z i * g i) ^ 2 ≤ (∑ i, z i ^ 2) * ∑ i, g i ^ 2 :=
    Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  set A := ∑ i, z i * g i with hA
  set Z := ∑ i, z i ^ 2 with hZ
  set G := ∑ i, g i ^ 2 with hGdef
  have hZ0 : 0 ≤ Z := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hsum1 : ∑ i, (1 - g i ^ 2) = d - G := by
    simp [Finset.sum_sub_distrib, hGdef]
  have hRHS : ∑ i, (z i ^ 2 - X ^ 2) = Z - d * X ^ 2 := by
    simp [Finset.sum_sub_distrib, hZ]
  have hpt : ∀ i, (z i + X) ^ 2 ≤ 2 * (z i + X * g i) ^ 2 + 2 * (X ^ 2 * (g i - 1) ^ 2) := by
    intro i; nlinarith [sq_nonneg (z i + X * g i + X * (g i - 1))]
  have hs1 : ∑ i, (z i + X * g i) ^ 2 = Z + 2 * X * A + X ^ 2 * G := by
    have : ∀ i, (z i + X * g i) ^ 2 = z i ^ 2 + 2 * X * (z i * g i) + X ^ 2 * g i ^ 2 := by
      intro i; ring
    simp only [this, Finset.sum_add_distrib, ← Finset.mul_sum, hZ, hA, hGdef]
  have hs2 : ∑ i, X ^ 2 * (g i - 1) ^ 2 ≤ X ^ 2 * (K * (d - G)) := by
    rw [← Finset.mul_sum, ← hsum1]
    exact mul_le_mul_of_nonneg_left hE (sq_nonneg X)
  have hAX : A = -(X * d) := by rw [hX]; ring
  have h1 : X ^ 2 * (d : ℝ) ^ 2 ≤ Z * G := by
    have : A ^ 2 = X ^ 2 * (d : ℝ) ^ 2 := by rw [hAX]; ring
    linarith
  have h2 : G * (2 * d - G) ≤ (d : ℝ) ^ 2 := by nlinarith [sq_nonneg (G - d)]
  have h3 : 0 ≤ 2 * (d : ℝ) - G := by linarith
  have h4 : X ^ 2 * (d : ℝ) ^ 2 * (2 * d - G) ≤ Z * G * (2 * d - G) :=
    mul_le_mul_of_nonneg_right h1 h3
  have h5 : Z * (G * (2 * d - G)) ≤ Z * (d : ℝ) ^ 2 := mul_le_mul_of_nonneg_left h2 hZ0
  have h6 : X ^ 2 * (2 * d - G) ≤ Z := by
    have hd2 : (0 : ℝ) < (d : ℝ) ^ 2 := by positivity
    have : X ^ 2 * (2 * d - G) * (d : ℝ) ^ 2 ≤ Z * (d : ℝ) ^ 2 := by nlinarith
    exact le_of_mul_le_mul_right this hd2
  have h7 : X ^ 2 * (d - G) ≤ Z - d * X ^ 2 := by nlinarith
  have hfirst : ∑ i, (z i + X * g i) ^ 2 ≤ Z - d * X ^ 2 := by
    rw [hs1, hAX]; nlinarith [sq_nonneg X]
  calc ∑ i, (z i + X) ^ 2 ≤ ∑ i, (2 * (z i + X * g i) ^ 2 + 2 * (X ^ 2 * (g i - 1) ^ 2)) :=
        Finset.sum_le_sum fun i _ => hpt i
    _ = 2 * ∑ i, (z i + X * g i) ^ 2 + 2 * ∑ i, X ^ 2 * (g i - 1) ^ 2 := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ 2 * (Z - d * X ^ 2) + 2 * (X ^ 2 * (K * (d - G))) := by linarith
    _ ≤ (2 + 2 * K) * ∑ i, (z i ^ 2 - X ^ 2) := by
        rw [hRHS]
        have : X ^ 2 * (K * (d - G)) ≤ K * (Z - d * X ^ 2) := by
          have := mul_le_mul_of_nonneg_left h7 hK
          nlinarith
        nlinarith

theorem am_hasDerivAt_tanh (x : ℝ) : HasDerivAt Real.tanh (1 / Real.cosh x ^ 2) x := by
  have h := (Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x) (Real.cosh_pos x).ne'
  have hf : (Real.sinh / Real.cosh) = Real.tanh := by
    funext y; rw [Pi.div_apply, Real.tanh_eq_sinh_div_cosh]
  rw [hf] at h
  refine h.congr_deriv ?_
  have h1 := Real.cosh_sq x
  have h2 := (Real.cosh_pos x).ne'
  field_simp
  linear_combination h1

theorem am_tanh_lip_lt {a b : ℝ} (hab : a < b) : |Real.tanh b - Real.tanh a| ≤ b - a := by
  have hc : Continuous Real.tanh :=
    continuous_iff_continuousAt.2 fun x => (am_hasDerivAt_tanh x).continuousAt
  obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope Real.tanh (fun x => 1 / Real.cosh x ^ 2) hab
    hc.continuousOn (fun x _ => am_hasDerivAt_tanh x)
  have hba : 0 < b - a := by linarith
  have heq : Real.tanh b - Real.tanh a = (1 / Real.cosh c ^ 2) * (b - a) := by
    rw [hc]; field_simp
  have h1 : 1 ≤ Real.cosh c ^ 2 := by nlinarith [Real.one_le_cosh c]
  have h0 : 0 ≤ 1 / Real.cosh c ^ 2 := by positivity
  have h2 : 1 / Real.cosh c ^ 2 ≤ 1 := by rw [div_le_one (by positivity)]; exact h1
  rw [heq, abs_mul, abs_of_nonneg h0, abs_of_pos hba]
  nlinarith

/-- `tanh` is `1`-Lipschitz. -/
theorem am_tanh_lip (a b : ℝ) : |Real.tanh a - Real.tanh b| ≤ |a - b| := by
  rcases lt_trichotomy a b with h | h | h
  · rw [abs_sub_comm, abs_sub_comm a b, abs_of_pos (by linarith : 0 < b - a)]
    exact am_tanh_lip_lt h
  · subst h; simp
  · rw [abs_of_pos (by linarith : 0 < a - b)]
    exact am_tanh_lip_lt h


/-- The critical angle `y₀ = arsinh √(λ_c q^d)`, so that `tanh² y₀ = 1/d`. -/
noncomputable def am_y0 (d : ℕ) : ℝ := Real.arsinh (Real.sqrt (lamc d * qd d ^ d))

/-- The largest live angle `A₀ = arsinh √λ_c`. -/
noncomputable def am_A0 (d : ℕ) : ℝ := Real.arsinh (Real.sqrt (lamc d))

/-- The angular form of the recursion, `F(y) = arsinh(√λ_c ∏ sech y_i)`. -/
noncomputable def am_F {d : ℕ} (y : Fin d → ℝ) : ℝ :=
  Real.arsinh (Real.sqrt (lamc d) * (∏ i, Real.cosh (y i))⁻¹)

theorem am_y0_nonneg (d : ℕ) : 0 ≤ am_y0 d :=
  Real.arsinh_nonneg_iff.2 (Real.sqrt_nonneg _)

theorem am_y0_le_A0 {d : ℕ} (hd : 2 ≤ d) : am_y0 d ≤ am_A0 d := by
  unfold am_y0 am_A0
  rw [Real.arsinh_le_arsinh]
  apply Real.sqrt_le_sqrt
  have hq := qd_pos hd
  have hq1 := qd_lt_one hd
  have : qd d ^ d ≤ 1 := pow_le_one₀ hq.le hq1.le
  have hl := lamc_pos hd
  nlinarith

theorem am_F_const {d : ℕ} (hd : 2 ≤ d) : am_F (fun _ : Fin d => am_y0 d) = am_y0 d := by
  unfold am_F
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hq := qd_pos hd
  have hl := lamc_pos hd
  have hfix := fixed_point hd
  set c := Real.cosh (am_y0 d) with hc
  have hc0 : 0 < c := Real.cosh_pos _
  have hc2 : c ^ 2 = (qd d)⁻¹ := by
    rw [hc, Real.cosh_sq', am_y0, Real.sinh_arsinh, Real.sq_sqrt (by positivity)]
    have h1 : 1 + lamc d * qd d ^ d ≠ 0 := by positivity
    have h2 : (1 + lamc d * qd d ^ d) * qd d = 1 := by
      have h := hfix
      rw [div_eq_iff h1] at h
      linarith
    field_simp
    linarith [h2]
  have key : (Real.sqrt (lamc d) * (c ^ d)⁻¹) ^ 2 = lamc d * qd d ^ d := by
    rw [mul_pow, Real.sq_sqrt hl.le, inv_pow, ← pow_mul, mul_comm d 2, pow_mul, hc2, inv_pow,
      inv_inv]
  have hnn : 0 ≤ Real.sqrt (lamc d) * (c ^ d)⁻¹ := by positivity
  have : Real.sqrt (lamc d) * (c ^ d)⁻¹ = Real.sqrt (lamc d * qd d ^ d) := by
    rw [← key, Real.sqrt_sq hnn]
  rw [this]
  rfl

/-- **Angular rigidity (angles.md Lemma 1, last display).** With `z_i = y_i - y₀` and
`X = F(y) - y₀`, `∑ (z_i + X)² ≤ K' ∑ (z_i² - X²)` on `[0, A₀]^d`. Proof: mean value theorem
along `r ↦ F(y₀ + r z)`, whose derivative is `-d⁻¹ ∑ z_i g_i` with `g_i = d√(P p_i)` at the
intermediate point, and `am_local`, `am_alg`. -/
theorem am_core {d : ℕ} (hd : 2 ≤ d) : ∃ K' : ℝ, 0 ≤ K' ∧ ∀ y : Fin d → ℝ, (∀ i, 0 ≤ y i) →
    (∀ i, y i ≤ am_A0 d) →
    ∑ i, ((y i - am_y0 d) + (am_F y - am_y0 d)) ^ 2 ≤
      K' * ∑ i, ((y i - am_y0 d) ^ 2 - (am_F y - am_y0 d) ^ 2) := by
  obtain ⟨κ, K, hκ, hK, hloc⟩ := am_local hd
  refine ⟨2 + 2 * K, by positivity, ?_⟩
  intro y hy0 hyA
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hdpos : (0 : ℝ) < d := by linarith
  have hl := lamc_pos hd
  have hy00 := am_y0_nonneg d
  have hy0A := am_y0_le_A0 hd
  set y0 := am_y0 d with hy0def
  set z : Fin d → ℝ := fun i => y i - y0 with hz
  -- the path and its derivative
  have hprodexp : ∀ r : ℝ, Real.exp (-∑ i, Real.log (Real.cosh (y0 + r * z i))) =
      (∏ i, Real.cosh (y0 + r * z i))⁻¹ := by
    intro r
    rw [Real.exp_neg, Real.exp_sum]
    congr 1
    exact Finset.prod_congr rfl fun i _ => Real.exp_log (Real.cosh_pos _)
  set φ : ℝ → ℝ := fun r => am_F (fun i => y0 + r * z i) with hφdef
  set S : ℝ → ℝ := fun r => Real.sqrt (lamc d) * (∏ i, Real.cosh (y0 + r * z i))⁻¹ with hSdef
  set φ' : ℝ → ℝ := fun r => -(S r / Real.sqrt (1 + S r ^ 2)) *
    ∑ i, z i * (Real.sinh (y0 + r * z i) / Real.cosh (y0 + r * z i)) with hφ'def
  have hφ : ∀ r, HasDerivAt φ (φ' r) r := by
    intro r
    have hfun : φ = fun r => Real.arsinh (Real.sqrt (lamc d) *
        Real.exp (-∑ i, Real.log (Real.cosh (y0 + r * z i)))) := by
      funext r
      simp only [hφdef, am_F, hprodexp]
    have hL : HasDerivAt (fun r => ∑ i, Real.log (Real.cosh (y0 + r * z i)))
        (∑ i, Real.sinh (y0 + r * z i) * z i / Real.cosh (y0 + r * z i)) r := by
      apply HasDerivAt.fun_sum
      intro i _
      have h1 : HasDerivAt (fun r => y0 + r * z i) (z i) r := by
        simpa using ((hasDerivAt_id r).mul_const (z i)).const_add y0
      have h2 : HasDerivAt (fun r => Real.cosh (y0 + r * z i))
          (Real.sinh (y0 + r * z i) * z i) r := (Real.hasDerivAt_cosh _).comp r h1
      exact h2.log (Real.cosh_pos _).ne'
    have hA := ((hL.neg.exp).const_mul (Real.sqrt (lamc d))).arsinh
    rw [hfun]
    refine hA.congr_deriv ?_
    simp only [smul_eq_mul, Pi.neg_apply, hprodexp, hφ'def, hSdef]
    have : ∑ i, Real.sinh (y0 + r * z i) * z i / Real.cosh (y0 + r * z i) =
        ∑ i, z i * (Real.sinh (y0 + r * z i) / Real.cosh (y0 + r * z i)) :=
      Finset.sum_congr rfl fun i _ => by ring
    rw [this]
    ring
  have hcont : ContinuousOn φ (Set.Icc 0 1) := fun r _ => (hφ r).continuousAt.continuousWithinAt
  obtain ⟨r, hr, hr'⟩ := exists_hasDerivAt_eq_slope φ φ' zero_lt_one hcont (fun r _ => hφ r)
  have hφ1 : φ 1 = am_F y := by
    simp only [hφdef, hz, one_mul, add_sub_cancel]
  have hφ0 : φ 0 = y0 := by
    simp only [hφdef, zero_mul, add_zero]
    exact am_F_const hd
  rw [hφ1, hφ0, sub_zero, div_one] at hr'
  set X := am_F y - y0 with hXdef
  -- the intermediate point
  set u : Fin d → ℝ := fun i => y0 + r * z i with hu
  have hu0 : ∀ i, 0 ≤ u i := by
    intro i
    have : u i = (1 - r) * y0 + r * y i := by simp only [hu, hz]; ring
    rw [this]
    have := hy0 i
    nlinarith [hr.1, hr.2]
  have huA : ∀ i, u i ≤ am_A0 d := by
    intro i
    have : u i = (1 - r) * y0 + r * y i := by simp only [hu, hz]; ring
    rw [this]
    have := hyA i
    nlinarith [hr.1, hr.2]
  set τ := S r / Real.sqrt (1 + S r ^ 2) with hτ
  set t : Fin d → ℝ := fun i => Real.sinh (u i) / Real.cosh (u i) with ht
  have hSr : S r = Real.sqrt (lamc d) * (∏ i, Real.cosh (u i))⁻¹ := rfl
  have hC0 : 0 < ∏ i, Real.cosh (u i) := Finset.prod_pos fun i _ => Real.cosh_pos _
  have hS0 : 0 ≤ S r := by rw [hSr]; positivity
  have hτ0 : 0 ≤ τ := by rw [hτ]; positivity
  have ht0 : ∀ i, 0 ≤ t i := by
    intro i
    have := Real.sinh_nonneg_iff.2 (hu0 i)
    have := Real.cosh_pos (u i)
    simp only [ht]; positivity
  have hsinh : ∀ i, Real.sinh (u i) ^ 2 ≤ lamc d := by
    intro i
    have h1 : Real.sinh (u i) ≤ Real.sqrt (lamc d) := by
      have := Real.sinh_le_sinh.2 (huA i)
      rwa [am_A0, Real.sinh_arsinh] at this
    have h0 := Real.sinh_nonneg_iff.2 (hu0 i)
    calc Real.sinh (u i) ^ 2 ≤ Real.sqrt (lamc d) ^ 2 := pow_le_pow_left₀ h0 h1 2
      _ = lamc d := Real.sq_sqrt hl.le
  have ht2 : ∀ i, t i ^ 2 = Real.sinh (u i) ^ 2 / (1 + Real.sinh (u i) ^ 2) := by
    intro i
    simp only [ht, div_pow, Real.cosh_sq']
  have htb : ∀ i, t i ^ 2 ≤ lamc d / (1 + lamc d) := by
    intro i
    rw [ht2, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [hsinh i]
  have h1t : ∀ i, (1 - t i ^ 2)⁻¹ = Real.cosh (u i) ^ 2 := by
    intro i
    rw [ht2, Real.cosh_sq']
    have : 0 < 1 + Real.sinh (u i) ^ 2 := by positivity
    field_simp
    ring
  have hτP : τ ^ 2 = parentOcc (lamc d) (fun i => t i ^ 2) := by
    unfold parentOcc
    simp only [h1t]
    rw [Finset.prod_pow, hτ, div_pow, Real.sq_sqrt (by positivity), hSr, mul_pow,
      Real.sq_sqrt hl.le, inv_pow]
    have : 0 < (∏ i, Real.cosh (u i)) ^ 2 := by positivity
    field_simp
  obtain ⟨hfirst, hsecond⟩ := hloc τ t hτ0 ht0 htb hτP
  set g : Fin d → ℝ := fun i => (d : ℝ) * τ * t i with hg
  have hG : ∑ i, g i ^ 2 ≤ d := by
    have hQ : 0 ≤ κ * ∑ i, (t i ^ 2 - 1 / d) ^ 2 :=
      mul_nonneg hκ.le (Finset.sum_nonneg fun i _ => sq_nonneg _)
    have : ∑ i, (1 - g i ^ 2) = d - ∑ i, g i ^ 2 := by simp [Finset.sum_sub_distrib]
    have h2 : 0 ≤ ∑ i, (1 - g i ^ 2) := le_trans hQ hfirst
    linarith
  have hX : X * d = -∑ i, z i * g i := by
    have e1 : ∑ i, z i * g i = d * τ *
        ∑ i, z i * (Real.sinh (y0 + r * z i) / Real.cosh (y0 + r * z i)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [hg, ht, hu]
      ring
    rw [e1, ← hr']
    simp only [hφ'def, hτ]
    ring
  exact am_alg hdpos z g X K hK hX hG hsecond


/-- Angle of a vertex of vacancy `v`: `arsinh √(1/v - 1)`, so `tanh² = 1 - v` (the occupancy). -/
noncomputable def am_ang (v : ℝ) : ℝ := Real.arsinh (Real.sqrt (1 / v - 1))

/-- The angular potential `(ang v - y₀)²`. -/
noncomputable def am_Phi (d : ℕ) (v : ℝ) : ℝ := (am_ang v - am_y0 d) ^ 2

theorem am_one_div_sub_nonneg {v : ℝ} (hv0 : 0 < v) (hv1 : v ≤ 1) : 0 ≤ 1 / v - 1 := by
  rw [sub_nonneg, le_div_iff₀ hv0]; linarith

theorem am_cosh_ang_sq {v : ℝ} (hv0 : 0 < v) (hv1 : v ≤ 1) :
    Real.cosh (am_ang v) ^ 2 = 1 / v := by
  have h := am_one_div_sub_nonneg hv0 hv1
  rw [am_ang, Real.cosh_sq', Real.sinh_arsinh, Real.sq_sqrt h]
  ring

theorem am_tanh_ang {v : ℝ} (hv0 : 0 < v) (hv1 : v ≤ 1) :
    Real.tanh (am_ang v) = Real.sqrt (1 - v) := by
  have h := am_one_div_sub_nonneg hv0 hv1
  rw [am_ang, Real.tanh_arsinh]
  have hnn : 0 ≤ Real.sqrt (1 / v - 1) / Real.sqrt (1 + Real.sqrt (1 / v - 1) ^ 2) := by
    positivity
  rw [← Real.sqrt_sq hnn]
  congr 1
  rw [div_pow, Real.sq_sqrt h, Real.sq_sqrt (by linarith : (0 : ℝ) ≤ 1 + (1 / v - 1))]
  field_simp
  ring

theorem am_ang_nonneg (v : ℝ) : 0 ≤ am_ang v :=
  Real.arsinh_nonneg_iff.2 (Real.sqrt_nonneg _)

theorem am_ang_le {d : ℕ} (hd : 2 ≤ d) {v : ℝ} (hv0 : 1 / (1 + lamc d) ≤ v) :
    am_ang v ≤ am_A0 d := by
  have hl := lamc_pos hd
  have hv : 0 < v := lt_of_lt_of_le (by positivity) hv0
  unfold am_ang am_A0
  rw [Real.arsinh_le_arsinh]
  apply Real.sqrt_le_sqrt
  rw [div_le_iff₀ (by positivity)] at hv0
  rw [sub_le_iff_le_add, div_le_iff₀ hv]
  linarith

theorem am_ang_one : am_ang 1 = 0 := by simp [am_ang]

/-- The recursion in angles: if `1/z = 1 + λ_c ∏ z_i` then `F(ang z_i) = ang z`. -/
theorem am_F_ang {d : ℕ} (hd : 2 ≤ d) (zc : Fin d → ℝ) (hz0 : ∀ i, 0 < zc i)
    (hz1 : ∀ i, zc i ≤ 1) {z : ℝ} (hrec : 1 / z = 1 + lamc d * ∏ i, zc i) :
    am_F (fun i => am_ang (zc i)) = am_ang z := by
  have hl := lamc_pos hd
  unfold am_F
  have hC : (∏ i, Real.cosh (am_ang (zc i))) ^ 2 = (∏ i, zc i)⁻¹ := by
    rw [← Finset.prod_pow, Finset.prod_congr rfl fun i _ => am_cosh_ang_sq (hz0 i) (hz1 i)]
    simp [one_div, Finset.prod_inv_distrib]
  have hP : 0 < ∏ i, zc i := Finset.prod_pos fun i _ => hz0 i
  have hnn : 0 ≤ Real.sqrt (lamc d) * (∏ i, Real.cosh (am_ang (zc i)))⁻¹ := by
    have : 0 < ∏ i, Real.cosh (am_ang (zc i)) := Finset.prod_pos fun i _ => Real.cosh_pos _
    positivity
  have key : (Real.sqrt (lamc d) * (∏ i, Real.cosh (am_ang (zc i)))⁻¹) ^ 2 = 1 / z - 1 := by
    rw [mul_pow, Real.sq_sqrt hl.le, inv_pow, hC, inv_inv, hrec]
    ring
  have : Real.sqrt (lamc d) * (∏ i, Real.cosh (am_ang (zc i)))⁻¹ = Real.sqrt (1 / z - 1) := by
    rw [← key, Real.sqrt_sq hnn]
  rw [this]
  rfl


namespace DeletionTree

variable {d N : ℕ} (T : DeletionTree d N)

/-- Occupancy of the current vertex. -/
noncomputable def occ {t : ℕ} (w : Word d t) : ℝ := 1 - T.z w

open Classical in
/-- Angular weight of the move `ℓ` from `w`. -/
noncomputable def angW {t : ℕ} (w : Word d t) (ℓ : Letter d) : ℝ :=
  if T.live (ext w ℓ) then (d : ℝ) * Real.sqrt (T.occ w * T.occ (ext w ℓ)) else 0

/-- `W_{s,t}`: product of the angular weights of the moves `s, …, t-1` of a history of length `t`
(empty product `1` when `s ≥ t`). -/
noncomputable def angProd : ∀ t : ℕ, Word d t → ℕ → ℝ
  | 0, _, _ => 1
  | t + 1, w, s => if s ≤ t then angProd t (Fin.tail w) s * T.angW (Fin.tail w) (w 0) else 1

/-- `R_t = max_{s ≤ t} W_{s,t}`. -/
noncomputable def angMax (t : ℕ) (w : Word d t) : ℝ :=
  (Finset.range (t + 1)).sup' ⟨0, by simp⟩ fun s => T.angProd t w s

/-- A row with at least one failed slot. -/
def FailRow {t : ℕ} (w : Word d t) : Prop := ∃ ℓ : Letter d, ¬ T.live (ext w ℓ)

/-- Average over letters of a function of the move. -/
noncomputable def avgL {d : ℕ} (f : Letter d → ℝ) : ℝ :=
  (((d.factorial * d : ℕ) : ℝ))⁻¹ * ∑ ℓ, f ℓ

/-! ### Letter averages -/

theorem am_card_pos (hd : 2 ≤ d) : (0 : ℝ) < ((d.factorial * d : ℕ) : ℝ) := by
  have : 0 < d.factorial * d := Nat.mul_pos (Nat.factorial_pos d) (by omega)
  exact_mod_cast this

theorem am_card_letter : (Fintype.card (Letter d) : ℝ) = ((d.factorial * d : ℕ) : ℝ) := by
  simp [Fintype.card_prod, Fintype.card_perm]

theorem am_avgL_eq (f : Letter d → ℝ) :
    avgL f = ((d.factorial * d : ℕ) : ℝ)⁻¹ * ∑ π, ∑ i, f (π, i) := by
  unfold avgL; rw [Fintype.sum_prod_type]

theorem am_avgL_const (hd : 2 ≤ d) (c : ℝ) : avgL (fun _ : Letter d => c) = c := by
  unfold avgL
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, am_card_letter]
  have := am_card_pos hd
  field_simp

theorem am_avgL_add (f g : Letter d → ℝ) : avgL (fun ℓ => f ℓ + g ℓ) = avgL f + avgL g := by
  unfold avgL; rw [Finset.sum_add_distrib]; ring

theorem am_avgL_sub (f g : Letter d → ℝ) : avgL (fun ℓ => f ℓ - g ℓ) = avgL f - avgL g := by
  unfold avgL; rw [Finset.sum_sub_distrib]; ring

theorem am_avgL_smul (c : ℝ) (f : Letter d → ℝ) : avgL (fun ℓ => c * f ℓ) = c * avgL f := by
  unfold avgL; rw [← Finset.mul_sum]; ring

theorem am_avgL_mono {f g : Letter d → ℝ} (h : ∀ ℓ, f ℓ ≤ g ℓ) : avgL f ≤ avgL g := by
  unfold avgL
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ℓ _ => h ℓ)
    (inv_nonneg.2 (Nat.cast_nonneg _))

theorem am_avgL_nonneg {f : Letter d → ℝ} (h : ∀ ℓ, 0 ≤ f ℓ) : 0 ≤ avgL f := by
  unfold avgL
  exact mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) (Finset.sum_nonneg fun ℓ _ => h ℓ)

/-- `Var f ≤ E (f - c)²` for every constant `c`. -/
theorem am_var_le (hd : 2 ≤ d) (f : Letter d → ℝ) (c : ℝ) :
    avgL (fun ℓ => f ℓ ^ 2) - avgL f ^ 2 ≤ avgL (fun ℓ => (f ℓ - c) ^ 2) := by
  have e : avgL (fun ℓ => (f ℓ - c) ^ 2) = avgL (fun ℓ => f ℓ ^ 2) - 2 * c * avgL f + c ^ 2 := by
    have h1 := am_avgL_add (fun ℓ => f ℓ ^ 2 + (-2 * c) * f ℓ) (fun _ => c ^ 2)
    have h2 := am_avgL_add (fun ℓ => f ℓ ^ 2) (fun ℓ => (-2 * c) * f ℓ)
    have h3 := am_avgL_smul (-2 * c) f
    have h4 := am_avgL_const hd (c ^ 2)
    have e0 : (fun ℓ => (f ℓ - c) ^ 2) = fun ℓ => (f ℓ ^ 2 + (-2 * c) * f ℓ) + c ^ 2 := by
      funext ℓ; ring
    rw [e0, h1, h2, h3, h4]
    ring
  rw [e]
  nlinarith [sq_nonneg (avgL f - c)]

/-- `E (f - m)² = E f² - m²` for the mean `m = E f`. -/
theorem am_var_eq (hd : 2 ≤ d) (f : Letter d → ℝ) :
    avgL (fun ℓ => (f ℓ - avgL f) ^ 2) = avgL (fun ℓ => f ℓ ^ 2) - avgL f ^ 2 := by
  have h1 := am_avgL_add (fun ℓ => f ℓ ^ 2 + (-2 * avgL f) * f ℓ) (fun _ => avgL f ^ 2)
  have h2 := am_avgL_add (fun ℓ => f ℓ ^ 2) (fun ℓ => (-2 * avgL f) * f ℓ)
  have h3 := am_avgL_smul (-2 * avgL f) f
  have h4 := am_avgL_const hd (avgL f ^ 2)
  have e0 : (fun ℓ => (f ℓ - avgL f) ^ 2) =
      fun ℓ => (f ℓ ^ 2 + (-2 * avgL f) * f ℓ) + avgL f ^ 2 := by
    funext ℓ; ring
  rw [e0, h1, h2, h3, h4]
  ring

/-! ### Level sums: a discrete supermartingale identity -/

open Classical in
/-- Telescoping over levels: if at every live row
`E_ℓ[g(child) 1_live] + E ≤ g + Y`, then summing over levels with the masses `μ_t` gives
`μ_n(g) + ∑_{t<n} μ_t(E) ≤ g(∅) + ∑_{t<n} μ_t(Y)`. -/
theorem am_tele (g E Y : ∀ t : ℕ, Word d t → ℝ)
    (h : ∀ (t : ℕ) (w : Word d t), T.live w →
      avgL (fun ℓ => if T.live (ext w ℓ) then g (t + 1) (ext w ℓ) else 0) + E t w ≤
        g t w + Y t w)
    (n : ℕ) :
    ∑ w : Word d n, (if T.live w then mass d n * g n w else 0) +
      ∑ t ∈ Finset.range n, ∑ w : Word d t, (if T.live w then mass d t * E t w else 0) ≤
    g 0 (hroot d) +
      ∑ t ∈ Finset.range n, ∑ w : Word d t, (if T.live w then mass d t * Y t w else 0) := by
  induction n with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, add_zero]
    rw [Fintype.sum_unique]
    have h0 : (default : Word d 0) = hroot d := Subsingleton.elim _ _
    rw [h0, if_pos T.live_root]
    simp [mass]
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    have hre := stab_sum_ext (d := d) (t := n) (fun u => if T.live u then
      mass d (n + 1) * g (n + 1) u else 0)
    have hstep : ∑ u : Word d (n + 1), (if T.live u then mass d (n + 1) * g (n + 1) u else 0) ≤
        ∑ w : Word d n, (if T.live w then mass d n * (g n w + Y n w - E n w) else 0) := by
      rw [← hre]
      refine Finset.sum_le_sum fun w _ => ?_
      by_cases hw : T.live w
      · rw [if_pos hw]
        have heq : ∑ ℓ : Letter d,
            (if T.live (ext w ℓ) then mass d (n + 1) * g (n + 1) (ext w ℓ) else 0) =
            mass d n * avgL (fun ℓ => if T.live (ext w ℓ) then g (n + 1) (ext w ℓ) else 0) := by
          unfold avgL
          rw [stab_mass_succ, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun ℓ _ => ?_
          split_ifs <;> ring
        rw [heq]
        have := h n w hw
        exact mul_le_mul_of_nonneg_left (by linarith) (stab_mass_nonneg n)
      · rw [if_neg hw]
        apply le_of_eq
        apply Finset.sum_eq_zero
        intro ℓ _
        rw [if_neg (fun h' => hw (T.live_of_ext w ℓ h'))]
    have hsplit : ∑ w : Word d n, (if T.live w then mass d n * (g n w + Y n w - E n w) else 0) =
        ∑ w : Word d n, (if T.live w then mass d n * g n w else 0) +
        ∑ w : Word d n, (if T.live w then mass d n * Y n w else 0) -
        ∑ w : Word d n, (if T.live w then mass d n * E n w else 0) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun w _ => ?_
      split_ifs <;> ring
    linarith

/-! ### The row of a live history -/

theorem am_z_ge (hd : 2 ≤ d) {t : ℕ} (w : Word d t) (hw : T.live w) :
    1 / (1 + lamc d) ≤ T.z w := by
  have h := T.one_sub_z_le hd w hw
  have hl := lamc_pos hd
  have : 1 / (1 + lamc d) = 1 - lamc d / (1 + lamc d) := by field_simp; ring
  linarith

theorem am_zc_ge (hd : 2 ≤ d) {t : ℕ} (w : Word d t) (π : Equiv.Perm (Fin d)) (i : Fin d) :
    1 / (1 + lamc d) ≤ T.zc w π i := by
  unfold zc
  split_ifs with h
  · exact T.am_z_ge hd _ h
  · have hl := lamc_pos hd
    rw [div_le_one (by positivity)]
    linarith

theorem am_occ_nonneg {t : ℕ} (w : Word d t) (hw : T.live w) : 0 ≤ T.occ w := by
  unfold occ; linarith [T.z_le_one w hw]

theorem am_angW_eq {t : ℕ} (w : Word d t) (hw : T.live w) (π : Equiv.Perm (Fin d)) (i : Fin d) :
    T.angW w (π, i) = (d : ℝ) * Real.sqrt (T.occ w) * Real.sqrt (1 - T.zc w π i) := by
  unfold angW
  split_ifs with h
  · rw [Real.sqrt_mul (T.am_occ_nonneg w hw)]
    unfold zc occ
    rw [if_pos h]
    ring
  · unfold zc
    rw [if_neg h]
    simp

theorem am_angW_nonneg {t : ℕ} (w : Word d t) (ℓ : Letter d) : 0 ≤ T.angW w ℓ := by
  unfold angW
  split_ifs
  · positivity
  · exact le_rfl

theorem am_parentOcc (hd : 2 ≤ d) {t : ℕ} (w : Word d t) (hw : T.live w)
    (π : Equiv.Perm (Fin d)) :
    Real.sqrt (T.occ w) ^ 2 =
      parentOcc (lamc d) (fun i => Real.sqrt (1 - T.zc w π i) ^ 2) := by
  have hocc := T.istab_occ hd w hw π
  rw [Real.sq_sqrt (T.am_occ_nonneg w hw)]
  have e : (fun i => Real.sqrt (1 - T.zc w π i) ^ 2) = fun i => 1 - T.zc w π i :=
    funext fun i => Real.sq_sqrt (by linarith [T.zc_le_one w π i])
  rw [e]
  unfold parentOcc occ
  rw [hocc]
  simp only [sub_sub_cancel]
  rw [Finset.prod_inv_distrib]
  have hP : 0 < ∏ j, T.zc w π j := Finset.prod_pos fun j _ => T.zc_pos w π j
  have hl := lamc_pos hd
  field_simp

/-- `am_local` at a live row, for each order `π`. -/
theorem am_row_local (hd : 2 ≤ d) : ∃ κ K : ℝ, 0 < κ ∧ 0 ≤ K ∧
    ∀ (N : ℕ) (T : DeletionTree d N) (t : ℕ) (w : Word d t), T.live w →
      ∀ π : Equiv.Perm (Fin d),
        κ * ∑ i, ((1 - T.zc w π i) - 1 / d) ^ 2 ≤ ∑ i, (1 - T.angW w (π, i) ^ 2) ∧
        ∑ i, (T.angW w (π, i) - 1) ^ 2 ≤ K * ∑ i, (1 - T.angW w (π, i) ^ 2) := by
  obtain ⟨κ, K, hκ, hK, hloc⟩ := am_local hd
  refine ⟨κ, K, hκ, hK, ?_⟩
  intro N T t w hw π
  have hsq : ∀ i, Real.sqrt (1 - T.zc w π i) ^ 2 = 1 - T.zc w π i :=
    fun i => Real.sq_sqrt (by linarith [T.zc_le_one w π i])
  have htb : ∀ i, Real.sqrt (1 - T.zc w π i) ^ 2 ≤ lamc d / (1 + lamc d) := by
    intro i
    rw [hsq]
    have h := T.am_zc_ge hd w π i
    have hl := lamc_pos hd
    have : 1 / (1 + lamc d) = 1 - lamc d / (1 + lamc d) := by field_simp; ring
    linarith
  have h := hloc (Real.sqrt (T.occ w)) (fun i => Real.sqrt (1 - T.zc w π i))
    (Real.sqrt_nonneg _) (fun i => Real.sqrt_nonneg _) htb (T.am_parentOcc hd w hw π)
  have hW : ∀ i, T.angW w (π, i) =
      (d : ℝ) * Real.sqrt (T.occ w) * Real.sqrt (1 - T.zc w π i) := T.am_angW_eq w hw π
  simp only [hW]
  simp only [hsq] at h
  exact h

/-- Lemma 1 (mean): `1 - E_ℓ w ≤ C (1 - E_ℓ w²)` at every live row, with `C` depending only on `d`. -/
theorem angular_mean_deficit (hd : 2 ≤ d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ) (T : DeletionTree d N) (t : ℕ) (w : Word d t), T.live w →
      1 - avgL (T.angW w) ≤ C * (1 - avgL (fun ℓ => T.angW w ℓ ^ 2)) := by
  obtain ⟨κ, K, hκ, hK, hrow⟩ := am_row_local hd
  refine ⟨(1 + K) / 2, by positivity, ?_⟩
  intro N T t w hw
  have hπ : ∀ π, ∑ i, (1 - T.angW w (π, i)) ≤ (1 + K) / 2 * ∑ i, (1 - T.angW w (π, i) ^ 2) := by
    intro π
    obtain ⟨_, h2⟩ := hrow N T t w hw π
    have e : ∑ i, (1 - T.angW w (π, i)) =
        (∑ i, (1 - T.angW w (π, i) ^ 2) + ∑ i, (T.angW w (π, i) - 1) ^ 2) / 2 := by
      rw [← Finset.sum_add_distrib, Finset.sum_div]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [e]
    nlinarith
  have hsum : ∑ π, ∑ i, (1 - T.angW w (π, i)) ≤
      (1 + K) / 2 * ∑ π, ∑ i, (1 - T.angW w (π, i) ^ 2) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun π _ => hπ π
  have e1 : 1 - avgL (T.angW w) = avgL (fun ℓ => 1 - T.angW w ℓ) := by
    have := am_avgL_sub (fun _ : Letter d => (1 : ℝ)) (T.angW w)
    rw [am_avgL_const hd] at this
    rw [this]
  have e2 : 1 - avgL (fun ℓ => T.angW w ℓ ^ 2) = avgL (fun ℓ => 1 - T.angW w ℓ ^ 2) := by
    have := am_avgL_sub (fun _ : Letter d => (1 : ℝ)) (fun ℓ => T.angW w ℓ ^ 2)
    rw [am_avgL_const hd] at this
    rw [this]
  rw [e1, e2, am_avgL_eq, am_avgL_eq]
  have hc := am_card_pos hd
  calc ((d.factorial * d : ℕ) : ℝ)⁻¹ * ∑ π, ∑ i, (1 - T.angW w (π, i))
      ≤ ((d.factorial * d : ℕ) : ℝ)⁻¹ * ((1 + K) / 2 * ∑ π, ∑ i, (1 - T.angW w (π, i) ^ 2)) :=
        mul_le_mul_of_nonneg_left hsum (inv_nonneg.2 hc.le)
    _ = (1 + K) / 2 * (((d.factorial * d : ℕ) : ℝ)⁻¹ * ∑ π, ∑ i, (1 - T.angW w (π, i) ^ 2)) := by
        ring

/-- The angular potential is bounded on attainable vacancies. -/
theorem am_Phi_le (hd : 2 ≤ d) {v : ℝ} (hv : 1 / (1 + lamc d) ≤ v) :
    am_Phi d v ≤ (am_A0 d + am_y0 d) ^ 2 := by
  have h1 := am_ang_nonneg v
  have h2 := am_ang_le hd hv
  have h3 := am_y0_nonneg d
  unfold am_Phi
  apply sq_le_sq' <;> linarith

theorem am_Phi_nonneg (v : ℝ) : 0 ≤ am_Phi d v := sq_nonneg _

/-- **Per-row variance bound** (angles.md Lemma 1, last display, averaged over orders):
`Var_ℓ(w) ≤ K₂ (E_ℓ Φ(child) - Φ(parent))` with the angular potential `Φ = (ang - y₀)²`
(failed children have vacancy `1`, angle `0`). -/
theorem am_row_var (hd : 2 ≤ d) : ∃ K₂ : ℝ, 0 ≤ K₂ ∧
    ∀ (N : ℕ) (T : DeletionTree d N) (t : ℕ) (w : Word d t), T.live w →
      avgL (fun ℓ => T.angW w ℓ ^ 2) - avgL (T.angW w) ^ 2 ≤
        K₂ * (avgL (fun ℓ => am_Phi d (T.zc w ℓ.1 ℓ.2)) - am_Phi d (T.z w)) := by
  obtain ⟨K', hK', hcore⟩ := am_core hd
  refine ⟨(d : ℝ) ^ 2 * K', by positivity, ?_⟩
  intro N T t w hw
  set y0 := am_y0 d with hy0def
  set X := am_ang (T.z w) - y0 with hX
  set c := (d : ℝ) * Real.sqrt (T.occ w) * Real.tanh (y0 - X) with hc
  have hP0 := T.am_occ_nonneg w hw
  have hP1 : T.occ w ≤ 1 := by unfold occ; linarith [T.z_pos w hw]
  have hπ : ∀ π, ∑ i, (T.angW w (π, i) - c) ^ 2 ≤
      (d : ℝ) ^ 2 * K' * ∑ i, (am_Phi d (T.zc w π i) - am_Phi d (T.z w)) := by
    intro π
    set y : Fin d → ℝ := fun i => am_ang (T.zc w π i) with hy
    have hy0 : ∀ i, 0 ≤ y i := fun i => am_ang_nonneg _
    have hyA : ∀ i, y i ≤ am_A0 d := fun i => am_ang_le hd (T.am_zc_ge hd w π i)
    have hF : am_F y = am_ang (T.z w) :=
      am_F_ang hd _ (fun i => T.zc_pos w π i) (fun i => T.zc_le_one w π i)
        (T.istab_rec hd w hw π)
    have h := hcore y hy0 hyA
    rw [hF] at h
    have hterm : ∀ i, (T.angW w (π, i) - c) ^ 2 ≤ (d : ℝ) ^ 2 * ((y i - y0) + X) ^ 2 := by
      intro i
      rw [T.am_angW_eq w hw π i, hc]
      have htanh : Real.sqrt (1 - T.zc w π i) = Real.tanh (y i) :=
        (am_tanh_ang (T.zc_pos w π i) (T.zc_le_one w π i)).symm
      rw [htanh]
      have hlip := am_tanh_lip (y i) (y0 - X)
      have e : (d : ℝ) * Real.sqrt (T.occ w) * Real.tanh (y i) -
          (d : ℝ) * Real.sqrt (T.occ w) * Real.tanh (y0 - X) =
          (d : ℝ) * Real.sqrt (T.occ w) * (Real.tanh (y i) - Real.tanh (y0 - X)) := by ring
      rw [e, mul_pow, mul_pow, Real.sq_sqrt hP0]
      have h1 : (Real.tanh (y i) - Real.tanh (y0 - X)) ^ 2 ≤ ((y i - y0) + X) ^ 2 := by
        have e2 : y i - (y0 - X) = (y i - y0) + X := by ring
        rw [← e2, ← sq_abs, ← sq_abs (y i - (y0 - X))]
        exact pow_le_pow_left₀ (abs_nonneg _) hlip 2
      have h2 : 0 ≤ (Real.tanh (y i) - Real.tanh (y0 - X)) ^ 2 := sq_nonneg _
      calc (d : ℝ) ^ 2 * T.occ w * (Real.tanh (y i) - Real.tanh (y0 - X)) ^ 2
          ≤ (d : ℝ) ^ 2 * 1 * ((y i - y0) + X) ^ 2 := by gcongr
        _ = (d : ℝ) ^ 2 * ((y i - y0) + X) ^ 2 := by ring
    calc ∑ i, (T.angW w (π, i) - c) ^ 2 ≤ ∑ i, (d : ℝ) ^ 2 * ((y i - y0) + X) ^ 2 :=
          Finset.sum_le_sum fun i _ => hterm i
      _ = (d : ℝ) ^ 2 * ∑ i, ((y i - y0) + X) ^ 2 := by rw [Finset.mul_sum]
      _ ≤ (d : ℝ) ^ 2 * (K' * ∑ i, ((y i - y0) ^ 2 - X ^ 2)) :=
          mul_le_mul_of_nonneg_left h (by positivity)
      _ = (d : ℝ) ^ 2 * K' * ∑ i, (am_Phi d (T.zc w π i) - am_Phi d (T.z w)) := by
          simp only [am_Phi, hy, hX]
          ring
  have hvar := am_var_le hd (T.angW w) c
  refine le_trans hvar ?_
  have e3 : avgL (fun ℓ => am_Phi d (T.zc w ℓ.1 ℓ.2)) - am_Phi d (T.z w) =
      avgL (fun ℓ => am_Phi d (T.zc w ℓ.1 ℓ.2) - am_Phi d (T.z w)) := by
    rw [am_avgL_sub, am_avgL_const hd]
  rw [e3, am_avgL_eq, am_avgL_eq]
  have hc0 := am_card_pos hd
  have hsum : ∑ π, ∑ i, (T.angW w (π, i) - c) ^ 2 ≤
      (d : ℝ) ^ 2 * K' * ∑ π, ∑ i, (am_Phi d (T.zc w π i) - am_Phi d (T.z w)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun π _ => hπ π
  calc ((d.factorial * d : ℕ) : ℝ)⁻¹ * ∑ π, ∑ i, (T.angW w (π, i) - c) ^ 2
      ≤ ((d.factorial * d : ℕ) : ℝ)⁻¹ *
          ((d : ℝ) ^ 2 * K' * ∑ π, ∑ i, (am_Phi d (T.zc w π i) - am_Phi d (T.z w))) :=
        mul_le_mul_of_nonneg_left hsum (inv_nonneg.2 hc0.le)
    _ = (d : ℝ) ^ 2 * K' * (((d.factorial * d : ℕ) : ℝ)⁻¹ *
          ∑ π, ∑ i, (am_Phi d (T.zc w π i) - am_Phi d (T.z w))) := by ring

open Classical in
/-- Variance budget for every horizon `n`. -/
theorem am_var_budget (hd : 2 ≤ d) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ) (T : DeletionTree d N) (n : ℕ),
    ∑ t ∈ Finset.range n, ∑ w : Word d t,
      (if T.live w then mass d t *
        (avgL (fun ℓ => T.angW w ℓ ^ 2) - avgL (T.angW w) ^ 2) else 0) ≤ C := by
  obtain ⟨K₂, hK₂, hrow⟩ := am_row_var hd
  set B := (am_A0 d + am_y0 d) ^ 2 with hB
  refine ⟨K₂ * B, by positivity, ?_⟩
  intro N T n
  have hl := lamc_pos hd
  have htele := T.am_tele (fun t w => K₂ * (B - am_Phi d (T.z w)))
    (fun t w => avgL (fun ℓ => T.angW w ℓ ^ 2) - avgL (T.angW w) ^ 2) (fun _ _ => 0) ?_ n
  · simp only [mul_zero, ite_self, Finset.sum_const_zero, add_zero] at htele
    have hg0 : 0 ≤ ∑ w : Word d n, (if T.live w then mass d n * (K₂ * (B - am_Phi d (T.z w)))
        else 0) := by
      refine Finset.sum_nonneg fun w _ => ?_
      split_ifs with hw
      · have := am_Phi_le hd (T.am_z_ge hd w hw)
        have := stab_mass_nonneg (d := d) n
        have : 0 ≤ B - am_Phi d (T.z w) := by linarith
        positivity
      · exact le_rfl
    have hroot : K₂ * (B - am_Phi d (T.z (hroot d))) ≤ K₂ * B := by
      have := am_Phi_nonneg (d := d) (T.z (hroot d))
      nlinarith
    linarith
  · intro t w hw
    have hmono : avgL (fun ℓ => if T.live (ext w ℓ) then K₂ * (B - am_Phi d (T.z (ext w ℓ)))
        else 0) ≤ avgL (fun ℓ => K₂ * (B - am_Phi d (T.zc w ℓ.1 ℓ.2))) := by
      apply am_avgL_mono
      intro ℓ
      have hzc : T.zc w ℓ.1 ℓ.2 = if T.live (ext w ℓ) then T.z (ext w ℓ) else 1 := by
        simp only [zc]
      split_ifs with hl'
      · rw [hzc, if_pos hl']
      · rw [hzc, if_neg hl']
        have : am_Phi d 1 ≤ B := am_Phi_le hd (by
          rw [div_le_one (by positivity)]; linarith)
        nlinarith
    have e : avgL (fun ℓ => K₂ * (B - am_Phi d (T.zc w ℓ.1 ℓ.2))) =
        K₂ * (B - avgL (fun ℓ => am_Phi d (T.zc w ℓ.1 ℓ.2))) := by
      rw [am_avgL_smul, am_avgL_sub, am_avgL_const hd]
    have hv := hrow N T t w hw
    rw [e] at hmono
    linarith

open Classical in
/-- Variance budget: the expected total conditional variance of the angular weight along the walk
is bounded uniformly. -/
theorem angular_variance_budget (hd : 2 ≤ d) :
    ∃ C : ℝ, ∀ (N : ℕ) (T : DeletionTree d N),
      ∑ t ∈ Finset.range N, ∑ w : Word d t,
        (if T.live w then mass d t *
          (avgL (fun ℓ => T.angW w ℓ ^ 2) - avgL (T.angW w) ^ 2) else 0) ≤ C := by
  obtain ⟨C, _, hC⟩ := am_var_budget hd
  exact ⟨C, fun N T => hC N T N⟩

/-! ### Running maxima of the products -/

theorem am_angProd_self (t : ℕ) (w : Word d t) : T.angProd t w t = 1 := by
  cases t with
  | zero => rfl
  | succ t => simp [angProd]

theorem am_angProd_ext {t : ℕ} (w : Word d t) (ℓ : Letter d) (s : ℕ) :
    T.angProd (t + 1) (ext w ℓ) s = if s ≤ t then T.angProd t w s * T.angW w ℓ else 1 := by
  simp only [angProd, ext, Fin.tail_cons, Fin.cons_zero]

theorem am_angMax_ge_one (t : ℕ) (w : Word d t) : 1 ≤ T.angMax t w := by
  unfold angMax
  calc (1 : ℝ) = T.angProd t w t := (T.am_angProd_self t w).symm
    _ ≤ _ := Finset.le_sup' (fun s => T.angProd t w s) (Finset.mem_range.2 (by omega))

theorem am_angMax_zero (w : Word d 0) : T.angMax 0 w = 1 := by
  unfold angMax
  simp [angProd]

/-- `R_{t+1} = max(1, R_t w_t)`. -/
theorem am_angMax_ext {t : ℕ} (w : Word d t) (ℓ : Letter d) :
    T.angMax (t + 1) (ext w ℓ) = max 1 (T.angMax t w * T.angW w ℓ) := by
  have ha := T.am_angW_nonneg w ℓ
  apply le_antisymm
  · unfold angMax
    apply Finset.sup'_le
    intro s hs
    rw [T.am_angProd_ext]
    split_ifs with h
    · apply le_max_of_le_right
      apply mul_le_mul_of_nonneg_right _ ha
      exact Finset.le_sup' (fun s => T.angProd t w s) (Finset.mem_range.2 (by omega))
    · exact le_max_left _ _
  · apply max_le
    · unfold angMax
      apply Finset.le_sup'_of_le _ (Finset.mem_range.2 (by omega : t + 1 < t + 1 + 1))
      rw [T.am_angProd_ext, if_neg (by omega)]
    · obtain ⟨s, hs, heq⟩ := Finset.exists_mem_eq_sup' (⟨0, by simp⟩ : (Finset.range (t + 1)).Nonempty)
        (fun s => T.angProd t w s)
      have hR : T.angMax t w = T.angProd t w s := heq
      rw [hR]
      unfold angMax
      have hs' : s ≤ t := by have := Finset.mem_range.1 hs; omega
      apply Finset.le_sup'_of_le _ (Finset.mem_range.2 (by omega : s < t + 1 + 1))
      rw [T.am_angProd_ext, if_pos hs']

/-- `E_ℓ w² ≤ 1` at a live row. -/
theorem am_avgL_sq_le_one (hd : 2 ≤ d) : ∀ (N : ℕ) (T : DeletionTree d N) (t : ℕ) (w : Word d t),
    T.live w → avgL (fun ℓ => T.angW w ℓ ^ 2) ≤ 1 := by
  obtain ⟨κ, K, hκ, hK, hrow⟩ := am_row_local hd
  intro N T t w hw
  have hπ : ∀ π, ∑ i, T.angW w (π, i) ^ 2 ≤ d := by
    intro π
    have h1 := (hrow N T t w hw π).1
    have h0 : 0 ≤ κ * ∑ i, ((1 - T.zc w π i) - 1 / d) ^ 2 :=
      mul_nonneg hκ.le (Finset.sum_nonneg fun i _ => sq_nonneg _)
    have e : ∑ i, (1 - T.angW w (π, i) ^ 2) = d - ∑ i, T.angW w (π, i) ^ 2 := by
      simp [Finset.sum_sub_distrib]
    linarith
  rw [am_avgL_eq]
  have hc := am_card_pos hd
  have hs : ∑ π : Equiv.Perm (Fin d), ∑ i, T.angW w (π, i) ^ 2 ≤
      ∑ _π : Equiv.Perm (Fin d), (d : ℝ) := Finset.sum_le_sum fun π _ => hπ π
  have hcard : ∑ _π : Equiv.Perm (Fin d), (d : ℝ) = ((d.factorial * d : ℕ) : ℝ) := by
    simp [Finset.sum_const, Finset.card_univ, Fintype.card_perm]
  rw [hcard] at hs
  calc ((d.factorial * d : ℕ) : ℝ)⁻¹ * ∑ π, ∑ i, T.angW w (π, i) ^ 2
      ≤ ((d.factorial * d : ℕ) : ℝ)⁻¹ * ((d.factorial * d : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_left hs (inv_nonneg.2 hc.le)
    _ = 1 := inv_mul_cancel₀ hc.ne'

/-- The one-step drift of `ψ(R) = (R-1)²` (angles.md Theorem 2): above `r₀` it gains
`R² D/2`, below `r₀` it costs at most `r₀² Var`. -/
theorem am_drift (hd : 2 ≤ d) (f : Letter d → ℝ) (hf : ∀ ℓ, 0 ≤ f ℓ) (C₁ r₀ R : ℝ)
    (hr₀ : 4 * C₁ ≤ r₀) (hR : 1 ≤ R)
    (hmean : 1 - avgL f ≤ C₁ * (1 - avgL (fun ℓ => f ℓ ^ 2)))
    (hD : avgL (fun ℓ => f ℓ ^ 2) ≤ 1) :
    avgL (fun ℓ => (max 1 (R * f ℓ) - 1) ^ 2) +
      (if r₀ ≤ R then R ^ 2 * (1 - avgL (fun ℓ => f ℓ ^ 2)) / 2 else 0) ≤
    (R - 1) ^ 2 + r₀ ^ 2 * (avgL (fun ℓ => f ℓ ^ 2) - avgL f ^ 2) := by
  have hvar0 : 0 ≤ avgL (fun ℓ => f ℓ ^ 2) - avgL f ^ 2 := by
    rw [← am_var_eq hd f]; exact am_avgL_nonneg fun ℓ => sq_nonneg _
  have hm0 : 0 ≤ avgL f := am_avgL_nonneg hf
  have hm1 : avgL f ≤ 1 := by nlinarith
  split_ifs with hRr
  · have h1 : avgL (fun ℓ => (max 1 (R * f ℓ) - 1) ^ 2) ≤ avgL (fun ℓ => (R * f ℓ - 1) ^ 2) := by
      apply am_avgL_mono
      intro ℓ
      rcases le_total 1 (R * f ℓ) with h | h
      · rw [max_eq_right h]
      · rw [max_eq_left h, sub_self, zero_pow two_ne_zero]
        exact sq_nonneg _
    have h2 : avgL (fun ℓ => (R * f ℓ - 1) ^ 2) =
        R ^ 2 * avgL (fun ℓ => f ℓ ^ 2) - 2 * R * avgL f + 1 := by
      have e0 : (fun ℓ => (R * f ℓ - 1) ^ 2) =
          fun ℓ => (R ^ 2 * f ℓ ^ 2 + (-2 * R) * f ℓ) + 1 := by
        funext ℓ; ring
      rw [e0, am_avgL_add, am_avgL_add, am_avgL_smul (R ^ 2), am_avgL_smul, am_avgL_const hd]
      ring
    have hD0 : 0 ≤ 1 - avgL (fun ℓ => f ℓ ^ 2) := by linarith
    have hk : 2 * R * (1 - avgL f) ≤ R ^ 2 * (1 - avgL (fun ℓ => f ℓ ^ 2)) / 2 := by
      have h3 := mul_le_mul_of_nonneg_left hmean (by linarith : (0 : ℝ) ≤ 2 * R)
      have h4 : 2 * R * (C₁ * (1 - avgL (fun ℓ => f ℓ ^ 2))) ≤
          R ^ 2 * (1 - avgL (fun ℓ => f ℓ ^ 2)) / 2 := by
        have : 0 ≤ R * (1 - avgL (fun ℓ => f ℓ ^ 2)) * (R - 4 * C₁) :=
          mul_nonneg (mul_nonneg (by linarith) hD0) (by linarith)
        nlinarith
      linarith
    nlinarith [mul_nonneg (sq_nonneg r₀) hvar0]
  · have hRr' : R < r₀ := lt_of_not_ge hRr
    have hpt : ∀ ℓ, (max 1 (R * f ℓ) - 1) ^ 2 ≤
        (max 1 (R * avgL f) - 1) ^ 2 + 2 * (max 1 (R * avgL f) - 1) * R * (f ℓ - avgL f) +
          R ^ 2 * (f ℓ - avgL f) ^ 2 := by
      intro ℓ
      rcases le_total 1 (R * avgL f) with h | h <;> rcases le_total 1 (R * f ℓ) with h' | h'
      · rw [max_eq_right h, max_eq_right h']; nlinarith
      · rw [max_eq_right h, max_eq_left h']; nlinarith [sq_nonneg (R * f ℓ - R * avgL f)]
      · rw [max_eq_left h, max_eq_right h']; nlinarith
      · rw [max_eq_left h, max_eq_left h']; nlinarith [sq_nonneg (R * f ℓ - R * avgL f)]
    have hav := am_avgL_mono hpt
    have e : avgL (fun ℓ => (max 1 (R * avgL f) - 1) ^ 2 +
        2 * (max 1 (R * avgL f) - 1) * R * (f ℓ - avgL f) + R ^ 2 * (f ℓ - avgL f) ^ 2) =
        (max 1 (R * avgL f) - 1) ^ 2 + R ^ 2 * (avgL (fun ℓ => f ℓ ^ 2) - avgL f ^ 2) := by
      rw [am_avgL_add, am_avgL_add, am_avgL_const hd, am_avgL_smul, am_avgL_smul, am_var_eq hd,
        am_avgL_sub, am_avgL_const hd]
      ring
    rw [e] at hav
    have hk0 : 0 ≤ max 1 (R * avgL f) - 1 := by linarith [le_max_left 1 (R * avgL f)]
    have hk1 : max 1 (R * avgL f) - 1 ≤ R - 1 := by
      have : R * avgL f ≤ R := by nlinarith
      have := max_le hR this
      linarith
    have hR2 : R ^ 2 ≤ r₀ ^ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right hR2 hvar0, mul_le_mul hk1 hk1 hk0 (by linarith)]

open Classical in
/-- The total live mass at every level is at most one. -/
theorem am_live_mass (hd : 2 ≤ d) (n : ℕ) :
    ∑ w : Word d n, (if T.live w then mass d n * 1 else 0) ≤ 1 := by
  have h := T.am_tele (fun _ _ => 1) (fun _ _ => 0) (fun _ _ => 0) ?_ n
  · simp only [mul_zero, ite_self, Finset.sum_const_zero, add_zero] at h
    exact h
  · intro t w _
    have : avgL (fun ℓ => if T.live (ext w ℓ) then (1 : ℝ) else 0) ≤ avgL (fun _ => (1 : ℝ)) :=
      am_avgL_mono fun ℓ => by split_ifs <;> norm_num
    rw [am_avgL_const hd] at this
    linarith

/-- The gain `R² D / 2` of the drift on rows with `R ≥ r₀`. -/
noncomputable def am_gain (r₀ : ℝ) {t : ℕ} (w : Word d t) : ℝ :=
  if r₀ ≤ T.angMax t w then T.angMax t w ^ 2 * (1 - avgL (fun ℓ => T.angW w ℓ ^ 2)) / 2 else 0

theorem am_gain_nonneg (hd : 2 ≤ d) (r₀ : ℝ) {t : ℕ} (w : Word d t) (hw : T.live w) :
    0 ≤ T.am_gain r₀ w := by
  have hD : 0 ≤ 1 - avgL (fun ℓ => T.angW w ℓ ^ 2) := by
    linarith [am_avgL_sq_le_one hd N T t w hw]
  unfold am_gain
  split_ifs
  · positivity
  · exact le_rfl

open Classical in
/-- **The supermartingale bound for `ψ(R) = (R-1)²`** (angles.md Theorem 2):
`μ_n(ψ(R_n)) + ∑_{t<n} μ_t(R_t² D_t 1_{R_t ≥ r₀}/2) ≤ C` uniformly. -/
theorem am_max_tele (hd : 2 ≤ d) : ∃ r₀ C : ℝ, 1 ≤ r₀ ∧ 0 ≤ C ∧
    ∀ (N : ℕ) (T : DeletionTree d N) (n : ℕ),
      ∑ w : Word d n, (if T.live w then mass d n * (T.angMax n w - 1) ^ 2 else 0) +
      ∑ t ∈ Finset.range n, ∑ w : Word d t,
        (if T.live w then mass d t * T.am_gain r₀ w else 0) ≤ C := by
  obtain ⟨C₁, _, hmean⟩ := angular_mean_deficit hd
  obtain ⟨CV, hCV, hbud⟩ := am_var_budget hd
  refine ⟨max 1 (4 * C₁), max 1 (4 * C₁) ^ 2 * CV, le_max_left _ _, by positivity, ?_⟩
  intro N T n
  set r₀ := max 1 (4 * C₁) with hr₀
  have h := T.am_tele (fun t w => (T.angMax t w - 1) ^ 2) (fun t w => T.am_gain r₀ w)
    (fun t w => r₀ ^ 2 * (avgL (fun ℓ => T.angW w ℓ ^ 2) - avgL (T.angW w) ^ 2)) ?_ n
  · have hroot : (T.angMax 0 (hroot d) - 1) ^ 2 = 0 := by rw [T.am_angMax_zero]; ring
    have hY : ∑ t ∈ Finset.range n, ∑ w : Word d t, (if T.live w then mass d t *
        (r₀ ^ 2 * (avgL (fun ℓ => T.angW w ℓ ^ 2) - avgL (T.angW w) ^ 2)) else 0) =
        r₀ ^ 2 * ∑ t ∈ Finset.range n, ∑ w : Word d t, (if T.live w then mass d t *
        (avgL (fun ℓ => T.angW w ℓ ^ 2) - avgL (T.angW w) ^ 2) else 0) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun w _ => ?_
      split_ifs <;> ring
    have hb := hbud N T n
    rw [hroot, hY] at h
    nlinarith [mul_le_mul_of_nonneg_left hb (sq_nonneg r₀)]
  · intro t w hw
    have hR := T.am_angMax_ge_one t w
    have hmono : avgL (fun ℓ => if T.live (ext w ℓ) then (T.angMax (t + 1) (ext w ℓ) - 1) ^ 2
        else 0) ≤ avgL (fun ℓ => (max 1 (T.angMax t w * T.angW w ℓ) - 1) ^ 2) := by
      apply am_avgL_mono
      intro ℓ
      split_ifs
      · rw [T.am_angMax_ext]
      · exact sq_nonneg _
    have hdrift := am_drift hd (T.angW w) (T.am_angW_nonneg w) C₁ r₀ (T.angMax t w)
      (le_max_right _ _) hR (hmean N T t w hw) (am_avgL_sq_le_one hd N T t w hw)
    have hg : T.am_gain r₀ w = if r₀ ≤ T.angMax t w then
        T.angMax t w ^ 2 * (1 - avgL (fun ℓ => T.angW w ℓ ^ 2)) / 2 else 0 := rfl
    rw [hg]
    linarith

/-- At a row with a failed slot the angular deficit is bounded below. -/
theorem am_fail_deficit (hd : 2 ≤ d) : ∃ c₁ : ℝ, 0 < c₁ ∧
    ∀ (N : ℕ) (T : DeletionTree d N) (t : ℕ) (w : Word d t), T.live w → T.FailRow w →
      c₁ ≤ 1 - avgL (fun ℓ => T.angW w ℓ ^ 2) := by
  obtain ⟨κ, K, hκ, _, hrow⟩ := am_row_local hd
  have hc := am_card_pos hd
  have hdpos : (0 : ℝ) < d := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  refine ⟨((d.factorial * d : ℕ) : ℝ)⁻¹ * (κ * (1 / (d : ℝ)) ^ 2), by positivity, ?_⟩
  rintro N T t w hw ⟨⟨π₀, i₀⟩, hnl⟩
  have hπ0 : ∀ π, 0 ≤ ∑ i, (1 - T.angW w (π, i) ^ 2) := fun π =>
    le_trans (mul_nonneg hκ.le (Finset.sum_nonneg fun i _ => sq_nonneg _)) (hrow N T t w hw π).1
  have hzc : T.zc w π₀ i₀ = 1 := by unfold zc; rw [if_neg hnl]
  have hQ : (1 / (d : ℝ)) ^ 2 ≤ ∑ i, ((1 - T.zc w π₀ i) - 1 / d) ^ 2 := by
    have := Finset.single_le_sum (f := fun i => ((1 - T.zc w π₀ i) - 1 / (d : ℝ)) ^ 2)
      (fun i _ => sq_nonneg _) (Finset.mem_univ i₀)
    simp only [hzc] at this
    have e : ((1 : ℝ) - 1 - 1 / d) ^ 2 = (1 / (d : ℝ)) ^ 2 := by ring
    linarith
  have h0 : κ * (1 / (d : ℝ)) ^ 2 ≤ ∑ i, (1 - T.angW w (π₀, i) ^ 2) :=
    le_trans (mul_le_mul_of_nonneg_left hQ hκ.le) (hrow N T t w hw π₀).1
  have hsum : κ * (1 / (d : ℝ)) ^ 2 ≤ ∑ π, ∑ i, (1 - T.angW w (π, i) ^ 2) :=
    le_trans h0 (Finset.single_le_sum (f := fun π => ∑ i, (1 - T.angW w (π, i) ^ 2))
      (fun π _ => hπ0 π) (Finset.mem_univ π₀))
  have e2 : 1 - avgL (fun ℓ => T.angW w ℓ ^ 2) = avgL (fun ℓ => 1 - T.angW w ℓ ^ 2) := by
    have := am_avgL_sub (fun _ : Letter d => (1 : ℝ)) (fun ℓ => T.angW w ℓ ^ 2)
    rw [am_avgL_const hd] at this
    rw [this]
  rw [e2, am_avgL_eq]
  exact mul_le_mul_of_nonneg_left hsum (inv_nonneg.2 hc.le)

open Classical in
/-- The total mass of rows with a failed slot is at most `d!·d` (each such row loses at least a
`1/(d!d)` fraction of its mass to failure, and the total failure mass is at most one). -/
theorem am_fail_mass (hd : 2 ≤ d) (n : ℕ) :
    ∑ t ∈ Finset.range n, ∑ w : Word d t,
      (if T.live w then mass d t * (if T.FailRow w then 1 else 0) else 0) ≤
      ((d.factorial * d : ℕ) : ℝ) := by
  have hc := am_card_pos hd
  have h := T.am_tele (fun _ _ => 1)
    (fun t w => (if T.FailRow w then 1 else 0) / ((d.factorial * d : ℕ) : ℝ)) (fun _ _ => 0) ?_ n
  · simp only [mul_zero, ite_self, Finset.sum_const_zero, add_zero] at h
    have hg0 : 0 ≤ ∑ w : Word d n, (if T.live w then mass d n * 1 else 0) :=
      Finset.sum_nonneg fun w _ => by
        split_ifs
        · have := stab_mass_nonneg (d := d) n; positivity
        · exact le_rfl
    have e : ∑ t ∈ Finset.range n, ∑ w : Word d t,
        (if T.live w then mass d t * (if T.FailRow w then 1 else 0) else 0) =
        ((d.factorial * d : ℕ) : ℝ) * ∑ t ∈ Finset.range n, ∑ w : Word d t,
        (if T.live w then mass d t *
          ((if T.FailRow w then 1 else 0) / ((d.factorial * d : ℕ) : ℝ)) else 0) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun w _ => ?_
      split_ifs
      · field_simp
      · field_simp
      · ring
    rw [e]
    have h2 : ∑ t ∈ Finset.range n, ∑ w : Word d t, (if T.live w then mass d t *
        ((if T.FailRow w then 1 else 0) / ((d.factorial * d : ℕ) : ℝ)) else 0) ≤ 1 := by
      linarith
    calc ((d.factorial * d : ℕ) : ℝ) * _ ≤ ((d.factorial * d : ℕ) : ℝ) * 1 :=
          mul_le_mul_of_nonneg_left h2 hc.le
      _ = _ := mul_one _
  · intro t w _
    by_cases hf : T.FailRow w
    · obtain ⟨ℓ₀, hℓ₀⟩ := hf
      rw [if_pos ⟨ℓ₀, hℓ₀⟩]
      have hs : ∑ ℓ, (if T.live (ext w ℓ) then (1 : ℝ) else 0) ≤
          ((d.factorial * d : ℕ) : ℝ) - 1 := by
        have h1 : 1 ≤ ∑ ℓ, (1 - if T.live (ext w ℓ) then (1 : ℝ) else 0) := by
          have := Finset.single_le_sum (f := fun ℓ => 1 - if T.live (ext w ℓ) then (1 : ℝ) else 0)
            (fun ℓ _ => by split_ifs <;> norm_num) (Finset.mem_univ ℓ₀)
          simp only [if_neg hℓ₀] at this
          linarith
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
          am_card_letter] at h1
        linarith
      unfold avgL
      have h3 := mul_le_mul_of_nonneg_left hs (inv_nonneg.2 hc.le)
      have e : ((d.factorial * d : ℕ) : ℝ)⁻¹ * (((d.factorial * d : ℕ) : ℝ) - 1) +
          1 / ((d.factorial * d : ℕ) : ℝ) = 1 := by
        field_simp
        ring
      linarith
    · rw [if_neg hf]
      have : avgL (fun ℓ => if T.live (ext w ℓ) then (1 : ℝ) else 0) ≤ avgL (fun _ => (1 : ℝ)) :=
        am_avgL_mono fun ℓ => by split_ifs <;> norm_num
      rw [am_avgL_const hd] at this
      simp only [zero_div, add_zero]
      linarith

open Classical in
/-- **angles.md Theorem 2 (fixed times).** -/
theorem angular_max_moment (hd : 2 ≤ d) :
    ∃ C : ℝ, ∀ (N : ℕ) (T : DeletionTree d N) (t : ℕ),
      ∑ w : Word d t, (if T.live w then mass d t * T.angMax t w ^ 2 else 0) ≤ C := by
  obtain ⟨r₀, C, _, _, hmax⟩ := am_max_tele hd
  refine ⟨2 * C + 2, ?_⟩
  intro N T t
  have h1 := hmax N T t
  have hE : 0 ≤ ∑ s ∈ Finset.range t, ∑ w : Word d s,
      (if T.live w then mass d s * T.am_gain r₀ w else 0) := by
    refine Finset.sum_nonneg fun s _ => Finset.sum_nonneg fun w _ => ?_
    split_ifs with hw
    · have := stab_mass_nonneg (d := d) s
      have := T.am_gain_nonneg hd r₀ w hw
      positivity
    · exact le_rfl
  have hL := T.am_live_mass hd t
  have hpt : ∀ w : Word d t, (if T.live w then mass d t * T.angMax t w ^ 2 else 0) ≤
      2 * (if T.live w then mass d t * (T.angMax t w - 1) ^ 2 else 0) +
        2 * (if T.live w then mass d t * 1 else 0) := by
    intro w
    split_ifs
    · have hm := stab_mass_nonneg (d := d) t
      nlinarith [mul_nonneg hm (sq_nonneg (T.angMax t w - 2))]
    · norm_num
  calc ∑ w : Word d t, (if T.live w then mass d t * T.angMax t w ^ 2 else 0)
      ≤ ∑ w : Word d t, (2 * (if T.live w then mass d t * (T.angMax t w - 1) ^ 2 else 0) +
          2 * (if T.live w then mass d t * 1 else 0)) := Finset.sum_le_sum fun w _ => hpt w
    _ = 2 * ∑ w : Word d t, (if T.live w then mass d t * (T.angMax t w - 1) ^ 2 else 0) +
          2 * ∑ w : Word d t, (if T.live w then mass d t * 1 else 0) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ 2 * C + 2 := by linarith

open Classical in
/-- **angles.md Theorem 2 (failure rows).** -/
theorem angular_max_fail (hd : 2 ≤ d) :
    ∃ C : ℝ, ∀ (N : ℕ) (T : DeletionTree d N),
      ∑ t ∈ Finset.range N, ∑ w : Word d t,
        (if T.live w ∧ T.FailRow w then mass d t * T.angMax t w ^ 2 else 0) ≤ C := by
  obtain ⟨r₀, C, hr₀, _, hmax⟩ := am_max_tele hd
  obtain ⟨c₁, hc₁, hfail⟩ := am_fail_deficit hd
  refine ⟨2 / c₁ * C + r₀ ^ 2 * ((d.factorial * d : ℕ) : ℝ), ?_⟩
  intro N T
  have h1 := hmax N T N
  have hg0 : 0 ≤ ∑ w : Word d N, (if T.live w then mass d N * (T.angMax N w - 1) ^ 2 else 0) := by
    refine Finset.sum_nonneg fun w _ => ?_
    split_ifs
    · have := stab_mass_nonneg (d := d) N
      positivity
    · exact le_rfl
  have hE : ∑ t ∈ Finset.range N, ∑ w : Word d t,
      (if T.live w then mass d t * T.am_gain r₀ w else 0) ≤ C := by linarith
  have hF := T.am_fail_mass hd N
  have hpt : ∀ (t : ℕ) (w : Word d t),
      (if T.live w ∧ T.FailRow w then mass d t * T.angMax t w ^ 2 else 0) ≤
      2 / c₁ * (if T.live w then mass d t * T.am_gain r₀ w else 0) +
        r₀ ^ 2 * (if T.live w then mass d t * (if T.FailRow w then 1 else 0) else 0) := by
    intro t w
    have hm := stab_mass_nonneg (d := d) t
    by_cases hw : T.live w
    · have hR := T.am_angMax_ge_one t w
      have hE0 := T.am_gain_nonneg hd r₀ w hw
      by_cases hf : T.FailRow w
      · rw [if_pos ⟨hw, hf⟩, if_pos hw, if_pos hw, if_pos hf]
        have hD := hfail N T t w hw hf
        have hkey : T.angMax t w ^ 2 ≤ 2 / c₁ * T.am_gain r₀ w + r₀ ^ 2 := by
          unfold am_gain
          split_ifs with hRr
          · have e : 2 / c₁ * (T.angMax t w ^ 2 * (1 - avgL (fun ℓ => T.angW w ℓ ^ 2)) / 2) =
                T.angMax t w ^ 2 * (1 - avgL (fun ℓ => T.angW w ℓ ^ 2)) / c₁ := by
              field_simp
            rw [e]
            have h2 : T.angMax t w ^ 2 ≤
                T.angMax t w ^ 2 * (1 - avgL (fun ℓ => T.angW w ℓ ^ 2)) / c₁ := by
              rw [le_div_iff₀ hc₁]
              exact mul_le_mul_of_nonneg_left hD (sq_nonneg _)
            nlinarith [sq_nonneg r₀]
          · have hlt : T.angMax t w < r₀ := lt_of_not_ge hRr
            nlinarith
        nlinarith [mul_le_mul_of_nonneg_left hkey hm]
      · rw [if_neg (fun h => hf h.2), if_pos hw, if_pos hw, if_neg hf]
        have : 0 ≤ 2 / c₁ * (mass d t * T.am_gain r₀ w) := by positivity
        linarith
    · rw [if_neg (fun h => hw h.1), if_neg hw, if_neg hw]
      norm_num
  calc ∑ t ∈ Finset.range N, ∑ w : Word d t,
        (if T.live w ∧ T.FailRow w then mass d t * T.angMax t w ^ 2 else 0)
      ≤ ∑ t ∈ Finset.range N, ∑ w : Word d t,
        (2 / c₁ * (if T.live w then mass d t * T.am_gain r₀ w else 0) +
          r₀ ^ 2 * (if T.live w then mass d t * (if T.FailRow w then 1 else 0) else 0)) :=
        Finset.sum_le_sum fun t _ => Finset.sum_le_sum fun w _ => hpt t w
    _ = 2 / c₁ * ∑ t ∈ Finset.range N, ∑ w : Word d t,
          (if T.live w then mass d t * T.am_gain r₀ w else 0) +
        r₀ ^ 2 * ∑ t ∈ Finset.range N, ∑ w : Word d t,
          (if T.live w then mass d t * (if T.FailRow w then 1 else 0) else 0) := by
        simp only [Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ 2 / c₁ * C + r₀ ^ 2 * ((d.factorial * d : ℕ) : ℝ) := by
        have hc2 : 0 ≤ 2 / c₁ := by positivity
        gcongr

end DeletionTree

end CritFPTAS
