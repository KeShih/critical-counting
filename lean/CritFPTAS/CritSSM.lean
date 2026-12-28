import CritFPTAS.AngularMax

/-!
# Critical strong spatial mixing on deletion trees (rate `R^{-1/2}`)

Sources: `proof/angles.md` §4 (the modulus `b(1 - c b²)`), `proof/arms.md` (A5) (repair R-A5,
reviewer C-2: uniform critical SSM on trees, activities `≤ λ_c`, rate `C_d R^{-1/2}`), and the
`J_R = 0` rows of `proof/scale.md` Lemma 1 (children within `δ_R` of the fixed point).

Two deletion trees whose liveness structure agrees through depth `R` below two live histories have
root vacancies within `C/√(R+1)`; in particular a live history all of whose extensions of length
`≤ R` are live has vacancy within `C/√(R+1)` of the critical value `q = (d-1)/d`. At criticality the
rate cannot be exponential (C-2 found changes near `10⁻²` persisting to `R = 4096`).
-/

namespace CritFPTAS

theorem cs_tanh_nonneg {u : ℝ} (hu : 0 ≤ u) : 0 ≤ Real.tanh u := by
  rw [Real.tanh_eq_sinh_div_cosh]
  exact div_nonneg (Real.sinh_nonneg_iff.2 hu) (Real.cosh_pos u).le

theorem cs_cosh_A0_sq {d : ℕ} (hd : 2 ≤ d) : Real.cosh (am_A0 d) ^ 2 = 1 + lamc d := by
  rw [Real.cosh_sq', am_A0, Real.sinh_arsinh, Real.sq_sqrt (lamc_pos hd).le]

theorem cs_A0_pos {d : ℕ} (hd : 2 ≤ d) : 0 < am_A0 d := by
  unfold am_A0
  rw [Real.arsinh_pos_iff]
  exact Real.sqrt_pos.2 (lamc_pos hd)

/-- Lower mean-value bound for `tanh` on `[0, A₀]`. -/
theorem cs_tanh_sub_ge {d : ℕ} (hd : 2 ≤ d) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (hb : b ≤ am_A0 d) : (b - a) / (1 + lamc d) ≤ Real.tanh b - Real.tanh a := by
  have hc : Continuous Real.tanh :=
    continuous_iff_continuousAt.2 fun x => (am_hasDerivAt_tanh x).continuousAt
  obtain ⟨c, hc1, hc2⟩ := exists_hasDerivAt_eq_slope Real.tanh (fun x => 1 / Real.cosh x ^ 2) hab
    hc.continuousOn (fun x _ => am_hasDerivAt_tanh x)
  have hl := lamc_pos hd
  have hcosh : Real.cosh c ^ 2 ≤ 1 + lamc d := by
    have h1 : Real.cosh c ≤ Real.cosh (am_A0 d) := by
      rw [Real.cosh_le_cosh, abs_of_nonneg (by linarith [hc1.1]),
        abs_of_nonneg (by linarith [hc1.2])]
      linarith [hc1.2]
    have h0 := Real.cosh_pos c
    rw [← cs_cosh_A0_sq hd]
    exact pow_le_pow_left₀ h0.le h1 2
  have hba : 0 < b - a := by linarith
  have heq : Real.tanh b - Real.tanh a = (1 / Real.cosh c ^ 2) * (b - a) := by
    rw [hc2]; field_simp
  have hc0 : 0 < Real.cosh c ^ 2 := by have := Real.cosh_pos c; positivity
  have h3 : 1 / (1 + lamc d) ≤ 1 / Real.cosh c ^ 2 := one_div_le_one_div_of_le hc0 hcosh
  rw [heq]
  calc (b - a) / (1 + lamc d) = (1 / (1 + lamc d)) * (b - a) := by ring
    _ ≤ (1 / Real.cosh c ^ 2) * (b - a) := mul_le_mul_of_nonneg_right h3 hba.le

theorem cs_tanh_sq_sub_ge {d : ℕ} (hd : 2 ≤ d) {a b : ℝ} (ha0 : 0 ≤ a) (haA : a ≤ am_A0 d)
    (hb0 : 0 ≤ b) (hbA : b ≤ am_A0 d) :
    (a - b) ^ 2 / (1 + lamc d) ^ 2 ≤ (Real.tanh a - Real.tanh b) ^ 2 := by
  have hl := lamc_pos hd
  rcases lt_trichotomy a b with h | h | h
  · have h1 := cs_tanh_sub_ge hd ha0 h hbA
    have h2 : 0 ≤ (b - a) / (1 + lamc d) := div_nonneg (by linarith) (by linarith)
    calc (a - b) ^ 2 / (1 + lamc d) ^ 2 = ((b - a) / (1 + lamc d)) ^ 2 := by
          rw [div_pow]; ring
      _ ≤ (Real.tanh b - Real.tanh a) ^ 2 := pow_le_pow_left₀ h2 h1 2
      _ = (Real.tanh a - Real.tanh b) ^ 2 := by ring
  · subst h; simp
  · have h1 := cs_tanh_sub_ge hd hb0 h haA
    have h2 : 0 ≤ (a - b) / (1 + lamc d) := div_nonneg (by linarith) (by linarith)
    calc (a - b) ^ 2 / (1 + lamc d) ^ 2 = ((a - b) / (1 + lamc d)) ^ 2 := by
          rw [div_pow]
      _ ≤ (Real.tanh a - Real.tanh b) ^ 2 := pow_le_pow_left₀ h2 h1 2

theorem cs_tanh_y0_sq {d : ℕ} (hd : 2 ≤ d) : Real.tanh (am_y0 d) ^ 2 = 1 / d := by
  have hl := lamc_pos hd
  have hq := qd_pos hd
  have hx : 0 ≤ lamc d * qd d ^ d := by positivity
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have h1 : (d : ℝ) - 1 ≠ 0 := by linarith
  have h2 : (d : ℝ) ≠ 0 := by linarith
  rw [am_y0, Real.tanh_arsinh, div_pow, Real.sq_sqrt hx, Real.sq_sqrt (by positivity),
    lamc_mul_qd_pow hd]
  field_simp
  ring_nf
  exact mul_inv_cancel₀ h2

/-- The gap of `tanh²` from `1/d`, linear in the distance to the critical angle. -/
theorem cs_gap {d : ℕ} (hd : 2 ≤ d) {u : ℝ} (hu0 : 0 ≤ u) (huA : u ≤ am_A0 d) :
    (u - am_y0 d) ^ 2 / ((d : ℝ) * (1 + lamc d) ^ 2) ≤ (Real.tanh u ^ 2 - 1 / d) ^ 2 := by
  have hl := lamc_pos hd
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have h1 := cs_tanh_sq_sub_ge hd hu0 huA (am_y0_nonneg d) (am_y0_le_A0 hd)
  have ht0 := cs_tanh_nonneg hu0
  have ht1 := cs_tanh_nonneg (am_y0_nonneg d)
  have hy := cs_tanh_y0_sq hd
  have h2 : 1 / (d : ℝ) ≤ (Real.tanh u + Real.tanh (am_y0 d)) ^ 2 := by
    rw [← hy]; nlinarith
  have e : Real.tanh u ^ 2 - 1 / d =
      (Real.tanh u - Real.tanh (am_y0 d)) * (Real.tanh u + Real.tanh (am_y0 d)) := by
    rw [← hy]; ring
  rw [e, mul_pow]
  calc (u - am_y0 d) ^ 2 / ((d : ℝ) * (1 + lamc d) ^ 2)
      = ((u - am_y0 d) ^ 2 / (1 + lamc d) ^ 2) * (1 / d) := by
        field_simp
    _ ≤ (Real.tanh u - Real.tanh (am_y0 d)) ^ 2 * (Real.tanh u + Real.tanh (am_y0 d)) ^ 2 :=
        mul_le_mul h1 h2 (by positivity) (sq_nonneg _)

/-- `|tanh² a - tanh² b| ≤ 2|a - b|`. -/
theorem cs_tanh_sq_lip (a b : ℝ) : |Real.tanh a ^ 2 - Real.tanh b ^ 2| ≤ 2 * |a - b| := by
  have e : Real.tanh a ^ 2 - Real.tanh b ^ 2 =
      (Real.tanh a - Real.tanh b) * (Real.tanh a + Real.tanh b) := by ring
  rw [e, abs_mul]
  have h1 := am_tanh_lip a b
  have h2 : |Real.tanh a + Real.tanh b| ≤ 2 := by
    have := Real.abs_tanh_lt_one a
    have := Real.abs_tanh_lt_one b
    calc |Real.tanh a + Real.tanh b| ≤ |Real.tanh a| + |Real.tanh b| := abs_add_le _ _
      _ ≤ 2 := by linarith
  calc |Real.tanh a - Real.tanh b| * |Real.tanh a + Real.tanh b| ≤ |a - b| * 2 :=
        mul_le_mul h1 h2 (abs_nonneg _) (abs_nonneg _)
    _ = 2 * |a - b| := by ring

/-- Gradient bound: at a point of `[0, A₀]^d`, `∑_i |∂_i F| = τ ∑ tanh u_i ≤ 1 - κ ∑(tanh² u_i - 1/d)²`. -/
theorem cs_grad {d : ℕ} (hd : 2 ≤ d) : ∃ κ : ℝ, 0 < κ ∧ ∀ u : Fin d → ℝ, (∀ i, 0 ≤ u i) →
    (∀ i, u i ≤ am_A0 d) →
    Real.sqrt (lamc d) * (∏ i, Real.cosh (u i))⁻¹ /
        Real.sqrt (1 + (Real.sqrt (lamc d) * (∏ i, Real.cosh (u i))⁻¹) ^ 2) *
      ∑ i, Real.tanh (u i) ≤ 1 - κ * ∑ i, (Real.tanh (u i) ^ 2 - 1 / d) ^ 2 := by
  obtain ⟨κ, K, hκ, hK, hloc⟩ := am_local hd
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hdpos : (0 : ℝ) < d := by linarith
  refine ⟨κ / (2 * d), by positivity, ?_⟩
  intro u hu0 huA
  have hl := lamc_pos hd
  set S := Real.sqrt (lamc d) * (∏ i, Real.cosh (u i))⁻¹ with hSr
  set τ := S / Real.sqrt (1 + S ^ 2) with hτ
  set t : Fin d → ℝ := fun i => Real.tanh (u i) with ht
  have hC0 : 0 < ∏ i, Real.cosh (u i) := Finset.prod_pos fun i _ => Real.cosh_pos _
  have hS0 : 0 ≤ S := by rw [hSr]; positivity
  have hτ0 : 0 ≤ τ := by rw [hτ]; positivity
  have ht0 : ∀ i, 0 ≤ t i := fun i => cs_tanh_nonneg (hu0 i)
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
    simp only [ht, Real.tanh_eq_sinh_div_cosh, div_pow, Real.cosh_sq']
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
  obtain ⟨hfirst, -⟩ := hloc τ t hτ0 ht0 htb hτP
  set Q := ∑ i, (t i ^ 2 - 1 / d) ^ 2 with hQ
  have hQ0 : 0 ≤ Q := Finset.sum_nonneg fun i _ => sq_nonneg _
  set g : Fin d → ℝ := fun i => (d : ℝ) * τ * t i with hg
  have hG : ∑ i, g i ^ 2 ≤ d - κ * Q := by
    have : ∑ i, (1 - g i ^ 2) = d - ∑ i, g i ^ 2 := by simp [Finset.sum_sub_distrib]
    linarith
  have hCS : (∑ i, 1 * g i) ^ 2 ≤ (∑ _i : Fin d, (1 : ℝ) ^ 2) * ∑ i, g i ^ 2 :=
    Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one] at hCS
  have hsum : ∑ i, g i = d * (τ * ∑ i, t i) := by
    simp only [hg, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
  rw [hsum] at hCS
  set s := τ * ∑ i, t i with hs
  have hs0 : 0 ≤ s := mul_nonneg hτ0 (Finset.sum_nonneg fun i _ => ht0 i)
  have hs2 : s ^ 2 ≤ 1 - κ * Q / d := by
    have h1 : (d : ℝ) ^ 2 * s ^ 2 ≤ d * (d - κ * Q) := by
      calc (d : ℝ) ^ 2 * s ^ 2 = (d * s) ^ 2 := by ring
        _ ≤ d * ∑ i, g i ^ 2 := hCS
        _ ≤ d * (d - κ * Q) := mul_le_mul_of_nonneg_left hG hdpos.le
    have h2 : s ^ 2 ≤ (d - κ * Q) / d := by
      rw [le_div_iff₀ hdpos]; nlinarith
    calc s ^ 2 ≤ (d - κ * Q) / d := h2
      _ = 1 - κ * Q / d := by field_simp
  have hx0 : 0 ≤ κ * Q / d := by positivity
  have hgoal : s ≤ 1 - κ * Q / d / 2 := by nlinarith [sq_nonneg s, sq_nonneg (κ * Q / d)]
  calc s ≤ 1 - κ * Q / d / 2 := hgoal
    _ = 1 - κ / (2 * d) * Q := by field_simp


/-- Comparison form of the mean value inequality: `|φ'| ≤ G'` on `[0,1]` gives
`|φ 1 - φ 0| ≤ G 1 - G 0`. -/
theorem cs_compare {φ φ' G G' : ℝ → ℝ} (hφ : ∀ r, HasDerivAt φ (φ' r) r)
    (hG : ∀ r, HasDerivAt G (G' r) r) (hb : ∀ r, 0 ≤ r → r ≤ 1 → |φ' r| ≤ G' r) :
    |φ 1 - φ 0| ≤ G 1 - G 0 := by
  have hcont : ∀ f : ℝ → ℝ, (∀ r, DifferentiableAt ℝ f r) → ContinuousOn f (Set.Icc 0 1) :=
    fun f hf r _ => (hf r).continuousAt.continuousWithinAt
  have hup : φ 1 - φ 0 ≤ G 1 - G 0 := by
    obtain ⟨ξ, hξ, hξ'⟩ := exists_hasDerivAt_eq_slope (fun r => G r - φ r)
      (fun r => G' r - φ' r) zero_lt_one
      (hcont _ fun r => ((hG r).sub (hφ r)).differentiableAt) (fun r _ => (hG r).sub (hφ r))
    have h1 := hb ξ hξ.1.le hξ.2.le
    have h2 := le_abs_self (φ' ξ)
    have h3 : 0 ≤ G' ξ - φ' ξ := by linarith
    rw [hξ'] at h3
    simp only [sub_zero, div_one] at h3
    linarith
  have hdown : φ 0 - φ 1 ≤ G 1 - G 0 := by
    obtain ⟨ξ, hξ, hξ'⟩ := exists_hasDerivAt_eq_slope (fun r => G r + φ r)
      (fun r => G' r + φ' r) zero_lt_one
      (hcont _ fun r => ((hG r).add (hφ r)).differentiableAt) (fun r _ => (hG r).add (hφ r))
    have h1 := hb ξ hξ.1.le hξ.2.le
    have h2 := neg_abs_le (φ' ξ)
    have h3 : 0 ≤ G' ξ + φ' ξ := by linarith
    rw [hξ'] at h3
    simp only [sub_zero, div_one] at h3
    linarith
  rw [abs_le]
  constructor <;> linarith

/-- The derivative of `F` along a segment. -/
theorem cs_path_deriv {d : ℕ} (y δ : Fin d → ℝ) (r : ℝ) :
    HasDerivAt (fun r => am_F (fun i => y i + r * δ i))
      (-(Real.sqrt (lamc d) * (∏ i, Real.cosh (y i + r * δ i))⁻¹ /
          Real.sqrt (1 + (Real.sqrt (lamc d) * (∏ i, Real.cosh (y i + r * δ i))⁻¹) ^ 2)) *
        ∑ i, δ i * Real.tanh (y i + r * δ i)) r := by
  have hprodexp : ∀ r : ℝ, Real.exp (-∑ i, Real.log (Real.cosh (y i + r * δ i))) =
      (∏ i, Real.cosh (y i + r * δ i))⁻¹ := by
    intro r
    rw [Real.exp_neg, Real.exp_sum]
    congr 1
    exact Finset.prod_congr rfl fun i _ => Real.exp_log (Real.cosh_pos _)
  have hfun : (fun r => am_F (fun i => y i + r * δ i)) = fun r => Real.arsinh (Real.sqrt (lamc d) *
      Real.exp (-∑ i, Real.log (Real.cosh (y i + r * δ i)))) := by
    funext r
    simp only [am_F, hprodexp]
  have hL : HasDerivAt (fun r => ∑ i, Real.log (Real.cosh (y i + r * δ i)))
      (∑ i, Real.sinh (y i + r * δ i) * δ i / Real.cosh (y i + r * δ i)) r := by
    apply HasDerivAt.fun_sum
    intro i _
    have h1 : HasDerivAt (fun r => y i + r * δ i) (δ i) r := by
      simpa using ((hasDerivAt_id r).mul_const (δ i)).const_add (y i)
    have h2 : HasDerivAt (fun r => Real.cosh (y i + r * δ i))
        (Real.sinh (y i + r * δ i) * δ i) r := (Real.hasDerivAt_cosh _).comp r h1
    exact h2.log (Real.cosh_pos _).ne'
  have hA' := ((hL.neg.exp).const_mul (Real.sqrt (lamc d))).arsinh
  rw [hfun]
  refine hA'.congr_deriv ?_
  simp only [smul_eq_mul, Pi.neg_apply, hprodexp]
  have : ∑ i, Real.sinh (y i + r * δ i) * δ i / Real.cosh (y i + r * δ i) =
      ∑ i, δ i * Real.tanh (y i + r * δ i) :=
    Finset.sum_congr rfl fun i _ => by rw [Real.tanh_eq_sinh_div_cosh]; ring
  rw [this]
  ring

/-- Pointwise bound on the directional derivative: `|∇F(u)·δ| ≤ B(1 - c₂ (u_k - y₀)²)` when
`|δ_i| ≤ B`. -/
theorem cs_dir_bound {d : ℕ} (hd : 2 ≤ d) : ∃ c2 : ℝ, 0 < c2 ∧ ∀ u δ : Fin d → ℝ,
    (∀ i, 0 ≤ u i) → (∀ i, u i ≤ am_A0 d) → ∀ B : ℝ, (∀ i, |δ i| ≤ B) → ∀ k : Fin d,
    |Real.sqrt (lamc d) * (∏ i, Real.cosh (u i))⁻¹ /
          Real.sqrt (1 + (Real.sqrt (lamc d) * (∏ i, Real.cosh (u i))⁻¹) ^ 2) *
        ∑ i, δ i * Real.tanh (u i)| ≤ B * (1 - c2 * (u k - am_y0 d) ^ 2) := by
  obtain ⟨κ, hκ, hgrad⟩ := cs_grad hd
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hdpos : (0 : ℝ) < d := by linarith
  have hl := lamc_pos hd
  refine ⟨κ / ((d : ℝ) * (1 + lamc d) ^ 2), by positivity, ?_⟩
  intro u δ hu0 huA B hδB k
  have hg := hgrad u hu0 huA
  set τ := Real.sqrt (lamc d) * (∏ i, Real.cosh (u i))⁻¹ /
          Real.sqrt (1 + (Real.sqrt (lamc d) * (∏ i, Real.cosh (u i))⁻¹) ^ 2) with hτ
  have hτ0 : 0 ≤ τ := by
    have : 0 < ∏ i, Real.cosh (u i) := Finset.prod_pos fun i _ => Real.cosh_pos _
    positivity
  have ht0 : ∀ i, 0 ≤ Real.tanh (u i) := fun i => cs_tanh_nonneg (hu0 i)
  have hB0 : 0 ≤ B := le_trans (abs_nonneg _) (hδB k)
  have h1 : |τ * ∑ i, δ i * Real.tanh (u i)| ≤ τ * ∑ i, B * Real.tanh (u i) := by
    rw [abs_mul, abs_of_nonneg hτ0]
    apply mul_le_mul_of_nonneg_left _ hτ0
    calc |∑ i, δ i * Real.tanh (u i)| ≤ ∑ i, |δ i * Real.tanh (u i)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, B * Real.tanh (u i) := by
          apply Finset.sum_le_sum
          intro i _
          rw [abs_mul, abs_of_nonneg (ht0 i)]
          exact mul_le_mul_of_nonneg_right (hδB i) (ht0 i)
  have h2 : (u k - am_y0 d) ^ 2 / ((d : ℝ) * (1 + lamc d) ^ 2) ≤
      ∑ i, (Real.tanh (u i) ^ 2 - 1 / d) ^ 2 := by
    calc (u k - am_y0 d) ^ 2 / ((d : ℝ) * (1 + lamc d) ^ 2)
        ≤ (Real.tanh (u k) ^ 2 - 1 / d) ^ 2 := cs_gap hd (hu0 k) (huA k)
      _ ≤ ∑ i, (Real.tanh (u i) ^ 2 - 1 / d) ^ 2 :=
          Finset.single_le_sum (f := fun i => (Real.tanh (u i) ^ 2 - 1 / d) ^ 2)
            (fun i _ => sq_nonneg _) (Finset.mem_univ k)
  have h3 : κ / ((d : ℝ) * (1 + lamc d) ^ 2) * (u k - am_y0 d) ^ 2 ≤
      κ * ∑ i, (Real.tanh (u i) ^ 2 - 1 / d) ^ 2 := by
    have : κ / ((d : ℝ) * (1 + lamc d) ^ 2) * (u k - am_y0 d) ^ 2 =
        κ * ((u k - am_y0 d) ^ 2 / ((d : ℝ) * (1 + lamc d) ^ 2)) := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_left h2 hκ.le
  calc |τ * ∑ i, δ i * Real.tanh (u i)| ≤ τ * ∑ i, B * Real.tanh (u i) := h1
    _ = B * (τ * ∑ i, Real.tanh (u i)) := by rw [← Finset.mul_sum]; ring
    _ ≤ B * (1 - κ / ((d : ℝ) * (1 + lamc d) ^ 2) * (u k - am_y0 d) ^ 2) := by
        apply mul_le_mul_of_nonneg_left _ hB0
        linarith

/-- Antiderivative of `B(1 - c₂(α + rβ)²)`. -/
theorem cs_poly_deriv (B c2 α β r : ℝ) :
    HasDerivAt (fun r => B * (r - c2 * (α ^ 2 * r + α * β * r ^ 2 + β ^ 2 / 3 * r ^ 3)))
      (B * (1 - c2 * (α + r * β) ^ 2)) r := by
  have e1 : HasDerivAt (fun x : ℝ => x) 1 r := hasDerivAt_id' r
  have e2 : HasDerivAt (fun x : ℝ => x ^ 2) (2 * r) r := by simpa using hasDerivAt_pow 2 r
  have e3 : HasDerivAt (fun x : ℝ => x ^ 3) (3 * r ^ 2) r := by simpa using hasDerivAt_pow 3 r
  have e := ((e1.const_mul (α ^ 2)).fun_add (e2.const_mul (α * β))).fun_add
    (e3.const_mul (β ^ 2 / 3))
  have e' := (e1.fun_sub (e.const_mul c2)).const_mul B
  exact e'.congr_deriv (by ring)

/-- **The modulus of the angular recursion** (`proof/angles.md` §4; C-2 Lemma D): on `[0, A₀]^d`,
`‖y - y'‖_∞ ≤ b ≤ A₀` implies `|F(y) - F(y')| ≤ b(1 - c b²)`. -/
theorem cs_modulus {d : ℕ} (hd : 2 ≤ d) : ∃ c : ℝ, 0 < c ∧ 3 * c * am_A0 d ^ 2 ≤ 1 ∧
    ∀ y y' : Fin d → ℝ, (∀ i, 0 ≤ y i) → (∀ i, y i ≤ am_A0 d) → (∀ i, 0 ≤ y' i) →
      (∀ i, y' i ≤ am_A0 d) → ∀ b : ℝ, b ≤ am_A0 d → (∀ i, |y i - y' i| ≤ b) →
        |am_F y - am_F y'| ≤ b * (1 - c * b ^ 2) := by
  obtain ⟨c2, hc2pos, hdir⟩ := cs_dir_bound hd
  have hA := cs_A0_pos hd
  set A := am_A0 d with hAdef
  set c := min (c2 / 12) (1 / (3 * A ^ 2)) with hcdef
  have hcpos : 0 < c := lt_min (by positivity) (by positivity)
  have hc_le : c ≤ c2 / 12 := min_le_left _ _
  have hcA : 3 * c * A ^ 2 ≤ 1 := by
    have h := min_le_right (c2 / 12) (1 / (3 * A ^ 2))
    rw [← hcdef] at h
    have h3 : 0 < 3 * A ^ 2 := by positivity
    calc 3 * c * A ^ 2 = c * (3 * A ^ 2) := by ring
      _ ≤ 1 / (3 * A ^ 2) * (3 * A ^ 2) := mul_le_mul_of_nonneg_right h h3.le
      _ = 1 := by field_simp
  refine ⟨c, hcpos, hcA, ?_⟩
  intro y y' hy0 hyA hy0' hyA' b hbA hyb
  set δ : Fin d → ℝ := fun i => y' i - y i with hδ
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  obtain ⟨k, -, hk⟩ := Finset.exists_max_image Finset.univ (fun i => |δ i|) Finset.univ_nonempty
  set B := |δ k| with hB
  have hB0 : 0 ≤ B := abs_nonneg _
  have hδB : ∀ i, |δ i| ≤ B := fun i => hk i (Finset.mem_univ i)
  have hBb : B ≤ b := by
    have := hyb k
    rw [abs_sub_comm] at this
    exact this
  set α := y k - am_y0 d with hα
  set β := δ k with hβ
  have hcmp := cs_compare (cs_path_deriv y δ) (cs_poly_deriv B c2 α β) (by
    intro r hr0 hr1
    have hu0 : ∀ i, 0 ≤ y i + r * δ i := by
      intro i
      have : y i + r * δ i = (1 - r) * y i + r * y' i := by simp only [hδ]; ring
      rw [this]
      have := hy0 i; have := hy0' i
      nlinarith
    have huA : ∀ i, y i + r * δ i ≤ A := by
      intro i
      have : y i + r * δ i = (1 - r) * y i + r * y' i := by simp only [hδ]; ring
      rw [this]
      have := hyA i; have := hyA' i
      nlinarith
    have h := hdir (fun i => y i + r * δ i) δ hu0 huA B hδB k
    have e : y k + r * δ k - am_y0 d = α + r * β := by simp only [hα, hβ]; ring
    rw [e] at h
    rw [neg_mul, abs_neg]
    exact h)
  have hφ0 : am_F (fun i => y i + 0 * δ i) = am_F y := by simp only [zero_mul, add_zero]
  have hφ1 : am_F (fun i => y i + 1 * δ i) = am_F y' := by
    simp only [hδ, one_mul, add_sub_cancel]
  simp only [hφ0, hφ1] at hcmp
  have hβB : β ^ 2 = B ^ 2 := (sq_abs β).symm
  have hmain : |am_F y - am_F y'| ≤ B * (1 - c2 / 12 * B ^ 2) := by
    rw [abs_sub_comm]
    have hsq : B ^ 2 / 12 ≤ α ^ 2 + α * β + β ^ 2 / 3 := by
      rw [← hβB]; nlinarith [sq_nonneg (α + β / 2)]
    have h2 : B * (1 - c2 * (α ^ 2 + α * β + β ^ 2 / 3)) ≤ B * (1 - c2 / 12 * B ^ 2) := by
      apply mul_le_mul_of_nonneg_left _ hB0
      nlinarith
    calc |am_F y' - am_F y| ≤ _ := hcmp
      _ = B * (1 - c2 * (α ^ 2 + α * β + β ^ 2 / 3)) := by ring
      _ ≤ B * (1 - c2 / 12 * B ^ 2) := h2
  have hb0 : 0 ≤ b := le_trans hB0 hBb
  calc |am_F y - am_F y'| ≤ B * (1 - c2 / 12 * B ^ 2) := hmain
    _ ≤ B * (1 - c * B ^ 2) := by
        apply mul_le_mul_of_nonneg_left _ hB0
        nlinarith [sq_nonneg B]
    _ ≤ b * (1 - c * b ^ 2) := by
        have hsum : c * (b ^ 2 + b * B + B ^ 2) ≤ 1 := by
          have h1 : b ^ 2 + b * B + B ^ 2 ≤ 3 * A ^ 2 := by nlinarith
          nlinarith
        nlinarith [mul_nonneg (sub_nonneg.2 hBb) (sub_nonneg.2 hsum)]


/-- The iterated modulus: `b₀ = A`, `b_{R+1} = b_R (1 - c b_R²)`. -/
noncomputable def cs_seq (c A : ℝ) : ℕ → ℝ
  | 0 => A
  | R + 1 => cs_seq c A R * (1 - c * cs_seq c A R ^ 2)

theorem cs_seq_bounds {c A : ℝ} (hc : 0 < c) (hA : 0 < A) (hcA : 3 * c * A ^ 2 ≤ 1) :
    ∀ R : ℕ, 0 ≤ cs_seq c A R ∧ cs_seq c A R ≤ A ∧
      cs_seq c A R ^ 2 * (1 / A ^ 2 + 2 * c * R) ≤ 1
  | 0 => by
    refine ⟨hA.le, le_rfl, ?_⟩
    simp only [cs_seq, Nat.cast_zero, mul_zero, add_zero]
    field_simp
    rfl
  | R + 1 => by
    obtain ⟨h0, h1, h2⟩ := cs_seq_bounds hc hA hcA R
    have e : cs_seq c A (R + 1) = cs_seq c A R * (1 - c * cs_seq c A R ^ 2) := rfl
    rw [e]
    set b := cs_seq c A R with hb
    set x := c * b ^ 2 with hx
    have hx0 : 0 ≤ x := by positivity
    have hx1 : x ≤ 1 / 3 := by
      have : b ^ 2 ≤ A ^ 2 := pow_le_pow_left₀ h0 h1 2
      have : c * b ^ 2 ≤ c * A ^ 2 := mul_le_mul_of_nonneg_left this hc.le
      linarith
    refine ⟨by nlinarith, by nlinarith, ?_⟩
    push_cast
    have e2 : (b * (1 - x)) ^ 2 * (1 / A ^ 2 + 2 * c * ((R : ℝ) + 1)) =
        (1 - x) ^ 2 * (b ^ 2 * (1 / A ^ 2 + 2 * c * R) + 2 * x) := by
      simp only [hx]; ring
    rw [e2]
    calc (1 - x) ^ 2 * (b ^ 2 * (1 / A ^ 2 + 2 * c * R) + 2 * x)
        ≤ (1 - x) ^ 2 * (1 + 2 * x) :=
          mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
      _ ≤ 1 := by nlinarith [sq_nonneg x, mul_nonneg (sq_nonneg x) hx0]

/-- The rate `b_R ≤ K/√(R+1)`. -/
theorem cs_seq_rate {c A : ℝ} (hc : 0 < c) (hA : 0 < A) (hcA : 3 * c * A ^ 2 ≤ 1) (R : ℕ) :
    cs_seq c A R ≤ Real.sqrt (max (A ^ 2) (1 / (2 * c))) / Real.sqrt (R + 1) := by
  obtain ⟨h0, -, h2⟩ := cs_seq_bounds hc hA hcA R
  set b := cs_seq c A R
  set M := max (A ^ 2) (1 / (2 * c)) with hM
  have hM1 : A ^ 2 ≤ M := le_max_left _ _
  have hM2 : 1 / (2 * c) ≤ M := le_max_right _ _
  have hMpos : 0 < M := lt_of_lt_of_le (by positivity) hM1
  have hR : (0 : ℝ) ≤ R := Nat.cast_nonneg R
  have hR1 : (0 : ℝ) < R + 1 := by linarith
  have hk1 : 1 ≤ M * (1 / A ^ 2) := by
    rw [mul_one_div, le_div_iff₀ (by positivity)]; linarith
  have hk2 : 1 ≤ M * (2 * c) := by
    rw [div_le_iff₀ (by positivity)] at hM2; linarith
  have hkey : b ^ 2 * (R + 1) ≤ M := by
    have h3 : (R + 1 : ℝ) ≤ M * (1 / A ^ 2 + 2 * c * R) := by nlinarith
    calc b ^ 2 * (R + 1) ≤ b ^ 2 * (M * (1 / A ^ 2 + 2 * c * R)) :=
          mul_le_mul_of_nonneg_left h3 (sq_nonneg b)
      _ = M * (b ^ 2 * (1 / A ^ 2 + 2 * c * R)) := by ring
      _ ≤ M * 1 := mul_le_mul_of_nonneg_left h2 hMpos.le
      _ = M := mul_one M
  rw [le_div_iff₀ (Real.sqrt_pos.2 hR1)]
  have hs : (b * Real.sqrt (R + 1)) ^ 2 = b ^ 2 * (R + 1) := by
    rw [mul_pow, Real.sq_sqrt hR1.le]
  have hnn : 0 ≤ b * Real.sqrt (R + 1) := mul_nonneg h0 (Real.sqrt_nonneg _)
  rw [← Real.sqrt_sq hnn, hs]
  exact Real.sqrt_le_sqrt hkey

/-- A vacancy is `1 - tanh²` of its angle. -/
theorem cs_v_eq {v : ℝ} (hv0 : 0 < v) (hv1 : v ≤ 1) : v = 1 - Real.tanh (am_ang v) ^ 2 := by
  rw [am_tanh_ang hv0 hv1, Real.sq_sqrt (by linarith)]
  ring


namespace DeletionTree

/-- Liveness structures agree through depth `R` below `w` (in `T`) and `w'` (in `T'`). -/
def Agree {d N N' : ℕ} (T : DeletionTree d N) (T' : DeletionTree d N') :
    ℕ → ∀ {t t' : ℕ}, Word d t → Word d t' → Prop
  | 0, _, _, _, _ => True
  | R + 1, _, _, w, w' => ∀ ℓ : Letter d, (T.live (ext w ℓ) ↔ T'.live (ext w' ℓ)) ∧
      (T.live (ext w ℓ) → Agree T T' R (ext w ℓ) (ext w' ℓ))

/-- Every extension of `w` of length `≤ R` is live (no failure possible within `R` moves). -/
def FullR {d N : ℕ} (T : DeletionTree d N) : ℕ → ∀ {t : ℕ}, Word d t → Prop
  | 0, _, _ => True
  | R + 1, _, w => ∀ ℓ : Letter d, T.live (ext w ℓ) ∧ FullR T R (ext w ℓ)

theorem cs_row {d N : ℕ} (hd : 2 ≤ d) (T : DeletionTree d N) {t : ℕ} (w : Word d t)
    (hw : T.live w) : am_ang (T.z w) = am_F (fun j => am_ang (T.zc w 1 j)) :=
  (am_F_ang hd (fun j => T.zc w 1 j) (fun i => T.zc_pos w 1 i) (fun i => T.zc_le_one w 1 i)
    (T.istab_rec hd w hw 1)).symm

/-- Angle form of critical SSM. -/
theorem cs_ssm_ang {d : ℕ} (hd : 2 ≤ d) {c : ℝ}
    (hmod : ∀ y y' : Fin d → ℝ, (∀ i, 0 ≤ y i) → (∀ i, y i ≤ am_A0 d) → (∀ i, 0 ≤ y' i) →
      (∀ i, y' i ≤ am_A0 d) → ∀ b : ℝ, b ≤ am_A0 d → (∀ i, |y i - y' i| ≤ b) →
        |am_F y - am_F y'| ≤ b * (1 - c * b ^ 2))
    (hseq : ∀ R, 0 ≤ cs_seq c (am_A0 d) R ∧ cs_seq c (am_A0 d) R ≤ am_A0 d) :
    ∀ R : ℕ, ∀ (N N' : ℕ) (T : DeletionTree d N) (T' : DeletionTree d N') (t t' : ℕ)
      (w : Word d t) (w' : Word d t'), T.live w → T'.live w' → Agree T T' R w w' →
        |am_ang (T.z w) - am_ang (T'.z w')| ≤ cs_seq c (am_A0 d) R := by
  intro R
  induction R with
  | zero =>
    intro N N' T T' t t' w w' hw hw' _
    have h1 := am_ang_nonneg (T.z w)
    have h2 := am_ang_le hd (T.am_z_ge hd w hw)
    have h3 := am_ang_nonneg (T'.z w')
    have h4 := am_ang_le hd (T'.am_z_ge hd w' hw')
    show _ ≤ am_A0 d
    rw [abs_le]; constructor <;> linarith
  | succ R ih =>
    intro N N' T T' t t' w w' hw hw' hA
    have hA' : ∀ ℓ : Letter d, (T.live (ext w ℓ) ↔ T'.live (ext w' ℓ)) ∧
        (T.live (ext w ℓ) → Agree T T' R (ext w ℓ) (ext w' ℓ)) := hA
    show _ ≤ cs_seq c (am_A0 d) R * (1 - c * cs_seq c (am_A0 d) R ^ 2)
    rw [cs_row hd T w hw, cs_row hd T' w' hw']
    obtain ⟨h0, hAb⟩ := hseq R
    apply hmod _ _ (fun i => am_ang_nonneg _) (fun i => am_ang_le hd (T.am_zc_ge hd w 1 i))
      (fun i => am_ang_nonneg _) (fun i => am_ang_le hd (T'.am_zc_ge hd w' 1 i)) _ hAb
    intro j
    obtain ⟨hiff, hrec⟩ := hA' (1, j)
    by_cases hl : T.live (ext w (1, j))
    · have hl' := hiff.1 hl
      simp only [DeletionTree.zc, if_pos hl, if_pos hl']
      exact ih N N' T T' _ _ _ _ hl hl' (hrec hl)
    · have hl' : ¬ T'.live (ext w' (1, j)) := fun h => hl (hiff.2 h)
      simp only [DeletionTree.zc, if_neg hl, if_neg hl', sub_self, abs_zero]
      exact h0

/-- Angle form of the decay to the fixed point. -/
theorem cs_near_ang {d : ℕ} (hd : 2 ≤ d) {c : ℝ}
    (hmod : ∀ y y' : Fin d → ℝ, (∀ i, 0 ≤ y i) → (∀ i, y i ≤ am_A0 d) → (∀ i, 0 ≤ y' i) →
      (∀ i, y' i ≤ am_A0 d) → ∀ b : ℝ, b ≤ am_A0 d → (∀ i, |y i - y' i| ≤ b) →
        |am_F y - am_F y'| ≤ b * (1 - c * b ^ 2))
    (hseq : ∀ R, 0 ≤ cs_seq c (am_A0 d) R ∧ cs_seq c (am_A0 d) R ≤ am_A0 d) :
    ∀ R : ℕ, ∀ (N : ℕ) (T : DeletionTree d N) (t : ℕ) (w : Word d t), T.live w → FullR T R w →
        |am_ang (T.z w) - am_y0 d| ≤ cs_seq c (am_A0 d) R := by
  intro R
  induction R with
  | zero =>
    intro N T t w hw _
    have h1 := am_ang_nonneg (T.z w)
    have h2 := am_ang_le hd (T.am_z_ge hd w hw)
    have h3 := am_y0_nonneg d
    have h4 := am_y0_le_A0 hd
    show _ ≤ am_A0 d
    rw [abs_le]; constructor <;> linarith
  | succ R ih =>
    intro N T t w hw hF
    have hF' : ∀ ℓ : Letter d, T.live (ext w ℓ) ∧ FullR T R (ext w ℓ) := hF
    show _ ≤ cs_seq c (am_A0 d) R * (1 - c * cs_seq c (am_A0 d) R ^ 2)
    have hconst := am_F_const hd
    calc |am_ang (T.z w) - am_y0 d|
        = |am_F (fun j => am_ang (T.zc w 1 j)) - am_F (fun _ : Fin d => am_y0 d)| := by
          rw [cs_row hd T w hw, hconst]
      _ ≤ _ := by
          obtain ⟨h0, hAb⟩ := hseq R
          apply hmod _ _ (fun i => am_ang_nonneg _)
            (fun i => am_ang_le hd (T.am_zc_ge hd w 1 i))
            (fun _ => am_y0_nonneg d) (fun _ => am_y0_le_A0 hd) _ hAb
          intro j
          obtain ⟨hl, hrec⟩ := hF' (1, j)
          simp only [DeletionTree.zc, if_pos hl]
          exact ih N T _ _ hl hrec

/-- **Critical strong spatial mixing.** -/
theorem crit_ssm {d : ℕ} (hd : 2 ≤ d) :
    ∃ C : ℝ, ∀ (N N' : ℕ) (T : DeletionTree d N) (T' : DeletionTree d N') (t t' : ℕ)
      (w : Word d t) (w' : Word d t'), T.live w → T'.live w' → ∀ R : ℕ, Agree T T' R w w' →
        |T.z w - T'.z w'| ≤ C / Real.sqrt (R + 1) := by
  obtain ⟨c, hc, hcA, hmod⟩ := cs_modulus hd
  have hA := cs_A0_pos hd
  have hseq : ∀ R, 0 ≤ cs_seq c (am_A0 d) R ∧ cs_seq c (am_A0 d) R ≤ am_A0 d :=
    fun R => ⟨(cs_seq_bounds hc hA hcA R).1, (cs_seq_bounds hc hA hcA R).2.1⟩
  refine ⟨2 * Real.sqrt (max (am_A0 d ^ 2) (1 / (2 * c))), ?_⟩
  intro N N' T T' t t' w w' hw hw' R hR
  have hang := cs_ssm_ang hd hmod hseq R N N' T T' t t' w w' hw hw' hR
  have hrate := cs_seq_rate hc hA hcA R
  have e1 := cs_v_eq (T.z_pos w hw) (T.z_le_one w hw)
  have e2 := cs_v_eq (T'.z_pos w' hw') (T'.z_le_one w' hw')
  have hlip := cs_tanh_sq_lip (am_ang (T'.z w')) (am_ang (T.z w))
  rw [abs_sub_comm (am_ang (T'.z w'))] at hlip
  calc |T.z w - T'.z w'|
      = |Real.tanh (am_ang (T'.z w')) ^ 2 - Real.tanh (am_ang (T.z w)) ^ 2| := by
        congr 1; linarith
    _ ≤ 2 * |am_ang (T.z w) - am_ang (T'.z w')| := hlip
    _ ≤ 2 * (Real.sqrt (max (am_A0 d ^ 2) (1 / (2 * c))) / Real.sqrt (R + 1)) := by
        linarith
    _ = 2 * Real.sqrt (max (am_A0 d ^ 2) (1 / (2 * c))) / Real.sqrt (R + 1) := by ring

/-- **Decay to the fixed point** on rows with no failure possible within `R` moves. -/
theorem near_fixed_point {d : ℕ} (hd : 2 ≤ d) :
    ∃ C : ℝ, ∀ (N : ℕ) (T : DeletionTree d N) (t : ℕ) (w : Word d t), T.live w →
      ∀ R : ℕ, FullR T R w → |T.z w - qd d| ≤ C / Real.sqrt (R + 1) := by
  obtain ⟨c, hc, hcA, hmod⟩ := cs_modulus hd
  have hA := cs_A0_pos hd
  have hseq : ∀ R, 0 ≤ cs_seq c (am_A0 d) R ∧ cs_seq c (am_A0 d) R ≤ am_A0 d :=
    fun R => ⟨(cs_seq_bounds hc hA hcA R).1, (cs_seq_bounds hc hA hcA R).2.1⟩
  refine ⟨2 * Real.sqrt (max (am_A0 d ^ 2) (1 / (2 * c))), ?_⟩
  intro N T t w hw R hR
  have hang := cs_near_ang hd hmod hseq R N T t w hw hR
  have hrate := cs_seq_rate hc hA hcA R
  have e1 := cs_v_eq (T.z_pos w hw) (T.z_le_one w hw)
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have e2 : qd d = 1 - Real.tanh (am_y0 d) ^ 2 := by
    rw [cs_tanh_y0_sq hd]
    unfold qd
    have : (d : ℝ) ≠ 0 := by linarith
    field_simp
  have hlip := cs_tanh_sq_lip (am_y0 d) (am_ang (T.z w))
  rw [abs_sub_comm (am_y0 d)] at hlip
  calc |T.z w - qd d|
      = |Real.tanh (am_y0 d) ^ 2 - Real.tanh (am_ang (T.z w)) ^ 2| := by
        congr 1; linarith
    _ ≤ 2 * |am_ang (T.z w) - am_y0 d| := hlip
    _ ≤ 2 * (Real.sqrt (max (am_A0 d ^ 2) (1 / (2 * c))) / Real.sqrt (R + 1)) := by
        linarith
    _ = 2 * Real.sqrt (max (am_A0 d ^ 2) (1 / (2 * c))) / Real.sqrt (R + 1) := by ring

end DeletionTree

end CritFPTAS
