import CritFPTAS.CA1V2_P16_alt_agyR2_Z4ShortK

/-!
# CA-1 v2, P16 (`altAgyR2`). Leaf-flip and mixed second-difference `(Z7)` bounds on `dom L₀`

Proves elementary polydisc leaf-flip (`nablaQ`) and mixed second-difference (`nablaQ (z4f - tf)`)
bounds at the exact `D0` parameters (`Lblk = D0.len`, `bblk = bblkT`), on ALL of `dom L₀`,
without invoking `SCShort.Z5DiskStmt`:

1. **`psiK_mixed_diff_ball` & `fullV_mixed_diff_ball`**: exact algebraic mixed second difference
   of `psiK` and `fullV` on `InBall n r` (`r ≤ 1 / 100`) along a single changed leaf path.
2. **Prefix locality (`promAt_sub_eq_of_agree_below`, `shortAt_sub_eq_of_no_stopped'`,
   `z4f_eq_of_not_prefix`, `tf_eq_of_not_prefix`)**: changing `st` at leaf `γ` leaves `tf`, `z4f`,
   `z4bA`, `bA`, `z4bC`, `bC` unchanged at every node `u` with `¬ (u <+: γ)`.
3. **First leaf-flip difference (`z4f_flip_diff_le_of_rate`)**: for any `γ ∈ leaves T0 ∪
   leaves (shortAt bblk T0 f)`, both `‖tf(st₁) u - tf(st₀) u‖` and `‖z4f(st₁) u - z4f(st₀) u‖`
   decay as `(10 * s₀ / d) * d^Blast * dpow ((1 - lam / 2) * (γ.length - u.length))`.
4. **Mixed second difference (`nablaQ_z4f_sub_tf_le_of_rate`)**: for any `γ ∈ leaves T0` having
   no stopped prefix (`∀ y ∈ S, ¬ y <+: γ`), unrolling along `γ` yields
   `‖nablaQ (z4f - tf) st γ v‖ ≤ C_mix * ∑_{y ∈ S, v <+: y} dpow ((1 - lam) * unionLenFrom v [γ, y])`.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P16.altAgyR2

open Finset AH ReadoutAsm CA2 SC.Phi SC.Proj SCShort
open Probe2Layout Probe2Layout.PTree

set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

/-! ## 1. Polydisc mixed second difference of `psiK` and `fullV` -/

section PolydiscMixed

variable {n : ℕ}

private def psiDenC' (n : ℕ) (q : Fin (n + 1) → ℂ) : ℂ :=
  1 + ((lamc (n + 1) : ℝ) : ℂ) * ∏ i, (1 - q i)

private lemma one_sub_pN_eq' (n : ℕ) :
    1 - pN n = (((n + 1 : ℕ) : ℝ) - 1) / ((n + 1 : ℕ) : ℝ) := by
  unfold pN
  have hd0 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp

private lemma lamc_mul_one_sub_pN_pow_eq (hd : 2 ≤ n + 1) :
    lamc (n + 1) * (1 - pN n) ^ (n + 1) = 1 / (((n + 1 : ℕ) : ℝ) - 1) := by
  have hd2 : (2 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast hd
  have hd0 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by linarith
  have hd1 : ((n + 1 : ℕ) : ℝ) - 1 ≠ 0 := by linarith
  have hfix := SCAng.fwd_fixed hd
  unfold SCAng.fwd at hfix
  set P := lamc (n + 1) * (1 - pN n) ^ (n + 1)
  have hP0 : 0 ≤ P := mul_nonneg (lamc_pos hd).le (pow_nonneg (by
    rw [one_sub_pN_eq']; exact div_nonneg (by linarith) (by linarith)) _)
  have h1 : P = (1 / ((n + 1 : ℕ) : ℝ)) * (1 + P) := (div_eq_iff (by linarith)).mp hfix
  have h2 : P * (((n + 1 : ℕ) : ℝ) - 1) = 1 := by
    have := congrArg (· * ((n + 1 : ℕ) : ℝ)) h1
    field_simp [hd0] at this
    linarith
  exact (eq_div_iff hd1).mpr h2

private lemma rel_err_inBall' (hd : 2 ≤ n + 1) {r : ℝ} {z : ℂ} (hz : InBall n r z) :
    ‖(((pN n : ℝ) : ℂ) - z) / ((1 - pN n : ℝ) : ℂ)‖ ≤ r / (((n + 1 : ℕ) : ℝ) - 1) := by
  have hd2 : (2 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by linarith
  have h1p : 0 < 1 - pN n := by rw [one_sub_pN_eq']; exact div_pos (by linarith) hd0
  rw [norm_div, norm_sub_rev, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h1p]
  calc ‖z - ((pN n : ℝ) : ℂ)‖ / (1 - pN n)
      ≤ (r / ((n + 1 : ℕ) : ℝ)) / ((((n + 1 : ℕ) : ℝ) - 1) / ((n + 1 : ℕ) : ℝ)) := by
        rw [← one_sub_pN_eq']
        exact div_le_div_of_nonneg_right hz h1p.le
    _ = r / (((n + 1 : ℕ) : ℝ) - 1) := by
        field_simp [hd0.ne', show ((n + 1 : ℕ) : ℝ) - 1 ≠ 0 by linarith]

private lemma prod_one_add_sub_one_le' {ι : Type*} (s : Finset ι) (g : ι → ℂ) :
    ‖(∏ i ∈ s, (1 + g i)) - 1‖ ≤ Real.exp (∑ i ∈ s, ‖g i‖) - 1 := by
  classical
  refine le_trans ?_ (sub_le_sub (Real.prod_one_add_le_exp_sum s (fun i => norm_nonneg (g i))) le_rfl)
  rw [Finset.prod_one_add, Finset.prod_one_add]
  have hem : (∅ : Finset ι) ∈ s.powerset := Finset.mem_powerset.mpr (Finset.empty_subset _)
  simpa only [Finset.sum_erase_eq_sub hem, Finset.prod_empty, norm_prod, norm_one] using
    norm_sum_le (s.powerset.erase ∅) (fun t => ∏ i ∈ t, g i)

private lemma prod_norm_sub_le' {ι : Type*} (s : Finset ι) (f g : ι → ℂ) {M : ℝ} (hM : 1 ≤ M)
    (hf : ∀ i ∈ s, ‖f i‖ ≤ M) (hg : ∀ i ∈ s, ‖g i‖ ≤ M) :
    ‖∏ i ∈ s, f i - ∏ i ∈ s, g i‖ ≤ M ^ s.card * ∑ i ∈ s, ‖f i - g i‖ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.card_insert_of_notMem ha,
      Finset.sum_insert ha]
    have hsplit : f a * ∏ x ∈ s, f x - g a * ∏ x ∈ s, g x =
        (f a - g a) * ∏ x ∈ s, f x + g a * (∏ x ∈ s, f x - ∏ x ∈ s, g x) := by ring
    rw [hsplit]
    have hpf : ‖∏ x ∈ s, f x‖ ≤ M ^ s.card := by
      rw [norm_prod]
      calc ∏ x ∈ s, ‖f x‖ ≤ ∏ _x ∈ s, M :=
            Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun x hx => hf x (mem_insert_of_mem hx))
        _ = M ^ s.card := by rw [Finset.prod_const]
    have hga : ‖g a‖ ≤ M := hg a (mem_insert_self _ _)
    have hih := ih (fun x hx => hf x (mem_insert_of_mem hx)) (fun x hx => hg x (mem_insert_of_mem hx))
    have hM0 : 0 ≤ M := by linarith
    have hMs0 : 0 ≤ M ^ s.card := pow_nonneg hM0 _
    calc ‖(f a - g a) * ∏ x ∈ s, f x + g a * (∏ x ∈ s, f x - ∏ x ∈ s, g x)‖
        ≤ ‖f a - g a‖ * ‖∏ x ∈ s, f x‖ + ‖g a‖ * ‖∏ x ∈ s, f x - ∏ x ∈ s, g x‖ := by
          simpa [norm_mul] using norm_add_le ((f a - g a) * ∏ x ∈ s, f x)
            (g a * (∏ x ∈ s, f x - ∏ x ∈ s, g x))
      _ ≤ ‖f a - g a‖ * M ^ s.card + M * (M ^ s.card * ∑ i ∈ s, ‖f i - g i‖) :=
          add_le_add (mul_le_mul_of_nonneg_left hpf (norm_nonneg _))
            (mul_le_mul hga hih (norm_nonneg _) hM0)
      _ ≤ ‖f a - g a‖ * (M * M ^ s.card) + M * (M ^ s.card * ∑ i ∈ s, ‖f i - g i‖) := by
          gcongr
          exact le_mul_of_one_le_left hMs0 hM
      _ = M ^ (s.card + 1) * (‖f a - g a‖ + ∑ i ∈ s, ‖f i - g i‖) := by
          rw [pow_succ']; ring

private lemma exp_sub_one_le_two_mul' {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    Real.exp x - 1 ≤ 2 * x := by
  have h := Real.exp_bound (x := x) (n := 2) (by rw [abs_of_nonneg hx0]; linarith) (by decide)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial,
    pow_zero, pow_one, zero_add, Nat.cast_one, div_one, abs_of_nonneg hx0,
    Nat.succ_eq_add_one] at h
  norm_num at h
  rw [abs_le] at h
  have hsq : x ^ 2 ≤ x / 2 := by nlinarith only [hx0, hx1]
  linarith only [h.2, hsq, hx0]

private lemma psiDenC'_bounds (hd : 2 ≤ n + 1) {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 1 / 100)
    (u : Fin (n + 1) → ℂ) (hu : ∀ i, InBall n r (u i)) :
    psiDenC' n u ≠ 0 ∧
      ((n + 1 : ℕ) : ℝ) / (((n + 1 : ℕ) : ℝ) - 1) * (1 - 2 * r) ≤ ‖psiDenC' n u‖ ∧
      ‖psiDenC' n u‖ ≤ ((n + 1 : ℕ) : ℝ) / (((n + 1 : ℕ) : ℝ) - 1) * (1 + 2 * r) := by
  have hd2 : (2 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by linarith
  have hd1 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) - 1 := by linarith
  have h1p : 0 < 1 - pN n := by rw [one_sub_pN_eq']; exact div_pos hd1 hd0
  let ε : Fin (n + 1) → ℂ := fun i => (((pN n : ℝ) : ℂ) - u i) / ((1 - pN n : ℝ) : ℂ)
  have hfac : ∀ i, (1 : ℂ) - u i = ((1 - pN n : ℝ) : ℂ) * (1 + ε i) := fun i => by
    unfold ε
    have hne : ((1 - pN n : ℝ) : ℂ) ≠ 0 := by exact_mod_cast h1p.ne'
    field_simp [hne]; push_cast; ring
  have hprod_eq : ((lamc (n + 1) : ℝ) : ℂ) * ∏ i, (1 - u i) =
      ((1 / (((n + 1 : ℕ) : ℝ) - 1) : ℝ) : ℂ) * ∏ i, (1 + ε i) := by
    simp_rw [hfac, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [← mul_assoc]; congr 1
    exact_mod_cast lamc_mul_one_sub_pN_pow_eq hd
  have hsum_le : ∑ i : Fin (n + 1), ‖ε i‖ ≤ 2 * r := by
    calc ∑ i : Fin (n + 1), ‖ε i‖
        ≤ ∑ _i : Fin (n + 1), (r / (((n + 1 : ℕ) : ℝ) - 1)) :=
          Finset.sum_le_sum fun i _ => rel_err_inBall' hd (hu i)
      _ = ((n + 1 : ℕ) : ℝ) * (r / (((n + 1 : ℕ) : ℝ) - 1)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ 2 * r := by rw [mul_div_assoc', div_le_iff₀ hd1]; nlinarith only [hd2, hr0]
  have hpe : ‖(∏ i : Fin (n + 1), (1 + ε i)) - 1‖ ≤ 4 * r := by
    calc ‖(∏ i : Fin (n + 1), (1 + ε i)) - 1‖
        ≤ Real.exp (∑ i : Fin (n + 1), ‖ε i‖) - 1 := prod_one_add_sub_one_le' _ _
      _ ≤ Real.exp (2 * r) - 1 := sub_le_sub_right (Real.exp_le_exp.mpr hsum_le) 1
      _ ≤ 2 * (2 * r) := exp_sub_one_le_two_mul' (by linarith) (by linarith)
      _ = 4 * r := by ring
  set den0 : ℝ := ((n + 1 : ℕ) : ℝ) / (((n + 1 : ℕ) : ℝ) - 1)
  have hden0_pos : 0 < den0 := div_pos hd0 hd1
  have hden_split : psiDenC' n u = (den0 : ℂ) +
      ((1 / (((n + 1 : ℕ) : ℝ) - 1) : ℝ) : ℂ) * ((∏ i, (1 + ε i)) - 1) := by
    unfold psiDenC'
    rw [hprod_eq]
    have h1 : (den0 : ℂ) = 1 + ((1 / (((n + 1 : ℕ) : ℝ) - 1) : ℝ) : ℂ) := by
      unfold den0
      have hreal : ((n + 1 : ℕ) : ℝ) / (((n + 1 : ℕ) : ℝ) - 1) =
          1 + 1 / (((n + 1 : ℕ) : ℝ) - 1) := by field_simp [hd1.ne']; ring
      exact_mod_cast hreal
    rw [h1]; ring
  have hpert : ‖((1 / (((n + 1 : ℕ) : ℝ) - 1) : ℝ) : ℂ) * ((∏ i, (1 + ε i)) - 1)‖ ≤
      den0 * (2 * r) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (div_pos one_pos hd1)]
    calc (1 / (((n + 1 : ℕ) : ℝ) - 1)) * ‖(∏ i, (1 + ε i)) - 1‖
        ≤ (1 / (((n + 1 : ℕ) : ℝ) - 1)) * (4 * r) := mul_le_mul_of_nonneg_left hpe (by positivity)
      _ ≤ den0 * (2 * r) := by
          unfold den0
          rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_div_iff_of_pos_right hd1]
          nlinarith only [hd2, hr0]
  have hlow : den0 * (1 - 2 * r) ≤ ‖psiDenC' n u‖ := by
    rw [hden_split]
    have htri := norm_sub_norm_le (den0 : ℂ)
      (-(((1 / (((n + 1 : ℕ) : ℝ) - 1) : ℝ) : ℂ) * ((∏ i, (1 + ε i)) - 1)))
    rw [sub_neg_eq_add, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hden0_pos] at htri
    linarith only [htri, hpert]
  have hhi : ‖psiDenC' n u‖ ≤ den0 * (1 + 2 * r) := by
    rw [hden_split]
    have htri := norm_add_le (den0 : ℂ)
      (((1 / (((n + 1 : ℕ) : ℝ) - 1) : ℝ) : ℂ) * ((∏ i, (1 + ε i)) - 1))
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hden0_pos] at htri
    linarith only [htri, hpert]
  have hpos : 0 < ‖psiDenC' n u‖ := lt_of_lt_of_le (mul_pos hden0_pos (by linarith)) hlow
  exact ⟨norm_pos_iff.mp hpos, hlow, hhi⟩

/-- **Polydisc mixed second difference of `psiK`**:
if `(x₁, x₀)` and `(y₁, y₀)` each differ only at coordinate `j`, and all four lie in `InBall n r`
(`r ≤ 1 / 100`), then
`‖(psiK x₁ - psiK x₀) - (psiK y₁ - psiK y₀)‖ ≤ (exp(6r) / d) * ‖(x₁ j - x₀ j) - (y₁ j - y₀ j)‖ +`
`  (8 / d) * ‖y₁ j - y₀ j‖ * (‖x₁ j - y₁ j‖ + ‖x₀ j - y₀ j‖ + ∑_{i ≠ j} ‖x₁ i - y₁ i‖)`. -/
theorem psiK_mixed_diff_ball (hd : 2 ≤ n + 1) {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 1 / 100)
    (j : Fin (n + 1)) (x₁ x₀ y₁ y₀ : Fin (n + 1) → ℂ)
    (hx₁ : ∀ i, InBall n r (x₁ i)) (hx₀ : ∀ i, InBall n r (x₀ i))
    (hy₁ : ∀ i, InBall n r (y₁ i)) (hy₀ : ∀ i, InBall n r (y₀ i))
    (hx_eq : ∀ i, i ≠ j → x₁ i = x₀ i) (hy_eq : ∀ i, i ≠ j → y₁ i = y₀ i) :
    ‖(psiK (n := n) (𝕜 := ℂ) x₁ - psiK (n := n) (𝕜 := ℂ) x₀) -
        (psiK (n := n) (𝕜 := ℂ) y₁ - psiK (n := n) (𝕜 := ℂ) y₀)‖ ≤
      (Real.exp (6 * r) / ((n + 1 : ℕ) : ℝ)) * ‖(x₁ j - x₀ j) - (y₁ j - y₀ j)‖ +
      (8 / ((n + 1 : ℕ) : ℝ)) * ‖y₁ j - y₀ j‖ *
        (‖x₁ j - y₁ j‖ + ‖x₀ j - y₀ j‖ + ∑ i ∈ univ.erase j, ‖x₁ i - y₁ i‖) := by
  have hd2 : (2 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by linarith
  have hd1 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) - 1 := by linarith
  have h1p : 0 < 1 - pN n := by rw [one_sub_pN_eq']; exact div_pos hd1 hd0
  obtain ⟨hdx₁_ne, hdx₁_lo, hdx₁_hi⟩ := psiDenC'_bounds hd hr0 hr x₁ hx₁
  obtain ⟨hdx₀_ne, hdx₀_lo, _⟩ := psiDenC'_bounds hd hr0 hr x₀ hx₀
  obtain ⟨hdy₁_ne, hdy₁_lo, _⟩ := psiDenC'_bounds hd hr0 hr y₁ hy₁
  obtain ⟨hdy₀_ne, hdy₀_lo, hdy₀_hi⟩ := psiDenC'_bounds hd hr0 hr y₀ hy₀
  set Ax : ℂ := ((lamc (n + 1) : ℝ) : ℂ) * ∏ i ∈ univ.erase j, (1 - x₁ i)
  set Ay : ℂ := ((lamc (n + 1) : ℝ) : ℂ) * ∏ i ∈ univ.erase j, (1 - y₁ i)
  set Dx : ℂ := psiDenC' n x₁ * psiDenC' n x₀
  set Dy : ℂ := psiDenC' n y₁ * psiDenC' n y₀
  have hDx_ne : Dx ≠ 0 := mul_ne_zero hdx₁_ne hdx₀_ne
  have hDy_ne : Dy ≠ 0 := mul_ne_zero hdy₁_ne hdy₀_ne
  have hdiff_id : ∀ (u₁ u₀ : Fin (n + 1) → ℂ),
      (∀ i, i ≠ j → u₁ i = u₀ i) → psiDenC' n u₁ ≠ 0 → psiDenC' n u₀ ≠ 0 →
      psiK (n := n) (𝕜 := ℂ) u₁ - psiK (n := n) (𝕜 := ℂ) u₀ =
        ((((lamc (n + 1) : ℝ) : ℂ) * ∏ i ∈ univ.erase j, (1 - u₁ i)) /
          (psiDenC' n u₁ * psiDenC' n u₀)) * (u₀ j - u₁ j) := by
    intro u₁ u₀ hu_eq h1ne h0ne
    set Au : ℂ := ((lamc (n + 1) : ℝ) : ℂ) * ∏ i ∈ univ.erase j, (1 - u₁ i)
    have hp1 : ((lamc (n + 1) : ℝ) : ℂ) * ∏ i, (1 - u₁ i) = Au * (1 - u₁ j) := by
      rw [← mul_prod_erase univ (fun i => 1 - u₁ i) (mem_univ j)]; dsimp [Au]; ring
    have hp0 : ((lamc (n + 1) : ℝ) : ℂ) * ∏ i, (1 - u₀ i) = Au * (1 - u₀ j) := by
      rw [← mul_prod_erase univ (fun i => 1 - u₀ i) (mem_univ j),
        prod_congr rfl fun i hi => by rw [← hu_eq i (ne_of_mem_erase hi)]]
      dsimp [Au]; ring
    unfold psiK
    change (((lamc (n + 1) : ℝ) : ℂ) * ∏ i, (1 - u₁ i)) / psiDenC' n u₁ -
        (((lamc (n + 1) : ℝ) : ℂ) * ∏ i, (1 - u₀ i)) / psiDenC' n u₀ = _
    have hd1' : psiDenC' n u₁ = 1 + Au * (1 - u₁ j) := by unfold psiDenC'; rw [hp1]
    have hd0' : psiDenC' n u₀ = 1 + Au * (1 - u₀ j) := by unfold psiDenC'; rw [hp0]
    rw [hp1, hp0]
    field_simp [h1ne, h0ne]
    rw [hd1', hd0']; ring
  set Mx : ℂ := Ax / Dx
  set My : ℂ := Ay / Dy
  have hsplit : (psiK (n := n) (𝕜 := ℂ) x₁ - psiK (n := n) (𝕜 := ℂ) x₀) -
      (psiK (n := n) (𝕜 := ℂ) y₁ - psiK (n := n) (𝕜 := ℂ) y₀) =
      Mx * ((x₀ j - x₁ j) - (y₀ j - y₁ j)) + (Mx - My) * (y₀ j - y₁ j) := by
    rw [hdiff_id x₁ x₀ hx_eq hdx₁_ne hdx₀_ne, hdiff_id y₁ y₀ hy_eq hdy₁_ne hdy₀_ne]
    dsimp only [Mx, My, Ax, Ay, Dx, Dy]; ring
  -- Helper: normalized error representation `1 - u i = (1 - p*) * (1 + ε i)`
  let mkEps : (Fin (n + 1) → ℂ) → Fin (n + 1) → ℂ := fun u i =>
    (((pN n : ℝ) : ℂ) - u i) / ((1 - pN n : ℝ) : ℂ)
  have hfac : ∀ (u : Fin (n + 1) → ℂ) (i : Fin (n + 1)),
      (1 : ℂ) - u i = ((1 - pN n : ℝ) : ℂ) * (1 + mkEps u i) := fun u i => by
    dsimp only [mkEps]
    have hne : ((1 - pN n : ℝ) : ℂ) ≠ 0 := by exact_mod_cast h1p.ne'
    field_simp [hne]; push_cast; ring
  have hM1 : 1 ≤ Real.exp (r / (((n + 1 : ℕ) : ℝ) - 1)) :=
    Real.one_le_exp (div_nonneg hr0 hd1.le)
  have h1e_le : ∀ (u : Fin (n + 1) → ℂ), (∀ i, InBall n r (u i)) → ∀ i,
      ‖(1 : ℂ) + mkEps u i‖ ≤ Real.exp (r / (((n + 1 : ℕ) : ℝ) - 1)) := fun u hu i => by
    calc ‖(1 : ℂ) + mkEps u i‖ ≤ 1 + ‖mkEps u i‖ := by simpa using norm_add_le (1 : ℂ) (mkEps u i)
      _ ≤ 1 + r / (((n + 1 : ℕ) : ℝ) - 1) := add_le_add le_rfl (rel_err_inBall' hd (hu i))
      _ ≤ Real.exp (r / (((n + 1 : ℕ) : ℝ) - 1)) := by linarith [Real.add_one_le_exp (r / (((n + 1 : ℕ) : ℝ) - 1))]
  have hcard_er : (univ.erase j : Finset (Fin (n + 1))).card = n := by
    simp [card_erase_of_mem (mem_univ j)]
  have hnumA : lamc (n + 1) * (1 - pN n) ^ n =
      ((n + 1 : ℕ) : ℝ) / (((n + 1 : ℕ) : ℝ) - 1) ^ 2 := by
    have hlm := lamc_mul_one_sub_pN_pow_eq hd
    rw [pow_succ, ← mul_assoc] at hlm
    have hst := eq_div_of_mul_eq h1p.ne' hlm
    rw [hst, one_sub_pN_eq']
    field_simp [hd0.ne', hd1.ne']
  have hA_eq : ∀ u : Fin (n + 1) → ℂ,
      ((lamc (n + 1) : ℝ) : ℂ) * ∏ i ∈ univ.erase j, (1 - u i) =
      ((((n + 1 : ℕ) : ℝ) / (((n + 1 : ℕ) : ℝ) - 1) ^ 2 : ℝ) : ℂ) *
        ∏ i ∈ univ.erase j, (1 + mkEps u i) := fun u => by
    simp_rw [hfac u, Finset.prod_mul_distrib, Finset.prod_const, hcard_er]
    rw [← mul_assoc]; congr 1
    exact_mod_cast hnumA
  have hA_le : ∀ (u : Fin (n + 1) → ℂ), (∀ i, InBall n r (u i)) →
      ‖((lamc (n + 1) : ℝ) : ℂ) * ∏ i ∈ univ.erase j, (1 - u i)‖ ≤
        (((n + 1 : ℕ) : ℝ) / (((n + 1 : ℕ) : ℝ) - 1) ^ 2) * Real.exp r := fun u hu => by
    rw [hA_eq u, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (div_pos hd0 (sq_pos_of_pos hd1)), norm_prod]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc ∏ i ∈ univ.erase j, ‖1 + mkEps u i‖
        ≤ ∏ _i ∈ univ.erase j, Real.exp (r / (((n + 1 : ℕ) : ℝ) - 1)) :=
          Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun i _ => h1e_le u hu i
      _ = Real.exp (r / (((n + 1 : ℕ) : ℝ) - 1)) ^ n := by rw [Finset.prod_const, hcard_er]
      _ = Real.exp ((n : ℝ) * (r / (((n + 1 : ℕ) : ℝ) - 1))) := (Real.exp_nat_mul _ _).symm
      _ = Real.exp r := by
          congr 1
          have hn : (n : ℝ) = ((n + 1 : ℕ) : ℝ) - 1 := by push_cast; ring
          rw [hn, mul_div_cancel₀ _ hd1.ne']
  have hAx_le := hA_le x₁ hx₁
  have hAy_le := hA_le y₁ hy₁
  set den0 : ℝ := ((n + 1 : ℕ) : ℝ) / (((n + 1 : ℕ) : ℝ) - 1)
  have hden0_pos : 0 < den0 := div_pos hd0 hd1
  have hDx_lo : (den0 * (1 - 2 * r)) ^ 2 ≤ ‖Dx‖ := by
    rw [norm_mul, sq]
    exact mul_le_mul hdx₁_lo hdx₀_lo (mul_nonneg hden0_pos.le (by linarith)) (norm_nonneg _)
  have hDy_lo : (den0 * (1 - 2 * r)) ^ 2 ≤ ‖Dy‖ := by
    rw [norm_mul, sq]
    exact mul_le_mul hdy₁_lo hdy₀_lo (mul_nonneg hden0_pos.le (by linarith)) (norm_nonneg _)
  have hden2_pos : 0 < (den0 * (1 - 2 * r)) ^ 2 := sq_pos_of_pos (mul_pos hden0_pos (by linarith))
  -- Step 1: Bound `‖Mx‖ ≤ exp(6 r) / d`
  have hMx_le : ‖Mx‖ ≤ Real.exp (6 * r) / ((n + 1 : ℕ) : ℝ) := by
    have hsq_le : ((1 - 2 * r) ^ 2)⁻¹ ≤ Real.exp (5 * r) := by
      have h1 : (1 - 2 * r) ^ 2 ≥ 1 - 4 * r := by nlinarith only [sq_nonneg r]
      have h3 : ((1 - 2 * r) ^ 2)⁻¹ ≤ (1 - 4 * r)⁻¹ := inv_anti₀ (by linarith) h1
      have h4 : (1 - 4 * r)⁻¹ ≤ Real.exp (5 * r) := by
        rw [inv_le_iff_one_le_mul₀ (by linarith)]
        have he := Real.add_one_le_exp (5 * r)
        nlinarith only [hr0, hr, he]
      exact h3.trans h4
    calc ‖Mx‖ = ‖Ax‖ / ‖Dx‖ := norm_div Ax Dx
      _ ≤ ((((n + 1 : ℕ) : ℝ) / (((n + 1 : ℕ) : ℝ) - 1) ^ 2) * Real.exp r) /
            ((den0 * (1 - 2 * r)) ^ 2) := div_le_div₀ (by positivity) hAx_le hden2_pos hDx_lo
      _ = (Real.exp r * ((1 - 2 * r) ^ 2)⁻¹) / ((n + 1 : ℕ) : ℝ) := by
          unfold den0; field_simp [hd0.ne', hd1.ne', show 1 - 2 * r ≠ 0 by linarith]
      _ ≤ (Real.exp r * Real.exp (5 * r)) / ((n + 1 : ℕ) : ℝ) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsq_le (Real.exp_pos _).le) hd0.le
      _ = Real.exp (6 * r) / ((n + 1 : ℕ) : ℝ) := by rw [← Real.exp_add]; congr 2; ring
  -- Step 2: Bound `‖Ax - Ay‖`
  have hdiff_eps : ∀ (u v : Fin (n + 1) → ℂ) (i : Fin (n + 1)),
      ‖(1 + mkEps u i) - (1 + mkEps v i)‖ = den0 * ‖u i - v i‖ := fun u v i => by
    have hsub : (1 + mkEps u i) - (1 + mkEps v i) = (v i - u i) / ((1 - pN n : ℝ) : ℂ) := by
      dsimp only [mkEps]; ring
    rw [hsub, norm_div, norm_sub_rev, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h1p,
      one_sub_pN_eq']
    unfold den0; field_simp [hd0.ne', hd1.ne']
  have hAxAy_le : ‖Ax - Ay‖ ≤
      (((n + 1 : ℕ) : ℝ) / (((n + 1 : ℕ) : ℝ) - 1) ^ 2) * Real.exp r * den0 *
        ∑ i ∈ univ.erase j, ‖x₁ i - y₁ i‖ := by
    have heq : Ax - Ay = ((((n + 1 : ℕ) : ℝ) / (((n + 1 : ℕ) : ℝ) - 1) ^ 2 : ℝ) : ℂ) *
        (∏ i ∈ univ.erase j, (1 + mkEps x₁ i) - ∏ i ∈ univ.erase j, (1 + mkEps y₁ i)) := by
      dsimp only [Ax, Ay]; rw [hA_eq x₁, hA_eq y₁]; ring
    rw [heq, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (div_pos hd0 (sq_pos_of_pos hd1))]
    have hp := prod_norm_sub_le' (univ.erase j) (fun i => 1 + mkEps x₁ i) (fun i => 1 + mkEps y₁ i)
      hM1 (fun i _ => h1e_le x₁ hx₁ i) (fun i _ => h1e_le y₁ hy₁ i)
    rw [hcard_er, ← Real.exp_nat_mul] at hp
    have hexp : (n : ℝ) * (r / (((n + 1 : ℕ) : ℝ) - 1)) = r := by
      have hn : (n : ℝ) = ((n + 1 : ℕ) : ℝ) - 1 := by push_cast; ring
      rw [hn, mul_div_cancel₀ _ hd1.ne']
    rw [hexp] at hp
    simp_rw [hdiff_eps x₁ y₁, ← Finset.mul_sum] at hp
    calc _ ≤ (((n + 1 : ℕ) : ℝ) / (((n + 1 : ℕ) : ℝ) - 1) ^ 2) *
          (Real.exp r * (den0 * ∑ i ∈ univ.erase j, ‖x₁ i - y₁ i‖)) :=
          mul_le_mul_of_nonneg_left hp (by positivity)
      _ = _ := by ring
  -- Step 3: Bound `‖psiDenC' n u - psiDenC' n v‖`
  have hden_diff : ∀ (u v : Fin (n + 1) → ℂ),
      (∀ i, InBall n r (u i)) → (∀ i, InBall n r (v i)) →
      ‖psiDenC' n u - psiDenC' n v‖ ≤
        (((n + 1 : ℕ) : ℝ) / (((n + 1 : ℕ) : ℝ) - 1) ^ 2) * Real.exp (2 * r) *
          ∑ i : Fin (n + 1), ‖u i - v i‖ := fun u v hu hv => by
    have hprod_u : ((lamc (n + 1) : ℝ) : ℂ) * ∏ i, (1 - u i) =
        ((1 / (((n + 1 : ℕ) : ℝ) - 1) : ℝ) : ℂ) * ∏ i, (1 + mkEps u i) := by
      simp_rw [hfac u, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [← mul_assoc]; congr 1; exact_mod_cast lamc_mul_one_sub_pN_pow_eq hd
    have hprod_v : ((lamc (n + 1) : ℝ) : ℂ) * ∏ i, (1 - v i) =
        ((1 / (((n + 1 : ℕ) : ℝ) - 1) : ℝ) : ℂ) * ∏ i, (1 + mkEps v i) := by
      simp_rw [hfac v, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [← mul_assoc]; congr 1; exact_mod_cast lamc_mul_one_sub_pN_pow_eq hd
    have heq : psiDenC' n u - psiDenC' n v =
        ((1 / (((n + 1 : ℕ) : ℝ) - 1) : ℝ) : ℂ) *
          (∏ i, (1 + mkEps u i) - ∏ i, (1 + mkEps v i)) := by
      unfold psiDenC'; rw [hprod_u, hprod_v]; ring
    rw [heq, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (div_pos one_pos hd1)]
    have hp := prod_norm_sub_le' (univ : Finset (Fin (n + 1))) (fun i => 1 + mkEps u i)
      (fun i => 1 + mkEps v i) hM1 (fun i _ => h1e_le u hu i) (fun i _ => h1e_le v hv i)
    rw [Finset.card_univ, Fintype.card_fin, ← Real.exp_nat_mul] at hp
    have hexp_le : ((n + 1 : ℕ) : ℝ) * (r / (((n + 1 : ℕ) : ℝ) - 1)) ≤ 2 * r := by
      rw [mul_div_assoc', div_le_iff₀ hd1]; nlinarith only [hd2, hr0]
    simp_rw [hdiff_eps u v, ← Finset.mul_sum] at hp
    calc _ ≤ (1 / (((n + 1 : ℕ) : ℝ) - 1)) *
          (Real.exp (2 * r) * (den0 * ∑ i : Fin (n + 1), ‖u i - v i‖)) :=
          mul_le_mul_of_nonneg_left
            (hp.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hexp_le)
              (mul_nonneg hden0_pos.le (sum_nonneg fun _ _ => norm_nonneg _)))) (div_nonneg zero_le_one hd1.le)
      _ = _ := by unfold den0; field_simp [hd1.ne']
  -- Step 4: Bound `‖Mx - My‖`
  have hMxMy_eq : Mx - My = (Ax - Ay) / Dx +
      Ay * ((psiDenC' n y₁ - psiDenC' n x₁) * psiDenC' n y₀ +
        psiDenC' n x₁ * (psiDenC' n y₀ - psiDenC' n x₀)) / (Dx * Dy) := by
    dsimp only [Mx, My, Dx, Dy]; field_simp [hdx₁_ne, hdx₀_ne, hdy₁_ne, hdy₀_ne]; ring
  have hnum_exp : Real.exp (3 * r) ≤ 106 / 100 := by
    have h1 := exp_sub_one_le_two_mul' (show 0 ≤ 3 * r by linarith) (show 3 * r ≤ 1 / 2 by linarith)
    linarith
  have htermA : ‖(Ax - Ay) / Dx‖ ≤
      (4 / ((n + 1 : ℕ) : ℝ)) * ∑ i ∈ univ.erase j, ‖x₁ i - y₁ i‖ := by
    rw [norm_div]
    have h1 : ‖Ax - Ay‖ / ‖Dx‖ ≤
        ((((n + 1 : ℕ) : ℝ) / (((n + 1 : ℕ) : ℝ) - 1) ^ 2) * Real.exp r * den0 *
          ∑ i ∈ univ.erase j, ‖x₁ i - y₁ i‖) / ((den0 * (1 - 2 * r)) ^ 2) :=
      div_le_div₀ (mul_nonneg (mul_nonneg (mul_nonneg (div_nonneg hd0.le (sq_nonneg _))
        (Real.exp_pos _).le) hden0_pos.le) (sum_nonneg fun _ _ => norm_nonneg _)) hAxAy_le hden2_pos hDx_lo
    have hsimp : ((((n + 1 : ℕ) : ℝ) / (((n + 1 : ℕ) : ℝ) - 1) ^ 2) * Real.exp r * den0) /
        ((den0 * (1 - 2 * r)) ^ 2) = Real.exp r / ((((n + 1 : ℕ) : ℝ) - 1) * (1 - 2 * r) ^ 2) := by
      unfold den0; field_simp [hd0.ne', hd1.ne', show 1 - 2 * r ≠ 0 by linarith]
    have hcoeff : Real.exp r / ((((n + 1 : ℕ) : ℝ) - 1) * (1 - 2 * r) ^ 2) ≤
        4 / ((n + 1 : ℕ) : ℝ) := by
      rw [div_le_div_iff₀ (mul_pos hd1 (sq_pos_of_pos (by linarith))) hd0]
      have hexp1 : Real.exp r ≤ Real.exp (3 * r) := Real.exp_le_exp.mpr (by linarith)
      have hsq : (96 / 100 : ℝ) ≤ (1 - 2 * r) ^ 2 := by nlinarith only [hr0, hr]
      have hd_ratio : ((n + 1 : ℕ) : ℝ) ≤ 2 * (((n + 1 : ℕ) : ℝ) - 1) := by linarith
      nlinarith only [hd2, hd1, hexp1, hnum_exp, hsq, hd_ratio]
    calc ‖Ax - Ay‖ / ‖Dx‖
        ≤ ((((n + 1 : ℕ) : ℝ) / (((n + 1 : ℕ) : ℝ) - 1) ^ 2) * Real.exp r * den0 *
            ∑ i ∈ univ.erase j, ‖x₁ i - y₁ i‖) / ((den0 * (1 - 2 * r)) ^ 2) := h1
      _ = ((((n + 1 : ℕ) : ℝ) / (((n + 1 : ℕ) : ℝ) - 1) ^ 2) * Real.exp r * den0) /
            ((den0 * (1 - 2 * r)) ^ 2) * ∑ i ∈ univ.erase j, ‖x₁ i - y₁ i‖ := by ring
      _ = (Real.exp r / ((((n + 1 : ℕ) : ℝ) - 1) * (1 - 2 * r) ^ 2)) *
            ∑ i ∈ univ.erase j, ‖x₁ i - y₁ i‖ := by rw [hsimp]
      _ ≤ (4 / ((n + 1 : ℕ) : ℝ)) * ∑ i ∈ univ.erase j, ‖x₁ i - y₁ i‖ :=
          mul_le_mul_of_nonneg_right hcoeff (sum_nonneg fun _ _ => norm_nonneg _)
  have hsum_split : ∑ i : Fin (n + 1), ‖y₁ i - x₁ i‖ + ∑ i : Fin (n + 1), ‖y₀ i - x₀ i‖ =
      ‖x₁ j - y₁ j‖ + ‖x₀ j - y₀ j‖ + 2 * ∑ i ∈ univ.erase j, ‖x₁ i - y₁ i‖ := by
    rw [← add_sum_erase univ (fun i => ‖y₁ i - x₁ i‖) (mem_univ j),
      ← add_sum_erase univ (fun i => ‖y₀ i - x₀ i‖) (mem_univ j),
      norm_sub_rev (y₁ j), norm_sub_rev (y₀ j)]
    have h1 : ∑ i ∈ univ.erase j, ‖y₁ i - x₁ i‖ = ∑ i ∈ univ.erase j, ‖x₁ i - y₁ i‖ :=
      sum_congr rfl fun i _ => norm_sub_rev _ _
    have h0 : ∑ i ∈ univ.erase j, ‖y₀ i - x₀ i‖ = ∑ i ∈ univ.erase j, ‖x₁ i - y₁ i‖ :=
      sum_congr rfl fun i hi => by
        rw [← hx_eq i (ne_of_mem_erase hi), ← hy_eq i (ne_of_mem_erase hi), norm_sub_rev]
    rw [h1, h0]; ring
  have htermB : ‖Ay * ((psiDenC' n y₁ - psiDenC' n x₁) * psiDenC' n y₀ +
        psiDenC' n x₁ * (psiDenC' n y₀ - psiDenC' n x₀)) / (Dx * Dy)‖ ≤
      (2 / ((n + 1 : ℕ) : ℝ)) *
        (‖x₁ j - y₁ j‖ + ‖x₀ j - y₀ j‖ + 2 * ∑ i ∈ univ.erase j, ‖x₁ i - y₁ i‖) := by
    rw [norm_div, norm_mul, norm_mul Dx Dy]
    have h12r_nn : 0 ≤ 1 + 2 * r := by linarith
    have hmid : ‖(psiDenC' n y₁ - psiDenC' n x₁) * psiDenC' n y₀ +
        psiDenC' n x₁ * (psiDenC' n y₀ - psiDenC' n x₀)‖ ≤
        den0 * (1 + 2 * r) * ((((n + 1 : ℕ) : ℝ) / (((n + 1 : ℕ) : ℝ) - 1) ^ 2) * Real.exp (2 * r)) *
          (∑ i : Fin (n + 1), ‖y₁ i - x₁ i‖ + ∑ i : Fin (n + 1), ‖y₀ i - x₀ i‖) := by
      have hm1 : ‖(psiDenC' n y₁ - psiDenC' n x₁) * psiDenC' n y₀‖ ≤
          ((((n + 1 : ℕ) : ℝ) / (((n + 1 : ℕ) : ℝ) - 1) ^ 2) * Real.exp (2 * r) *
            ∑ i : Fin (n + 1), ‖y₁ i - x₁ i‖) * (den0 * (1 + 2 * r)) := by
        rw [norm_mul]
        exact mul_le_mul (hden_diff y₁ x₁ hy₁ hx₁) hdy₀_hi (norm_nonneg _)
          (mul_nonneg (mul_nonneg (div_nonneg hd0.le (sq_nonneg _)) (Real.exp_pos _).le)
            (sum_nonneg fun _ _ => norm_nonneg _))
      have hm2 : ‖psiDenC' n x₁ * (psiDenC' n y₀ - psiDenC' n x₀)‖ ≤
          (den0 * (1 + 2 * r)) *
            ((((n + 1 : ℕ) : ℝ) / (((n + 1 : ℕ) : ℝ) - 1) ^ 2) * Real.exp (2 * r) *
              ∑ i : Fin (n + 1), ‖y₀ i - x₀ i‖) := by
        rw [norm_mul]
        exact mul_le_mul hdx₁_hi (hden_diff y₀ x₀ hy₀ hx₀) (norm_nonneg _)
          (mul_nonneg hden0_pos.le h12r_nn)
      have h1 := (norm_add_le _ _).trans (add_le_add hm1 hm2)
      exact h1.trans (le_of_eq (by ring))
    have hnum_le : ‖Ay‖ * ‖(psiDenC' n y₁ - psiDenC' n x₁) * psiDenC' n y₀ +
        psiDenC' n x₁ * (psiDenC' n y₀ - psiDenC' n x₀)‖ ≤
        ((((n + 1 : ℕ) : ℝ) / (((n + 1 : ℕ) : ℝ) - 1) ^ 2) ^ 2 * den0 * (1 + 2 * r) * Real.exp (3 * r)) *
          (∑ i : Fin (n + 1), ‖y₁ i - x₁ i‖ + ∑ i : Fin (n + 1), ‖y₀ i - x₀ i‖) := by
      calc _ ≤ ((((n + 1 : ℕ) : ℝ) / (((n + 1 : ℕ) : ℝ) - 1) ^ 2) * Real.exp r) *
            (den0 * (1 + 2 * r) * ((((n + 1 : ℕ) : ℝ) / (((n + 1 : ℕ) : ℝ) - 1) ^ 2) * Real.exp (2 * r)) *
              (∑ i : Fin (n + 1), ‖y₁ i - x₁ i‖ + ∑ i : Fin (n + 1), ‖y₀ i - x₀ i‖)) :=
            mul_le_mul hAy_le hmid (norm_nonneg _) (mul_nonneg (div_nonneg hd0.le (sq_nonneg _)) (Real.exp_pos _).le)
        _ = _ := by
            have he3 : Real.exp r * Real.exp (2 * r) = Real.exp (3 * r) := by
              rw [← Real.exp_add]; congr 1; ring
            rw [← he3]; ring
    have hden4_lo : (den0 * (1 - 2 * r)) ^ 4 ≤ ‖Dx‖ * ‖Dy‖ := by
      have : (den0 * (1 - 2 * r)) ^ 4 = (den0 * (1 - 2 * r)) ^ 2 * (den0 * (1 - 2 * r)) ^ 2 := by ring
      rw [this]; exact mul_le_mul hDx_lo hDy_lo hden2_pos.le (norm_nonneg _)
    have hden4_pos : 0 < (den0 * (1 - 2 * r)) ^ 4 := pow_pos (mul_pos hden0_pos (by linarith)) 4
    have hnum_nn : 0 ≤ ((((n + 1 : ℕ) : ℝ) / (((n + 1 : ℕ) : ℝ) - 1) ^ 2) ^ 2 * den0 * (1 + 2 * r) *
        Real.exp (3 * r)) * (∑ i : Fin (n + 1), ‖y₁ i - x₁ i‖ + ∑ i : Fin (n + 1), ‖y₀ i - x₀ i‖) :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) hden0_pos.le) h12r_nn) (Real.exp_pos _).le)
        (add_nonneg (sum_nonneg fun _ _ => norm_nonneg _) (sum_nonneg fun _ _ => norm_nonneg _))
    have h1 := div_le_div₀ hnum_nn hnum_le hden4_pos hden4_lo
    have hsimp : ((((n + 1 : ℕ) : ℝ) / (((n + 1 : ℕ) : ℝ) - 1) ^ 2) ^ 2 * den0 * (1 + 2 * r) *
        Real.exp (3 * r)) / ((den0 * (1 - 2 * r)) ^ 4) =
        ((1 + 2 * r) * Real.exp (3 * r)) /
          (((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) - 1) * (1 - 2 * r) ^ 4) := by
      unfold den0; field_simp [hd0.ne', hd1.ne', show 1 - 2 * r ≠ 0 by linarith]
    have hcoeff : ((1 + 2 * r) * Real.exp (3 * r)) /
        (((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) - 1) * (1 - 2 * r) ^ 4) ≤
        2 / ((n + 1 : ℕ) : ℝ) := by
      rw [div_le_div_iff₀ (mul_pos (mul_pos hd0 hd1) (pow_pos (by linarith) 4)) hd0]
      have h12 : (1 + 2 * r) * Real.exp (3 * r) ≤ (102 / 100) * (106 / 100) :=
        mul_le_mul (by linarith) hnum_exp (Real.exp_pos _).le (by norm_num)
      have h4 : (92 / 100 : ℝ) ≤ (1 - 2 * r) ^ 4 := by
        have h2 : (96 / 100 : ℝ) ≤ (1 - 2 * r) ^ 2 := by nlinarith only [hr0, hr]
        nlinarith only [h2]
      have hge1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) - 1 := by linarith
      have hprod_ge : (92 / 100 : ℝ) ≤ (((n + 1 : ℕ) : ℝ) - 1) * (1 - 2 * r) ^ 4 := by
        nlinarith only [hge1, h4]
      nlinarith only [hd0, h12, hprod_ge]
    rw [hsum_split] at h1
    calc _ ≤ (((((n + 1 : ℕ) : ℝ) / (((n + 1 : ℕ) : ℝ) - 1) ^ 2) ^ 2 * den0 * (1 + 2 * r) *
            Real.exp (3 * r)) *
            (‖x₁ j - y₁ j‖ + ‖x₀ j - y₀ j‖ + 2 * ∑ i ∈ univ.erase j, ‖x₁ i - y₁ i‖)) /
            ((den0 * (1 - 2 * r)) ^ 4) := h1
      _ = (((((n + 1 : ℕ) : ℝ) / (((n + 1 : ℕ) : ℝ) - 1) ^ 2) ^ 2 * den0 * (1 + 2 * r) *
            Real.exp (3 * r)) / ((den0 * (1 - 2 * r)) ^ 4)) *
            (‖x₁ j - y₁ j‖ + ‖x₀ j - y₀ j‖ + 2 * ∑ i ∈ univ.erase j, ‖x₁ i - y₁ i‖) := by ring
      _ = (((1 + 2 * r) * Real.exp (3 * r)) /
            (((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) - 1) * (1 - 2 * r) ^ 4)) *
            (‖x₁ j - y₁ j‖ + ‖x₀ j - y₀ j‖ + 2 * ∑ i ∈ univ.erase j, ‖x₁ i - y₁ i‖) := by rw [hsimp]
      _ ≤ (2 / ((n + 1 : ℕ) : ℝ)) *
            (‖x₁ j - y₁ j‖ + ‖x₀ j - y₀ j‖ + 2 * ∑ i ∈ univ.erase j, ‖x₁ i - y₁ i‖) :=
          mul_le_mul_of_nonneg_right hcoeff (by positivity)
  have hMxMy_le : ‖Mx - My‖ ≤ (8 / ((n + 1 : ℕ) : ℝ)) *
      (‖x₁ j - y₁ j‖ + ‖x₀ j - y₀ j‖ + ∑ i ∈ univ.erase j, ‖x₁ i - y₁ i‖) := by
    rw [hMxMy_eq]
    refine (norm_add_le _ _).trans ((add_le_add htermA htermB).trans ?_)
    have hnn1 : 0 ≤ ‖x₁ j - y₁ j‖ := norm_nonneg _
    have hnn0 : 0 ≤ ‖x₀ j - y₀ j‖ := norm_nonneg _
    have h6 : 0 ≤ (6 / ((n + 1 : ℕ) : ℝ)) * (‖x₁ j - y₁ j‖ + ‖x₀ j - y₀ j‖) := by positivity
    have hrew : (4 / ((n + 1 : ℕ) : ℝ)) * ∑ i ∈ univ.erase j, ‖x₁ i - y₁ i‖ +
        (2 / ((n + 1 : ℕ) : ℝ)) *
          (‖x₁ j - y₁ j‖ + ‖x₀ j - y₀ j‖ + 2 * ∑ i ∈ univ.erase j, ‖x₁ i - y₁ i‖) =
        (8 / ((n + 1 : ℕ) : ℝ)) *
          (‖x₁ j - y₁ j‖ + ‖x₀ j - y₀ j‖ + ∑ i ∈ univ.erase j, ‖x₁ i - y₁ i‖) -
        (6 / ((n + 1 : ℕ) : ℝ)) * (‖x₁ j - y₁ j‖ + ‖x₀ j - y₀ j‖) := by ring
    linarith
  rw [hsplit]
  have hrev1 : ‖(x₀ j - x₁ j) - (y₀ j - y₁ j)‖ = ‖(x₁ j - x₀ j) - (y₁ j - y₀ j)‖ := by
    rw [← norm_neg]; congr 1; ring
  have hrev2 : ‖y₀ j - y₁ j‖ = ‖y₁ j - y₀ j‖ := norm_sub_rev _ _
  calc ‖Mx * ((x₀ j - x₁ j) - (y₀ j - y₁ j)) + (Mx - My) * (y₀ j - y₁ j)‖
      ≤ ‖Mx‖ * ‖(x₀ j - x₁ j) - (y₀ j - y₁ j)‖ + ‖Mx - My‖ * ‖y₀ j - y₁ j‖ := by
        simpa [norm_mul] using norm_add_le (Mx * ((x₀ j - x₁ j) - (y₀ j - y₁ j)))
          ((Mx - My) * (y₀ j - y₁ j))
    _ = ‖Mx‖ * ‖(x₁ j - x₀ j) - (y₁ j - y₀ j)‖ + ‖Mx - My‖ * ‖y₁ j - y₀ j‖ := by
        rw [hrev1, hrev2]
    _ ≤ (Real.exp (6 * r) / ((n + 1 : ℕ) : ℝ)) * ‖(x₁ j - x₀ j) - (y₁ j - y₀ j)‖ +
          ((8 / ((n + 1 : ℕ) : ℝ)) *
            (‖x₁ j - y₁ j‖ + ‖x₀ j - y₀ j‖ + ∑ i ∈ univ.erase j, ‖x₁ i - y₁ i‖)) *
            ‖y₁ j - y₀ j‖ :=
        add_le_add (mul_le_mul_of_nonneg_right hMx_le (norm_nonneg _))
          (mul_le_mul_of_nonneg_right hMxMy_le (norm_nonneg _))
    _ = _ := by ring

/-- Helper: `fullV` agrees when shell inputs agree on all leaves of length `h`. -/
lemma fullV_congr_len {𝕜 : Type*} [RCLike 𝕜] :
    ∀ (h : ℕ) (t₁ t₂ : Pos n → 𝕜),
      (∀ s : Pos n, s.length = h → t₁ s = t₂ s) →
      fullV (𝕜 := 𝕜) h t₁ = fullV (𝕜 := 𝕜) h t₂
  | 0, _, _, h => h [] rfl
  | h + 1, t₁, t₂, heq => by
      simp only [fullV]
      congr 1; funext i
      exact fullV_congr_len h _ _ fun s hs => heq (i :: s) (by simp [hs])

/-- **Iterated `fullV` mixed second difference along a single changed shell path `s₀`**:
if `(t₁, t₀)` and `(u₁, u₀)` each agree on all length-`h` paths except `s₀`, and every internal
level `0..h` of all four trees lies in `InBall n r` (`r ≤ 1 / 100`), then
`‖(fullV h t₁ - fullV h t₀) - (fullV h u₁ - fullV h u₀)‖` is bounded by the single-path
contraction `(exp(6r)/d)^h * ‖(t₁ s₀ - t₀ s₀) - (u₁ s₀ - u₀ s₀)‖` plus the `h`-level bilinear
sum along `s₀`. -/
theorem fullV_mixed_diff_ball (hd : 2 ≤ n + 1) {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 1 / 100) :
    ∀ (h : ℕ) (s₀ : Pos n), s₀.length = h →
      ∀ (t₁ t₀ u₁ u₀ : Pos n → ℂ),
        (∀ s : Pos n, s.length = h → s ≠ s₀ → t₁ s = t₀ s ∧ u₁ s = u₀ s) →
        (∀ (k : ℕ) (p : Pos n), p.length + k = h →
          InBall n r (fullV (𝕜 := ℂ) k (fun δ => t₁ (p ++ δ))) ∧
          InBall n r (fullV (𝕜 := ℂ) k (fun δ => t₀ (p ++ δ))) ∧
          InBall n r (fullV (𝕜 := ℂ) k (fun δ => u₁ (p ++ δ))) ∧
          InBall n r (fullV (𝕜 := ℂ) k (fun δ => u₀ (p ++ δ)))) →
        ‖(fullV (𝕜 := ℂ) h t₁ - fullV (𝕜 := ℂ) h t₀) -
            (fullV (𝕜 := ℂ) h u₁ - fullV (𝕜 := ℂ) h u₀)‖ ≤
          (Real.exp (6 * r) / ((n + 1 : ℕ) : ℝ)) ^ h *
            ‖(t₁ s₀ - t₀ s₀) - (u₁ s₀ - u₀ s₀)‖ +
          ∑ t ∈ range h,
            (Real.exp (6 * r) / ((n + 1 : ℕ) : ℝ)) ^ t * (8 / ((n + 1 : ℕ) : ℝ)) *
              ‖fullV (𝕜 := ℂ) (h - (t + 1)) (fun δ => u₁ (s₀.take (t + 1) ++ δ)) -
                fullV (𝕜 := ℂ) (h - (t + 1)) (fun δ => u₀ (s₀.take (t + 1) ++ δ))‖ *
              (‖fullV (𝕜 := ℂ) (h - (t + 1)) (fun δ => t₁ (s₀.take (t + 1) ++ δ)) -
                  fullV (𝕜 := ℂ) (h - (t + 1)) (fun δ => u₁ (s₀.take (t + 1) ++ δ))‖ +
               ‖fullV (𝕜 := ℂ) (h - (t + 1)) (fun δ => t₀ (s₀.take (t + 1) ++ δ)) -
                  fullV (𝕜 := ℂ) (h - (t + 1)) (fun δ => u₀ (s₀.take (t + 1) ++ δ))‖ +
               ∑ i ∈ univ.erase (s₀.getD t ⟨0, Nat.succ_pos _⟩),
                 ‖fullV (𝕜 := ℂ) (h - (t + 1)) (fun δ => t₁ (s₀.take t ++ i :: δ)) -
                   fullV (𝕜 := ℂ) (h - (t + 1)) (fun δ => u₁ (s₀.take t ++ i :: δ))‖) := by
  intro h
  induction h with
  | zero =>
    intro s₀ hs₀ t₁ t₀ u₁ u₀ _ _
    cases s₀ with
    | nil => simp [fullV]
    | cons _ _ => simp at hs₀
  | succ h ih =>
    intro s₀ hs₀ t₁ t₀ u₁ u₀ hagree hball
    cases s₀ with
    | nil => simp at hs₀
    | cons j s' =>
      have hs' : s'.length = h := by simpa using hs₀
      let x₁ : Fin (n + 1) → ℂ := fun i => fullV (𝕜 := ℂ) h (fun δ => t₁ (i :: δ))
      let x₀ : Fin (n + 1) → ℂ := fun i => fullV (𝕜 := ℂ) h (fun δ => t₀ (i :: δ))
      let y₁ : Fin (n + 1) → ℂ := fun i => fullV (𝕜 := ℂ) h (fun δ => u₁ (i :: δ))
      let y₀ : Fin (n + 1) → ℂ := fun i => fullV (𝕜 := ℂ) h (fun δ => u₀ (i :: δ))
      have hxb : ∀ i, InBall n r (x₁ i) ∧ InBall n r (x₀ i) ∧ InBall n r (y₁ i) ∧ InBall n r (y₀ i) :=
        fun i => by simpa [x₁, x₀, y₁, y₀] using hball h [i] (by simp; omega)
      have hxeq : ∀ i, i ≠ j → x₁ i = x₀ i := fun i hi =>
        fullV_congr_len h _ _ fun δ hδ =>
          (hagree (i :: δ) (by simp [hδ]) (fun he => hi (List.cons.inj he).1)).1
      have hyeq : ∀ i, i ≠ j → y₁ i = y₀ i := fun i hi =>
        fullV_congr_len h _ _ fun δ hδ =>
          (hagree (i :: δ) (by simp [hδ]) (fun he => hi (List.cons.inj he).1)).2
      have hstep := psiK_mixed_diff_ball hd hr0 hr j x₁ x₀ y₁ y₀
        (fun i => (hxb i).1) (fun i => (hxb i).2.1) (fun i => (hxb i).2.2.1)
        (fun i => (hxb i).2.2.2) hxeq hyeq
      have hsub := ih s' hs' (fun δ => t₁ (j :: δ)) (fun δ => t₀ (j :: δ))
        (fun δ => u₁ (j :: δ)) (fun δ => u₀ (j :: δ))
        (fun δ hδ hne => hagree (j :: δ) (by simp [hδ]) (by simpa))
        (fun k p hkp => by simpa [List.cons_append] using hball k (j :: p) (by simp; omega))
      set ρ : ℝ := Real.exp (6 * r) / ((n + 1 : ℕ) : ℝ)
      have hρ0 : 0 ≤ ρ := by positivity
      have hsum_succ :
          ∑ t ∈ range (h + 1),
            ρ ^ t * (8 / ((n + 1 : ℕ) : ℝ)) *
              ‖fullV (𝕜 := ℂ) (h + 1 - (t + 1)) (fun δ => u₁ ((j :: s').take (t + 1) ++ δ)) -
                fullV (𝕜 := ℂ) (h + 1 - (t + 1)) (fun δ => u₀ ((j :: s').take (t + 1) ++ δ))‖ *
              (‖fullV (𝕜 := ℂ) (h + 1 - (t + 1)) (fun δ => t₁ ((j :: s').take (t + 1) ++ δ)) -
                  fullV (𝕜 := ℂ) (h + 1 - (t + 1)) (fun δ => u₁ ((j :: s').take (t + 1) ++ δ))‖ +
               ‖fullV (𝕜 := ℂ) (h + 1 - (t + 1)) (fun δ => t₀ ((j :: s').take (t + 1) ++ δ)) -
                  fullV (𝕜 := ℂ) (h + 1 - (t + 1)) (fun δ => u₀ ((j :: s').take (t + 1) ++ δ))‖ +
               ∑ i ∈ univ.erase ((j :: s').getD t ⟨0, Nat.succ_pos _⟩),
                 ‖fullV (𝕜 := ℂ) (h + 1 - (t + 1)) (fun δ => t₁ ((j :: s').take t ++ i :: δ)) -
                   fullV (𝕜 := ℂ) (h + 1 - (t + 1)) (fun δ => u₁ ((j :: s').take t ++ i :: δ))‖) =
          (8 / ((n + 1 : ℕ) : ℝ)) * ‖y₁ j - y₀ j‖ *
            (‖x₁ j - y₁ j‖ + ‖x₀ j - y₀ j‖ + ∑ i ∈ univ.erase j, ‖x₁ i - y₁ i‖) +
          ρ * ∑ t ∈ range h,
            ρ ^ t * (8 / ((n + 1 : ℕ) : ℝ)) *
              ‖fullV (𝕜 := ℂ) (h - (t + 1)) (fun δ => u₁ (j :: (s'.take (t + 1) ++ δ))) -
                fullV (𝕜 := ℂ) (h - (t + 1)) (fun δ => u₀ (j :: (s'.take (t + 1) ++ δ)))‖ *
              (‖fullV (𝕜 := ℂ) (h - (t + 1)) (fun δ => t₁ (j :: (s'.take (t + 1) ++ δ))) -
                  fullV (𝕜 := ℂ) (h - (t + 1)) (fun δ => u₁ (j :: (s'.take (t + 1) ++ δ)))‖ +
               ‖fullV (𝕜 := ℂ) (h - (t + 1)) (fun δ => t₀ (j :: (s'.take (t + 1) ++ δ))) -
                  fullV (𝕜 := ℂ) (h - (t + 1)) (fun δ => u₀ (j :: (s'.take (t + 1) ++ δ)))‖ +
               ∑ i ∈ univ.erase (s'.getD t ⟨0, Nat.succ_pos _⟩),
                 ‖fullV (𝕜 := ℂ) (h - (t + 1)) (fun δ => t₁ (j :: (s'.take t ++ i :: δ))) -
                   fullV (𝕜 := ℂ) (h - (t + 1)) (fun δ => u₁ (j :: (s'.take t ++ i :: δ)))‖) := by
        rw [Finset.sum_range_succ', Finset.mul_sum, add_comm]
        congr 1
        · simp only [pow_zero, one_mul, Nat.add_sub_cancel, List.take_succ_cons, List.take_zero,
            List.cons_append, List.nil_append, List.getD_cons_zero]
          rfl
        · refine Finset.sum_congr rfl fun t _ => ?_
          simp only [List.take_succ_cons, List.cons_append, List.getD_cons_succ,
            Nat.succ_sub_succ, pow_succ', mul_assoc]
      rw [hsum_succ]
      change ‖(psiK (n := n) (𝕜 := ℂ) x₁ - psiK (n := n) (𝕜 := ℂ) x₀) -
        (psiK (n := n) (𝕜 := ℂ) y₁ - psiK (n := n) (𝕜 := ℂ) y₀)‖ ≤ _
      calc _ ≤ ρ * ‖(x₁ j - x₀ j) - (y₁ j - y₀ j)‖ +
            (8 / ((n + 1 : ℕ) : ℝ)) * ‖y₁ j - y₀ j‖ *
              (‖x₁ j - y₁ j‖ + ‖x₀ j - y₀ j‖ + ∑ i ∈ univ.erase j, ‖x₁ i - y₁ i‖) := hstep
        _ ≤ ρ * (ρ ^ h * ‖(t₁ (j :: s') - t₀ (j :: s')) - (u₁ (j :: s') - u₀ (j :: s'))‖ + _) +
            (8 / ((n + 1 : ℕ) : ℝ)) * ‖y₁ j - y₀ j‖ *
              (‖x₁ j - y₁ j‖ + ‖x₀ j - y₀ j‖ + ∑ i ∈ univ.erase j, ‖x₁ i - y₁ i‖) :=
            add_le_add (mul_le_mul_of_nonneg_left hsub hρ0) le_rfl
        _ = _ := by rw [pow_succ']; ring

end PolydiscMixed

/-! ## 2. Prefix locality under single-leaf status flips -/

section LeafLocality

variable {n : ℕ}

/-- If `st₁` and `st₂` agree on all descendants `u ++ δ`, and every strict prefix of `u` in `T`
has `mn ≥ 2`, then `(promAt T st₁).sub u = (promAt T st₂).sub u`. -/
lemma promAt_sub_eq_of_agree_below :
    ∀ (u : Pos n) (T : PTree n) (st₁ st₂ : Pos n → Bool),
      (∀ k < u.length, ∀ s', T.sub (u.take k) = some s' → 2 ≤ s'.mn) →
      (∀ δ, st₁ (u ++ δ) = st₂ (u ++ δ)) →
      (promAt T st₁).sub u = (promAt T st₂).sub u
  | [], T, st₁, st₂, _, hag => by
      have hst : st₁ = st₂ := funext fun δ => by simpa using hag δ
      rw [hst]
  | i :: u', .leaf, _, _, _, _ => by simp [promAt, PTree.sub]
  | i :: u', .node c, st₁, st₂, hmn, hag => by
      have h2 : 2 ≤ (PTree.node c).mn := hmn 0 (by simp) (.node c) (sub_nil _)
      have hno : ∀ st : Pos n → Bool, ¬ ∃ j, isLeaf (c j) = true ∧ st [j] = true := by
        rintro st ⟨j, hj, _⟩
        have hcj : c j = .leaf := by cases hc : c j <;> simp_all [isLeaf]
        have := mn_node_le c j
        rw [hcj, mn_leaf] at this; omega
      simp only [promAt, hno st₁, hno st₂, ↓reduceIte, PTree.sub]
      refine promAt_sub_eq_of_agree_below u' (c i) (fun δ => st₁ (i :: δ)) (fun δ => st₂ (i :: δ))
        (fun k hk s' hs' => hmn (k + 1) (by simp; omega) s' (by simpa [List.take_succ_cons, PTree.sub] using hs'))
        (fun δ => by simpa [List.cons_append] using hag δ)

/-- If `(T₁).sub u = (T₂).sub u`, then `tf T₁ σ ov u = tf T₂ σ ov u`. -/
lemma tf_eq_of_sub_eq {T₁ T₂ : PTree n} (σ : Pos n → Bool) (ov : Option (Pos n × ℝ))
    {u : Pos n} (hsub : T₁.sub u = T₂.sub u) :
    tf T₁ σ ov u = tf T₂ σ ov u := by
  have hcut_none : ∀ (a u : Pos n) (t : PTree n), t.sub u = none → (cutAt t a).sub u = none := by
    intro a u; induction u generalizing a with
    | nil => intro t h; simp at h
    | cons i u' ih =>
      intro t h; cases a with
      | nil => simp [cutAt, PTree.sub]
      | cons j a' =>
        cases t with
        | leaf => simp [cutAt, PTree.sub]
        | node c =>
          simp only [PTree.sub] at h
          by_cases hij : i = j
          · subst hij; simp only [cutAt, PTree.sub, ↓reduceIte]; exact ih a' (c i) h
          · simp only [cutAt, PTree.sub, hij, ↓reduceIte]; exact h
  have hcut : ∀ (a : Pos n) (u : Pos n) (t₁ t₂ : PTree n),
      t₁.sub u = t₂.sub u → (cutAt t₁ a).sub u = (cutAt t₂ a).sub u := by
    intro a u
    induction u generalizing a with
    | nil =>
      intro t₁ t₂ h
      simp only [PTree.sub_nil, Option.some.injEq] at h
      rw [h]
    | cons i u' ih =>
      intro t₁ t₂ h
      cases a with
      | nil => simp [cutAt, PTree.sub]
      | cons j a' =>
        cases t₁ <;> cases t₂ <;> simp only [PTree.sub] at h
        · rfl
        · rename_i c₂
          by_cases hij : i = j
          · subst hij; simp only [cutAt, PTree.sub, ↓reduceIte]
            exact (hcut_none a' u' (c₂ i) h.symm).symm
          · simp only [cutAt, PTree.sub, hij, ↓reduceIte]; exact h
        · rename_i c₁
          by_cases hij : i = j
          · subst hij; simp only [cutAt, PTree.sub, ↓reduceIte]
            exact hcut_none a' u' (c₁ i) h
          · simp only [cutAt, PTree.sub, hij, ↓reduceIte]; exact h
        · rename_i c₁ c₂
          by_cases hij : i = j
          · subst hij; simp only [cutAt, PTree.sub, ↓reduceIte]; exact ih a' (c₁ i) (c₂ i) h
          · simp only [cutAt, PTree.sub, hij, ↓reduceIte]; exact h
  cases ov with
  | none =>
    unfold tf; dsimp only; unfold tv Bridge.occ; rw [hsub]
  | some ap =>
    rcases ap with ⟨a, pa⟩
    unfold tf; dsimp only; unfold tvO Bridge.occ; rw [hcut a u T₁ T₂ hsub]

private lemma isRegOf_no_prefix_stopped_all {L b : ℕ} {T0 : PTree n} {f : Pos n → Bool} {v : Pos n}
    (hv : isRegOf L b T0 f v = true) (hf_in : ∀ p, f p = true → p ∈ regRootsT0 L b T0) :
    ∀ u, u <+: v → f u = false := by
  intro u hu
  by_contra hne
  have htr : f u = true := Bool.eq_true_of_not_eq_false hne
  have := isRegOf_no_prefix_stopped hv u (hf_in u htr) hu
  rw [htr] at this; exact Bool.noConfusion this

/-- Every regular root `v ∈ regRootsT0 L b T0` has `mn ≥ L + b + 2` at every prefix `v.take k`
(`k ≤ v.length`), and therefore `mn ≥ 2` at every strict prefix of `v ++ s` (`s.length ≤ L`). -/
lemma mn_ge_two_strict_prefixes {L b : ℕ} (hL : 1 ≤ L) (hb : 2 ≤ b)
    {T0 : PTree n} {v : Pos n} (hv : v ∈ regRootsT0 L b T0) (s : Pos n) (hs : s.length ≤ L) :
    ∀ k < (v ++ s).length, ∀ s', T0.sub ((v ++ s).take k) = some s' → 2 ≤ s'.mn := by
  obtain ⟨hv_dvd, hv_all⟩ := (mem_regRootsT0_iff hL T0 v).mp hv
  intro k hk s' hs'
  by_cases hkv : k < v.length
  · rw [List.take_append_of_le_length hkv.le] at hs'
    set q := k / L
    have hq_le : q ≤ v.length / L := Nat.div_le_div_right hkv.le
    obtain ⟨sq, hsq, hmnq⟩ := hv_all q hq_le
    have hqL_le : q * L ≤ k := Nat.div_mul_le_self k L
    have htake : v.take k = v.take (q * L) ++ (v.take k).drop (q * L) := by
      have h1 : (v.take k).take (q * L) = v.take (q * L) := by
        rw [List.take_take, min_eq_left hqL_le]
      conv_lhs => rw [← List.take_append_drop (q * L) (v.take k), h1]
    rw [htake, sub_append _ _ hsq] at hs'
    have hsub_mn := mn_sub_le ((v.take k).drop (q * L)) hs'
    have hdrop_len : ((v.take k).drop (q * L)).length < L := by
      rw [List.length_drop, List.length_take, min_eq_left hkv.le]
      have hmod : q * L + k % L = k := by rw [Nat.mul_comm]; exact Nat.div_add_mod k L
      have hlt : k % L < L := Nat.mod_lt k (by omega)
      omega
    omega
  · obtain ⟨sv, hsv, hmnv⟩ := hv_all (v.length / L) le_rfl
    have hmul : v.length / L * L = v.length := Nat.div_mul_cancel hv_dvd
    rw [hmul, List.take_length] at hsv
    rw [List.take_append, List.take_of_length_le (by omega), sub_append v _ hsv] at hs'
    have hsub_mn := mn_sub_le (s.take (k - v.length)) hs'
    have hlen_vs : (v ++ s).length = v.length + s.length := List.length_append
    have htake_len : (s.take (k - v.length)).length ≤ L := by rw [List.length_take]; omega
    omega

/-- Same strict-prefix `mn ≥ 2` property on `shortAt b T0 f` when no prefix of `v` is stopped. -/
lemma shortAt_mn_ge_two_strict_prefixes {L b : ℕ} (hL : 1 ≤ L) (hb : 2 ≤ b)
    {T0 : PTree n} {f : Pos n → Bool} {v : Pos n}
    (hv : isRegOf L b T0 f v = true) (s : Pos n) (hs : s.length ≤ L)
    (hf_in : ∀ p, f p = true → p ∈ regRootsT0 L b T0) :
    ∀ k < (v ++ s).length, ∀ s', (shortAt b T0 f).sub ((v ++ s).take k) = some s' → 2 ≤ s'.mn := by
  have hv_reg : v ∈ regRootsT0 L b T0 := isRegOf_mem_regRootsT0 hv
  have hno_v : ∀ u, u <+: v → f u = false := isRegOf_no_prefix_stopped_all hv hf_in
  have hv_dvd : L ∣ v.length := ((mem_regRootsT0_iff hL T0 v).mp hv_reg).1
  -- No strict prefix of `v ++ s` can be stopped (lengths of stopped nodes are multiples of `L`).
  have hno_vs : ∀ k < (v ++ s).length, f ((v ++ s).take k) = false := by
    intro k hk
    by_contra hne
    have htr : f ((v ++ s).take k) = true := Bool.eq_true_of_not_eq_false hne
    have hreg_k : (v ++ s).take k ∈ regRootsT0 L b T0 := hf_in _ htr
    have hk_dvd : L ∣ ((v ++ s).take k).length := ((mem_regRootsT0_iff hL T0 _).mp hreg_k).1
    have hlen_k : ((v ++ s).take k).length = k := by rw [List.length_take, min_eq_left hk.le]
    rw [hlen_k] at hk_dvd
    by_cases hkv : k ≤ v.length
    · rw [List.take_append_of_le_length hkv] at htr
      have := hno_v (v.take k) (List.take_prefix k v)
      rw [htr] at this; exact Bool.noConfusion this
    · have hlen_vs : (v ++ s).length ≤ v.length + L := by rw [List.length_append]; omega
      obtain ⟨qv, hqv⟩ := hv_dvd
      obtain ⟨qk, hqk⟩ := hk_dvd
      have h1 : qv < qk := by nlinarith only [hqv, hqk, hkv, hL]
      have h2 : L * (qv + 1) ≤ L * qk := Nat.mul_le_mul_left L h1
      have h3 : L * (qv + 1) = L * qv + L := by ring
      omega
  have hmn_T0 := mn_ge_two_strict_prefixes hL hb hv_reg s hs
  -- Since `shortAt b T0 f` only caps at depth `≥ b + 1` below stopped nodes, and no strict prefix
  -- of `v ++ s` is stopped, `(shortAt b T0 f).sub ((v ++ s).take k) = shortAt b s' ...` has `mn ≥ 2`.
  have hmn_short : ∀ (t : PTree n) (g : Pos n → Bool),
      (∀ u s'', g u = true → t.sub u = some s'' → b + 1 ≤ s''.mn) →
      min t.mn (b + 1) ≤ (shortAt b t g).mn := by
    intro t
    induction t with
    | leaf => intro g _; simp [shortAt]
    | node c ih =>
      intro g hg
      unfold shortAt
      split_ifs with hg0
      · have hcap_mn : ∀ (k : ℕ) (t' : PTree n), min t'.mn k ≤ (PTree.cap k t').mn := by
          intro k; induction k with
          | zero => intro t'; simp [PTree.cap]
          | succ k ihk =>
            intro t'; cases t' with
            | leaf => simp [PTree.cap]
            | node c' =>
              simp only [PTree.cap, PTree.mn]
              have hfin : ∀ i : Fin (n + 1), min (c' i).mn k ≤ (PTree.cap k (c' i)).mn :=
                fun i => ihk (c' i)
              have hinf : min ((Finset.univ : Finset (Fin (n + 1))).inf' Finset.univ_nonempty
                  (fun i => (c' i).mn)) k ≤
                  (Finset.univ : Finset (Fin (n + 1))).inf' Finset.univ_nonempty
                    (fun i => (PTree.cap k (c' i)).mn) := by
                refine Finset.le_inf' _ _ fun i _ => ?_
                exact le_trans (min_le_min_right k (Finset.inf'_le _ (Finset.mem_univ i))) (hfin i)
              omega
        exact hcap_mn (b + 1) (.node c)
      · simp only [PTree.mn]
        have hch : ∀ i : Fin (n + 1), min (c i).mn (b + 1) ≤ (shortAt b (c i) (fun δ => g (i :: δ))).mn :=
          fun i => ih i (fun δ => g (i :: δ)) fun u s'' hu hs'' =>
            hg (i :: u) s'' hu (by simpa [PTree.sub] using hs'')
        have hinf : min ((Finset.univ : Finset (Fin (n + 1))).inf' Finset.univ_nonempty
            (fun i => (c i).mn)) (b + 1) ≤
            (Finset.univ : Finset (Fin (n + 1))).inf' Finset.univ_nonempty
              (fun i => (shortAt b (c i) (fun δ => g (i :: δ))).mn) := by
          refine Finset.le_inf' _ _ fun i _ => ?_
          exact le_trans (min_le_min_right (b + 1) (Finset.inf'_le _ (Finset.mem_univ i))) (hch i)
        omega
  intro k hk s' hs'
  have hsub_eq := shortAt_sub_eq_of_no_stopped (b := b) T0 f ((v ++ s).take k)
    (fun u hu => by
      have hlen_u : u.length ≤ k := by
        have := hu.length_le; rw [List.length_take, min_eq_left hk.le] at this; exact this
      have hueq : u = (v ++ s).take u.length := by
        have h1 := List.prefix_iff_eq_take.mp hu
        rw [List.take_take, min_eq_left hlen_u] at h1; exact h1
      rw [hueq]; exact hno_vs u.length (by omega))
  cases hTsub : T0.sub ((v ++ s).take k) with
  | none => rw [hTsub] at hsub_eq; simp [hsub_eq] at hs'
  | some s0 =>
    rw [hTsub] at hsub_eq; simp only [Option.map_some] at hsub_eq
    rw [hsub_eq, Option.some.injEq] at hs'
    rw [← hs']
    have h2 : 2 ≤ s0.mn := hmn_T0 k hk s0 hTsub
    have hmin := hmn_short s0 (fun δ => f ((v ++ s).take k ++ δ)) fun u s'' hu hs'' => by
      have hreg_u := hf_in _ hu
      have hT_u : T0.sub ((v ++ s).take k ++ u) = some s'' := by
        rw [sub_append ((v ++ s).take k) u hTsub]; exact hs''
      obtain ⟨_, su, hsu, hmnsu⟩ := regRootsT0_sub hL hreg_u
      rw [hT_u, Option.some.injEq] at hsu; subst hsu; omega
    omega

/-- **Complete locality of `tf` and `z4f` under leaf flip `st_true` vs `st_false`**:
if `u = v ++ s` (`s.length ≤ L`) below a regular root `v` (or `u = v` regular) and `¬ (u <+: γ)`,
then `tf (promAt T0 st_true) σ ov u = tf (promAt T0 st_false) σ ov u` AND
`z4f L b T0 f st_true ov σ w u = z4f L b T0 f st_false ov σ w u`. -/
theorem tf_and_z4f_eq_of_not_prefix {L b : ℕ} (hL : 1 ≤ L) (hb : 2 ≤ b)
    (T0 : PTree n) (W θ : Pos n → ℝ) (st σ : Pos n → Bool) (ov : Option (Pos n × ℝ))
    (w : ℂ) (γ : Pos n) :
    let f := stoppedFn L b T0 W θ
    let st₁ := Function.update st γ true
    let st₀ := Function.update st γ false
    ∀ (v s : Pos n), isRegOf L b T0 f v = true → s.length ≤ L → ¬ (v ++ s <+: γ) →
      tf (promAt T0 st₁) σ ov (v ++ s) = tf (promAt T0 st₀) σ ov (v ++ s) ∧
      z4f L b T0 f st₁ ov σ w (v ++ s) = z4f L b T0 f st₀ ov σ w (v ++ s) := by
  classical
  dsimp only
  set f := stoppedFn L b T0 W θ
  set st₁ := Function.update st γ true
  set st₀ := Function.update st γ false
  have hf_in : ∀ p, f p = true → p ∈ regRootsT0 L b T0 := fun p hp => by
    have hpS : p ∈ stopSet L b T0 W θ := by
      unfold f stoppedFn at hp
      exact decide_eq_true_eq.mp hp
    exact (Finset.mem_filter.mp hpS).1
  -- Helper: equality of `tf` for any `u = v ++ s` with `v` regular, `s.length ≤ L`, `¬ (u <+: γ)`
  have htf_at : ∀ (v s : Pos n), isRegOf L b T0 f v = true → s.length ≤ L → ¬ (v ++ s <+: γ) →
      tf (promAt T0 st₁) σ ov (v ++ s) = tf (promAt T0 st₀) σ ov (v ++ s) ∧
      tf (actT b T0 f st₁) σ ov (v ++ s) = tf (actT b T0 f st₀) σ ov (v ++ s) := by
    intro v s hv hs hnp
    have hag : ∀ δ, st₁ ((v ++ s) ++ δ) = st₀ ((v ++ s) ++ δ) := fun δ => by
      have hne : (v ++ s) ++ δ ≠ γ := fun he => hnp ⟨δ, he⟩
      dsimp only [st₁, st₀]
      rw [Function.update_of_ne hne, Function.update_of_ne hne]
    have hsub1 : (promAt T0 st₁).sub (v ++ s) = (promAt T0 st₀).sub (v ++ s) :=
      promAt_sub_eq_of_agree_below (v ++ s) T0 st₁ st₀
        (mn_ge_two_strict_prefixes hL hb (isRegOf_mem_regRootsT0 hv) s hs) hag
    have hsub2 : (actT b T0 f st₁).sub (v ++ s) = (actT b T0 f st₀).sub (v ++ s) :=
      promAt_sub_eq_of_agree_below (v ++ s) (shortAt b T0 f) st₁ st₀
        (shortAt_mn_ge_two_strict_prefixes hL hb hv s hs hf_in) hag
    exact ⟨tf_eq_of_sub_eq σ ov hsub1, tf_eq_of_sub_eq σ ov hsub2⟩
  -- Prove `z4fAux` agreement by induction on fuel `fuel`
  have hz4_aux : ∀ (fuel : ℕ) (v s : Pos n),
      isRegOf L b T0 f v = true → s.length ≤ L → ¬ (v ++ s <+: γ) →
      z4fAux L b T0 f st₁ ov σ w fuel (v ++ s) = z4fAux L b T0 f st₀ ov σ w fuel (v ++ s) := by
    intro fuel
    induction fuel with
    | zero =>
      intro v s hv hs hnp
      have htf := (htf_at v s hv hs hnp).2
      unfold z4fAux
      rw [htf]
    | succ fuel ih =>
      intro v s hv hs hnp
      unfold z4fAux
      cases ov with
      | none =>
        dsimp only
        by_cases hreg : isRegOf L b T0 f (v ++ s) = true
        · rw [if_pos hreg, if_pos hreg]
          have htf1 := (htf_at v s hv hs hnp).1
          rw [htf1]
          congr 2; congr 1
          exact fullV_congr_len L _ _ fun t ht =>
            ih (v ++ s) t hreg ht.le fun hpre => hnp ((List.prefix_append (v ++ s) t).trans hpre)
        · rw [if_neg hreg, if_neg hreg, (htf_at v s hv hs hnp).2]
      | some ap =>
        rcases ap with ⟨a, pa⟩
        dsimp only
        by_cases hva : v ++ s = a
        · rw [if_pos hva, if_pos hva]
        · rw [if_neg hva, if_neg hva]
          by_cases hreg : isRegOf L b T0 f (v ++ s) = true
          · rw [if_pos hreg, if_pos hreg]
            have htf1 := (htf_at v s hv hs hnp).1
            rw [htf1]
            congr 2; congr 1
            exact fullV_congr_len L _ _ fun t ht =>
              ih (v ++ s) t hreg ht.le fun hpre => hnp ((List.prefix_append (v ++ s) t).trans hpre)
          · rw [if_neg hreg, if_neg hreg, (htf_at v s hv hs hnp).2]
  intro v s hv hs hnp
  exact ⟨(htf_at v s hv hs hnp).1, hz4_aux (T0.mx + 1) v s hv hs hnp⟩

end LeafLocality

/-! ## 3. First leaf-flip difference and mixed second difference on `dom L₀` -/

section Z7Bounds

variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
local notation "L₀" => (plan hd Q ε h)
local notation "s₀" => (D0.small hd ε)
local notation "Lblk" => (D0.len d (D0.small hd ε))
local notation "bblk" => (ConcreteCA1.L.bblkT d (D0.small hd ε))
local notation "Blast" => (4 * (Lblk + bblk + 2))
local notation "dec" => (D8.decay L₀)

/-- Helper: `2 * D0.tube hd ε h ≤ D0.small hd ε`. -/
lemma two_tube_le_small : 2 * D0.tube hd ε h ≤ s₀ := by
  have he := D0.envelope_pos hd ε h
  have hr := (D0.activity hd ε h).choose_spec.1
  have hact := altAgy.activity_le_small_div_envelope hd ε h
  have h1 : (D0.activity hd ε h).choose * D0.envelope hd ε h ≤ s₀ / 2 := by
    rw [le_div_iff₀ (by positivity)] at hact; linarith
  have h2 : 2 * D0.tube hd ε h * D0.envelope hd ε h ≤ (D0.activity hd ε h).choose := by
    refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (D0.tube_le_act hd ε h) (by norm_num)) he.le) ?_
    rw [← mul_div_assoc, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    linarith [mul_nonneg hr.le (Nat.cast_nonneg (α := ℝ) (D0.auxPrice d s₀))]
  have he1 : 1 ≤ D0.envelope hd ε h := by
    have hres := altAgy.reserve_le_envelope hd ε h
    have hres1 : 1 ≤ D0.reserve hd ε h := by
      have hs0 := D0.small_pos hd h
      have hpow : (1 : ℝ) ≤ ((d : ℝ) + 2) ^ D0.padding hd ε := by
        have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
        exact one_le_pow₀ (by linarith)
      unfold D0.reserve
      have hsum : 1 ≤ 1 + |D0.proj5 hd ε| + |(D0.proj6 hd ε h).choose| + |(D0.layout hd ε).BZ12| +
          |(D0.words hd ε).choose| + |D0.coeff3 hd s₀| + 1 / s₀ := by
        linarith [abs_nonneg (D0.proj5 hd ε), abs_nonneg (D0.proj6 hd ε h).choose,
          abs_nonneg (D0.layout hd ε).BZ12, abs_nonneg (D0.words hd ε).choose,
          abs_nonneg (D0.coeff3 hd s₀), div_nonneg zero_le_one hs0.le]
      nlinarith
    linarith
  have h3 : 2 * D0.tube hd ε h * (D0.envelope hd ε h) ^ 2 ≤ s₀ / 2 := by
    have := mul_le_mul_of_nonneg_right h2 he.le
    calc 2 * D0.tube hd ε h * D0.envelope hd ε h ^ 2
        = 2 * D0.tube hd ε h * D0.envelope hd ε h * D0.envelope hd ε h := by ring
      _ ≤ (D0.activity hd ε h).choose * D0.envelope hd ε h := this
      _ ≤ s₀ / 2 := h1
  have h4 : 1 ≤ (D0.envelope hd ε h) ^ 2 := by nlinarith
  have ht0 : 0 ≤ 2 * D0.tube hd ε h := by have := D0.tube_pos hd ε h; linarith
  have hs0 : 0 ≤ s₀ := (D0.small_pos hd h).le
  nlinarith

/-- On `dom L₀`, `‖w‖ ≤ 1 + s₀` and `‖1 - w‖ + ‖w‖ ≤ 1 + 2 * s₀`. -/
lemma dom_norm_bounds {w : ℂ} (hw : w ∈ dom L₀) :
    ‖w‖ ≤ 1 + s₀ ∧ ‖1 - w‖ + ‖w‖ ≤ 1 + 2 * s₀ := by
  obtain ⟨z0, ⟨t0, ht0a, ht0b, hz0⟩, hwz0⟩ := Metric.mem_thickening_iff.mp hw
  rw [dist_eq_norm] at hwz0
  have h2t : ‖w - (t0 : ℂ)‖ ≤ s₀ := by
    have h1 : ‖w - z0‖ + ‖z0 - (t0 : ℂ)‖ ≤ 2 * D0.tube hd ε h := by
      change ‖w - z0‖ < D0.tube hd ε h at hwz0
      change ‖z0 - (t0 : ℂ)‖ ≤ D0.tube hd ε h at hz0
      linarith
    exact ((norm_sub_le_norm_sub_add_norm_sub w z0 (t0 : ℂ)).trans h1).trans
      (two_tube_le_small hd ε h)
  have hw_le : ‖w‖ ≤ t0 + s₀ := by
    have htri := norm_add_le (t0 : ℂ) (w - (t0 : ℂ))
    rw [add_sub_cancel, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht0a] at htri
    linarith
  have h1w_le : ‖1 - w‖ ≤ (1 - t0) + s₀ := by
    have hsplit : (1 : ℂ) - w = ((1 - t0 : ℝ) : ℂ) - (w - (t0 : ℂ)) := by push_cast; ring
    rw [hsplit]
    have htri := norm_sub_le ((1 - t0 : ℝ) : ℂ) (w - (t0 : ℂ))
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)] at htri
    linarith
  exact ⟨by linarith, by linarith⟩

include h in
/-- One-block contraction with complex multiplier `1 + 2 * s₀`:
`(1 + 2 * s₀) * (exp(30 * s₀) / d)^Lblk ≤ dpow (d - 1) ((1 - lam / 2) * Lblk)`. -/
lemma one_add_two_small_step_le_of_rate {lam : ℝ} (h150 : 150 * s₀ ≤ lam * Real.log d) :
    (1 + 2 * s₀) * (Real.exp (30 * s₀) / (d : ℝ)) ^ Lblk ≤
      dpow (d - 1) ((1 - lam / 2) * (Lblk : ℝ)) := by
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  have hcast : d - 1 + 1 = d := by omega
  have hL8 : 8 ≤ Lblk := le_max_left 8 _
  have hL8R : (8 : ℝ) ≤ (Lblk : ℝ) := by exact_mod_cast hL8
  have hs0 : 0 < s₀ := D0.small_pos hd h
  have h1 : 1 + 2 * s₀ ≤ Real.exp (2 * s₀) := by linarith [Real.add_one_le_exp (2 * s₀)]
  have h2 : (Real.exp (30 * s₀) / (d : ℝ)) ^ Lblk =
      Real.exp (30 * s₀ * (Lblk : ℝ) - (Lblk : ℝ) * Real.log d) := by
    rw [div_pow, ← Real.exp_nat_mul, Real.exp_sub, ← Real.rpow_natCast, Real.rpow_def_of_pos hd0]
    congr 1 <;> [congr 1; congr 1] <;> ring
  have hdp : dpow (d - 1) ((1 - lam / 2) * (Lblk : ℝ)) =
      Real.exp (-(1 - lam / 2) * (Lblk : ℝ) * Real.log d) := by
    unfold dpow; rw [hcast, Real.rpow_def_of_pos hd0]; congr 1; ring
  rw [h2, hdp]
  calc (1 + 2 * s₀) * Real.exp (30 * s₀ * (Lblk : ℝ) - (Lblk : ℝ) * Real.log d)
      ≤ Real.exp (2 * s₀) * Real.exp (30 * s₀ * (Lblk : ℝ) - (Lblk : ℝ) * Real.log d) :=
        mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    _ = Real.exp (2 * s₀ + (30 * s₀ * (Lblk : ℝ) - (Lblk : ℝ) * Real.log d)) :=
        (Real.exp_add _ _).symm
    _ ≤ Real.exp (-(1 - lam / 2) * (Lblk : ℝ) * Real.log d) := by
        apply Real.exp_le_exp.mpr
        nlinarith only [h150, hL8R, hs0]

/-- Depth bound at a non-regular prefix of a leaf of `shortAt bblk T0 f`:
for 4-balanced `T0` and `γ ∈ leaves (shortAt bblk T0 f)` with `v <+: γ`, if `v` is NOT regular
in `actT` (`isRegOf Lblk bblk T0 f v = false`), then `γ.length ≤ v.length + Blast`. -/
lemma leaf_shortAt_length_le_add_Blast {T0 : PTree (d - 1)} (hbal : Balanced 4 T0)
    (W θ : Pos (d - 1) → ℝ) {γ v : Pos (d - 1)}
    (hγ : γ ∈ leaves (shortAt bblk T0 (stoppedFn Lblk bblk T0 W θ)))
    (hvγ : v <+: γ) (hvdvd : Lblk ∣ v.length)
    (hreg_prev : ∀ k < v.length / Lblk,
      isRegOf Lblk bblk T0 (stoppedFn Lblk bblk T0 W θ) (v.take (k * Lblk)) = true)
    (hvnr : isRegOf Lblk bblk T0 (stoppedFn Lblk bblk T0 W θ) v = false) :
    γ.length ≤ v.length + Blast := by
  classical
  set f := stoppedFn Lblk bblk T0 W θ
  set S := stopSet Lblk bblk T0 W θ
  have hL1 : 1 ≤ Lblk := le_trans (by decide : 1 ≤ 8) (le_max_left 8 _)
  -- Helper: any leaf of `t` has length ≤ `t.mx`
  have hleaf_le_mx : ∀ (t : PTree (d - 1)) (p : Pos (d - 1)), p ∈ leaves t → p.length ≤ t.mx := by
    intro t; induction t with
    | leaf => intro p hp; simp [leaves] at hp; subst hp; simp
    | node c ih =>
      intro p hp
      simp only [leaves, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image] at hp
      obtain ⟨i, q, hq, rfl⟩ := hp
      have h1 := ih i q hq
      have h2 : (c i).mx ≤ (Finset.univ : Finset (Fin (d - 1 + 1))).sup (fun j => (c j).mx) :=
        Finset.le_sup (f := fun j => (c j).mx) (Finset.mem_univ i)
      simp only [List.length_cons, PTree.mx]; omega
  -- Helper: `p ∈ leaves t → u <+: p → ∃ s, t.sub u = some s ∧ p.drop u.length ∈ leaves s`
  have hleaf_sub : ∀ (t : PTree (d - 1)) (u p : Pos (d - 1)),
      p ∈ leaves t → u <+: p → ∃ s, t.sub u = some s ∧ p.drop u.length ∈ leaves s := by
    intro t u; induction u generalizing t with
    | nil => intro p hp _; exact ⟨t, sub_nil t, by simpa using hp⟩
    | cons i u' ih =>
      intro p hp hpre
      cases t with
      | leaf =>
        simp [leaves] at hp; subst hp; simp at hpre
      | node c =>
        obtain ⟨r, hr⟩ := hpre
        have hp_cons : p = i :: (u' ++ r) := by simpa [List.cons_append] using hr.symm
        rw [hp_cons] at hp
        simp only [leaves, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
          List.cons.injEq] at hp
        obtain ⟨j, q, hq, hji, hqr⟩ := hp
        subst hji
        obtain ⟨s, hs, hdrop⟩ := ih (c j) q hq ⟨r, hqr.symm⟩
        refine ⟨s, by simpa [PTree.sub] using hs, ?_⟩
        rw [hp_cons, List.length_cons, List.drop_succ_cons, ← hqr]
        exact hdrop
  have hf_in : ∀ p, f p = true → p ∈ regRootsT0 Lblk bblk T0 := fun p hp => by
    have hpS : p ∈ S := by simpa [f, stoppedFn, S] using hp
    exact (Finset.mem_filter.mp hpS).1
  -- No strict prefix of `v` is stopped
  have hno_strict : ∀ u, u <+: v → u ≠ v → f u = false := by
    intro u huv hne
    by_contra htr
    have huS : u ∈ S := by simpa [f, stoppedFn, S] using Bool.eq_true_of_not_eq_false htr
    have hu_reg := (Finset.mem_filter.mp huS).1
    have hu_dvd : Lblk ∣ u.length := ((mem_regRootsT0_iff hL1 T0 u).mp hu_reg).1
    have hu_lt : u.length < v.length := lt_of_le_of_ne huv.length_le fun he =>
      hne (by rw [List.prefix_iff_eq_take.mp huv, he, List.take_length])
    obtain ⟨qu, hqu⟩ := hu_dvd
    obtain ⟨qv, hqv⟩ := hvdvd
    have hq_lt : qu < qv := by nlinarith only [hqu, hqv, hu_lt, hL1]
    have hvdiv : v.length / Lblk = qv := by rw [hqv, Nat.mul_div_cancel_left _ (by omega)]
    have hreg_u := hreg_prev qu (by omega)
    have htake_u : v.take (qu * Lblk) = u := by
      rw [mul_comm, ← hqu]; exact (List.prefix_iff_eq_take.mp huv).symm
    rw [htake_u] at hreg_u
    have := isRegOf_no_prefix_stopped_all hreg_u hf_in u (List.prefix_refl u)
    rw [Bool.eq_true_of_not_eq_false htr] at this
    exact Bool.noConfusion this
  obtain ⟨sv_sh, hsv_sh, hdrop_leaf⟩ := hleaf_sub _ v γ hγ hvγ
  have hdrop_le : γ.length - v.length ≤ sv_sh.mx := by
    have := hleaf_le_mx sv_sh (γ.drop v.length) hdrop_leaf
    rwa [List.length_drop] at this
  have hv_le_γ : v.length ≤ γ.length := hvγ.length_le
  by_cases hfv : f v = true
  · -- `v ∈ S`: `shortAt` caps at depth `bblk + 1`, so `sv_sh.mx ≤ bblk + 1 ≤ Blast`
    have hmx_le : sv_sh.mx ≤ bblk + 1 :=
      shortAt_sub_mx_le_of_stopped T0 f v sv_sh hfv hsv_sh
    omega
  · -- `f v = false`, so `v ∉ regRootsT0 Lblk bblk T0`, hence `(T0.sub v).mn < Lblk + bblk + 2`
    have hfv' : f v = false := Bool.eq_false_iff.mpr hfv
    have hno_v : ∀ u, u <+: v → f u = false := fun u hu => by
      by_cases he : u = v
      · exact he ▸ hfv'
      · exact hno_strict u hu he
    have hsub_sh := shortAt_sub_eq_of_no_stopped (b := bblk) T0 f v hno_v
    cases hT0v : T0.sub v with
    | none => rw [hT0v] at hsub_sh; simp [hsub_sh] at hsv_sh
    | some s0 =>
      rw [hT0v] at hsub_sh; simp only [Option.map_some] at hsub_sh
      rw [hsub_sh, Option.some.injEq] at hsv_sh
      have hsh_mx_le : ∀ (t : PTree (d - 1)) (g : Pos (d - 1) → Bool), (shortAt bblk t g).mx ≤ t.mx := by
        intro t; induction t with
        | leaf => intro g; simp [shortAt]
        | node c ih =>
          intro g; unfold shortAt
          split_ifs
          · have hcap : ∀ (k : ℕ) (t' : PTree (d - 1)), (PTree.cap k t').mx ≤ t'.mx := by
              intro k; induction k with
              | zero => intro t'; simp [PTree.cap]
              | succ k ihk =>
                intro t'; cases t' with
                | leaf => simp [PTree.cap]
                | node c' =>
                  simp only [PTree.cap, PTree.mx]
                  have : (Finset.univ : Finset (Fin (d - 1 + 1))).sup
                      (fun i => (PTree.cap k (c' i)).mx) ≤
                      (Finset.univ : Finset (Fin (d - 1 + 1))).sup (fun i => (c' i).mx) :=
                    Finset.sup_le fun i _ =>
                      (ihk (c' i)).trans (Finset.le_sup (f := fun j => (c' j).mx) (Finset.mem_univ i))
                  omega
            exact hcap (bblk + 1) (.node c)
          · simp only [PTree.mx]
            have : (Finset.univ : Finset (Fin (d - 1 + 1))).sup
                (fun i => (shortAt bblk (c i) (fun δ => g (i :: δ))).mx) ≤
                (Finset.univ : Finset (Fin (d - 1 + 1))).sup (fun i => (c i).mx) :=
              Finset.sup_le fun i _ =>
                (ih i _).trans (Finset.le_sup (f := fun j => (c j).mx) (Finset.mem_univ i))
            omega
      have hvnr_T0 : v ∉ regRootsT0 Lblk bblk T0 := by
        intro hv_reg
        have hlay : (v, PieceKind.regular) ∈ SC.Phi.Layout2.layoutT0 Lblk bblk T0 := by
          unfold regRootsT0 at hv_reg
          simp only [List.mem_toFinset, List.mem_map, List.mem_filter, beq_iff_eq] at hv_reg
          obtain ⟨⟨p, k⟩, ⟨hp, rfl⟩, rfl⟩ := hv_reg; exact hp
        have htr : isRegOf Lblk bblk T0 f v = true := by
          unfold isRegOf SC.Phi.Layout2.inheritLayout
          rw [decide_eq_true_eq, List.mem_map]
          refine ⟨(v, .regular), List.mem_filter.mpr ⟨hlay, ?_⟩, by simp [hfv']⟩
          rw [Bool.not_eq_true', List.any_eq_false]
          intro r _
          simp only [Bool.and_eq_true, decide_eq_true_eq, not_and]
          rintro ⟨hfr, hrpre⟩ hrne
          have := hno_strict r.1 hrpre hrne
          rw [hfr] at this; exact Bool.noConfusion this
        rw [htr] at hvnr; exact Bool.noConfusion hvnr
      have hs0_mn : s0.mn < Lblk + bblk + 2 := by
        by_contra hge; push Not at hge
        apply hvnr_T0
        rw [mem_regRootsT0_iff hL1 T0 v]
        refine ⟨hvdvd, fun k hk => ?_⟩
        by_cases hkeq : k = v.length / Lblk
        · subst hkeq
          rw [Nat.div_mul_cancel hvdvd, List.take_length]
          exact ⟨s0, hT0v, hge⟩
        · have hklt : k < v.length / Lblk := lt_of_le_of_ne hk hkeq
          exact (regRootsT0_sub hL1 (isRegOf_mem_regRootsT0 (hreg_prev k hklt))).2
      have hs0_mx : s0.mx ≤ Blast := by
        have hbal_s0 : Balanced 4 s0 := hbal.sub v hT0v
        have := hbal_s0.mx_le; omega
      have hsv_mx : sv_sh.mx ≤ s0.mx := by rw [← hsv_sh]; exact hsh_mx_le s0 _
      omega

/-- **First leaf-flip difference bound for `tf` and `z4f` on ALL of `dom L₀`**:
for ANY `γ ∈ leaves (shortAt bblk T0 f)` and ANY active regular root `v`,
at every internal level `k` (`p.length + k = Lblk`) and at root `v`, flipping `st` at `γ`
changes both `tf` and `z4f` by at most `(10 * s₀ / d) * d^Blast * dpow ((1 - lam/2) * (γ.length - |u|))`
when `u <+: γ`, and by `0` when `¬ (u <+: γ)`. -/
theorem z4f_flip_diff_le_of_rate {lam : ℝ} (hlam0 : 0 < lam) (hlam_le : lam ≤ dec)
    (h150 : 150 * s₀ ≤ lam * Real.log d)
    (T0 : PTree (d - 1)) (hbal : Balanced 4 T0)
    (W θ : Pos (d - 1) → ℝ) (st σ : Pos (d - 1) → Bool)
    (ov : Option (Pos (d - 1) × ℝ))
    (hs : ∀ v, isRegOf Lblk bblk T0 (stoppedFn Lblk bblk T0 W θ) v = true →
      P8.energy dec (stopSet Lblk bblk T0 W θ) v ≤ 2)
    (hov : OvOK Lblk bblk T0 (stoppedFn Lblk bblk T0 W θ) ov)
    {w : ℂ} (hw : w ∈ dom L₀)
    {γ : Pos (d - 1)} (hγ : γ ∈ leaves (shortAt bblk T0 (stoppedFn Lblk bblk T0 W θ))) :
    let f := stoppedFn Lblk bblk T0 W θ
    let st₁ := Function.update st γ true
    let st₀ := Function.update st γ false
    let X₁ := tf (promAt T0 st₁) σ ov
    let X₀ := tf (promAt T0 st₀) σ ov
    let F₁ := z4f Lblk bblk T0 f st₁ ov σ w
    let F₀ := z4f Lblk bblk T0 f st₀ ov σ w
    let Cflip := (10 * s₀ / (d : ℝ)) * (d : ℝ) ^ Blast
    ∀ v, isRegOf Lblk bblk T0 f v = true → P8.Active ov v →
      (v <+: γ →
        ‖(X₁ v : ℂ) - (X₀ v : ℂ)‖ ≤ Cflip * dpow (d - 1) ((1 - lam / 2) * ((γ.length - v.length : ℕ) : ℝ)) ∧
        ‖F₁ v - F₀ v‖ ≤ Cflip * dpow (d - 1) ((1 - lam / 2) * ((γ.length - v.length : ℕ) : ℝ))) ∧
      (∀ (k : ℕ) (p : Pos (d - 1)), p.length + k = Lblk →
        (¬ (v ++ p <+: γ) →
          fullV (𝕜 := ℂ) k (fun δ => (X₁ (v ++ p ++ δ) : ℂ)) =
            fullV (𝕜 := ℂ) k (fun δ => (X₀ (v ++ p ++ δ) : ℂ)) ∧
          fullV (𝕜 := ℂ) k (fun δ => F₁ (v ++ p ++ δ)) =
            fullV (𝕜 := ℂ) k (fun δ => F₀ (v ++ p ++ δ))) ∧
        (v ++ p <+: γ →
          ‖fullV (𝕜 := ℂ) k (fun δ => (X₁ (v ++ p ++ δ) : ℂ)) -
              fullV (𝕜 := ℂ) k (fun δ => (X₀ (v ++ p ++ δ) : ℂ))‖ ≤
            Cflip * dpow (d - 1) ((1 - lam / 2) * ((γ.length - (v ++ p).length : ℕ) : ℝ)) ∧
          ‖fullV (𝕜 := ℂ) k (fun δ => F₁ (v ++ p ++ δ)) -
              fullV (𝕜 := ℂ) k (fun δ => F₀ (v ++ p ++ δ))‖ ≤
            Cflip * dpow (d - 1) ((1 - lam / 2) * ((γ.length - (v ++ p).length : ℕ) : ℝ)))) := by
  classical
  dsimp only
  set f := stoppedFn Lblk bblk T0 W θ
  set st₁ := Function.update st γ true
  set st₀ := Function.update st γ false
  set X₁ := tf (promAt T0 st₁) σ ov
  set X₀ := tf (promAt T0 st₀) σ ov
  set F₁ := z4f Lblk bblk T0 f st₁ ov σ w
  set F₀ := z4f Lblk bblk T0 f st₀ ov σ w
  set Cflip : ℝ := (10 * s₀ / (d : ℝ)) * (d : ℝ) ^ Blast
  have hd' : 2 ≤ d - 1 + 1 := by omega
  have hcast : d - 1 + 1 = d := by omega
  have hcastR : ((d - 1 + 1 : ℕ) : ℝ) = (d : ℝ) := by exact_mod_cast hcast
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  have hL8 : 8 ≤ Lblk := le_max_left 8 _
  have hL1 : 1 ≤ Lblk := by omega
  have hb2 : 2 ≤ bblk := (ConcreteCA1.L.blocks_pos d s₀).2
  have hs0 : 0 < s₀ := D0.small_pos hd h
  have h5s : 5 * s₀ ≤ 1 / 100 := five_small_le hd ε
  have hCflip_nn : 0 ≤ Cflip := by unfold Cflip; positivity
  have hlam1 : lam ≤ 1 := hlam_le.trans (by
    have hb := beta_le_tiny_log hd ε h
    have hlog := ConcreteCA1.L.log_pos_of_two_le hd
    unfold D8.decay
    change D0.beta hd ε / (4 * Real.log d) ≤ 1
    rw [div_le_one (by positivity)]; linarith)
  have h1w := (dom_norm_bounds hd Q ε h hw).2
  have hstep_blk := one_add_two_small_step_le_of_rate hd ε h h150
  have hstep_1 : Real.exp (30 * s₀) / (d : ℝ) ≤ dpow (d - 1) (1 - lam / 2) := by
    have hlog := ConcreteCA1.L.log_pos_of_two_le hd
    unfold dpow; rw [hcastR, Real.rpow_def_of_pos hd0]
    conv_lhs => rw [div_eq_mul_inv, ← Real.exp_log hd0, ← Real.exp_neg, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    nlinarith only [h150, hlog, hs0]
  have hball1 := z4f_ball_and_linear_le_of_rate hd Q ε h hlam0 hlam_le h150
    T0 W θ st₁ σ ov hs hov hw
  have hball0 := z4f_ball_and_linear_le_of_rate hd Q ε h hlam0 hlam_le h150
    T0 W θ st₀ σ ov hs hov hw
  have h4le5 : ∀ z : ℂ, InBall (d - 1) (4 * s₀) z → InBall (d - 1) (5 * s₀) z := fun z hz => by
    unfold InBall at hz ⊢; exact hz.trans (div_le_div_of_nonneg_right (by linarith) (by positivity))
  have hactive_iff : ∀ u, P8.Active ov u ↔ NotBelowOv ov u ∧ P8.Layout.Apart ov u := fun u =>
    ⟨fun h => ⟨fun a pa he h' => h a pa he h'.1, fun a pa he ha => h a pa he (by rw [ha])⟩,
     fun ⟨h1, h2⟩ a pa he hp => h1 a pa he ⟨hp, (h2 a pa he).symm⟩⟩
  have hhit_eq : ∀ {a : Pos (d - 1)} {pa : ℝ}, ov = some (a, pa) →
      (X₁ a : ℂ) = (X₀ a : ℂ) ∧ F₁ a = F₀ a := by
    intro a pa hov_eq
    have hcut_sub : ∀ (t : PTree (d - 1)) (p : Pos (d - 1)), (cutAt t p).sub p = some .leaf ∨ (cutAt t p).sub p = none := by
      intro t p; induction p generalizing t with
      | nil => simp [cutAt]
      | cons i p' ih =>
        cases t with
        | leaf => simp [cutAt, PTree.sub]
        | node c => simpa [cutAt, PTree.sub] using ih (c i)
    have hF_eq : F₁ a = F₀ a := by
      unfold F₁ F₀ z4f; rw [hov_eq]; unfold z4fAux; simp
    have hX_eq : X₁ a = X₀ a := by
      have ha_reach := (hov a pa hov_eq).2
      have hcut_some : ∀ (p : Pos (d - 1)) (t : PTree (d - 1)), (t.sub p).isSome → (cutAt t p).sub p = some .leaf := by
        intro p; induction p with
        | nil => intro t _; simp [cutAt]
        | cons i p' ih =>
          intro t ht; cases t with
          | leaf => simp [PTree.sub] at ht
          | node c => simpa [cutAt, PTree.sub] using ih (c i) ht
      have hprom_some : ∀ (p : Pos (d - 1)) (t : PTree (d - 1)) (st' : Pos (d - 1) → Bool),
          (t.sub p).isSome → (∀ k < p.length, ∀ s', t.sub (p.take k) = some s' → 2 ≤ s'.mn) →
          ((promAt t st').sub p).isSome := by
        intro p; induction p with
        | nil => intro t st' _ _; simp
        | cons i p' ih =>
          intro t st' ht hmn; cases t with
          | leaf => simp [PTree.sub] at ht
          | node c =>
            have h2 := hmn 0 (by simp) (.node c) (sub_nil _)
            have hno : ¬ ∃ j, isLeaf (c j) = true ∧ st' [j] = true := by
              rintro ⟨j, hj, _⟩
              have hcj : c j = .leaf := by cases hc : c j <;> simp_all [isLeaf]
              have := mn_node_le c j; rw [hcj, mn_leaf] at this; omega
            simp only [promAt, hno, ↓reduceIte, PTree.sub]
            exact ih (c i) (fun δ => st' (i :: δ)) ht fun k hk s' hs' =>
              hmn (k + 1) (by simp; omega) s' (by simpa [List.take_succ_cons, PTree.sub] using hs')
      obtain ⟨ma, hma1, hmalen, hmareg⟩ := ha_reach
      have ha_pre : ∀ k < a.length, ∀ s', T0.sub (a.take k) = some s' → 2 ≤ s'.mn := by
        have hv_reg := isRegOf_mem_regRootsT0 (hmareg (ma - 1) (by omega))
        have hlen_pre : (a.take ((ma - 1) * Lblk)).length = (ma - 1) * Lblk := by
          rw [List.length_take, min_eq_left (by rw [hmalen]; exact Nat.mul_le_mul_right Lblk (by omega))]
        have ha_eq : a = a.take ((ma - 1) * Lblk) ++ a.drop ((ma - 1) * Lblk) := (List.take_append_drop _ a).symm
        have hdrop_len : (a.drop ((ma - 1) * Lblk)).length ≤ Lblk := by
          rw [List.length_drop, hmalen]
          have : (ma - 1) * Lblk + Lblk = ma * Lblk := by
            cases ma with | zero => omega | succ m' => simp [Nat.succ_mul]
          omega
        intro k hk s' hs'
        rw [ha_eq] at hk hs'
        exact mn_ge_two_strict_prefixes hL1 hb2 hv_reg (a.drop ((ma - 1) * Lblk)) hdrop_len k hk s' hs'
      have hT0a_some : (T0.sub a).isSome := by
        have hv_reg := isRegOf_mem_regRootsT0 (hmareg (ma - 1) (by omega))
        obtain ⟨_, sv, hsv, hmnv⟩ := regRootsT0_sub hL1 hv_reg
        have ha_eq : a = a.take ((ma - 1) * Lblk) ++ a.drop ((ma - 1) * Lblk) := (List.take_append_drop _ a).symm
        have hdrop_len : (a.drop ((ma - 1) * Lblk)).length = Lblk := by
          rw [List.length_drop, hmalen]
          cases ma with | zero => omega | succ m' => simp [Nat.succ_mul]
        have hsub_ex : ∀ (t : PTree (d - 1)) (q : Pos (d - 1)), q.length ≤ t.mn → (t.sub q).isSome := by
          intro t; induction t with
          | leaf => intro q hq; cases q with | nil => rfl | cons _ _ => simp at hq
          | node c ih =>
            intro q hq; cases q with
            | nil => rfl
            | cons i q' =>
              have := mn_node_le c i
              exact ih i q' (by simp at hq; omega)
        rw [ha_eq, sub_append _ _ hsv]
        exact hsub_ex sv _ (by omega)
      have hc1 := hcut_some a (promAt T0 st₁) (hprom_some a T0 st₁ hT0a_some ha_pre)
      have hc0 := hcut_some a (promAt T0 st₀) (hprom_some a T0 st₀ hT0a_some ha_pre)
      dsimp only [X₁, X₀]; rw [hov_eq]; simp only [tf, tvO, Bridge.occ]; rw [hc1, hc0]
    exact ⟨congrArg Complex.ofReal hX_eq, hF_eq⟩
  -- Core induction on `m = T0.mx - v.length` for regular `v` with `v <+: γ`
  have hroot : ∀ m : ℕ, ∀ v : Pos (d - 1), T0.mx - v.length = m →
      isRegOf Lblk bblk T0 f v = true → P8.Active ov v → v <+: γ →
      ‖(X₁ v : ℂ) - (X₀ v : ℂ)‖ ≤ Cflip * dpow (d - 1) ((1 - lam / 2) * ((γ.length - v.length : ℕ) : ℝ)) ∧
      ‖F₁ v - F₀ v‖ ≤ Cflip * dpow (d - 1) ((1 - lam / 2) * ((γ.length - v.length : ℕ) : ℝ)) := by
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro v hm hv hact hvγ
      obtain ⟨hnb, hap⟩ := (hactive_iff v).mp hact
      have hsh1 := shell_sandB hd' hL1 hb2 T0 W θ st₁ σ ov hov v hv hnb hap
      have hsh0 := shell_sandB hd' hL1 hb2 T0 W θ st₀ σ ov hov v hv hnb hap
      have hv_len_le : v.length ≤ T0.mx := hsh1.1
      have hf_in : ∀ p, f p = true → p ∈ regRootsT0 Lblk bblk T0 := fun p hp => by
        have hpS : p ∈ stopSet Lblk bblk T0 W θ := by simpa [f, stoppedFn] using hp
        exact (Finset.mem_filter.mp hpS).1
      -- Since `v` is regular in `actT` and `v <+: γ ∈ leaves (shortAt bblk T0 f)`, `γ.length ≥ v.length + Lblk + 1`
      have hγ_gt : v.length + Lblk < γ.length := by
        have hv_reg := isRegOf_mem_regRootsT0 hv
        have hno_v := isRegOf_no_prefix_stopped_all hv hf_in
        obtain ⟨_, sv, hsv, hmnv⟩ := regRootsT0_sub hL1 hv_reg
        have hsub_sh := shortAt_sub_eq_of_no_stopped (b := bblk) T0 f v hno_v
        rw [hsv, Option.map_some] at hsub_sh
        -- Every leaf of `shortAt bblk sv g` has length `≥ Lblk + 1` (since `g` only stops at multiples of `Lblk` ≥ `Lblk`)
        have hno_lt : ∀ u : Pos (d - 1), u.length < Lblk → f (v ++ u) = false := by
          intro u hu
          by_contra htr
          have huS : v ++ u ∈ stopSet Lblk bblk T0 W θ := by
            simpa [f, stoppedFn] using Bool.eq_true_of_not_eq_false htr
          have hureg := (Finset.mem_filter.mp huS).1
          have hdvd_vu : Lblk ∣ (v ++ u).length := ((mem_regRootsT0_iff hL1 T0 _).mp hureg).1
          have hdvd_v : Lblk ∣ v.length := ((mem_regRootsT0_iff hL1 T0 v).mp hv_reg).1
          rw [List.length_append] at hdvd_vu
          have hdvd_u : Lblk ∣ u.length := (Nat.dvd_add_right hdvd_v).mp hdvd_vu
          cases hu0 : u.length with
          | zero =>
            have hunil : u = [] := List.eq_nil_of_length_eq_zero hu0
            rw [hunil, List.append_nil] at htr
            exact htr (hno_v v (List.prefix_refl v))
          | succ k =>
            have hle := Nat.le_of_dvd (by omega) hdvd_u
            omega
        -- Helper: if `t.mn ≥ L + 1` and `∀ u, u.length < L → g u = false`, then every leaf of `shortAt b t g` has length `> L`
        have hleaf_gt : ∀ (L' : ℕ) (t : PTree (d - 1)) (g : Pos (d - 1) → Bool),
            L' + 1 ≤ t.mn → (∀ u, u.length < L' → g u = false) →
            ∀ p ∈ leaves (shortAt bblk t g), L' < p.length := by
          intro L'; induction L' with
          | zero =>
            intro t g hmn _ p hp
            cases t with
            | leaf => simp at hmn
            | node c =>
              unfold shortAt at hp
              split_ifs at hp
              · simp only [PTree.cap, leaves, Finset.mem_biUnion, Finset.mem_univ, true_and,
                  Finset.mem_image] at hp
                obtain ⟨i, q, _, rfl⟩ := hp; simp
              · simp only [leaves, Finset.mem_biUnion, Finset.mem_univ, true_and,
                  Finset.mem_image] at hp
                obtain ⟨i, q, _, rfl⟩ := hp; simp
          | succ L' ihL =>
            intro t g hmn hng p hp
            cases t with
            | leaf => simp at hmn
            | node c =>
              have hg0 : g [] = false := hng [] (by simp)
              unfold shortAt at hp
              rw [if_neg (by rw [hg0]; decide)] at hp
              simp only [leaves, Finset.mem_biUnion, Finset.mem_univ, true_and,
                Finset.mem_image] at hp
              obtain ⟨i, q, hq, rfl⟩ := hp
              have hci := mn_node_le c i
              have hq_gt := ihL (c i) (fun δ => g (i :: δ)) (by omega)
                (fun u hu => hng (i :: u) (by simp; omega)) q hq
              simp; omega
        -- Extract `γ.drop v.length ∈ leaves (shortAt bblk sv (fun δ => f (v ++ δ)))`
        have hdrop_leaf : ∀ (t : PTree (d - 1)) (u p : Pos (d - 1)),
            p ∈ leaves t → u <+: p → ∀ s', t.sub u = some s' → p.drop u.length ∈ leaves s' := by
          intro t u; induction u generalizing t with
          | nil => intro p hp _ s' hs'; rw [sub_nil, Option.some.injEq] at hs'; subst hs'; simpa using hp
          | cons i u' ihu =>
            intro p hp hpre s' hs'
            cases t with
            | leaf => simp [leaves] at hp; subst hp; simp at hpre
            | node c =>
              obtain ⟨r, hr⟩ := hpre
              have hp_cons : p = i :: (u' ++ r) := by simpa [List.cons_append] using hr.symm
              rw [hp_cons] at hp
              simp only [leaves, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
                List.cons.injEq] at hp
              obtain ⟨j, q, hq, hji, hqr⟩ := hp
              subst hji
              have h1 := ihu (c j) q hq ⟨r, hqr.symm⟩ s' (by simpa [PTree.sub] using hs')
              rw [hp_cons, List.length_cons, List.drop_succ_cons, ← hqr]; exact h1
        have hdl := hdrop_leaf _ v γ hγ hvγ _ hsub_sh
        have hgt := hleaf_gt Lblk sv (fun δ => f (v ++ δ)) (by omega) hno_lt _ hdl
        rw [List.length_drop] at hgt
        have := hvγ.length_le
        omega
      -- Unique shell step `s0` with `v ++ s0 <+: γ`
      set s0 : Pos (d - 1) := (γ.drop v.length).take Lblk
      have hs0_len : s0.length = Lblk := by
        rw [List.length_take, List.length_drop, min_eq_left (by omega)]
      have hvs0_pre : v ++ s0 <+: γ := by
        have hvdrop : v ++ γ.drop v.length = γ :=
          (congrArg (· ++ γ.drop v.length) (List.prefix_iff_eq_take.mp hvγ)).trans
            (List.take_append_drop v.length γ)
        conv_rhs => rw [← hvdrop]
        exact List.prefix_append_right_inj v |>.mpr (List.take_prefix Lblk (γ.drop v.length))
      -- Every other shell leaf `s ≠ s0` has `¬ (v ++ s <+: γ)`, so `X₁ = X₀` and `F₁ = F₀` there!
      have hne_eq : ∀ s : Pos (d - 1), s.length = Lblk → s ≠ s0 →
          X₁ (v ++ s) = X₀ (v ++ s) ∧ F₁ (v ++ s) = F₀ (v ++ s) := by
        intro s hsl hne
        have hnp : ¬ (v ++ s <+: γ) := by
          intro hpre
          apply hne
          have h1 := List.prefix_iff_eq_take.mp hpre
          have h2 : γ.take (v.length + Lblk) = v ++ s := by
            rw [List.length_append, hsl] at h1; exact h1.symm
          have hvdrop : v ++ γ.drop v.length = γ :=
            (congrArg (· ++ γ.drop v.length) (List.prefix_iff_eq_take.mp hvγ)).trans
              (List.take_append_drop v.length γ)
          have h3 : γ.take (v.length + Lblk) = v ++ s0 := by
            conv_lhs => rw [← hvdrop]
            rw [List.take_append, List.take_of_length_le (by omega), Nat.add_sub_cancel_left]
          exact List.append_cancel_left (h2.symm.trans h3)
        exact tf_and_z4f_eq_of_not_prefix hL1 hb2 T0 W θ st σ ov w γ v s hv hsl.le hnp
      -- Bound at the child `u = v ++ s0` (either regular → IH, or non-regular → `γ.length ≤ |u| + Blast`)
      have hchild :
          ‖(X₁ (v ++ s0) : ℂ) - (X₀ (v ++ s0) : ℂ)‖ ≤
            Cflip * dpow (d - 1) ((1 - lam / 2) * ((γ.length - (v ++ s0).length : ℕ) : ℝ)) ∧
          ‖F₁ (v ++ s0) - F₀ (v ++ s0)‖ ≤
            Cflip * dpow (d - 1) ((1 - lam / 2) * ((γ.length - (v ++ s0).length : ℕ) : ℝ)) := by
        obtain ⟨hnu, hcase⟩ := hsh1.2.2.2 s0 hs0_len
        rcases hcase with ⟨hreg_u, hap_u⟩ | _
        · have hu_lt : T0.mx - (v ++ s0).length < m := by
            rw [← hm, List.length_append, hs0_len]
            have hule := (shell_sandB hd' hL1 hb2 T0 W θ st₁ σ ov hov (v ++ s0) hreg_u hnu hap_u).1
            rw [List.length_append, hs0_len] at hule
            omega
          exact ih (T0.mx - (v ++ s0).length) hu_lt (v ++ s0) rfl hreg_u ((hactive_iff _).mpr ⟨hnu, hap_u⟩) hvs0_pre
        · -- Non-regular child `v ++ s0` (either `isRegOf = false`, or `Apart = false` i.e. `v ++ s0 = a`)
          by_cases hreg_u : isRegOf Lblk bblk T0 f (v ++ s0) = true
          · by_cases hap_u : P8.Layout.Apart ov (v ++ s0)
            · have hu_lt : T0.mx - (v ++ s0).length < m := by
                rw [← hm, List.length_append, hs0_len]
                have hule := (shell_sandB hd' hL1 hb2 T0 W θ st₁ σ ov hov (v ++ s0) hreg_u hnu hap_u).1
                rw [List.length_append, hs0_len] at hule; omega
              exact ih (T0.mx - (v ++ s0).length) hu_lt (v ++ s0) rfl hreg_u
                ((hactive_iff _).mpr ⟨hnu, hap_u⟩) hvs0_pre
            · unfold P8.Layout.Apart at hap_u; push Not at hap_u
              obtain ⟨a, pa, hov_eq, hua⟩ := hap_u
              rw [hua, (hhit_eq hov_eq).1, (hhit_eq hov_eq).2, sub_self, sub_self, norm_zero]
              exact ⟨mul_nonneg hCflip_nn (SC.Proj.dpow_nonneg _ _),
                mul_nonneg hCflip_nn (SC.Proj.dpow_nonneg _ _)⟩
          · -- `isRegOf Lblk bblk T0 f (v ++ s0) = false`: apply `leaf_shortAt_length_le_add_Blast`!
            have hv_reg := isRegOf_mem_regRootsT0 hv
            have hvdvd : Lblk ∣ v.length := ((mem_regRootsT0_iff hL1 T0 v).mp hv_reg).1
            have hudvd : Lblk ∣ (v ++ s0).length := by
              rw [List.length_append, hs0_len]; exact dvd_add hvdvd (dvd_refl Lblk)
            have hreg_prev : ∀ k < (v ++ s0).length / Lblk,
                isRegOf Lblk bblk T0 f ((v ++ s0).take (k * Lblk)) = true := by
              intro k hk
              rw [List.length_append, hs0_len, Nat.add_div_right _ (by omega)] at hk
              by_cases hkv : k = v.length / Lblk
              · subst hkv
                rw [Nat.div_mul_cancel hvdvd, List.take_append_of_le_length le_rfl, List.take_length]
                exact hv
              · have hklt : k < v.length / Lblk := by omega
                have hkle : k * Lblk ≤ v.length := by
                  have := Nat.mul_le_mul_right Lblk hklt.le
                  rwa [Nat.div_mul_cancel hvdvd] at this
                rw [List.take_append_of_le_length hkle]
                -- Any multiple-of-`Lblk` prefix of regular `v` is also regular!
                have hpre_reg : v.take (k * Lblk) ∈ regRootsT0 Lblk bblk T0 :=
                  regRootsT0_prefix_closed hL1
                    (by rw [List.length_take, min_eq_left hkle]; exact dvd_mul_left Lblk k)
                    (by rw [List.take_append_drop]; exact hv_reg)
                have hlay : (v.take (k * Lblk), PieceKind.regular) ∈ SC.Phi.Layout2.layoutT0 Lblk bblk T0 := by
                  unfold regRootsT0 at hpre_reg
                  simp only [List.mem_toFinset, List.mem_map, List.mem_filter, beq_iff_eq] at hpre_reg
                  obtain ⟨⟨p', k'⟩, ⟨hp', rfl⟩, rfl⟩ := hpre_reg; exact hp'
                have hno_v := isRegOf_no_prefix_stopped_all hv hf_in
                unfold isRegOf SC.Phi.Layout2.inheritLayout
                rw [decide_eq_true_eq, List.mem_map]
                refine ⟨(v.take (k * Lblk), .regular), List.mem_filter.mpr ⟨hlay, ?_⟩, ?_⟩
                · rw [Bool.not_eq_true', List.any_eq_false]
                  intro r _
                  simp only [Bool.and_eq_true, decide_eq_true_eq, not_and]
                  rintro ⟨hfr, hrpre⟩ _
                  have := hno_v r.1 (hrpre.trans (List.take_prefix _ _))
                  rw [hfr] at this; exact Bool.noConfusion this
                · simp [hno_v _ (List.take_prefix _ _)]
            have hγ_le := leaf_shortAt_length_le_add_Blast hd ε hbal W θ hγ hvs0_pre hudvd
              hreg_prev (Bool.eq_false_iff.mpr hreg_u)
            have hdiff_le : γ.length - (v ++ s0).length ≤ Blast := by omega
            have hdp_ge : (d : ℝ) ^ Blast *
                dpow (d - 1) ((1 - lam / 2) * ((γ.length - (v ++ s0).length : ℕ) : ℝ)) ≥ 1 := by
              unfold dpow; rw [hcastR]
              rw [← Real.rpow_natCast (d : ℝ) Blast, ← Real.rpow_add hd0]
              apply Real.one_le_rpow (by linarith)
              have hdiffR : ((γ.length - (v ++ s0).length : ℕ) : ℝ) ≤ (Blast : ℝ) := by exact_mod_cast hdiff_le
              push_cast at hdiffR ⊢
              nlinarith only [hdiffR, hlam0, hlam1]
            have hX1_b : InBall (d - 1) (5 * s₀) (X₁ (v ++ s0) : ℂ) :=
              h4le5 _ (by simpa [fullV, List.append_nil, X₁] using (hball1 v hv hact).2.2 0 s0 hs0_len |>.2.1)
            have hX0_b : InBall (d - 1) (5 * s₀) (X₀ (v ++ s0) : ℂ) :=
              h4le5 _ (by simpa [fullV, List.append_nil, X₀] using (hball0 v hv hact).2.2 0 s0 hs0_len |>.2.1)
            have hF1_b : InBall (d - 1) (5 * s₀) (F₁ (v ++ s0)) := by
              simpa [fullV, List.append_nil, F₁] using (hball1 v hv hact).2.2 0 s0 hs0_len |>.1
            have hF0_b : InBall (d - 1) (5 * s₀) (F₀ (v ++ s0)) := by
              simpa [fullV, List.append_nil, F₀] using (hball0 v hv hact).2.2 0 s0 hs0_len |>.1
            have hball_diff : ∀ z₁ z₀ : ℂ, InBall (d - 1) (5 * s₀) z₁ → InBall (d - 1) (5 * s₀) z₀ →
                ‖z₁ - z₀‖ ≤ 10 * s₀ / (d : ℝ) := fun z₁ z₀ h1 h0 => by
              unfold InBall at h1 h0; rw [hcastR] at h1 h0
              calc ‖z₁ - z₀‖ ≤ ‖z₁ - ((pN (d - 1) : ℝ) : ℂ)‖ + ‖((pN (d - 1) : ℝ) : ℂ) - z₀‖ :=
                    norm_sub_le_norm_sub_add_norm_sub _ _ _
                _ = ‖z₁ - ((pN (d - 1) : ℝ) : ℂ)‖ + ‖z₀ - ((pN (d - 1) : ℝ) : ℂ)‖ := by
                    rw [norm_sub_rev ((pN (d - 1) : ℝ) : ℂ) z₀]
                _ ≤ 5 * s₀ / (d : ℝ) + 5 * s₀ / (d : ℝ) := add_le_add h1 h0
                _ = 10 * s₀ / (d : ℝ) := by ring
            have hX_le : ‖(X₁ (v ++ s0) : ℂ) - (X₀ (v ++ s0) : ℂ)‖ ≤ 10 * s₀ / (d : ℝ) :=
              hball_diff _ _ hX1_b hX0_b
            have hF_le : ‖F₁ (v ++ s0) - F₀ (v ++ s0)‖ ≤ 10 * s₀ / (d : ℝ) :=
              hball_diff _ _ hF1_b hF0_b
            have hC_ge : 10 * s₀ / (d : ℝ) ≤
                Cflip * dpow (d - 1) ((1 - lam / 2) * ((γ.length - (v ++ s0).length : ℕ) : ℝ)) := by
              unfold Cflip; rw [mul_assoc]
              exact le_mul_of_one_le_right (by positivity) hdp_ge
            exact ⟨hX_le.trans hC_ge, hF_le.trans hC_ge⟩
      -- Propagate from child `v ++ s0` up `Lblk` steps to `v` via `fullV_lip_ball`!
      have hlip_X : ‖(X₁ v : ℂ) - (X₀ v : ℂ)‖ ≤
          (Real.exp (30 * s₀) / (d : ℝ)) ^ Lblk * ‖(X₁ (v ++ s0) : ℂ) - (X₀ (v ++ s0) : ℂ)‖ := by
        have hX1_rec : (X₁ v : ℂ) = fullV (𝕜 := ℂ) Lblk (fun s => (X₁ (v ++ s) : ℂ)) := by
          dsimp only [X₁]; rw [hsh1.2.1]; exact ((SC.Proj.k1_ofReal (n := d - 1) Lblk _).1).symm
        have hX0_rec : (X₀ v : ℂ) = fullV (𝕜 := ℂ) Lblk (fun s => (X₀ (v ++ s) : ℂ)) := by
          dsimp only [X₀]; rw [hsh0.2.1]; exact ((SC.Proj.k1_ofReal (n := d - 1) Lblk _).1).symm
        rw [hX1_rec, hX0_rec]
        have hlip := fullV_lip_ball hd' (show 0 ≤ 5 * s₀ by positivity) h5s Lblk
          (fun s => (X₁ (v ++ s) : ℂ)) (fun s => (X₀ (v ++ s) : ℂ))
          (fun k p hkp => by
            have ha : ∀ δ : Pos (d - 1), v ++ (p ++ δ) = v ++ p ++ δ := fun _ => (List.append_assoc _ _ _).symm
            have h1 := h4le5 _ ((hball1 v hv hact).2.2 k p hkp).2.1
            have h0 := h4le5 _ ((hball0 v hv hact).2.2 k p hkp).2.1
            simpa only [X₁, X₀, ha] using ⟨h1, h0⟩)
        rw [hcastR, show 6 * (5 * s₀) = 30 * s₀ by ring] at hlip
        have hsum_single : ∑ s ∈ leaves (PTree.full Lblk : PTree (d - 1)),
            ‖(X₁ (v ++ s) : ℂ) - (X₀ (v ++ s) : ℂ)‖ =
            ‖(X₁ (v ++ s0) : ℂ) - (X₀ (v ++ s0) : ℂ)‖ := by
          rw [Finset.sum_eq_single s0]
          · intro s hs hne
            have hsl := (SC.Proj.mem_leaves_full Lblk s).mp hs
            rw [(hne_eq s hsl hne).1, sub_self, norm_zero]
          · intro hnot; exact absurd ((SC.Proj.mem_leaves_full Lblk s0).mpr hs0_len) hnot
        rwa [hsum_single] at hlip
      have hlip_F : ‖fullV (𝕜 := ℂ) Lblk (fun s => F₁ (v ++ s)) -
            fullV (𝕜 := ℂ) Lblk (fun s => F₀ (v ++ s))‖ ≤
          (Real.exp (30 * s₀) / (d : ℝ)) ^ Lblk * ‖F₁ (v ++ s0) - F₀ (v ++ s0)‖ := by
        have hlip := fullV_lip_ball hd' (show 0 ≤ 5 * s₀ by positivity) h5s Lblk
          (fun s => F₁ (v ++ s)) (fun s => F₀ (v ++ s))
          (fun k p hkp => by
            have ha : ∀ δ : Pos (d - 1), v ++ (p ++ δ) = v ++ p ++ δ := fun _ => (List.append_assoc _ _ _).symm
            have h1 := ((hball1 v hv hact).2.2 k p hkp).1
            have h0 := ((hball0 v hv hact).2.2 k p hkp).1
            simpa only [F₁, F₀, ha] using ⟨h1, h0⟩)
        rw [hcastR, show 6 * (5 * s₀) = 30 * s₀ by ring] at hlip
        have hsum_single : ∑ s ∈ leaves (PTree.full Lblk : PTree (d - 1)),
            ‖F₁ (v ++ s) - F₀ (v ++ s)‖ = ‖F₁ (v ++ s0) - F₀ (v ++ s0)‖ := by
          rw [Finset.sum_eq_single s0]
          · intro s hs hne
            have hsl := (SC.Proj.mem_leaves_full Lblk s).mp hs
            rw [(hne_eq s hsl hne).2, sub_self, norm_zero]
          · intro hnot; exact absurd ((SC.Proj.mem_leaves_full Lblk s0).mpr hs0_len) hnot
        rwa [hsum_single] at hlip
      have hdp_mul : dpow (d - 1) ((1 - lam / 2) * (Lblk : ℝ)) *
          dpow (d - 1) ((1 - lam / 2) * ((γ.length - (v ++ s0).length : ℕ) : ℝ)) =
          dpow (d - 1) ((1 - lam / 2) * ((γ.length - v.length : ℕ) : ℝ)) := by
        rw [← dpow_add_eq]
        congr 1
        have hlen_sub : ((γ.length - v.length : ℕ) : ℝ) =
            (Lblk : ℝ) + ((γ.length - (v ++ s0).length : ℕ) : ℝ) := by
          rw [List.length_append, hs0_len]; exact_mod_cast (by omega : γ.length - v.length = Lblk + (γ.length - (v.length + Lblk)))
        rw [hlen_sub]; ring
      have hF_split : F₁ v - F₀ v = (1 - w) * ((X₁ v : ℂ) - (X₀ v : ℂ)) +
          w * (fullV (𝕜 := ℂ) Lblk (fun s => F₁ (v ++ s)) -
            fullV (𝕜 := ℂ) Lblk (fun s => F₀ (v ++ s))) := by
        dsimp only [F₁, F₀, X₁, X₀]; rw [hsh1.2.2.1 w, hsh0.2.2.1 w]; ring
      have hX_step : ‖(X₁ v : ℂ) - (X₀ v : ℂ)‖ ≤
          Cflip * dpow (d - 1) ((1 - lam / 2) * ((γ.length - v.length : ℕ) : ℝ)) := by
        have h1 : (Real.exp (30 * s₀) / (d : ℝ)) ^ Lblk ≤ dpow (d - 1) ((1 - lam / 2) * (Lblk : ℝ)) :=
          le_trans (le_mul_of_one_le_left (by positivity) (by linarith)) hstep_blk
        calc ‖(X₁ v : ℂ) - (X₀ v : ℂ)‖
            ≤ (Real.exp (30 * s₀) / (d : ℝ)) ^ Lblk *
                (Cflip * dpow (d - 1) ((1 - lam / 2) * ((γ.length - (v ++ s0).length : ℕ) : ℝ))) :=
              hlip_X.trans (mul_le_mul_of_nonneg_left hchild.1 (by positivity))
          _ ≤ dpow (d - 1) ((1 - lam / 2) * (Lblk : ℝ)) *
                (Cflip * dpow (d - 1) ((1 - lam / 2) * ((γ.length - (v ++ s0).length : ℕ) : ℝ))) :=
              mul_le_mul_of_nonneg_right h1 (mul_nonneg hCflip_nn (SC.Proj.dpow_nonneg _ _))
          _ = Cflip * dpow (d - 1) ((1 - lam / 2) * ((γ.length - v.length : ℕ) : ℝ)) := by
              rw [mul_left_comm, hdp_mul]
      have hF_step : ‖F₁ v - F₀ v‖ ≤
          Cflip * dpow (d - 1) ((1 - lam / 2) * ((γ.length - v.length : ℕ) : ℝ)) := by
        rw [hF_split]
        set D0 := Cflip * dpow (d - 1) ((1 - lam / 2) * ((γ.length - (v ++ s0).length : ℕ) : ℝ))
        have hD0_nn : 0 ≤ D0 := mul_nonneg hCflip_nn (SC.Proj.dpow_nonneg _ _)
        calc ‖(1 - w) * ((X₁ v : ℂ) - (X₀ v : ℂ)) +
              w * (fullV (𝕜 := ℂ) Lblk (fun s => F₁ (v ++ s)) -
                fullV (𝕜 := ℂ) Lblk (fun s => F₀ (v ++ s)))‖
            ≤ ‖1 - w‖ * ‖(X₁ v : ℂ) - (X₀ v : ℂ)‖ +
              ‖w‖ * ‖fullV (𝕜 := ℂ) Lblk (fun s => F₁ (v ++ s)) -
                fullV (𝕜 := ℂ) Lblk (fun s => F₀ (v ++ s))‖ := by
              simpa [norm_mul] using norm_add_le
                ((1 - w) * ((X₁ v : ℂ) - (X₀ v : ℂ)))
                (w * (fullV (𝕜 := ℂ) Lblk (fun s => F₁ (v ++ s)) -
                  fullV (𝕜 := ℂ) Lblk (fun s => F₀ (v ++ s))))
          _ ≤ ‖1 - w‖ * ((Real.exp (30 * s₀) / (d : ℝ)) ^ Lblk * D0) +
              ‖w‖ * ((Real.exp (30 * s₀) / (d : ℝ)) ^ Lblk * D0) :=
              add_le_add
                (mul_le_mul_of_nonneg_left (hlip_X.trans (mul_le_mul_of_nonneg_left hchild.1 (by positivity))) (norm_nonneg _))
                (mul_le_mul_of_nonneg_left (hlip_F.trans (mul_le_mul_of_nonneg_left hchild.2 (by positivity))) (norm_nonneg _))
          _ = (‖1 - w‖ + ‖w‖) * (Real.exp (30 * s₀) / (d : ℝ)) ^ Lblk * D0 := by ring
          _ ≤ ((1 + 2 * s₀) * (Real.exp (30 * s₀) / (d : ℝ)) ^ Lblk) * D0 :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1w (by positivity)) hD0_nn
          _ ≤ dpow (d - 1) ((1 - lam / 2) * (Lblk : ℝ)) * D0 :=
              mul_le_mul_of_nonneg_right hstep_blk hD0_nn
          _ = Cflip * dpow (d - 1) ((1 - lam / 2) * ((γ.length - v.length : ℕ) : ℝ)) := by
              dsimp only [D0]; rw [mul_left_comm, hdp_mul]
      exact ⟨hX_step, hF_step⟩
  -- Deduce both root and internal-level `(k, p)` bounds from `hroot`
  intro v hv hact
  refine ⟨fun hvγ => hroot (T0.mx - v.length) v rfl hv hact hvγ, fun k p hkp => ?_⟩
  constructor
  · intro hnp
    have heq : ∀ δ : Pos (d - 1), δ.length = k →
        (X₁ (v ++ p ++ δ) : ℂ) = (X₀ (v ++ p ++ δ) : ℂ) ∧ F₁ (v ++ p ++ δ) = F₀ (v ++ p ++ δ) := by
      intro δ hδ
      have hnp' : ¬ (v ++ (p ++ δ) <+: γ) := fun hpre =>
        hnp ((List.prefix_append (v ++ p) δ).trans (by simpa [List.append_assoc] using hpre))
      have h := tf_and_z4f_eq_of_not_prefix hL1 hb2 T0 W θ st σ ov w γ v (p ++ δ) hv
        (by rw [List.length_append]; omega) hnp'
      rw [← List.append_assoc] at h
      exact ⟨congrArg Complex.ofReal h.1, h.2⟩
    exact ⟨fullV_congr_len k _ _ fun δ hδ => (heq δ hδ).1,
      fullV_congr_len k _ _ fun δ hδ => (heq δ hδ).2⟩
  · intro hvpγ
    have hvγ : v <+: γ := (List.prefix_append v p).trans hvpγ
    have hγ_gt : v.length + Lblk < γ.length := by
      -- Same leaf-depth argument via `hroot`'s `v` regular
      have hf_in : ∀ q, f q = true → q ∈ regRootsT0 Lblk bblk T0 := fun q hq => by
        have hqS : q ∈ stopSet Lblk bblk T0 W θ := by simpa [f, stoppedFn] using hq
        exact (Finset.mem_filter.mp hqS).1
      have hv_reg := isRegOf_mem_regRootsT0 hv
      have hno_v := isRegOf_no_prefix_stopped_all hv hf_in
      obtain ⟨_, sv, hsv, hmnv⟩ := regRootsT0_sub hL1 hv_reg
      have hsub_sh := shortAt_sub_eq_of_no_stopped (b := bblk) T0 f v hno_v
      rw [hsv, Option.map_some] at hsub_sh
      have hno_lt : ∀ u : Pos (d - 1), u.length < Lblk → f (v ++ u) = false := by
        intro u hu; by_contra htr
        have huS : v ++ u ∈ stopSet Lblk bblk T0 W θ := by simpa [f, stoppedFn] using Bool.eq_true_of_not_eq_false htr
        have hureg := (Finset.mem_filter.mp huS).1
        have hdvd_vu : Lblk ∣ (v ++ u).length := ((mem_regRootsT0_iff hL1 T0 _).mp hureg).1
        have hdvd_v : Lblk ∣ v.length := ((mem_regRootsT0_iff hL1 T0 v).mp hv_reg).1
        rw [List.length_append] at hdvd_vu
        have hdvd_u : Lblk ∣ u.length := (Nat.dvd_add_right hdvd_v).mp hdvd_vu
        cases hu0 : u.length with
        | zero =>
          have hunil : u = [] := List.eq_nil_of_length_eq_zero hu0
          rw [hunil, List.append_nil] at htr; exact htr (hno_v v (List.prefix_refl v))
        | succ _ => have := Nat.le_of_dvd (by omega) hdvd_u; omega
      have hleaf_gt : ∀ (L' : ℕ) (t : PTree (d - 1)) (g : Pos (d - 1) → Bool),
          L' + 1 ≤ t.mn → (∀ u, u.length < L' → g u = false) →
          ∀ q ∈ leaves (shortAt bblk t g), L' < q.length := by
        intro L'; induction L' with
        | zero =>
          intro t g hmn _ q hq; cases t with
          | leaf => simp at hmn
          | node c =>
            unfold shortAt at hq; split_ifs at hq <;>
            · simp only [PTree.cap, leaves, Finset.mem_biUnion, Finset.mem_univ, true_and,
                Finset.mem_image] at hq
              obtain ⟨i, q', _, rfl⟩ := hq; simp
        | succ L' ihL =>
          intro t g hmn hng q hq; cases t with
          | leaf => simp at hmn
          | node c =>
            have hg0 : g [] = false := hng [] (by simp)
            unfold shortAt at hq; rw [if_neg (by rw [hg0]; decide)] at hq
            simp only [leaves, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image] at hq
            obtain ⟨i, q', hq', rfl⟩ := hq
            have hci := mn_node_le c i
            have := ihL (c i) (fun δ => g (i :: δ)) (by omega)
              (fun u hu => hng (i :: u) (by simp; omega)) q' hq'
            simp; omega
      have hdrop_leaf : ∀ (t : PTree (d - 1)) (u q : Pos (d - 1)),
          q ∈ leaves t → u <+: q → ∀ s', t.sub u = some s' → q.drop u.length ∈ leaves s' := by
        intro t u; induction u generalizing t with
        | nil => intro q hq _ s' hs'; rw [sub_nil, Option.some.injEq] at hs'; subst hs'; simpa using hq
        | cons i u' ihu =>
          intro q hq hpre s' hs'; cases t with
          | leaf => simp [leaves] at hq; subst hq; simp at hpre
          | node c =>
            obtain ⟨r, hr⟩ := hpre
            have hq_cons : q = i :: (u' ++ r) := by simpa [List.cons_append] using hr.symm
            rw [hq_cons] at hq
            simp only [leaves, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
              List.cons.injEq] at hq
            obtain ⟨j, q', hq', hji, hqr⟩ := hq
            subst hji
            have h1 := ihu (c j) q' hq' ⟨r, hqr.symm⟩ s' (by simpa [PTree.sub] using hs')
            rw [hq_cons, List.length_cons, List.drop_succ_cons, ← hqr]; exact h1
      have hdl := hdrop_leaf _ v γ hγ hvγ _ hsub_sh
      have hgt := hleaf_gt Lblk sv (fun δ => f (v ++ δ)) (by omega) hno_lt _ hdl
      rw [List.length_drop] at hgt; have := hvγ.length_le; omega
    set δ0 : Pos (d - 1) := (γ.drop (v ++ p).length).take k
    have hδ0_len : δ0.length = k := by
      rw [List.length_take, List.length_drop, List.length_append, min_eq_left (by omega)]
    have hvpδ0_pre : v ++ p ++ δ0 <+: γ := by
      have hdrop : (v ++ p) ++ γ.drop (v ++ p).length = γ :=
        (congrArg (· ++ γ.drop (v ++ p).length) (List.prefix_iff_eq_take.mp hvpγ)).trans
          (List.take_append_drop (v ++ p).length γ)
      conv_rhs => rw [← hdrop]
      exact List.prefix_append_right_inj (v ++ p) |>.mpr (List.take_prefix k _)
    set s0 : Pos (d - 1) := p ++ δ0
    have hs0_len : s0.length = Lblk := by rw [List.length_append, hδ0_len]; omega
    have hvs0_pre : v ++ s0 <+: γ := by rwa [← List.append_assoc]
    have hne_δ : ∀ δ : Pos (d - 1), δ.length = k → δ ≠ δ0 →
        X₁ (v ++ p ++ δ) = X₀ (v ++ p ++ δ) ∧ F₁ (v ++ p ++ δ) = F₀ (v ++ p ++ δ) := by
      intro δ hδ hne
      have hnp : ¬ (v ++ (p ++ δ) <+: γ) := by
        intro hpre; apply hne
        have h1 : γ.take ((v ++ p).length + k) = v ++ p ++ δ := by
          have := (List.prefix_iff_eq_take.mp hpre).symm
          rw [List.length_append, List.length_append, hδ] at this
          rw [List.length_append, Nat.add_assoc, List.append_assoc]
          exact this
        have hdrop : (v ++ p) ++ γ.drop (v ++ p).length = γ :=
          (congrArg (· ++ γ.drop (v ++ p).length) (List.prefix_iff_eq_take.mp hvpγ)).trans
            (List.take_append_drop (v ++ p).length γ)
        have h2 : γ.take ((v ++ p).length + k) = v ++ p ++ δ0 := by
          conv_lhs => rw [← hdrop]
          rw [List.take_append, List.take_of_length_le (by omega), Nat.add_sub_cancel_left]
        exact List.append_cancel_left (h1.symm.trans h2)
      simpa [List.append_assoc] using
        tf_and_z4f_eq_of_not_prefix hL1 hb2 T0 W θ st σ ov w γ v (p ++ δ) hv
          (by rw [List.length_append]; omega) hnp
    -- Child bound at `v ++ s0` (same two-way split as in `hroot`, using `hroot` for regular case)
    have hchild :
        ‖(X₁ (v ++ s0) : ℂ) - (X₀ (v ++ s0) : ℂ)‖ ≤
          Cflip * dpow (d - 1) ((1 - lam / 2) * ((γ.length - (v ++ s0).length : ℕ) : ℝ)) ∧
        ‖F₁ (v ++ s0) - F₀ (v ++ s0)‖ ≤
          Cflip * dpow (d - 1) ((1 - lam / 2) * ((γ.length - (v ++ s0).length : ℕ) : ℝ)) := by
      obtain ⟨hnb_v, hap_v⟩ := (hactive_iff v).mp hact
      obtain ⟨hnu, hcase⟩ := (shell_sandB hd' hL1 hb2 T0 W θ st₁ σ ov hov v hv hnb_v hap_v).2.2.2 s0 hs0_len
      rcases hcase with ⟨hreg_u, hap_u⟩ | _
      · exact hroot (T0.mx - (v ++ s0).length) (v ++ s0) rfl hreg_u ((hactive_iff _).mpr ⟨hnu, hap_u⟩) hvs0_pre
      · by_cases hreg_u : isRegOf Lblk bblk T0 f (v ++ s0) = true
        · by_cases hap_u : P8.Layout.Apart ov (v ++ s0)
          · exact hroot (T0.mx - (v ++ s0).length) (v ++ s0) rfl hreg_u ((hactive_iff _).mpr ⟨hnu, hap_u⟩) hvs0_pre
          · unfold P8.Layout.Apart at hap_u; push Not at hap_u
            obtain ⟨a, pa, hov_eq, hua⟩ := hap_u
            rw [hua, (hhit_eq hov_eq).1, (hhit_eq hov_eq).2, sub_self, sub_self, norm_zero]
            exact ⟨mul_nonneg hCflip_nn (SC.Proj.dpow_nonneg _ _),
              mul_nonneg hCflip_nn (SC.Proj.dpow_nonneg _ _)⟩
        · have hv_reg := isRegOf_mem_regRootsT0 hv
          have hvdvd : Lblk ∣ v.length := ((mem_regRootsT0_iff hL1 T0 v).mp hv_reg).1
          have hudvd : Lblk ∣ (v ++ s0).length := by
            rw [List.length_append, hs0_len]; exact dvd_add hvdvd (dvd_refl Lblk)
          have hreg_prev : ∀ j < (v ++ s0).length / Lblk,
              isRegOf Lblk bblk T0 f ((v ++ s0).take (j * Lblk)) = true := by
            intro j hj
            rw [List.length_append, hs0_len, Nat.add_div_right _ (by omega)] at hj
            by_cases hjv : j = v.length / Lblk
            · subst hjv
              rw [Nat.div_mul_cancel hvdvd, List.take_append_of_le_length le_rfl, List.take_length]; exact hv
            · have hjlt : j < v.length / Lblk := by omega
              have hjle : j * Lblk ≤ v.length := by
                have := Nat.mul_le_mul_right Lblk hjlt.le; rwa [Nat.div_mul_cancel hvdvd] at this
              rw [List.take_append_of_le_length hjle]
              have hpre_reg : v.take (j * Lblk) ∈ regRootsT0 Lblk bblk T0 :=
                regRootsT0_prefix_closed hL1
                  (by rw [List.length_take, min_eq_left hjle]; exact dvd_mul_left Lblk j)
                  (by rw [List.take_append_drop]; exact hv_reg)
              have hlay : (v.take (j * Lblk), PieceKind.regular) ∈ SC.Phi.Layout2.layoutT0 Lblk bblk T0 := by
                unfold regRootsT0 at hpre_reg
                simp only [List.mem_toFinset, List.mem_map, List.mem_filter, beq_iff_eq] at hpre_reg
                obtain ⟨⟨p', k'⟩, ⟨hp', rfl⟩, rfl⟩ := hpre_reg; exact hp'
              have hf_in : ∀ q, f q = true → q ∈ regRootsT0 Lblk bblk T0 := fun q hq => by
                have hqS : q ∈ stopSet Lblk bblk T0 W θ := by simpa [f, stoppedFn] using hq
                exact (Finset.mem_filter.mp hqS).1
              have hno_v := isRegOf_no_prefix_stopped_all hv hf_in
              unfold isRegOf SC.Phi.Layout2.inheritLayout
              rw [decide_eq_true_eq, List.mem_map]
              refine ⟨(v.take (j * Lblk), .regular), List.mem_filter.mpr ⟨hlay, ?_⟩, ?_⟩
              · rw [Bool.not_eq_true', List.any_eq_false]; intro r _
                simp only [Bool.and_eq_true, decide_eq_true_eq, not_and]
                rintro ⟨hfr, hrpre⟩ _
                have := hno_v r.1 (hrpre.trans (List.take_prefix _ _))
                rw [hfr] at this; exact Bool.noConfusion this
              · simp [hno_v _ (List.take_prefix _ _)]
          have hγ_le := leaf_shortAt_length_le_add_Blast hd ε hbal W θ hγ hvs0_pre hudvd
            hreg_prev (Bool.eq_false_iff.mpr hreg_u)
          have hdiff_le : γ.length - (v ++ s0).length ≤ Blast := by omega
          have hdp_ge : (d : ℝ) ^ Blast *
              dpow (d - 1) ((1 - lam / 2) * ((γ.length - (v ++ s0).length : ℕ) : ℝ)) ≥ 1 := by
            unfold dpow; rw [hcastR]
            rw [← Real.rpow_natCast (d : ℝ) Blast, ← Real.rpow_add hd0]
            apply Real.one_le_rpow (by linarith)
            have hdiffR : ((γ.length - (v ++ s0).length : ℕ) : ℝ) ≤ (Blast : ℝ) := by exact_mod_cast hdiff_le
            push_cast at hdiffR ⊢
            nlinarith only [hdiffR, hlam0, hlam1]
          have hball_diff : ∀ z₁ z₀ : ℂ, InBall (d - 1) (5 * s₀) z₁ → InBall (d - 1) (5 * s₀) z₀ →
              ‖z₁ - z₀‖ ≤ 10 * s₀ / (d : ℝ) := fun z₁ z₀ h1 h0 => by
            unfold InBall at h1 h0; rw [hcastR] at h1 h0
            calc ‖z₁ - z₀‖ ≤ ‖z₁ - ((pN (d - 1) : ℝ) : ℂ)‖ + ‖((pN (d - 1) : ℝ) : ℂ) - z₀‖ :=
                  norm_sub_le_norm_sub_add_norm_sub _ _ _
              _ = ‖z₁ - ((pN (d - 1) : ℝ) : ℂ)‖ + ‖z₀ - ((pN (d - 1) : ℝ) : ℂ)‖ := by
                  rw [norm_sub_rev ((pN (d - 1) : ℝ) : ℂ) z₀]
              _ ≤ 5 * s₀ / (d : ℝ) + 5 * s₀ / (d : ℝ) := add_le_add h1 h0
              _ = 10 * s₀ / (d : ℝ) := by ring
          have hC_ge : 10 * s₀ / (d : ℝ) ≤
              Cflip * dpow (d - 1) ((1 - lam / 2) * ((γ.length - (v ++ s0).length : ℕ) : ℝ)) := by
            unfold Cflip; rw [mul_assoc]; exact le_mul_of_one_le_right (by positivity) hdp_ge
          refine ⟨(hball_diff _ _
              (h4le5 _ (by simpa [fullV, List.append_nil, X₁] using ((hball1 v hv hact).2.2 0 s0 hs0_len).2.1))
              (h4le5 _ (by simpa [fullV, List.append_nil, X₀] using ((hball0 v hv hact).2.2 0 s0 hs0_len).2.1))).trans hC_ge,
            (hball_diff _ _
              (by simpa [fullV, List.append_nil, F₁] using ((hball1 v hv hact).2.2 0 s0 hs0_len).1)
              (by simpa [fullV, List.append_nil, F₀] using ((hball0 v hv hact).2.2 0 s0 hs0_len).1)).trans hC_ge⟩
    have hpow_le : (Real.exp (30 * s₀) / (d : ℝ)) ^ k ≤ dpow (d - 1) ((1 - lam / 2) * (k : ℝ)) := by
      rw [mul_comm (1 - lam / 2), dpow_nat_mul_eq]
      exact pow_le_pow_left₀ (by positivity) hstep_1 k
    have hdp_k : dpow (d - 1) ((1 - lam / 2) * (k : ℝ)) *
        dpow (d - 1) ((1 - lam / 2) * ((γ.length - (v ++ s0).length : ℕ) : ℝ)) =
        dpow (d - 1) ((1 - lam / 2) * ((γ.length - (v ++ p).length : ℕ) : ℝ)) := by
      rw [← dpow_add_eq]; congr 1
      have hlen_sub : ((γ.length - (v ++ p).length : ℕ) : ℝ) =
          (k : ℝ) + ((γ.length - (v ++ s0).length : ℕ) : ℝ) := by
        rw [List.length_append, List.length_append, hs0_len]
        exact_mod_cast (by omega : γ.length - (v.length + p.length) = k + (γ.length - (v.length + Lblk)))
      rw [hlen_sub]; ring
    have hlip_X := fullV_lip_ball hd' (show 0 ≤ 5 * s₀ by positivity) h5s k
      (fun δ => (X₁ (v ++ p ++ δ) : ℂ)) (fun δ => (X₀ (v ++ p ++ δ) : ℂ))
      (fun k' p' hk'p' => by
        have h1 := (hball1 v hv hact).2.2 k' (p ++ p') (by rw [List.length_append]; omega)
        have h0 := (hball0 v hv hact).2.2 k' (p ++ p') (by rw [List.length_append]; omega)
        have ha : ∀ δ : Pos (d - 1), v ++ (p ++ p') ++ δ = v ++ p ++ (p' ++ δ) := fun _ => by simp [List.append_assoc]
        exact ⟨by simpa only [X₁, ha] using h4le5 _ h1.2.1, by simpa only [X₀, ha] using h4le5 _ h0.2.1⟩)
    have hlip_F := fullV_lip_ball hd' (show 0 ≤ 5 * s₀ by positivity) h5s k
      (fun δ => F₁ (v ++ p ++ δ)) (fun δ => F₀ (v ++ p ++ δ))
      (fun k' p' hk'p' => by
        have h1 := (hball1 v hv hact).2.2 k' (p ++ p') (by rw [List.length_append]; omega)
        have h0 := (hball0 v hv hact).2.2 k' (p ++ p') (by rw [List.length_append]; omega)
        have ha : ∀ δ : Pos (d - 1), v ++ (p ++ p') ++ δ = v ++ p ++ (p' ++ δ) := fun _ => by simp [List.append_assoc]
        exact ⟨by simpa only [F₁, ha] using h1.1, by simpa only [F₀, ha] using h0.1⟩)
    rw [hcastR, show 6 * (5 * s₀) = 30 * s₀ by ring] at hlip_X hlip_F
    have hsum_X : ∑ δ ∈ leaves (PTree.full k : PTree (d - 1)),
        ‖(X₁ (v ++ p ++ δ) : ℂ) - (X₀ (v ++ p ++ δ) : ℂ)‖ =
        ‖(X₁ (v ++ s0) : ℂ) - (X₀ (v ++ s0) : ℂ)‖ := by
      rw [Finset.sum_eq_single δ0]
      · simp [s0, List.append_assoc]
      · intro δ hδ hne
        rw [(hne_δ δ ((SC.Proj.mem_leaves_full k δ).mp hδ) hne).1, sub_self, norm_zero]
      · intro hnot; exact absurd ((SC.Proj.mem_leaves_full k δ0).mpr hδ0_len) hnot
    have hsum_F : ∑ δ ∈ leaves (PTree.full k : PTree (d - 1)),
        ‖F₁ (v ++ p ++ δ) - F₀ (v ++ p ++ δ)‖ = ‖F₁ (v ++ s0) - F₀ (v ++ s0)‖ := by
      rw [Finset.sum_eq_single δ0]
      · simp [s0, List.append_assoc]
      · intro δ hδ hne
        rw [(hne_δ δ ((SC.Proj.mem_leaves_full k δ).mp hδ) hne).2, sub_self, norm_zero]
      · intro hnot; exact absurd ((SC.Proj.mem_leaves_full k δ0).mpr hδ0_len) hnot
    rw [hsum_X] at hlip_X; rw [hsum_F] at hlip_F
    refine ⟨?_, ?_⟩
    · calc _ ≤ (Real.exp (30 * s₀) / (d : ℝ)) ^ k *
            (Cflip * dpow (d - 1) ((1 - lam / 2) * ((γ.length - (v ++ s0).length : ℕ) : ℝ))) :=
          hlip_X.trans (mul_le_mul_of_nonneg_left hchild.1 (by positivity))
        _ ≤ dpow (d - 1) ((1 - lam / 2) * (k : ℝ)) *
            (Cflip * dpow (d - 1) ((1 - lam / 2) * ((γ.length - (v ++ s0).length : ℕ) : ℝ))) :=
          mul_le_mul_of_nonneg_right hpow_le (mul_nonneg hCflip_nn (SC.Proj.dpow_nonneg _ _))
        _ = Cflip * dpow (d - 1) ((1 - lam / 2) * ((γ.length - (v ++ p).length : ℕ) : ℝ)) := by
          rw [mul_left_comm, hdp_k]
    · calc _ ≤ (Real.exp (30 * s₀) / (d : ℝ)) ^ k *
            (Cflip * dpow (d - 1) ((1 - lam / 2) * ((γ.length - (v ++ s0).length : ℕ) : ℝ))) :=
          hlip_F.trans (mul_le_mul_of_nonneg_left hchild.2 (by positivity))
        _ ≤ dpow (d - 1) ((1 - lam / 2) * (k : ℝ)) *
            (Cflip * dpow (d - 1) ((1 - lam / 2) * ((γ.length - (v ++ s0).length : ℕ) : ℝ))) :=
          mul_le_mul_of_nonneg_right hpow_le (mul_nonneg hCflip_nn (SC.Proj.dpow_nonneg _ _))
        _ = Cflip * dpow (d - 1) ((1 - lam / 2) * ((γ.length - (v ++ p).length : ℕ) : ℝ)) := by
          rw [mul_left_comm, hdp_k]

/-- Constant for the mixed second difference `nablaQ (z4f - tf)` on `dom L₀`. -/
def CmixF : ℝ := 17280 * (s₀ ^ 2 / (d : ℝ)) * (d : ℝ) ^ Blast

include h in
lemma CmixF_nonneg : 0 ≤ CmixF hd ε := by
  unfold CmixF; have := D0.small_pos hd h; positivity

/-- **Mixed second difference bound (`Z7` line 2) on ALL of `dom L₀`**:
for any `γ ∈ leaves (shortAt bblk T0 f)` with NO stopped prefix (`∀ y ∈ S, ¬ y <+: γ`),
at every active regular root `v` (`v <+: γ`) and every internal level `(k, p)` (`p.length + k = Lblk`,
`v ++ p <+: γ`),
`‖(F₁ - F₀) - (X₁ - X₀)‖ ≤ CmixF * ∑ y ∈ S.filter (u <+: ·), dpow ((1 - lam) * unionLenFrom u [γ, y])`. -/
theorem nablaQ_z4f_sub_tf_le_of_rate {lam : ℝ} (hlam0 : 0 < lam) (hlam_le : lam ≤ dec)
    (h150 : 150 * s₀ ≤ lam * Real.log d)
    (T0 : PTree (d - 1)) (hbal : Balanced 4 T0)
    (W θ : Pos (d - 1) → ℝ) (st σ : Pos (d - 1) → Bool)
    (ov : Option (Pos (d - 1) × ℝ))
    (hs : ∀ v, isRegOf Lblk bblk T0 (stoppedFn Lblk bblk T0 W θ) v = true →
      P8.energy dec (stopSet Lblk bblk T0 W θ) v ≤ 2)
    (hov : OvOK Lblk bblk T0 (stoppedFn Lblk bblk T0 W θ) ov)
    {w : ℂ} (hw : w ∈ dom L₀)
    {γ : Pos (d - 1)} (hγ : γ ∈ leaves (shortAt bblk T0 (stoppedFn Lblk bblk T0 W θ)))
    (hno_γ : ∀ y ∈ stopSet Lblk bblk T0 W θ, ¬ (y <+: γ)) :
    let f := stoppedFn Lblk bblk T0 W θ
    let S := stopSet Lblk bblk T0 W θ
    let st₁ := Function.update st γ true
    let st₀ := Function.update st γ false
    let X₁ := tf (promAt T0 st₁) σ ov
    let X₀ := tf (promAt T0 st₀) σ ov
    let F₁ := z4f Lblk bblk T0 f st₁ ov σ w
    let F₀ := z4f Lblk bblk T0 f st₀ ov σ w
    ∀ v, isRegOf Lblk bblk T0 f v = true → P8.Active ov v → v <+: γ →
      ‖(F₁ v - F₀ v) - ((X₁ v : ℂ) - (X₀ v : ℂ))‖ ≤
        CmixF hd ε / 2 * ∑ y ∈ S.filter (v <+: ·),
          dpow (d - 1) ((1 - lam) * (unionLenFrom v [γ, y] : ℝ)) ∧
      ∀ (k : ℕ) (p : Pos (d - 1)), p.length + k = Lblk → v ++ p <+: γ →
        ‖(fullV (𝕜 := ℂ) k (fun δ => F₁ (v ++ p ++ δ)) - fullV (𝕜 := ℂ) k (fun δ => F₀ (v ++ p ++ δ))) -
          (fullV (𝕜 := ℂ) k (fun δ => (X₁ (v ++ p ++ δ) : ℂ)) - fullV (𝕜 := ℂ) k (fun δ => (X₀ (v ++ p ++ δ) : ℂ)))‖ ≤
          CmixF hd ε * ∑ y ∈ S.filter (v ++ p <+: ·),
            dpow (d - 1) ((1 - lam) * (unionLenFrom (v ++ p) [γ, y] : ℝ)) := by
  dsimp only
  set f := stoppedFn Lblk bblk T0 W θ
  set S := stopSet Lblk bblk T0 W θ
  set st₁ := Function.update st γ true
  set st₀ := Function.update st γ false
  set X₁ := tf (promAt T0 st₁) σ ov
  set X₀ := tf (promAt T0 st₀) σ ov
  set F₁ := z4f Lblk bblk T0 f st₁ ov σ w
  set F₀ := z4f Lblk bblk T0 f st₀ ov σ w
  set Cflip : ℝ := (10 * s₀ / (d : ℝ)) * (d : ℝ) ^ Blast
  have hd' : 2 ≤ d - 1 + 1 := by omega
  have hcast : d - 1 + 1 = d := by omega
  have hcastR : ((d - 1 + 1 : ℕ) : ℝ) = (d : ℝ) := by exact_mod_cast hcast
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  have hL8 : 8 ≤ Lblk := le_max_left 8 _
  have hL1 : 1 ≤ Lblk := by omega
  have hb2 : 2 ≤ bblk := (ConcreteCA1.L.blocks_pos d s₀).2
  have hs0 : 0 < s₀ := D0.small_pos hd h
  have h5s : 5 * s₀ ≤ 1 / 100 := five_small_le hd ε
  have hlam1 : lam ≤ 1 := hlam_le.trans (by
    have hb := beta_le_tiny_log hd ε h
    have hlog := ConcreteCA1.L.log_pos_of_two_le hd
    unfold D8.decay
    change D0.beta hd ε / (4 * Real.log d) ≤ 1
    rw [div_le_one (by positivity)]; linarith)
  have hw_le := (dom_norm_bounds hd Q ε h hw).1
  have hw_le2 : ‖w‖ ≤ 2 := hw_le.trans (by linarith)
  have hstep_blk : ‖w‖ * (Real.exp (30 * s₀) / (d : ℝ)) ^ Lblk ≤
      dpow (d - 1) ((1 - lam / 2) * (Lblk : ℝ)) := by
    have h1 := one_add_two_small_step_le_of_rate hd ε h h150
    exact (mul_le_mul_of_nonneg_right (hw_le.trans (by linarith)) (by positivity)).trans h1
  have hstep_1 : Real.exp (30 * s₀) / (d : ℝ) ≤ dpow (d - 1) (1 - lam / 2) := by
    have hlog := ConcreteCA1.L.log_pos_of_two_le hd
    unfold dpow; rw [hcastR, Real.rpow_def_of_pos hd0]
    conv_lhs => rw [div_eq_mul_inv, ← Real.exp_log hd0, ← Real.exp_neg, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    nlinarith only [h150, hlog, hs0]
  have hball1 := z4f_ball_and_linear_le_of_rate hd Q ε h hlam0 hlam_le h150
    T0 W θ st₁ σ ov hs hov hw
  have hball0 := z4f_ball_and_linear_le_of_rate hd Q ε h hlam0 hlam_le h150
    T0 W θ st₀ σ ov hs hov hw
  have hflip := z4f_flip_diff_le_of_rate hd Q ε h hlam0 hlam_le h150
    T0 hbal W θ st σ ov hs hov hw hγ
  have h4le5 : ∀ z : ℂ, InBall (d - 1) (4 * s₀) z → InBall (d - 1) (5 * s₀) z := fun z hz => by
    unfold InBall at hz ⊢; exact hz.trans (div_le_div_of_nonneg_right (by linarith) (by positivity))
  have hactive_iff : ∀ u, P8.Active ov u ↔ NotBelowOv ov u ∧ P8.Layout.Apart ov u := fun u =>
    ⟨fun h => ⟨fun a pa he h' => h a pa he h'.1, fun a pa he ha => h a pa he (by rw [ha])⟩,
     fun ⟨h1, h2⟩ a pa he hp => h1 a pa he ⟨hp, (h2 a pa he).symm⟩⟩
  classical
  have hf_in : ∀ q, f q = true → q ∈ regRootsT0 Lblk bblk T0 := fun q hq => by
    have hqS : q ∈ S := by simpa [f, stoppedFn, S] using hq
    exact (Finset.mem_filter.mp hqS).1
  -- Helper: if `u` is regular and `u <+: γ`, then `u.length + Lblk < γ.length`
  have hγ_gt_of_reg : ∀ u, isRegOf Lblk bblk T0 f u = true → u <+: γ → u.length + Lblk < γ.length := by
    intro u hu huγ
    have hu_reg := isRegOf_mem_regRootsT0 hu
    have hno_u := isRegOf_no_prefix_stopped_all hu hf_in
    obtain ⟨_, su, hsu, hmnu⟩ := regRootsT0_sub hL1 hu_reg
    have hsub_sh := shortAt_sub_eq_of_no_stopped (b := bblk) T0 f u hno_u
    rw [hsu, Option.map_some] at hsub_sh
    have hno_lt : ∀ q : Pos (d - 1), q.length < Lblk → f (u ++ q) = false := by
      intro q hq; by_contra htr
      have hqS : u ++ q ∈ S := by simpa [f, stoppedFn, S] using Bool.eq_true_of_not_eq_false htr
      have hqreg := (Finset.mem_filter.mp hqS).1
      have hdvd_uq : Lblk ∣ (u ++ q).length := ((mem_regRootsT0_iff hL1 T0 _).mp hqreg).1
      have hdvd_u : Lblk ∣ u.length := ((mem_regRootsT0_iff hL1 T0 u).mp hu_reg).1
      rw [List.length_append] at hdvd_uq
      have hdvd_q : Lblk ∣ q.length := (Nat.dvd_add_right hdvd_u).mp hdvd_uq
      cases hq0 : q.length with
      | zero =>
        have hqnil : q = [] := List.eq_nil_of_length_eq_zero hq0
        rw [hqnil, List.append_nil] at htr; exact htr (hno_u u (List.prefix_refl u))
      | succ _ => have := Nat.le_of_dvd (by omega) hdvd_q; omega
    have hleaf_gt : ∀ (L' : ℕ) (t : PTree (d - 1)) (g : Pos (d - 1) → Bool),
        L' + 1 ≤ t.mn → (∀ q, q.length < L' → g q = false) →
        ∀ q ∈ leaves (shortAt bblk t g), L' < q.length := by
      intro L'; induction L' with
      | zero =>
        intro t g hmn _ q hq; cases t with
        | leaf => simp at hmn
        | node c =>
          unfold shortAt at hq; split_ifs at hq <;>
          · simp only [PTree.cap, leaves, Finset.mem_biUnion, Finset.mem_univ, true_and,
              Finset.mem_image] at hq
            obtain ⟨i, q', _, rfl⟩ := hq; simp
      | succ L' ihL =>
        intro t g hmn hng q hq; cases t with
        | leaf => simp at hmn
        | node c =>
          have hg0 : g [] = false := hng [] (by simp)
          unfold shortAt at hq; rw [if_neg (by rw [hg0]; decide)] at hq
          simp only [leaves, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image] at hq
          obtain ⟨i, q', hq', rfl⟩ := hq
          have hci := mn_node_le c i
          have := ihL (c i) (fun δ => g (i :: δ)) (by omega)
            (fun q'' hq'' => hng (i :: q'') (by simp; omega)) q' hq'
          simp; omega
    have hdrop_leaf : ∀ (t : PTree (d - 1)) (u' q : Pos (d - 1)),
        q ∈ leaves t → u' <+: q → ∀ s', t.sub u' = some s' → q.drop u'.length ∈ leaves s' := by
      intro t u'; induction u' generalizing t with
      | nil => intro q hq _ s' hs'; rw [sub_nil, Option.some.injEq] at hs'; subst hs'; simpa using hq
      | cons i u'' ihu =>
        intro q hq hpre s' hs'; cases t with
        | leaf => simp [leaves] at hq; subst hq; simp at hpre
        | node c =>
          obtain ⟨r, hr⟩ := hpre
          have hq_cons : q = i :: (u'' ++ r) := by simpa [List.cons_append] using hr.symm
          rw [hq_cons] at hq
          simp only [leaves, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
            List.cons.injEq] at hq
          obtain ⟨j, q', hq', hji, hqr⟩ := hq
          subst hji
          have h1 := ihu (c j) q' hq' ⟨r, hqr.symm⟩ s' (by simpa [PTree.sub] using hs')
          rw [hq_cons, List.length_cons, List.drop_succ_cons, ← hqr]; exact h1
    have hdl := hdrop_leaf _ u γ hγ huγ _ hsub_sh
    have hgt := hleaf_gt Lblk su (fun δ => f (u ++ δ)) (by omega) hno_lt _ hdl
    rw [List.length_drop] at hgt; have := huγ.length_le; omega
  -- Helper: single-step bilinear sum at `(u, p, k)` with `p.length + k = Lblk`, `u` regular & active, `u ++ p <+: γ`
  set Acoeff : ℝ := 1440 * (s₀ ^ 2 / (d : ℝ) ^ 3) * (d : ℝ) ^ Blast
  have hAcoeff_nn : 0 ≤ Acoeff := by unfold Acoeff; positivity
  have hbilin_step : ∀ (u : Pos (d - 1)), isRegOf Lblk bblk T0 f u = true → P8.Active ov u →
      ∀ (k : ℕ) (p : Pos (d - 1)), p.length + k = Lblk → u ++ p <+: γ →
      let δ0 := (γ.drop (u ++ p).length).take k
      ‖(fullV (𝕜 := ℂ) k (fun δ => F₁ (u ++ p ++ δ)) - fullV (𝕜 := ℂ) k (fun δ => F₀ (u ++ p ++ δ))) -
        (fullV (𝕜 := ℂ) k (fun δ => (X₁ (u ++ p ++ δ) : ℂ)) - fullV (𝕜 := ℂ) k (fun δ => (X₀ (u ++ p ++ δ) : ℂ)))‖ ≤
        (Real.exp (30 * s₀) / (d : ℝ)) ^ k *
          ‖(F₁ (u ++ p ++ δ0) - F₀ (u ++ p ++ δ0)) -
            ((X₁ (u ++ p ++ δ0) : ℂ) - (X₀ (u ++ p ++ δ0) : ℂ))‖ +
        Acoeff * ∑ t ∈ range k,
          dpow (d - 1) ((1 - lam / 2) * (t : ℝ)) *
          dpow (d - 1) ((1 - lam / 2) * ((γ.length - ((u ++ p).length + t + 1) : ℕ) : ℝ)) *
          ∑ y ∈ S.filter (γ.take ((u ++ p).length + t) <+: ·),
            dpow (d - 1) ((1 - lam) * ((y.length - ((u ++ p).length + t + 1) : ℕ) : ℝ)) := by
    intro u hu hact k p hkp hupγ
    dsimp only
    have huγ : u <+: γ := (List.prefix_append u p).trans hupγ
    have hγ_gt := hγ_gt_of_reg u hu huγ
    set δ0 : Pos (d - 1) := (γ.drop (u ++ p).length).take k
    have hδ0_len : δ0.length = k := by
      rw [List.length_take, List.length_drop, List.length_append, min_eq_left (by omega)]
    have hup_drop : (u ++ p) ++ γ.drop (u ++ p).length = γ :=
      (congrArg (· ++ γ.drop (u ++ p).length) (List.prefix_iff_eq_take.mp hupγ)).trans
        (List.take_append_drop (u ++ p).length γ)
    have hne_δ : ∀ δ : Pos (d - 1), δ.length = k → δ ≠ δ0 →
        F₁ (u ++ p ++ δ) = F₀ (u ++ p ++ δ) ∧ (X₁ (u ++ p ++ δ) : ℂ) = (X₀ (u ++ p ++ δ) : ℂ) := by
      intro δ hδ hne
      have hnp : ¬ (u ++ (p ++ δ) <+: γ) := by
        intro hpre; apply hne
        have h1 : γ.take ((u ++ p).length + k) = u ++ p ++ δ := by
          have := (List.prefix_iff_eq_take.mp hpre).symm
          rw [List.length_append, List.length_append, hδ] at this
          rw [List.length_append, Nat.add_assoc, List.append_assoc]
          exact this
        have h2 : γ.take ((u ++ p).length + k) = u ++ p ++ δ0 := by
          conv_lhs => rw [← hup_drop]
          rw [List.take_append, List.take_of_length_le (by omega), Nat.add_sub_cancel_left]
        exact List.append_cancel_left (h1.symm.trans h2)
      have hloc := tf_and_z4f_eq_of_not_prefix hL1 hb2 T0 W θ st σ ov w γ u (p ++ δ) hu
        (by rw [List.length_append]; omega) hnp
      rw [← List.append_assoc] at hloc
      exact ⟨hloc.2, congrArg Complex.ofReal hloc.1⟩
    have hmix := fullV_mixed_diff_ball hd' (show 0 ≤ 5 * s₀ by positivity) h5s k δ0 hδ0_len
      (fun δ => F₁ (u ++ p ++ δ)) (fun δ => F₀ (u ++ p ++ δ))
      (fun δ => (X₁ (u ++ p ++ δ) : ℂ)) (fun δ => (X₀ (u ++ p ++ δ) : ℂ))
      hne_δ (fun k' p' hk'p' => by
        have h1 := (hball1 u hu hact).2.2 k' (p ++ p') (by rw [List.length_append]; omega)
        have h0 := (hball0 u hu hact).2.2 k' (p ++ p') (by rw [List.length_append]; omega)
        have ha : ∀ δ : Pos (d - 1), u ++ (p ++ p') ++ δ = u ++ p ++ (p' ++ δ) := fun δ => by simp [List.append_assoc]
        refine ⟨?_, ?_, ?_, ?_⟩
        · simpa only [F₁, ha] using h1.1
        · simpa only [F₀, ha] using h0.1
        · simpa only [X₁, ha] using h4le5 _ h1.2.1
        · simpa only [X₀, ha] using h4le5 _ h0.2.1)
    rw [hcastR, show 6 * (5 * s₀) = 30 * s₀ by ring] at hmix
    refine hmix.trans (add_le_add le_rfl ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun t ht => ?_
    have htk : t < k := Finset.mem_range.mp ht
    have hup_take_t : u ++ p ++ δ0.take t = γ.take ((u ++ p).length + t) := by
      conv_rhs => rw [← hup_drop, List.take_append, List.take_of_length_le (by omega),
        Nat.add_sub_cancel_left]
      congr 1; dsimp only [δ0]; rw [List.take_take, min_eq_left htk.le]
    have hup_take_t1 : u ++ p ++ δ0.take (t + 1) = γ.take ((u ++ p).length + t + 1) := by
      conv_rhs => rw [← hup_drop, List.take_append, List.take_of_length_le (by omega),
        show (u ++ p).length + t + 1 - (u ++ p).length = t + 1 by omega]
      congr 1; dsimp only [δ0]; rw [List.take_take, min_eq_left (by omega)]
    have hpow_t : (Real.exp (30 * s₀) / (d : ℝ)) ^ t ≤ dpow (d - 1) ((1 - lam / 2) * (t : ℝ)) := by
      rw [mul_comm (1 - lam / 2), dpow_nat_mul_eq]; exact pow_le_pow_left₀ (by positivity) hstep_1 t
    have hlen_t1 : (p ++ δ0.take (t + 1)).length + (k - (t + 1)) = Lblk := by
      rw [List.length_append, List.length_take, hδ0_len, min_eq_left (by omega)]; omega
    have hpre_t1 : u ++ (p ++ δ0.take (t + 1)) <+: γ := by
      rw [← List.append_assoc, hup_take_t1]; exact List.take_prefix _ _
    have hXdiff : ‖fullV (𝕜 := ℂ) (k - (t + 1)) (fun δ => (X₁ (u ++ p ++ (δ0.take (t + 1) ++ δ)) : ℂ)) -
        fullV (𝕜 := ℂ) (k - (t + 1)) (fun δ => (X₀ (u ++ p ++ (δ0.take (t + 1) ++ δ)) : ℂ))‖ ≤
        Cflip * dpow (d - 1) ((1 - lam / 2) * ((γ.length - ((u ++ p).length + t + 1) : ℕ) : ℝ)) := by
      have h1 := ((hflip u hu hact).2 (k - (t + 1)) (p ++ δ0.take (t + 1)) hlen_t1).2 hpre_t1 |>.1
      have hlen_eq : (u ++ (p ++ δ0.take (t + 1))).length = (u ++ p).length + t + 1 := by
        rw [← List.append_assoc, hup_take_t1, List.length_take, min_eq_left (by rw [List.length_append]; omega)]
      simpa [List.append_assoc, hlen_eq] using h1
    set jt : Fin (d - 1 + 1) := δ0.getD t ⟨0, Nat.succ_pos _⟩
    have hjt_eq : jt = δ0[t]'(by omega) := by
      dsimp only [jt]; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
    have htake_jt : δ0.take (t + 1) = δ0.take t ++ [jt] := by
      rw [hjt_eq]; exact List.take_succ_eq_append_getElem (by omega)
    have hdiff_F1 : ‖fullV (𝕜 := ℂ) (k - (t + 1)) (fun δ => F₁ (u ++ p ++ (δ0.take (t + 1) ++ δ))) -
        fullV (𝕜 := ℂ) (k - (t + 1)) (fun δ => (X₁ (u ++ p ++ (δ0.take (t + 1) ++ δ)) : ℂ))‖ ≤
        (9 * s₀ / (d : ℝ)) * P8.energy lam S (γ.take ((u ++ p).length + t) ++ [jt]) := by
      have h1 := ((hball1 u hu hact).2.2 (k - (t + 1)) (p ++ δ0.take (t + 1)) hlen_t1).2.2
      have h2 : u ++ (p ++ δ0.take (t + 1)) = γ.take ((u ++ p).length + t) ++ [jt] := by
        rw [htake_jt, ← List.append_assoc, ← List.append_assoc, hup_take_t]
      have ha : ∀ δ : Pos (d - 1), u ++ (p ++ δ0.take (t + 1)) ++ δ = u ++ p ++ (δ0.take (t + 1) ++ δ) :=
        fun _ => by simp [List.append_assoc]
      simp_rw [ha] at h1
      rw [h2] at h1
      exact h1
    have hdiff_F0 : ‖fullV (𝕜 := ℂ) (k - (t + 1)) (fun δ => F₀ (u ++ p ++ (δ0.take (t + 1) ++ δ))) -
        fullV (𝕜 := ℂ) (k - (t + 1)) (fun δ => (X₀ (u ++ p ++ (δ0.take (t + 1) ++ δ)) : ℂ))‖ ≤
        (9 * s₀ / (d : ℝ)) * P8.energy lam S (γ.take ((u ++ p).length + t) ++ [jt]) := by
      have h1 := ((hball0 u hu hact).2.2 (k - (t + 1)) (p ++ δ0.take (t + 1)) hlen_t1).2.2
      have h2 : u ++ (p ++ δ0.take (t + 1)) = γ.take ((u ++ p).length + t) ++ [jt] := by
        rw [htake_jt, ← List.append_assoc, ← List.append_assoc, hup_take_t]
      have ha : ∀ δ : Pos (d - 1), u ++ (p ++ δ0.take (t + 1)) ++ δ = u ++ p ++ (δ0.take (t + 1) ++ δ) :=
        fun _ => by simp [List.append_assoc]
      simp_rw [ha] at h1
      rw [h2] at h1
      exact h1
    have hdiff_other : ∀ i ∈ univ.erase jt,
        ‖fullV (𝕜 := ℂ) (k - (t + 1)) (fun δ => F₁ (u ++ p ++ (δ0.take t ++ i :: δ))) -
          fullV (𝕜 := ℂ) (k - (t + 1)) (fun δ => (X₁ (u ++ p ++ (δ0.take t ++ i :: δ)) : ℂ))‖ ≤
        (9 * s₀ / (d : ℝ)) * P8.energy lam S (γ.take ((u ++ p).length + t) ++ [i]) := by
      intro i _
      have hlen_i : (p ++ δ0.take t ++ [i]).length + (k - (t + 1)) = Lblk := by
        rw [List.length_append, List.length_append, List.length_take, hδ0_len, min_eq_left htk.le]
        simp; omega
      have h1 := ((hball1 u hu hact).2.2 (k - (t + 1)) (p ++ δ0.take t ++ [i]) hlen_i).2.2
      have h2 : u ++ (p ++ δ0.take t ++ [i]) = γ.take ((u ++ p).length + t) ++ [i] := by
        rw [← List.append_assoc, ← List.append_assoc, hup_take_t]
      have ha : ∀ δ : Pos (d - 1), u ++ (p ++ δ0.take t ++ [i]) ++ δ = u ++ p ++ (δ0.take t ++ i :: δ) := by
        intro δ; simp [List.append_assoc]
      simp_rw [ha] at h1
      rw [h2] at h1
      exact h1
    -- Collapse `2 * E(jt) + ∑_{i ≠ jt} E(i) ≤ 2 * ∑_i E(i) = 2 * ∑_{y ∈ S, γ.take(|u++p|+t) <+: y} dpow(...)`
    have hsum_children :
        ∑ i : Fin (d - 1 + 1), P8.energy lam S (γ.take ((u ++ p).length + t) ++ [i]) =
        ∑ y ∈ S.filter (γ.take ((u ++ p).length + t) <+: ·),
          dpow (d - 1) ((1 - lam) * ((y.length - ((u ++ p).length + t + 1) : ℕ) : ℝ)) := by
      set q := γ.take ((u ++ p).length + t)
      have hq_len : q.length = (u ++ p).length + t := by
        rw [List.length_take, List.length_append, min_eq_left (by omega)]
      have hq_lt_y : ∀ y ∈ S.filter (q <+: ·), q.length < y.length := by
        intro y hy
        obtain ⟨hyS, hqy⟩ := Finset.mem_filter.mp hy
        have hy_reg := (Finset.mem_filter.mp hyS).1
        have hy_dvd : Lblk ∣ y.length := ((mem_regRootsT0_iff hL1 T0 y).mp hy_reg).1
        have hu_dvd : Lblk ∣ u.length := ((mem_regRootsT0_iff hL1 T0 u).mp (isRegOf_mem_regRootsT0 hu)).1
        have hu_pre_y : u <+: y := by
          have : u <+: q := by
            rw [← hup_take_t, List.append_assoc]; exact List.prefix_append u _
          exact this.trans hqy
        have hy_ne_u : y ≠ u := fun he => by
          rw [he] at hyS
          have := isRegOf_no_prefix_stopped_all hu hf_in u (List.prefix_refl u)
          simp [f, stoppedFn, S, hyS] at this
        have hu_lt_y : u.length < y.length := lt_of_le_of_ne hu_pre_y.length_le fun he =>
          hy_ne_u (by rw [List.prefix_iff_eq_take.mp hu_pre_y, he, List.take_length])
        obtain ⟨qu, hqu⟩ := hu_dvd
        obtain ⟨qy, hqy'⟩ := hy_dvd
        have hlt_q : qu < qy := by nlinarith only [hqu, hqy', hu_lt_y, hL1]
        have hmul_le : Lblk * (qu + 1) ≤ Lblk * qy := Nat.mul_le_mul_left Lblk hlt_q
        rw [Nat.mul_succ] at hmul_le
        rw [hq_len, List.length_append]; omega
      unfold P8.energy
      have hswap :
          (∑ i : Fin (d - 1 + 1), ∑ y ∈ S.filter (q ++ [i] <+: ·),
            ((d - 1 + 1 : ℕ) : ℝ) ^ (-(1 - lam) * ((y.length - (q ++ [i]).length : ℕ) : ℝ))) =
          ∑ y ∈ S.filter (q <+: ·), ∑ i : Fin (d - 1 + 1),
            if q ++ [i] <+: y then
              dpow (d - 1) ((1 - lam) * ((y.length - ((u ++ p).length + t + 1) : ℕ) : ℝ))
            else 0 := by
        trans ∑ i : Fin (d - 1 + 1), ∑ y ∈ S.filter (q <+: ·),
            if q ++ [i] <+: y then
              dpow (d - 1) ((1 - lam) * ((y.length - ((u ++ p).length + t + 1) : ℕ) : ℝ))
            else 0
        · refine sum_congr rfl fun i _ => ?_
          rw [← Finset.sum_filter]
          refine sum_congr ?_ fun y _ => by unfold dpow; rw [List.length_append, hq_len]; simp; ring_nf
          ext y; simp only [Finset.mem_filter]
          exact ⟨fun ⟨hy, hpi⟩ => ⟨⟨hy, (List.prefix_append q [i]).trans hpi⟩, hpi⟩,
            fun ⟨⟨hy, _⟩, hpi⟩ => ⟨hy, hpi⟩⟩
        · exact Finset.sum_comm
      rw [hswap]
      refine sum_congr rfl fun y hy => ?_
      have hlt := hq_lt_y y hy
      have hqy := (Finset.mem_filter.mp hy).2
      let i0 : Fin (d - 1 + 1) := y[q.length]'hlt
      have hqi0 : q ++ [i0] <+: y := by
        have h1 : y.take (q.length + 1) = y.take q.length ++ [i0] :=
          List.take_succ_eq_append_getElem hlt
        rw [← List.prefix_iff_eq_take.mp hqy] at h1
        rw [← h1]; exact List.take_prefix _ _
      rw [Finset.sum_eq_single i0]
      · rw [if_pos hqi0]
      · intro i _ hne
        rw [if_neg]; intro hip; apply hne
        obtain ⟨r, hr⟩ := hip
        have hget : y[q.length]'hlt = (q ++ [i] ++ r)[q.length]'(by rw [hr]; exact hlt) := by simp [hr]
        simpa [i0, List.append_assoc] using hget.symm
      · intro h'; exact absurd (Finset.mem_univ _) h'
    have hbracket :
        ‖fullV (𝕜 := ℂ) (k - (t + 1)) (fun δ => F₁ (u ++ p ++ (δ0.take (t + 1) ++ δ))) -
            fullV (𝕜 := ℂ) (k - (t + 1)) (fun δ => (X₁ (u ++ p ++ (δ0.take (t + 1) ++ δ)) : ℂ))‖ +
        ‖fullV (𝕜 := ℂ) (k - (t + 1)) (fun δ => F₀ (u ++ p ++ (δ0.take (t + 1) ++ δ))) -
            fullV (𝕜 := ℂ) (k - (t + 1)) (fun δ => (X₀ (u ++ p ++ (δ0.take (t + 1) ++ δ)) : ℂ))‖ +
        ∑ i ∈ univ.erase jt,
          ‖fullV (𝕜 := ℂ) (k - (t + 1)) (fun δ => F₁ (u ++ p ++ (δ0.take t ++ i :: δ))) -
            fullV (𝕜 := ℂ) (k - (t + 1)) (fun δ => (X₁ (u ++ p ++ (δ0.take t ++ i :: δ)) : ℂ))‖ ≤
        (18 * s₀ / (d : ℝ)) *
          ∑ y ∈ S.filter (γ.take ((u ++ p).length + t) <+: ·),
            dpow (d - 1) ((1 - lam) * ((y.length - ((u ++ p).length + t + 1) : ℕ) : ℝ)) := by
      have h1 : (9 * s₀ / (d : ℝ)) * P8.energy lam S (γ.take ((u ++ p).length + t) ++ [jt]) +
          (9 * s₀ / (d : ℝ)) * P8.energy lam S (γ.take ((u ++ p).length + t) ++ [jt]) +
          ∑ i ∈ univ.erase jt, (9 * s₀ / (d : ℝ)) * P8.energy lam S (γ.take ((u ++ p).length + t) ++ [i]) ≤
          (18 * s₀ / (d : ℝ)) * ∑ i : Fin (d - 1 + 1), P8.energy lam S (γ.take ((u ++ p).length + t) ++ [i]) := by
        rw [← Finset.mul_sum, ← add_sum_erase univ (fun i => P8.energy lam S (γ.take ((u ++ p).length + t) ++ [i])) (mem_univ jt)]
        have hnn : 0 ≤ ∑ i ∈ univ.erase jt, P8.energy lam S (γ.take ((u ++ p).length + t) ++ [i]) :=
          sum_nonneg fun _ _ => P8.energy_nn _ _ _
        have h9 : 0 ≤ 9 * s₀ / (d : ℝ) := by positivity
        have h18 : (18 * s₀ / (d : ℝ)) = 2 * (9 * s₀ / (d : ℝ)) := by ring
        rw [h18]
        nlinarith only [hnn, h9]
      rw [← hsum_children]
      exact (add_le_add (add_le_add hdiff_F1 hdiff_F0) (sum_le_sum hdiff_other)).trans h1
    have h8_eq : (8 / (d : ℝ)) * Cflip * (18 * s₀ / (d : ℝ)) = Acoeff := by
      unfold Acoeff Cflip; ring
    calc _ ≤ dpow (d - 1) ((1 - lam / 2) * (t : ℝ)) * (8 / (d : ℝ)) *
          (Cflip * dpow (d - 1) ((1 - lam / 2) * ((γ.length - ((u ++ p).length + t + 1) : ℕ) : ℝ))) *
          ((18 * s₀ / (d : ℝ)) * ∑ y ∈ S.filter (γ.take ((u ++ p).length + t) <+: ·),
            dpow (d - 1) ((1 - lam) * ((y.length - ((u ++ p).length + t + 1) : ℕ) : ℝ))) :=
          mul_le_mul
            (mul_le_mul (mul_le_mul_of_nonneg_right hpow_t (by positivity)) hXdiff (norm_nonneg _)
              (mul_nonneg (SC.Proj.dpow_nonneg _ _) (by positivity)))
            hbracket
            (add_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)) (sum_nonneg fun _ _ => norm_nonneg _))
            (mul_nonneg (mul_nonneg (SC.Proj.dpow_nonneg _ _) (by positivity))
              (mul_nonneg (by unfold Cflip; positivity) (SC.Proj.dpow_nonneg _ _)))
      _ = _ := by rw [← h8_eq]; ring
  -- Helper: compress geometric sum over `r ∈ range R` into `3 * d^2 * ∑_{y ∈ S, base <+: y} dpow ((1 - lam) * unionLenFrom base [γ, y])`
  have hgeom_compress : ∀ (base : Pos (d - 1)) (R : ℕ), base <+: γ → base.length + R ≤ γ.length →
      (∑ r ∈ range R,
        dpow (d - 1) ((1 - lam / 2) * (r : ℝ)) *
        dpow (d - 1) ((1 - lam / 2) * ((γ.length - (base.length + r + 1) : ℕ) : ℝ)) *
        ∑ y ∈ S.filter (γ.take (base.length + r) <+: ·),
          dpow (d - 1) ((1 - lam) * ((y.length - (base.length + r + 1) : ℕ) : ℝ))) ≤
      3 * (d : ℝ) ^ 2 * ∑ y ∈ S.filter (base <+: ·),
        dpow (d - 1) ((1 - lam) * (unionLenFrom base [γ, y] : ℝ)) := by
    intro base R hbaseγ hbaseR
    have hbase_pre : ∀ r < R, base <+: γ.take (base.length + r) := fun r hr => by
      have h1 : base = γ.take base.length := List.prefix_iff_eq_take.mp hbaseγ
      have h2 : γ.take base.length = (γ.take (base.length + r)).take base.length := by
        rw [List.take_take, min_eq_left (by omega)]
      conv_lhs => rw [h1, h2]
      exact List.take_prefix _ _
    have hswap :
        (∑ r ∈ range R,
          dpow (d - 1) ((1 - lam / 2) * (r : ℝ)) *
          dpow (d - 1) ((1 - lam / 2) * ((γ.length - (base.length + r + 1) : ℕ) : ℝ)) *
          ∑ y ∈ S.filter (γ.take (base.length + r) <+: ·),
            dpow (d - 1) ((1 - lam) * ((y.length - (base.length + r + 1) : ℕ) : ℝ))) =
        ∑ y ∈ S.filter (base <+: ·), ∑ r ∈ range R,
          if γ.take (base.length + r) <+: y then
            dpow (d - 1) ((1 - lam / 2) * (r : ℝ)) *
            dpow (d - 1) ((1 - lam / 2) * ((γ.length - (base.length + r + 1) : ℕ) : ℝ)) *
            dpow (d - 1) ((1 - lam) * ((y.length - (base.length + r + 1) : ℕ) : ℝ))
          else 0 := by
      trans ∑ r ∈ range R, ∑ y ∈ S.filter (base <+: ·),
          if γ.take (base.length + r) <+: y then
            dpow (d - 1) ((1 - lam / 2) * (r : ℝ)) *
            dpow (d - 1) ((1 - lam / 2) * ((γ.length - (base.length + r + 1) : ℕ) : ℝ)) *
            dpow (d - 1) ((1 - lam) * ((y.length - (base.length + r + 1) : ℕ) : ℝ))
          else 0
      · refine sum_congr rfl fun r hr => ?_
        rw [Finset.mul_sum, ← Finset.sum_filter]
        refine sum_congr ?_ fun _ _ => rfl
        ext y; simp only [Finset.mem_filter]
        exact ⟨fun ⟨hy, hpre⟩ => ⟨⟨hy, (hbase_pre r (Finset.mem_range.mp hr)).trans hpre⟩, hpre⟩,
          fun ⟨⟨hy, _⟩, hpre⟩ => ⟨hy, hpre⟩⟩
      · exact Finset.sum_comm
    rw [hswap, Finset.mul_sum]
    refine sum_le_sum fun y hy => ?_
    have hby : base <+: y := (Finset.mem_filter.mp hy).2
    set c := (routeE (γ.drop base.length) ∩ routeE (y.drop base.length)).card
    have hc_le_γ : c ≤ (γ.drop base.length).length := inter_card_le_left _ _
    have hc_le_y : c ≤ (y.drop base.length).length := inter_card_le_right _ _
    have hpair := unionLen_pair_eq (γ.drop base.length) (y.drop base.length)
    have hun_eq : unionLenFrom base [γ, y] = unionLen [γ.drop base.length, y.drop base.length] := by
      simp [unionLenFrom]
    have hpre_le_c : ∀ r < R, γ.take (base.length + r) <+: y → r ≤ c := by
      intro r hr hpre
      have hdrop_γ : base ++ γ.drop base.length = γ :=
        (congrArg (· ++ γ.drop base.length) (List.prefix_iff_eq_take.mp hbaseγ)).trans
          (List.take_append_drop base.length γ)
      have hdrop_y : base ++ y.drop base.length = y :=
        (congrArg (· ++ y.drop base.length) (List.prefix_iff_eq_take.mp hby)).trans
          (List.take_append_drop base.length y)
      have htake : γ.take (base.length + r) = base ++ (γ.drop base.length).take r := by
        conv_lhs => rw [← hdrop_γ]
        rw [List.take_append, List.take_of_length_le (by omega), Nat.add_sub_cancel_left]
      rw [htake, ← hdrop_y] at hpre
      have hpre_d : (γ.drop base.length).take r <+: y.drop base.length := by
        obtain ⟨rest, hrest⟩ := hpre
        exact ⟨rest, by simpa [List.append_assoc] using hrest⟩
      exact (take_prefix_iff_le_inter (γ.drop base.length) (y.drop base.length)
        (by rw [List.length_drop]; omega)).mp hpre_d
    have hterm_le : ∀ r ∈ range R,
        (if γ.take (base.length + r) <+: y then
          dpow (d - 1) ((1 - lam / 2) * (r : ℝ)) *
          dpow (d - 1) ((1 - lam / 2) * ((γ.length - (base.length + r + 1) : ℕ) : ℝ)) *
          dpow (d - 1) ((1 - lam) * ((y.length - (base.length + r + 1) : ℕ) : ℝ))
        else 0) ≤
        if r ≤ c then
          (d : ℝ) ^ 2 * dpow (d - 1) ((1 - lam) * (unionLenFrom base [γ, y] : ℝ)) *
            dpow (d - 1) ((1 - lam) * ((c - r : ℕ) : ℝ))
        else 0 := by
      intro r hr
      have hrR := Finset.mem_range.mp hr
      by_cases hpre : γ.take (base.length + r) <+: y
      · have hrc := hpre_le_c r hrR hpre
        rw [if_pos hpre, if_pos hrc]
        have h1 : dpow (d - 1) ((1 - lam / 2) * (r : ℝ)) ≤ dpow (d - 1) ((1 - lam) * (r : ℝ)) :=
          dpow_mono_le hd' (by nlinarith only [hlam0, Nat.cast_nonneg (α := ℝ) r])
        have h2 : dpow (d - 1) ((1 - lam / 2) * ((γ.length - (base.length + r + 1) : ℕ) : ℝ)) ≤
            dpow (d - 1) ((1 - lam) * ((γ.length - (base.length + r + 1) : ℕ) : ℝ)) :=
          dpow_mono_le hd' (by nlinarith only [hlam0, Nat.cast_nonneg (α := ℝ) (γ.length - (base.length + r + 1))])
        have hprod1 : dpow (d - 1) ((1 - lam / 2) * (r : ℝ)) *
            dpow (d - 1) ((1 - lam / 2) * ((γ.length - (base.length + r + 1) : ℕ) : ℝ)) *
            dpow (d - 1) ((1 - lam) * ((y.length - (base.length + r + 1) : ℕ) : ℝ)) ≤
            dpow (d - 1) ((1 - lam) * ((r + (γ.length - (base.length + r + 1)) + (y.length - (base.length + r + 1)) : ℕ) : ℝ)) := by
          refine (mul_le_mul_of_nonneg_right
            (mul_le_mul h1 h2 (SC.Proj.dpow_nonneg _ _) (SC.Proj.dpow_nonneg _ _))
            (SC.Proj.dpow_nonneg _ _)).trans (le_of_eq ?_)
          rw [← dpow_add_eq, ← dpow_add_eq]; congr 1; push_cast; ring
        refine hprod1.trans ?_
        have hlen_y : y.length ≥ base.length + r := by
          have := hpre.length_le; rw [List.length_take, min_eq_left (by omega)] at this; exact this
        have hexp_nat : unionLenFrom base [γ, y] + (c - r) ≤
            r + (γ.length - (base.length + r + 1)) + (y.length - (base.length + r + 1)) + 2 := by
          rw [hun_eq]
          rw [List.length_drop, List.length_drop] at hpair
          rw [List.length_drop] at hc_le_γ hc_le_y
          have := hbaseγ.length_le; have := hby.length_le; omega
        have hd2_eq : (d : ℝ) ^ 2 * dpow (d - 1) ((1 - lam) * (unionLenFrom base [γ, y] : ℝ)) *
            dpow (d - 1) ((1 - lam) * ((c - r : ℕ) : ℝ)) =
            (d : ℝ) ^ 2 * dpow (d - 1) ((1 - lam) * ((unionLenFrom base [γ, y] + (c - r) : ℕ) : ℝ)) := by
          rw [mul_assoc, ← dpow_add_eq]; congr 2; push_cast; ring
        rw [hd2_eq]
        have hd_ge : dpow (d - 1) ((1 - lam) * ((r + (γ.length - (base.length + r + 1)) + (y.length - (base.length + r + 1)) : ℕ) : ℝ)) ≤
            (d : ℝ) ^ 2 * dpow (d - 1) ((1 - lam) * ((r + (γ.length - (base.length + r + 1)) + (y.length - (base.length + r + 1)) + 2 : ℕ) : ℝ)) := by
          unfold dpow
          rw [hcastR, show (d : ℝ) ^ 2 = (d : ℝ) ^ (2 : ℝ) by norm_cast, ← Real.rpow_add hd0]
          apply Real.rpow_le_rpow_of_exponent_le (by linarith)
          push_cast; nlinarith only [hlam0, hlam1]
        refine hd_ge.trans (mul_le_mul_of_nonneg_left (dpow_mono_le hd' ?_) (by positivity))
        have hexp_r : ((unionLenFrom base [γ, y] + (c - r) : ℕ) : ℝ) ≤
            ((r + (γ.length - (base.length + r + 1)) + (y.length - (base.length + r + 1)) + 2 : ℕ) : ℝ) := by
          exact_mod_cast hexp_nat
        nlinarith only [hlam1, hexp_r]
      · rw [if_neg hpre]; split_ifs
        · exact mul_nonneg (mul_nonneg (by positivity) (SC.Proj.dpow_nonneg _ _)) (SC.Proj.dpow_nonneg _ _)
        · exact le_rfl
    calc ∑ r ∈ range R, _
        ≤ ∑ r ∈ range R, if r ≤ c then
            (d : ℝ) ^ 2 * dpow (d - 1) ((1 - lam) * (unionLenFrom base [γ, y] : ℝ)) *
              dpow (d - 1) ((1 - lam) * ((c - r : ℕ) : ℝ))
          else 0 := sum_le_sum hterm_le
      _ ≤ ∑ r ∈ range (c + 1),
            (d : ℝ) ^ 2 * dpow (d - 1) ((1 - lam) * (unionLenFrom base [γ, y] : ℝ)) *
              dpow (d - 1) ((1 - lam) * ((c - r : ℕ) : ℝ)) := by
          rw [← Finset.sum_filter]
          refine Finset.sum_le_sum_of_subset_of_nonneg (fun r hr => Finset.mem_range.mpr (by
            have := (Finset.mem_filter.mp hr).2; omega))
            (fun _ _ _ => mul_nonneg (mul_nonneg (by positivity) (SC.Proj.dpow_nonneg _ _))
              (SC.Proj.dpow_nonneg _ _))
      _ = (d : ℝ) ^ 2 * dpow (d - 1) ((1 - lam) * (unionLenFrom base [γ, y] : ℝ)) *
            ∑ r ∈ range (c + 1), dpow (d - 1) ((1 - lam) * ((c - r : ℕ) : ℝ)) := (Finset.mul_sum _ _ _).symm
      _ ≤ (d : ℝ) ^ 2 * dpow (d - 1) ((1 - lam) * (unionLenFrom base [γ, y] : ℝ)) * 3 := by
          refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (by positivity) (SC.Proj.dpow_nonneg _ _))
          have hrefl : ∑ r ∈ range (c + 1), dpow (d - 1) ((1 - lam) * ((c - r : ℕ) : ℝ)) =
              ∑ j ∈ range (c + 1), dpow (d - 1) ((1 - lam) * (j : ℝ)) := by
            simpa [Nat.add_sub_cancel] using
              Finset.sum_range_reflect (fun j => dpow (d - 1) ((1 - lam) * (j : ℝ))) (c + 1)
          rw [hrefl]; exact geom_dpow_one_sub_rate_le hd Q ε h hlam_le (c + 1)
      _ = 3 * (d : ℝ) ^ 2 * dpow (d - 1) ((1 - lam) * (unionLenFrom base [γ, y] : ℝ)) := by ring
  -- Unroll the recurrence along `γ` starting at regular active `v` (`v <+: γ`)
  have hroot_unroll : ∀ m : ℕ, ∀ v : Pos (d - 1), T0.mx - v.length = m →
      isRegOf Lblk bblk T0 f v = true → P8.Active ov v → v <+: γ →
      ∃ M : ℕ, v.length + M * Lblk ≤ γ.length ∧
        ‖(F₁ v - F₀ v) - ((X₁ v : ℂ) - (X₀ v : ℂ))‖ ≤
          2 * Acoeff * ∑ r ∈ range (M * Lblk),
            dpow (d - 1) ((1 - lam / 2) * (r : ℝ)) *
            dpow (d - 1) ((1 - lam / 2) * ((γ.length - (v.length + r + 1) : ℕ) : ℝ)) *
            ∑ y ∈ S.filter (γ.take (v.length + r) <+: ·),
              dpow (d - 1) ((1 - lam) * ((y.length - (v.length + r + 1) : ℕ) : ℝ)) := by
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro v hm hv hact hvγ
      obtain ⟨hnb, hap⟩ := (hactive_iff v).mp hact
      have hsh1 := shell_sandB hd' hL1 hb2 T0 W θ st₁ σ ov hov v hv hnb hap
      have hsh0 := shell_sandB hd' hL1 hb2 T0 W θ st₀ σ ov hov v hv hnb hap
      have hγ_gt := hγ_gt_of_reg v hv hvγ
      set s0 : Pos (d - 1) := (γ.drop v.length).take Lblk
      have hs0_len : s0.length = Lblk := by
        rw [List.length_take, List.length_drop, min_eq_left (by omega)]
      have hvs0_pre : v ++ s0 <+: γ := by
        have hdrop : v ++ γ.drop v.length = γ :=
          (congrArg (· ++ γ.drop v.length) (List.prefix_iff_eq_take.mp hvγ)).trans
            (List.take_append_drop v.length γ)
        conv_rhs => rw [← hdrop]
        exact List.prefix_append_right_inj v |>.mpr (List.take_prefix Lblk _)
      have hF_rec : (F₁ v - F₀ v) - ((X₁ v : ℂ) - (X₀ v : ℂ)) =
          w * ((fullV (𝕜 := ℂ) Lblk (fun s => F₁ (v ++ s)) - fullV (𝕜 := ℂ) Lblk (fun s => F₀ (v ++ s))) -
            (fullV (𝕜 := ℂ) Lblk (fun s => (X₁ (v ++ s) : ℂ)) - fullV (𝕜 := ℂ) Lblk (fun s => (X₀ (v ++ s) : ℂ)))) := by
        have hX1 : (X₁ v : ℂ) = fullV (𝕜 := ℂ) Lblk (fun s => (X₁ (v ++ s) : ℂ)) := by
          dsimp only [X₁]; rw [hsh1.2.1]; exact ((SC.Proj.k1_ofReal (n := d - 1) Lblk _).1).symm
        have hX0 : (X₀ v : ℂ) = fullV (𝕜 := ℂ) Lblk (fun s => (X₀ (v ++ s) : ℂ)) := by
          dsimp only [X₀]; rw [hsh0.2.1]; exact ((SC.Proj.k1_ofReal (n := d - 1) Lblk _).1).symm
        dsimp only [F₁, F₀] at *; rw [hsh1.2.2.1 w, hsh0.2.2.1 w]
        dsimp only [X₁, X₀] at hX1 hX0; rw [hX1, hX0]; ring
      have hstep_v := hbilin_step v hv hact Lblk [] (by simp) (by simpa using hvγ)
      simp only [List.append_nil] at hstep_v
      have hbound1 : ‖(F₁ v - F₀ v) - ((X₁ v : ℂ) - (X₀ v : ℂ))‖ ≤
          dpow (d - 1) ((1 - lam / 2) * (Lblk : ℝ)) *
            ‖(F₁ (v ++ s0) - F₀ (v ++ s0)) - ((X₁ (v ++ s0) : ℂ) - (X₀ (v ++ s0) : ℂ))‖ +
          2 * Acoeff * ∑ t ∈ range Lblk,
            dpow (d - 1) ((1 - lam / 2) * (t : ℝ)) *
            dpow (d - 1) ((1 - lam / 2) * ((γ.length - (v.length + t + 1) : ℕ) : ℝ)) *
            ∑ y ∈ S.filter (γ.take (v.length + t) <+: ·),
              dpow (d - 1) ((1 - lam) * ((y.length - (v.length + t + 1) : ℕ) : ℝ)) := by
        rw [hF_rec, norm_mul]
        calc ‖w‖ * _ ≤ ‖w‖ * ((Real.exp (30 * s₀) / (d : ℝ)) ^ Lblk * _ + Acoeff * _) :=
              mul_le_mul_of_nonneg_left hstep_v (norm_nonneg _)
          _ = (‖w‖ * (Real.exp (30 * s₀) / (d : ℝ)) ^ Lblk) * _ + (‖w‖ * Acoeff) * _ := by ring
          _ ≤ dpow (d - 1) ((1 - lam / 2) * (Lblk : ℝ)) * _ + (2 * Acoeff) * _ :=
              add_le_add (mul_le_mul_of_nonneg_right hstep_blk (norm_nonneg _))
                (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hw_le2 hAcoeff_nn)
                  (sum_nonneg fun _ _ => mul_nonneg (mul_nonneg (SC.Proj.dpow_nonneg _ _) (SC.Proj.dpow_nonneg _ _))
                    (sum_nonneg fun _ _ => SC.Proj.dpow_nonneg _ _)))
      obtain ⟨hnu, hcase⟩ := hsh1.2.2.2 s0 hs0_len
      by_cases hchild_reg : isRegOf Lblk bblk T0 f (v ++ s0) = true ∧ P8.Layout.Apart ov (v ++ s0)
      · have hu_lt : T0.mx - (v ++ s0).length < m := by
          rw [← hm, List.length_append, hs0_len]
          have hule := (shell_sandB hd' hL1 hb2 T0 W θ st₁ σ ov hov (v ++ s0) hchild_reg.1 hnu hchild_reg.2).1
          rw [List.length_append, hs0_len] at hule; omega
        obtain ⟨M', hM'le, hM'bd⟩ := ih (T0.mx - (v ++ s0).length) hu_lt (v ++ s0) rfl
          hchild_reg.1 ((hactive_iff _).mpr ⟨hnu, hchild_reg.2⟩) hvs0_pre
        refine ⟨M' + 1, by rw [List.length_append, hs0_len] at hM'le; nlinarith, ?_⟩
        refine hbound1.trans ?_
        have hlen_vs0 : (v ++ s0).length = v.length + Lblk := by rw [List.length_append, hs0_len]
        rw [hlen_vs0] at hM'bd
        have hsum_split :
            ∑ r ∈ range ((M' + 1) * Lblk),
              dpow (d - 1) ((1 - lam / 2) * (r : ℝ)) *
              dpow (d - 1) ((1 - lam / 2) * ((γ.length - (v.length + r + 1) : ℕ) : ℝ)) *
              ∑ y ∈ S.filter (γ.take (v.length + r) <+: ·),
                dpow (d - 1) ((1 - lam) * ((y.length - (v.length + r + 1) : ℕ) : ℝ)) =
            (∑ t ∈ range Lblk,
              dpow (d - 1) ((1 - lam / 2) * (t : ℝ)) *
              dpow (d - 1) ((1 - lam / 2) * ((γ.length - (v.length + t + 1) : ℕ) : ℝ)) *
              ∑ y ∈ S.filter (γ.take (v.length + t) <+: ·),
                dpow (d - 1) ((1 - lam) * ((y.length - (v.length + t + 1) : ℕ) : ℝ))) +
            dpow (d - 1) ((1 - lam / 2) * (Lblk : ℝ)) *
              ∑ r ∈ range (M' * Lblk),
                dpow (d - 1) ((1 - lam / 2) * (r : ℝ)) *
                dpow (d - 1) ((1 - lam / 2) * ((γ.length - (v.length + Lblk + r + 1) : ℕ) : ℝ)) *
                ∑ y ∈ S.filter (γ.take (v.length + Lblk + r) <+: ·),
                  dpow (d - 1) ((1 - lam) * ((y.length - (v.length + Lblk + r + 1) : ℕ) : ℝ)) := by
          rw [show (M' + 1) * Lblk = Lblk + M' * Lblk by ring, Finset.sum_range_add, Finset.mul_sum]
          congr 1; refine sum_congr rfl fun r _ => ?_
          have hdp : dpow (d - 1) ((1 - lam / 2) * ((Lblk + r : ℕ) : ℝ)) =
              dpow (d - 1) ((1 - lam / 2) * (Lblk : ℝ)) * dpow (d - 1) ((1 - lam / 2) * (r : ℝ)) := by
            rw [← dpow_add_eq]; congr 1; push_cast; ring
          rw [hdp, show v.length + (Lblk + r) + 1 = v.length + Lblk + r + 1 by omega,
            show v.length + (Lblk + r) = v.length + Lblk + r by omega]; ring
        rw [hsum_split, mul_add, add_comm]
        refine add_le_add le_rfl ?_
        calc dpow (d - 1) ((1 - lam / 2) * (Lblk : ℝ)) * _
            ≤ dpow (d - 1) ((1 - lam / 2) * (Lblk : ℝ)) * (2 * Acoeff * _) :=
              mul_le_mul_of_nonneg_left hM'bd (SC.Proj.dpow_nonneg _ _)
          _ = 2 * Acoeff * (dpow (d - 1) ((1 - lam / 2) * (Lblk : ℝ)) * _) := by ring
      · -- Base case at `v ++ s0`: either hits `ov` (both diffs 0), or non-regular with `∀ y ∈ S, ¬ y <+: γ` so `F₁ = X₁` and `F₀ = X₀`!
        have hzero : (F₁ (v ++ s0) - F₀ (v ++ s0)) - ((X₁ (v ++ s0) : ℂ) - (X₀ (v ++ s0) : ℂ)) = 0 := by
          rcases hcase with hgood | ⟨_, _, _, _, hy_or⟩
          · exact absurd hgood hchild_reg
          · -- `hsh1` says `y₁ = X₁ (v ++ s0) ∨ v ++ s0 ∈ S`, and `v ++ s0 ∉ S` by `hno_γ`!
            have hnotS : v ++ s0 ∉ S := fun hmem => hno_γ (v ++ s0) hmem hvs0_pre
            obtain ⟨_, hcase0⟩ := hsh0.2.2.2 s0 hs0_len
            have hF1_eq : F₁ (v ++ s0) = (X₁ (v ++ s0) : ℂ) := by
              obtain ⟨_, y1, _, hFy1, hy1_or⟩ := (hsh1.2.2.2 s0 hs0_len).2.resolve_left hchild_reg
              rcases hy1_or with rfl | hmem
              · exact hFy1 w
              · exact absurd hmem hnotS
            have hF0_eq : F₀ (v ++ s0) = (X₀ (v ++ s0) : ℂ) := by
              obtain ⟨_, y0, _, hFy0, hy0_or⟩ := hcase0.resolve_left hchild_reg
              rcases hy0_or with rfl | hmem
              · exact hFy0 w
              · exact absurd hmem hnotS
            rw [hF1_eq, hF0_eq]; ring
        refine ⟨1, by omega, ?_⟩
        rw [hzero, norm_zero, mul_zero, zero_add] at hbound1
        simpa only [one_mul] using hbound1
  -- Assemble final root and internal-level bounds
  have hCmix_half : 2 * Acoeff * (3 * (d : ℝ) ^ 2) = CmixF hd ε / 2 := by
    dsimp only [Acoeff, CmixF]; field_simp [hd0.ne']; ring
  intro v hv hact hvγ
  have hroot_bd : ‖(F₁ v - F₀ v) - ((X₁ v : ℂ) - (X₀ v : ℂ))‖ ≤
      CmixF hd ε / 2 * ∑ y ∈ S.filter (v <+: ·),
        dpow (d - 1) ((1 - lam) * (unionLenFrom v [γ, y] : ℝ)) := by
    obtain ⟨M, hMle, hMbd⟩ := hroot_unroll (T0.mx - v.length) v rfl hv hact hvγ
    have hcomp := hgeom_compress v (M * Lblk) hvγ hMle
    calc _ ≤ 2 * Acoeff * (3 * (d : ℝ) ^ 2 * ∑ y ∈ S.filter (v <+: ·),
            dpow (d - 1) ((1 - lam) * (unionLenFrom v [γ, y] : ℝ))) :=
          hMbd.trans (mul_le_mul_of_nonneg_left hcomp (by positivity))
      _ = (2 * Acoeff * (3 * (d : ℝ) ^ 2)) * ∑ y ∈ S.filter (v <+: ·),
            dpow (d - 1) ((1 - lam) * (unionLenFrom v [γ, y] : ℝ)) := by ring
      _ = CmixF hd ε / 2 * ∑ y ∈ S.filter (v <+: ·),
            dpow (d - 1) ((1 - lam) * (unionLenFrom v [γ, y] : ℝ)) := by rw [hCmix_half]
  refine ⟨hroot_bd, fun k p hkp hvpγ => ?_⟩
  have hγ_gt := hγ_gt_of_reg v hv hvγ
  have hst := hbilin_step v hv hact k p hkp hvpγ
  set δ0 : Pos (d - 1) := (γ.drop (v ++ p).length).take k
  have hδ0_len : δ0.length = k := by
    rw [List.length_take, List.length_drop, List.length_append, min_eq_left (by omega)]
  have hvpδ0_pre : v ++ p ++ δ0 <+: γ := by
    have hdrop : (v ++ p) ++ γ.drop (v ++ p).length = γ :=
      (congrArg (· ++ γ.drop (v ++ p).length) (List.prefix_iff_eq_take.mp hvpγ)).trans
        (List.take_append_drop (v ++ p).length γ)
    conv_rhs => rw [← hdrop]
    exact List.prefix_append_right_inj (v ++ p) |>.mpr (List.take_prefix k _)
  have hpow_k : (Real.exp (30 * s₀) / (d : ℝ)) ^ k ≤ dpow (d - 1) ((1 - lam / 2) * (k : ℝ)) := by
    rw [mul_comm (1 - lam / 2), dpow_nat_mul_eq]; exact pow_le_pow_left₀ (by positivity) hstep_1 k
  have hterm1 : (Real.exp (30 * s₀) / (d : ℝ)) ^ k *
      ‖(F₁ (v ++ p ++ δ0) - F₀ (v ++ p ++ δ0)) -
        ((X₁ (v ++ p ++ δ0) : ℂ) - (X₀ (v ++ p ++ δ0) : ℂ))‖ ≤
      CmixF hd ε / 2 * ∑ y ∈ S.filter (v ++ p <+: ·),
        dpow (d - 1) ((1 - lam) * (unionLenFrom (v ++ p) [γ, y] : ℝ)) := by
    set s0 : Pos (d - 1) := p ++ δ0
    have hs0_len : s0.length = Lblk := by rw [List.length_append, hδ0_len]; omega
    have hvs0_eq : v ++ p ++ δ0 = v ++ s0 := by simp [s0, List.append_assoc]
    rw [hvs0_eq]
    have hvs0_pre : v ++ s0 <+: γ := by rwa [← hvs0_eq]
    obtain ⟨hnb_v, hap_v⟩ := (hactive_iff v).mp hact
    have hsh1 := shell_sandB hd' hL1 hb2 T0 W θ st₁ σ ov hov v hv hnb_v hap_v
    have hsh0 := shell_sandB hd' hL1 hb2 T0 W θ st₀ σ ov hov v hv hnb_v hap_v
    obtain ⟨hnu, hcase1⟩ := hsh1.2.2.2 s0 hs0_len
    by_cases hchild_reg : isRegOf Lblk bblk T0 f (v ++ s0) = true ∧ P8.Layout.Apart ov (v ++ s0)
    · obtain ⟨M', hM'le, hM'bd⟩ := hroot_unroll (T0.mx - (v ++ s0).length) (v ++ s0) rfl
        hchild_reg.1 ((hactive_iff _).mpr ⟨hnu, hchild_reg.2⟩) hvs0_pre
      have hchild_bd : ‖(F₁ (v ++ s0) - F₀ (v ++ s0)) - ((X₁ (v ++ s0) : ℂ) - (X₀ (v ++ s0) : ℂ))‖ ≤
          CmixF hd ε / 2 * ∑ y ∈ S.filter (v ++ s0 <+: ·),
            dpow (d - 1) ((1 - lam) * (unionLenFrom (v ++ s0) [γ, y] : ℝ)) := by
        have hcomp := hgeom_compress (v ++ s0) (M' * Lblk) hvs0_pre hM'le
        calc _ ≤ 2 * Acoeff * (3 * (d : ℝ) ^ 2 * _) := hM'bd.trans (mul_le_mul_of_nonneg_left hcomp (by positivity))
          _ = CmixF hd ε / 2 * _ := by rw [← hCmix_half]; ring
      calc _ ≤ dpow (d - 1) ((1 - lam / 2) * (k : ℝ)) * (CmixF hd ε / 2 * ∑ y ∈ S.filter (v ++ s0 <+: ·),
              dpow (d - 1) ((1 - lam) * (unionLenFrom (v ++ s0) [γ, y] : ℝ))) :=
            mul_le_mul hpow_k hchild_bd (norm_nonneg _) (SC.Proj.dpow_nonneg _ _)
        _ = CmixF hd ε / 2 * ∑ y ∈ S.filter (v ++ s0 <+: ·),
              dpow (d - 1) ((1 - lam / 2) * (k : ℝ)) *
                dpow (d - 1) ((1 - lam) * (unionLenFrom (v ++ s0) [γ, y] : ℝ)) := by
            rw [mul_left_comm, Finset.mul_sum]
        _ ≤ CmixF hd ε / 2 * ∑ y ∈ S.filter (v ++ s0 <+: ·),
              dpow (d - 1) ((1 - lam) * (unionLenFrom (v ++ p) [γ, y] : ℝ)) := by
            refine mul_le_mul_of_nonneg_left (sum_le_sum fun y hy => ?_) (by have := CmixF_nonneg hd ε h; linarith)
            have hvs0_y : v ++ s0 <+: y := (Finset.mem_filter.mp hy).2
            have hvp_y : v ++ p <+: y := (List.prefix_append (v ++ p) δ0).trans (by rwa [hvs0_eq])
            have hlen_add : k + unionLenFrom (v ++ s0) [γ, y] = unionLenFrom (v ++ p) [γ, y] := by
              have h1 := length_add_unionLenFrom_eq hvs0_pre hvs0_y
              have h2 := length_add_unionLenFrom_eq hvpγ hvp_y
              rw [List.length_append, hs0_len] at h1
              rw [List.length_append] at h2
              omega
            have hdp_k : dpow (d - 1) ((1 - lam / 2) * (k : ℝ)) ≤ dpow (d - 1) ((1 - lam) * (k : ℝ)) :=
              dpow_mono_le hd' (by nlinarith only [hlam0, Nat.cast_nonneg (α := ℝ) k])
            calc _ ≤ dpow (d - 1) ((1 - lam) * (k : ℝ)) *
                  dpow (d - 1) ((1 - lam) * (unionLenFrom (v ++ s0) [γ, y] : ℝ)) :=
                mul_le_mul_of_nonneg_right hdp_k (SC.Proj.dpow_nonneg _ _)
              _ = dpow (d - 1) ((1 - lam) * (unionLenFrom (v ++ p) [γ, y] : ℝ)) := by
                rw [← dpow_add_eq]; congr 1
                have : (k : ℝ) + (unionLenFrom (v ++ s0) [γ, y] : ℝ) = (unionLenFrom (v ++ p) [γ, y] : ℝ) := by
                  exact_mod_cast hlen_add
                rw [← this]; ring
        _ ≤ CmixF hd ε / 2 * ∑ y ∈ S.filter (v ++ p <+: ·),
              dpow (d - 1) ((1 - lam) * (unionLenFrom (v ++ p) [γ, y] : ℝ)) := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg (fun y hy => ?_)
              (fun _ _ _ => SC.Proj.dpow_nonneg _ _)) (by have := CmixF_nonneg hd ε h; linarith)
            obtain ⟨hyS, hypre⟩ := Finset.mem_filter.mp hy
            exact Finset.mem_filter.mpr ⟨hyS, (List.prefix_append (v ++ p) δ0).trans (by rwa [hvs0_eq])⟩
    · have hnotS : v ++ s0 ∉ S := fun hmem => hno_γ (v ++ s0) hmem hvs0_pre
      obtain ⟨_, hcase0⟩ := hsh0.2.2.2 s0 hs0_len
      have hF1_eq : F₁ (v ++ s0) = (X₁ (v ++ s0) : ℂ) := by
        obtain ⟨_, y1, _, hFy1, hy1_or⟩ := hcase1.resolve_left hchild_reg
        rcases hy1_or with rfl | hmem; exact hFy1 w; exact absurd hmem hnotS
      have hF0_eq : F₀ (v ++ s0) = (X₀ (v ++ s0) : ℂ) := by
        obtain ⟨_, y0, _, hFy0, hy0_or⟩ := hcase0.resolve_left hchild_reg
        rcases hy0_or with rfl | hmem; exact hFy0 w; exact absurd hmem hnotS
      rw [hF1_eq, hF0_eq]; simp only [sub_self, norm_zero, mul_zero]
      exact mul_nonneg (by have := CmixF_nonneg hd ε h; linarith) (sum_nonneg fun _ _ => SC.Proj.dpow_nonneg _ _)
  have hterm2 : Acoeff * ∑ t ∈ range k,
      dpow (d - 1) ((1 - lam / 2) * (t : ℝ)) *
      dpow (d - 1) ((1 - lam / 2) * ((γ.length - ((v ++ p).length + t + 1) : ℕ) : ℝ)) *
      ∑ y ∈ S.filter (γ.take ((v ++ p).length + t) <+: ·),
        dpow (d - 1) ((1 - lam) * ((y.length - ((v ++ p).length + t + 1) : ℕ) : ℝ)) ≤
      CmixF hd ε / 2 * ∑ y ∈ S.filter (v ++ p <+: ·),
        dpow (d - 1) ((1 - lam) * (unionLenFrom (v ++ p) [γ, y] : ℝ)) := by
    have hcomp := hgeom_compress (v ++ p) k hvpγ (by rw [List.length_append]; omega)
    calc _ ≤ Acoeff * (3 * (d : ℝ) ^ 2 * _) := mul_le_mul_of_nonneg_left hcomp hAcoeff_nn
      _ ≤ (2 * Acoeff * (3 * (d : ℝ) ^ 2)) * _ := by
          have hnn : 0 ≤ Acoeff * (3 * (d : ℝ) ^ 2) * ∑ y ∈ S.filter (v ++ p <+: ·),
              dpow (d - 1) ((1 - lam) * (unionLenFrom (v ++ p) [γ, y] : ℝ)) :=
            mul_nonneg (mul_nonneg hAcoeff_nn (by positivity)) (sum_nonneg fun _ _ => SC.Proj.dpow_nonneg _ _)
          linarith
      _ = CmixF hd ε / 2 * _ := by rw [hCmix_half]
  calc _ ≤ _ := hst.trans (add_le_add hterm1 hterm2)
    _ = CmixF hd ε * _ := by ring

end Z7Bounds

end CritFPTAS.CA1V2J.P16.altAgyR2
end
