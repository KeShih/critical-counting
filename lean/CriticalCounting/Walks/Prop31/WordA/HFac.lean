import CriticalCounting.Walks.Prop31.WordA.Tanh

/-!
# Walks Prop 3.1, lane L16: the lifted calibration factor near neutrality (B4.2.4, part 2)

Paper (*Critical Ising and hard-core counting by compressing walks*, §9.2, (eq:cancel)):

> The conversion factors `e^{−h(X)} ∫_0^1 ℓ'((1−s)Y⁰ + sY¹) ds` [...] equal `ℓ'(y_*)` at neutrality.

Blueprint B4.2.4 (2): `c(X) − c_* = Σ_k X_k Γ_k(X)` with `Γ_k` analytic on the `c/b` tube and
polynomially bounded. For the factor `e^{−h}`: with `σ = (1 + b²|X|²)^{1/2}` (principal branch),
`h = κ₀ b |X|² /(σ + 1)` and `e^{−h} − 1 = −h φ(−h)`, `φ = dslope exp 0`, so
`e^{−h} − 1 = Σ_k X_k G_k`, `G_k = −φ(−h) κ₀ b X_k /(σ + 1)`, `|G_k| ≤ 5κ₀b ≤ b` on the tube
(`κ₀ ≤ 1/5`: then `|h| ≤ 1`, `|φ(−h)| ≤ 2`, `Re σ ≥ 0`).

## Main statements
* `sqN`, `re_sqN_nonneg`, `sqN_sq`, `hN_eq` (`h = κ₀ b|X|²/(σ+1)`), `phiE`, `kG`, `expH_sub_one`
  (`e^{−h} − 1 = Σ_k G_k X_k` on the domain), `norm_kG_le` (`≤ b`), `differentiableOn_kG`.
* **`expH_one_apply_le`** (K2): `‖((e^{−h})~ − 1) w‖ ≤ 128 b³ (‖|X| w‖ + ‖(Ỹ⁰−Y⁰)w‖ + ‖(Ỹ¹−Y¹)w‖)`
  for inputs in `[0,2]` within `γ ≤ 1/(8b)`, `0 ≤ κ₀ ≤ 1/5`, `b ≥ 1`.

## Deviations
`κ₀ ≤ 1/5` (the paper's `κ_0` is a small fixed constant; L10 uses `κ₀ ≤ kap d`).
-/

noncomputable section

set_option linter.unusedSectionVars false

open Complex Set Finset

namespace CriticalCounting.Walks.Prop31.WordA

open CriticalCounting CriticalCounting.Walks.Prop31.FC CriticalCounting.Walks.Prop31.Word
  CriticalCounting.Walks.Prop31.Sec8.Holo

variable (d : ℕ)

/-- `σ = (1 + b²|X|²)^{1/2}` (principal branch) at the offsets of `ζ`. -/
def sqN (b : ℝ) (ζ : Fin 2 → ℂ) : ℂ :=
  radC b (ζ 0 - yStar d) (ζ 1 - yStar d) ^ ((1 / 2 : ℝ) : ℂ)

lemma re_sqN_nonneg (b : ℝ) (ζ : Fin 2 → ℂ) : 0 ≤ (sqN d b ζ).re := by
  unfold sqN
  rw [cpow_ofReal_re]
  refine mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (Real.cos_nonneg_of_mem_Icc ⟨?_, ?_⟩)
  · have := neg_pi_lt_arg (radC b (ζ 0 - yStar d) (ζ 1 - yStar d)); nlinarith [Real.pi_pos]
  · have := arg_le_pi (radC b (ζ 0 - yStar d) (ζ 1 - yStar d)); nlinarith [Real.pi_pos]

lemma sqN_add_one_ne (b : ℝ) (ζ : Fin 2 → ℂ) : sqN d b ζ + 1 ≠ 0 := fun h => by
  have := congrArg Complex.re h
  simp only [add_re, one_re, zero_re] at this
  linarith [re_sqN_nonneg d b ζ]

lemma one_le_norm_sqN_add_one (b : ℝ) (ζ : Fin 2 → ℂ) : 1 ≤ ‖sqN d b ζ + 1‖ := by
  refine le_trans ?_ (re_le_norm _)
  simp only [add_re, one_re]
  linarith [re_sqN_nonneg d b ζ]

lemma sqN_sq (b : ℝ) (ζ : Fin 2 → ℂ) :
    sqN d b ζ ^ 2 = radC b (ζ 0 - yStar d) (ζ 1 - yStar d) := by
  unfold sqN
  rw [← cpow_nat_mul]
  norm_num

/-- `h = κ₀ b |X|² / (σ + 1)`. -/
lemma hN_eq {κ₀ b : ℝ} (hb : b ≠ 0) (ζ : Fin 2 → ℂ) :
    hN d κ₀ b ζ = ((κ₀ * b : ℝ) : ℂ) * ((ζ 0 - yStar d) ^ 2 + (ζ 1 - yStar d) ^ 2) /
      (sqN d b ζ + 1) := by
  have hne := sqN_add_one_ne d b ζ
  have hsq := sqN_sq d b ζ
  rw [eq_div_iff hne]
  unfold hN hC
  rw [show radC b (ζ 0 - yStar d) (ζ 1 - yStar d) ^ ((1 / 2 : ℝ) : ℂ) = sqN d b ζ from rfl]
  unfold radC at hsq
  have hb' : (b : ℂ) ≠ 0 := by exact_mod_cast hb
  push_cast
  field_simp
  linear_combination (κ₀ : ℂ) * hsq

/-- `φ(z) = (e^z − 1)/z`, `φ(0) = 1`. -/
def phiE : ℂ → ℂ := dslope Complex.exp 0

lemma exp_sub_one_eq (z : ℂ) : Complex.exp z - 1 = z * phiE z := by
  have := sub_smul_dslope Complex.exp 0 z
  rw [sub_zero, smul_eq_mul, Complex.exp_zero] at this
  exact this.symm

lemma differentiable_phiE : DifferentiableOn ℂ phiE univ :=
  (differentiableOn_dslope (Filter.univ_mem)).2 Complex.differentiable_exp.differentiableOn

lemma norm_phiE_le {z : ℂ} (hz : ‖z‖ ≤ 1) : ‖phiE z‖ ≤ 2 := by
  by_cases h0 : z = 0
  · subst h0
    simp only [phiE, dslope_same, Complex.deriv_exp, Complex.exp_zero, norm_one]
    norm_num
  · have e : phiE z = (Complex.exp z - 1) / z := by
      rw [phiE, dslope_of_ne _ h0, slope_def_field, sub_zero, Complex.exp_zero]
    rw [e, norm_div]
    rw [div_le_iff₀ (norm_pos_iff.2 h0)]
    exact Complex.norm_exp_sub_one_le hz

/-- `G_k = −φ(−h) κ₀ b X_k /(σ + 1)`. -/
def kG (κ₀ b : ℝ) (k : Fin 2) (ζ : Fin 2 → ℂ) : ℂ :=
  -phiE (-hN d κ₀ b ζ) * ((κ₀ * b : ℝ) : ℂ) * (ζ k - yStar d) / (sqN d b ζ + 1)

/-- `e^{−h} − 1 = Σ_k G_k X_k` (everywhere). -/
lemma expH_sub_one {κ₀ b : ℝ} (hb : b ≠ 0) (ζ : Fin 2 → ℂ) :
    kE d κ₀ b (-1) ζ - 1 = ∑ k, kG d κ₀ b k ζ * (ζ k - yStar d) := by
  have hne := sqN_add_one_ne d b ζ
  rw [Fin.sum_univ_two]
  unfold kE kG
  rw [show ((-1 : ℝ) : ℂ) * hN d κ₀ b ζ = -hN d κ₀ b ζ by push_cast; ring, exp_sub_one_eq,
    hN_eq d hb]
  field_simp
  ring

/-! ### Holomorphy and bounds -/

lemma differentiableOn_sqN (b : ℝ) : DifferentiableOn ℂ (sqN d b) (UC d b) :=
  (differentiable_radN d b).differentiableOn.cpow_const fun ζ hζ => Or.inl hζ

lemma differentiableOn_kG (κ₀ b : ℝ) (k : Fin 2) : DifferentiableOn ℂ (kG d κ₀ b k) (UC d b) := by
  have hden : DifferentiableOn ℂ (fun ζ => (sqN d b ζ + 1)⁻¹) (UC d b) :=
    ((differentiableOn_sqN d b).add (differentiableOn_const _)).inv
      fun ζ _ => sqN_add_one_ne d b ζ
  have hnum : DifferentiableOn ℂ (fun ζ : Fin 2 → ℂ =>
      -phiE (-hN d κ₀ b ζ) * ((κ₀ * b : ℝ) : ℂ) * (ζ k - yStar d)) (UC d b) := by
    refine (((differentiable_phiE.comp (differentiableOn_hN d κ₀ b).neg
      (mapsTo_univ _ _)).neg).mul (differentiableOn_const _)).mul ?_
    exact (differentiable_apply k).differentiableOn.sub (differentiableOn_const _)
  have h : DifferentiableOn ℂ (fun ζ : Fin 2 → ℂ =>
      (-phiE (-hN d κ₀ b ζ) * ((κ₀ * b : ℝ) : ℂ) * (ζ k - yStar d)) * (sqN d b ζ + 1)⁻¹)
      (UC d b) := hnum.mul hden
  refine h.congr fun ζ _ => ?_
  simp only [kG, div_eq_mul_inv]

variable {d}

lemma norm_kG_le {κ₀ b : ℝ} (hκ : 0 ≤ κ₀) (hκ5 : κ₀ ≤ 1 / 5) (hb : 1 ≤ b) (hd : 2 ≤ d)
    (k : Fin 2) {ζ : Fin 2 → ℂ} (hζ : ζ ∈ polyRect (lo0 2) (hi2 2) (rb b)) :
    ‖kG d κ₀ b k ζ‖ ≤ b := by
  have hh : ‖-hN d κ₀ b ζ‖ ≤ 1 := by
    rw [norm_neg]; exact (norm_hN_le hκ hb hd hζ).trans (by linarith)
  have hphi := norm_phiE_le hh
  have hX := norm_off_le hb hd hζ k
  have hden := one_le_norm_sqN_add_one d b ζ
  unfold kG
  rw [norm_div, norm_mul, norm_mul, norm_neg, norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ κ₀ * b)]
  rw [div_le_iff₀ (by linarith)]
  have hb0 : 0 ≤ b := by linarith
  calc ‖phiE (-hN d κ₀ b ζ)‖ * (κ₀ * b) * ‖ζ k - yStar d‖ ≤ 2 * (κ₀ * b) * (5 / 2) := by
        gcongr
    _ = 5 * κ₀ * b := by ring
    _ ≤ b * 1 := by nlinarith
    _ ≤ b * ‖sqN d b ζ + 1‖ := mul_le_mul_of_nonneg_left hden hb0

section Lifted

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

local notation "E" => EuclideanSpace ℂ ι

lemma kG_lift_le (Ψ : E ≃L[ℂ] E) (hd : 2 ≤ d) {κ₀ b γ : ℝ} (hκ : 0 ≤ κ₀) (hκ5 : κ₀ ≤ 1 / 5)
    (hb : 1 ≤ b) (hγ : γ ≤ 1 / (8 * b)) {Y0 Y1 : ι → ℝ} (h0 : InpOK Ψ γ Y0) (h1 : InpOK Ψ γ Y1)
    (k : Fin 2) :
    ‖liftCLM Ψ (fun a => kG d κ₀ b k (fun l => ((two Y0 Y1 l a : ℝ) : ℂ)))‖ ≤ 64 * b ^ 3 := by
  have hγ' : γ ≤ rb b / 2 := by
    unfold rb; rw [show 1 / (4 * b) / 2 = 1 / (8 * b) by ring]; exact hγ
  have h := (lifted_fun_bounds Ψ (rb_pos hb) hγ' (lo_le_hi2 2) (two Y0 Y1)
    (fun l a => ((two Y0 Y1 l a : ℝ) : ℂ)) (two_mem h0 h1) (two_close h0 h1)
    (isOpen_UC d b) (polyRect_sub_UC hb hd) (differentiableOn_kG d κ₀ b k)
    (M := b) fun ζ hζ => norm_kG_le hκ hκ5 hb hd k
      (polyBdry_subset_polyRect (rb_pos hb).le (lo_le_hi2 2) hζ)).1
  refine h.trans ?_
  have := K0_two_le hb
  calc K0 (lo0 2) (hi2 2) (rb b) * b ≤ 64 * b ^ 2 * b :=
        mul_le_mul_of_nonneg_right this (by linarith)
    _ = 64 * b ^ 3 := by ring

lemma kE_two_neg (κ₀ b : ℝ) (Y0 Y1 : ι → ℝ) (a : ι) :
    kE d κ₀ b (-1) (fun l => ((two Y0 Y1 l a : ℝ) : ℂ)) =
      (Real.exp ((-1) * calH κ₀ b (Y0 a - yStar d) (Y1 a - yStar d)) : ℂ) := kE_two _ _ _ _ _ _

/-- **(K2)**: `‖((e^{−h})~ − 1) w‖ ≤ 128 b³ (‖|X| w‖ + ‖(Ỹ⁰ − Y⁰)w‖ + ‖(Ỹ¹ − Y¹)w‖)`. -/
theorem expH_one_apply_le (Ψ : E ≃L[ℂ] E) (hd : 2 ≤ d) {κ₀ b γ : ℝ} (hκ : 0 ≤ κ₀)
    (hκ5 : κ₀ ≤ 1 / 5) (hb : 1 ≤ b) (hγ : γ ≤ 1 / (8 * b)) {Y0 Y1 : ι → ℝ}
    (h0 : InpOK Ψ γ Y0) (h1 : InpOK Ψ γ Y1) (w : E) :
    ‖(liftCLM Ψ (fun a => (Real.exp ((-1) * calH κ₀ b (Y0 a - yStar d) (Y1 a - yStar d)) : ℂ))
        - 1) w‖ ≤ 128 * b ^ 3 * (‖diagCLM (absX d Y0 Y1) w‖ + errA Ψ Y0 w + errA Ψ Y1 w) := by
  have hb0 : b ≠ 0 := by positivity
  set z : Fin 2 → ι → ℝ := two Y0 Y1
  have heq : liftCLM Ψ (fun a => (Real.exp ((-1) * calH κ₀ b (Y0 a - yStar d)
      (Y1 a - yStar d)) : ℂ)) - 1 = ∑ k : Fin 2,
        liftCLM Ψ (fun a => kG d κ₀ b k (fun l => ((z l a : ℝ) : ℂ))) *
          liftCLM Ψ (fun a => ((z k a : ℝ) : ℂ) - (yStar d : ℂ)) := by
    simp_rw [← liftCLM_mul]
    rw [← liftCLM_sum, ← liftCLM_one Ψ, ← liftCLM_sub]
    congr 1; funext a
    rw [← kE_two_neg (d := d) κ₀ b Y0 Y1 a, expH_sub_one d hb0]
  rw [heq, ContinuousLinearMap.sum_apply, Fin.sum_univ_two]
  have hoff : ∀ k : Fin 2, ‖liftCLM Ψ (fun a => ((z k a : ℝ) : ℂ) - (yStar d : ℂ)) w‖ ≤
      ‖diagCLM (absX d Y0 Y1) w‖ + errA Ψ Y0 w + errA Ψ Y1 w := by
    intro k
    fin_cases k
    · have e : (fun a => ((z 0 a : ℝ) : ℂ) - (yStar d : ℂ)) =
          fun a => ((comb Y0 Y1 0 a : ℝ) : ℂ) - (yStar d : ℂ) := by
        funext a; simp [z, two, comb]
      simp only [Fin.zero_eta, Fin.isValue]
      rw [e]
      exact comb_off_apply_le Ψ Y0 Y1 ⟨le_rfl, zero_le_one⟩ w
    · have e : (fun a => ((z 1 a : ℝ) : ℂ) - (yStar d : ℂ)) =
          fun a => ((comb Y0 Y1 1 a : ℝ) : ℂ) - (yStar d : ℂ) := by
        funext a; simp [z, two, comb]
      simp only [Fin.mk_one, Fin.isValue]
      rw [e]
      exact comb_off_apply_le Ψ Y0 Y1 ⟨zero_le_one, le_rfl⟩ w
  have hk : ∀ k : Fin 2, ‖(liftCLM Ψ (fun a => kG d κ₀ b k (fun l => ((z l a : ℝ) : ℂ))) *
      liftCLM Ψ (fun a => ((z k a : ℝ) : ℂ) - (yStar d : ℂ))) w‖ ≤
        64 * b ^ 3 * (‖diagCLM (absX d Y0 Y1) w‖ + errA Ψ Y0 w + errA Ψ Y1 w) := by
    intro k
    rw [ContinuousLinearMap.mul_apply]
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    exact mul_le_mul (kG_lift_le Ψ hd hκ hκ5 hb hγ h0 h1 k) (hoff k) (norm_nonneg _)
      (by positivity)
  refine (norm_add_le _ _).trans ?_
  linarith [hk 0, hk 1]

end Lifted

end CriticalCounting.Walks.Prop31.WordA
